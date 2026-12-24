/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Sprouts.CanonicalSoundness

/-!
# Pure-Kernel Certificate Checker for Normal & Misère Sprouts

Zero-dependency Lean 4 formalization on top of `Sprouts.PlanarSemantics` and
`Sprouts.CanonicalSoundness`:
1. `BraunTree α`: `O(log N)` random-access lookup table with `BraunTree.get?_ofList`.
2. Normal-play certificate checker (`NormalChildJust`, `NormalJust`, `NormalEntry`,
   `checkNormalEntry`, `checkNormalRange`, `checkNormalCert`, `checkNormalCert_sound`,
   `normalLoss_of_cert`, `normalWin_of_cert`).
3. Misère-play certificate checker (`MisereJust`, `MisereEntry`, `checkMisereEntry`,
   `checkMisereRange`, `checkMisereCert`, `checkMisereCert_sound`,
   `misereWin_of_cert`, `misereLoss_of_cert`).
4. Built-in pure-kernel `decide` smoke tests for Normal and Misère `n = 1`.
-/

namespace Sprouts.CertChecker

open Sprouts.PlanarSemantics
open Sprouts.CanonicalSoundness

/-! ### 1. O(log N) Braun-Tree Table (`BraunTree α`) -/

inductive BraunTree (α : Type) where
  | leaf : BraunTree α
  | node : α → BraunTree α → BraunTree α → BraunTree α

def BraunTree.insert {α : Type} (x : α) : BraunTree α → BraunTree α
  | .leaf => .node x .leaf .leaf
  | .node y l r => .node x (BraunTree.insert y r) l

def BraunTree.ofList {α : Type} (xs : List α) : BraunTree α :=
  xs.foldr BraunTree.insert .leaf

def BraunTree.get? {α : Type} : BraunTree α → Nat → Option α
  | .leaf, _ => none
  | .node x _ _, 0 => some x
  | .node _ l r, n + 1 =>
    if n % 2 == 0 then l.get? (n / 2) else r.get? (n / 2)

theorem BraunTree.get?_insert {α : Type} (x : α) (t : BraunTree α) (i : Nat) :
    (t.insert x).get? i = match i with | 0 => some x | k + 1 => t.get? k := by
  induction t generalizing x i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [BraunTree.insert, BraunTree.get?]
      split <;> rfl
  | node y l r ihl ihr =>
    cases i with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        simp only [BraunTree.insert, BraunTree.get?, Nat.zero_mod, beq_self_eq_true, ↓reduceIte,
          Nat.zero_div, ihr]
      | succ m =>
        by_cases hmod : (m + 1) % 2 = 0
        · have hm1 : m % 2 ≠ 0 := by omega
          have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
          simp only [BraunTree.insert, BraunTree.get?, hmod, beq_self_eq_true, ↓reduceIte, hdiv,
            ihr, beq_false_of_ne hm1, Bool.false_eq_true]
        · have hm0 : m % 2 = 0 := by omega
          have hdiv : (m + 1) / 2 = m / 2 := by omega
          simp only [BraunTree.insert, BraunTree.get?, beq_false_of_ne hmod, Bool.false_eq_true,
            ↓reduceIte, hdiv, hm0, beq_self_eq_true]

theorem BraunTree.get?_ofList {α : Type} (xs : List α) (i : Nat) :
    (BraunTree.ofList xs).get? i = xs[i]? := by
  induction xs generalizing i with
  | nil =>
    simp [BraunTree.ofList, BraunTree.get?]
  | cons x xs ih =>
    simp only [BraunTree.ofList, List.foldr_cons]
    rw [BraunTree.get?_insert]
    cases i with
    | zero => rfl
    | succ k =>
      simpa [BraunTree.ofList] using ih k

/-! ### 2. Normal-Play Certificate Structures & Pure-Kernel Checker -/

inductive NormalChildJust where
  | empty : NormalChildJust
  | split (j : Nat) (idxs : List Nat) : NormalChildJust
deriving Repr, DecidableEq

inductive NormalJust where
  | lt (gp : Nat) (ref : Nat) : NormalJust
  | move (spec : MoveSpec) (idxs : List Nat) : NormalJust
  | all (ltIdxs : List Nat) (childJusts : List NormalChildJust) : NormalJust
deriving Repr, DecidableEq

structure NormalEntry where
  pos : Pos
  g : Nat
  claim : Bool
  just : NormalJust
deriving Repr, DecidableEq

/-- Check that every `(l, ref)` in `(lands, idxs)` points to a valid earlier `claim = true`
    entry for `l`, and that the XOR of their nimbers starting from `acc` equals `target`. -/
def checkMoveLands (t : BraunTree NormalEntry) (idx : Nat) :
    List Pos → List Nat → Nat → Nat → Bool
  | [], [], acc, target => acc == target
  | l :: ls, ref :: refs, acc, target =>
    if ref < idx then
      match t.get? ref with
      | some e' =>
        if e'.pos == l && e'.claim then
          checkMoveLands t idx ls refs (acc ^^^ e'.g) target
        else false
      | none => false
    else false
  | _, _, _, _ => false

/-- Check that `refs` has length `rem` and for each offset `m < rem`, `refs[m]` points to
    an earlier `claim = false` entry for `(pos, gp + m)`. -/
def checkLtRefs (t : BraunTree NormalEntry) (idx : Nat) (pos : Pos) :
    Nat → Nat → List Nat → Bool
  | _, 0, [] => true
  | gp, rem + 1, ref :: refs =>
    if ref < idx then
      match t.get? ref with
      | some e' =>
        if e'.pos == pos && e'.g == gp && !e'.claim then
          checkLtRefs t idx pos (gp + 1) rem refs
        else false
      | none => false
    else false
  | _, _, _ => false

/-- Single-pass checker for a `.split j idxs` child justification:
    verifies `idxs.length == lands.length`, `j < lands.length`, every `i ≠ j` points to an
    earlier `claim = true` entry for `lands[i]`, and `i = j` points to an earlier `claim = false`
    entry for `lands[j]` with nimber `g ^^^ xorExcept gs j`. -/
def checkSplitLands (t : BraunTree NormalEntry) (idx : Nat) (g : Nat) :
    Nat → List Pos → List Nat → Nat → Option Nat → Bool
  | _, [], [], acc, some gj => gj == (g ^^^ acc)
  | _, [], [], _, none => false
  | 0, l :: ls, ref :: refs, acc, none =>
    if ref < idx then
      match t.get? ref with
      | some e' =>
        if e'.pos == l && !e'.claim then
          checkSplitLands t idx g 0 ls refs acc (some e'.g)
        else false
      | none => false
    else false
  | 0, l :: ls, ref :: refs, acc, some gj =>
    if ref < idx then
      match t.get? ref with
      | some e' =>
        if e'.pos == l && e'.claim then
          checkSplitLands t idx g 0 ls refs (acc ^^^ e'.g) (some gj)
        else false
      | none => false
    else false
  | j + 1, l :: ls, ref :: refs, acc, none =>
    if ref < idx then
      match t.get? ref with
      | some e' =>
        if e'.pos == l && e'.claim then
          checkSplitLands t idx g j ls refs (acc ^^^ e'.g) none
        else false
      | none => false
    else false
  | _, _, _, _, _ => false

def checkNormalChild (t : BraunTree NormalEntry) (idx : Nat) (g : Nat)
    (mv : Pos) (cj : NormalChildJust) : Bool :=
  match cj with
  | .empty => (reducedLands mv).isEmpty && g != 0
  | .split j idxs => checkSplitLands t idx g j (reducedLands mv) idxs 0 none

def checkNormalChildren (t : BraunTree NormalEntry) (idx : Nat) (g : Nat) :
    List Pos → List NormalChildJust → Bool
  | [], [] => true
  | mv :: mvs, cj :: cjs =>
    checkNormalChild t idx g mv cj && checkNormalChildren t idx g mvs cjs
  | _, _ => false

def checkNormalEntry (t : BraunTree NormalEntry) (idx : Nat) (e : NormalEntry) : Bool :=
  if e.claim then
    match e.just with
    | .all ltIdxs childJusts =>
      checkLtRefs t idx e.pos 0 e.g ltIdxs &&
      checkNormalChildren t idx e.g (execMoves e.pos) childJusts
    | _ => false
  else
    match e.just with
    | .lt gp ref =>
      if gp < e.g && ref < idx then
        match t.get? ref with
        | some e' => e'.pos == e.pos && e'.g == gp && e'.claim
        | none => false
      else false
    | .move spec idxs =>
      match stepWitness e.pos spec with
      | none => false
      | some q => checkMoveLands t idx (reducedLands q) idxs 0 e.g
    | .all _ _ => false

def checkNormalRange (t : BraunTree NormalEntry) : List NormalEntry → Nat → Bool
  | [], _ => true
  | e :: es, idx => checkNormalEntry t idx e && checkNormalRange t es (idx + 1)

def checkNormalCert (entries : List NormalEntry) : Bool :=
  checkNormalRange (BraunTree.ofList entries) entries 0

theorem checkNormalRange_append (t : BraunTree NormalEntry) (xs ys : List NormalEntry) (k : Nat) :
    checkNormalRange t (xs ++ ys) k = true ↔
      checkNormalRange t xs k = true ∧ checkNormalRange t ys (k + xs.length) = true := by
  induction xs generalizing k with
  | nil =>
    simp [checkNormalRange]
  | cons x xs ih =>
    simp only [List.cons_append, checkNormalRange, Bool.and_eq_true, ih, List.length_cons]
    have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rw [hadd, and_assoc]

private theorem checkNormalRange_getElem (t : BraunTree NormalEntry) (es : List NormalEntry) (k : Nat)
    (h : checkNormalRange t es k = true) :
    ∀ i (hi : i < es.length), checkNormalEntry t (k + i) es[i] = true := by
  induction es generalizing k with
  | nil =>
    intro i hi; simp at hi
  | cons e es ih =>
    simp only [checkNormalRange, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero =>
      simpa using h.1
    | succ m =>
      simp only [List.length_cons] at hi
      have hrec := ih (k + 1) h.2 m (by omega)
      have hadd : k + 1 + m = k + (m + 1) := by omega
      rwa [hadd] at hrec

/-! #### 2.1 Soundness Lemmas for Normal-Play Helpers -/

def normalEntryHolds (e : NormalEntry) : Prop :=
  if e.claim then HasNimber e.pos e.g else ¬ HasNimber e.pos e.g

private theorem checkMoveLands_sound {t : BraunTree NormalEntry} {idx : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    {ls : List Pos} {refs : List Nat} {acc target : Nat}
    (h : checkMoveLands t idx ls refs acc target = true) :
    ∃ gs : List Nat, ∃ hlen : ls.length = gs.length,
      (∀ i (hi : i < ls.length), HasNimber ls[i] (gs[i]'(hlen ▸ hi))) ∧
      gs.foldl (· ^^^ ·) acc = target := by
  induction ls generalizing refs acc with
  | nil =>
    cases refs with
    | nil =>
      simp only [checkMoveLands, beq_iff_eq] at h
      exact ⟨[], rfl, ⟨fun i hi => by simp at hi, h⟩⟩
    | cons _ _ => simp [checkMoveLands] at h
  | cons l ls ih =>
    cases refs with
    | nil => simp [checkMoveLands] at h
    | cons ref refs =>
      simp only [checkMoveLands] at h
      split at h
      · next href =>
        cases hget : t.get? ref with
        | none => rw [hget] at h; cases h
        | some e' =>
          rw [hget] at h
          dsimp only at h
          split at h
          · next hok =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨gs, hlen, hlands, hxor⟩ := ih h
            have he' : HasNimber l e'.g := by
              have hh := ht ref href e' hget
              simp only [normalEntryHolds, hok.2, ↓reduceIte, hok.1] at hh
              exact hh
            refine ⟨e'.g :: gs, by simp [hlen], ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => exact he'
              | succ m =>
                simp only [List.length_cons] at hi
                exact hlands m (by omega)
            · simpa [List.foldl_cons] using hxor
          · cases h
      · cases h

private theorem checkLtRefs_sound {t : BraunTree NormalEntry} {idx : Nat} {pos : Pos}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    {gp rem : Nat} {refs : List Nat}
    (h : checkLtRefs t idx pos gp rem refs = true) :
    ∀ g', gp ≤ g' → g' < gp + rem → ¬ HasNimber pos g' := by
  induction rem generalizing gp refs with
  | zero =>
    intro g' h1 h2; omega
  | succ rem ih =>
    cases refs with
    | nil => simp [checkLtRefs] at h
    | cons ref refs =>
      simp only [checkLtRefs] at h
      split at h
      · next href =>
        cases hget : t.get? ref with
        | none => rw [hget] at h; cases h
        | some e' =>
          rw [hget] at h
          dsimp only at h
          split at h
          · next hok =>
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
            have he' : ¬ HasNimber pos gp := by
              have hh := ht ref href e' hget
              simp only [normalEntryHolds, hok.2, Bool.false_eq_true, ↓reduceIte,
                hok.1.1, hok.1.2] at hh
              exact hh
            intro g' h1 h2
            by_cases heq : g' = gp
            · subst heq; exact he'
            · exact ih h g' (by omega) (by omega)
          · cases h
      · cases h

private theorem checkSplitLands_tail_sound {t : BraunTree NormalEntry} {idx g : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    {ls : List Pos} {refs : List Nat} {acc gj : Nat}
    (h : checkSplitLands t idx g 0 ls refs acc (some gj) = true) :
    ∃ gs : List Nat, ∃ hlen : ls.length = gs.length,
      (∀ i (hi : i < ls.length), HasNimber ls[i] (gs[i]'(hlen ▸ hi))) ∧
      gj = g ^^^ gs.foldl (· ^^^ ·) acc := by
  induction ls generalizing refs acc with
  | nil =>
    cases refs with
    | nil =>
      simp only [checkSplitLands, beq_iff_eq] at h
      exact ⟨[], rfl, ⟨fun i hi => by simp at hi, h⟩⟩
    | cons _ _ => simp [checkSplitLands] at h
  | cons l ls ih =>
    cases refs with
    | nil => simp [checkSplitLands] at h
    | cons ref refs =>
      simp only [checkSplitLands] at h
      split at h
      · next href =>
        cases hget : t.get? ref with
        | none => rw [hget] at h; cases h
        | some e' =>
          rw [hget] at h
          dsimp only at h
          split at h
          · next hok =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨gs, hlen, hlands, hxor⟩ := ih h
            have he' : HasNimber l e'.g := by
              have hh := ht ref href e' hget
              simp only [normalEntryHolds, hok.2, ↓reduceIte, hok.1] at hh
              exact hh
            refine ⟨e'.g :: gs, by simp [hlen], ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => exact he'
              | succ m =>
                simp only [List.length_cons] at hi
                exact hlands m (by omega)
            · simpa [List.foldl_cons] using hxor
          · cases h
      · cases h

private theorem checkSplitLands_sound {t : BraunTree NormalEntry} {idx g : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    {j : Nat} {ls : List Pos} {refs : List Nat} {acc : Nat}
    (h : checkSplitLands t idx g j ls refs acc none = true) :
    ∃ gs : List Nat, ∃ hlen : ls.length = gs.length, ∃ hj : j < ls.length,
      (∀ i (hi : i < ls.length), i ≠ j → HasNimber ls[i] (gs[i]'(hlen ▸ hi))) ∧
      ¬ HasNimber ls[j] (g ^^^ (gs.set j 0).foldl (· ^^^ ·) acc) := by
  induction j generalizing ls refs acc with
  | zero =>
    cases ls with
    | nil =>
      cases refs <;> simp [checkSplitLands] at h
    | cons l ls =>
      cases refs with
      | nil => simp [checkSplitLands] at h
      | cons ref refs =>
        simp only [checkSplitLands] at h
        split at h
        · next href =>
          cases hget : t.get? ref with
          | none => rw [hget] at h; cases h
          | some e' =>
            rw [hget] at h
            dsimp only at h
            split at h
            · next hok =>
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
              obtain ⟨gs, hlen, hlands, hxor⟩ := checkSplitLands_tail_sound ht h
              have he' : ¬ HasNimber l e'.g := by
                have hh := ht ref href e' hget
                simp only [normalEntryHolds, hok.2, Bool.false_eq_true, ↓reduceIte, hok.1] at hh
                exact hh
              refine ⟨0 :: gs, by simp [hlen], by simp, ?_, ?_⟩
              · intro i hi hne
                cases i with
                | zero => exact absurd rfl hne
                | succ m =>
                  simp only [List.length_cons] at hi
                  exact hlands m (by omega)
              · simp only [List.getElem_cons_zero, List.set_cons_zero, List.foldl_cons, Nat.xor_zero]
                rwa [← hxor]
            · cases h
        · cases h
  | succ j ih =>
    cases ls with
    | nil =>
      cases refs <;> simp [checkSplitLands] at h
    | cons l ls =>
      cases refs with
      | nil => simp [checkSplitLands] at h
      | cons ref refs =>
        simp only [checkSplitLands] at h
        split at h
        · next href =>
          cases hget : t.get? ref with
          | none => rw [hget] at h; cases h
          | some e' =>
            rw [hget] at h
            dsimp only at h
            split at h
            · next hok =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨gs, hlen, hj, hothers, hneq⟩ := ih h
              have he' : HasNimber l e'.g := by
                have hh := ht ref href e' hget
                simp only [normalEntryHolds, hok.2, ↓reduceIte, hok.1] at hh
                exact hh
              refine ⟨e'.g :: gs, by simp [hlen], by simp; omega, ?_, ?_⟩
              · intro i hi hne
                cases i with
                | zero => exact he'
                | succ m =>
                  simp only [List.length_cons] at hi
                  exact hothers m (by omega) (fun hm => hne (congrArg Nat.succ hm))
              · simpa [List.set_cons_succ, List.foldl_cons] using hneq
            · cases h
        · cases h

private theorem checkNormalChild_sound {t : BraunTree NormalEntry} {idx g : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    {mv : Pos} {cj : NormalChildJust}
    (h : checkNormalChild t idx g mv cj = true) :
    ¬ HasNimber mv g := by
  cases cj with
  | empty =>
    simp only [checkNormalChild, Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne] at h
    have h0 : HasNimber mv 0 := by
      have hlen : (reducedLands mv).length = ([] : List Nat).length := by simp [h.1]
      exact hasNimber_of_reducedLands mv [] hlen (fun i hi => by simp [h.1] at hi)
    intro hg
    exact h.2 (hasNimber_unique hg h0)
  | split j idxs =>
    simp only [checkNormalChild] at h
    obtain ⟨gs, hlen, hj, hothers, hneq⟩ := checkSplitLands_sound ht h
    exact not_hasNimber_of_reducedLands mv g j gs hlen hj hothers hneq

private theorem checkNormalChildren_sound {t : BraunTree NormalEntry} {idx g : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    {mvs : List Pos} {cjs : List NormalChildJust}
    (h : checkNormalChildren t idx g mvs cjs = true) :
    ∀ mv ∈ mvs, ¬ HasNimber mv g := by
  induction mvs generalizing cjs with
  | nil =>
    intro mv hmv; cases hmv
  | cons mv mvs ih =>
    cases cjs with
    | nil => simp [checkNormalChildren] at h
    | cons cj cjs =>
      simp only [checkNormalChildren, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact checkNormalChild_sound ht h.1
      · exact ih h.2 x hx'

private theorem checkNormalEntry_sound {t : BraunTree NormalEntry} {idx : Nat} {e : NormalEntry}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → normalEntryHolds e')
    (h : checkNormalEntry t idx e = true) :
    normalEntryHolds e := by
  unfold checkNormalEntry at h
  unfold normalEntryHolds
  cases hclaim : e.claim with
  | false =>
    simp only [hclaim, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hjust : e.just with
    | lt gp ref =>
      rw [hjust] at h
      dsimp only at h
      split at h
      · next hlt =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        cases hget : t.get? ref with
        | none => rw [hget] at h; cases h
        | some e' =>
          rw [hget] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have he' : HasNimber e.pos gp := by
            have hh := ht ref hlt.2 e' hget
            simp only [normalEntryHolds, h.2, ↓reduceIte, h.1.1, h.1.2] at hh
            exact hh
          intro hpos
          have heq := hasNimber_unique he' hpos
          omega
      · cases h
    | move spec idxs =>
      rw [hjust] at h
      dsimp only at h
      cases hsw : stepWitness e.pos spec with
      | none => rw [hsw] at h; cases h
      | some q =>
        rw [hsw] at h
        dsimp only at h
        obtain ⟨gs, hlen, hlands, hxor⟩ := checkMoveLands_sound ht h
        have hq : HasNimber q e.g := by
          rw [← hxor]
          exact hasNimber_of_reducedLands q gs hlen hlands
        obtain ⟨q', hstep, hbis⟩ := stepWitness_sound hsw
        have hq' : HasNimber q' e.g := hbis.preserves_hasNimber.mpr hq
        intro hpos
        exact ((hasNimber_iff e.pos e.g).mp hpos).2 q' hstep hq'
    | all _ _ =>
      rw [hjust] at h; cases h
  | true =>
    simp only [hclaim, ↓reduceIte] at h ⊢
    cases hjust : e.just with
    | lt _ _ => rw [hjust] at h; cases h
    | move _ _ => rw [hjust] at h; cases h
    | all ltIdxs childJusts =>
      rw [hjust] at h
      simp only [Bool.and_eq_true] at h
      have hlt : ∀ g' < e.g, ¬ HasNimber e.pos g' := fun g' hg' =>
        checkLtRefs_sound ht h.1 g' (Nat.zero_le _) (by omega)
      have hch : ∀ mv ∈ execMoves e.pos, ¬ HasNimber mv e.g :=
        checkNormalChildren_sound ht h.2
      obtain ⟨g0, hg0⟩ := hasNimber_exists e.pos
      by_cases h1 : g0 < e.g
      · exact absurd hg0 (hlt g0 h1)
      · by_cases h2 : e.g < g0
        · obtain ⟨q, hstep, hq⟩ := ((hasNimber_iff e.pos g0).mp hg0).1 e.g h2
          obtain ⟨mv, hmv, hbis⟩ := execMoves_complete hstep
          exact absurd (hbis.preserves_hasNimber.mp hq) (hch mv hmv)
        · have heq : g0 = e.g := by omega
          rwa [← heq]

/-! #### 2.2 Headline Theorem 1 & Corollaries (Normal Play) -/

/-- **Headline Theorem 1**: Every entry in a Normal-play certificate verified by
    `checkNormalCert` holds in the exact planar Sprouts game semantics. -/
theorem checkNormalCert_sound (entries : List NormalEntry)
    (h : checkNormalCert entries = true) :
    ∀ i (hi : i < entries.length), normalEntryHolds entries[i] := by
  have hall := checkNormalRange_getElem (BraunTree.ofList entries) entries 0 h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hcheck : checkNormalEntry (BraunTree.ofList entries) i entries[i] = true := by
      simpa using hall i hi
    refine checkNormalEntry_sound ?_ hcheck
    intro ref href e' hget
    rw [BraunTree.get?_ofList] at hget
    have href_len : ref < entries.length := Nat.lt_trans href hi
    rw [List.getElem?_eq_getElem href_len, Option.some.injEq] at hget
    rw [← hget]
    exact ih ref href href_len

/-- Headline Corollary: Certifying that Normal-play `n`-spot Sprouts is a second-player win
    (nimber `0`). -/
theorem normalLoss_of_cert (n : Nat) (entries : List NormalEntry) (rootIdx : Nat) (e : NormalEntry)
    (hcert : checkNormalCert entries = true)
    (hroot : entries[rootIdx]? = some e)
    (hpos : e.pos = normalizePos (startPos n))
    (hg : e.g = 0)
    (hclaim : e.claim = true) :
    HasNimber (startPos n) 0 ∧ ¬ NormalWin (startPos n) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hroot
  have hholds := checkNormalCert_sound entries hcert rootIdx hlt
  rw [heq] at hholds
  simp only [normalEntryHolds, hclaim, ↓reduceIte, hpos, hg] at hholds
  have h0 : HasNimber (startPos n) 0 :=
    (normalizePos_bisim (startPos n)).preserves_hasNimber.mpr hholds
  exact ⟨h0, fun hw => (normalWin_iff_not_nimber_zero (startPos n)).mp hw h0⟩

/-- Headline Corollary: Certifying that Normal-play `n`-spot Sprouts is a first-player win
    (nimber `≠ 0`). -/
theorem normalWin_of_cert (n : Nat) (entries : List NormalEntry) (rootIdx : Nat) (e : NormalEntry)
    (hcert : checkNormalCert entries = true)
    (hroot : entries[rootIdx]? = some e)
    (hpos : e.pos = normalizePos (startPos n))
    (hg : e.g = 0)
    (hclaim : e.claim = false) :
    NormalWin (startPos n) ∧ ¬ HasNimber (startPos n) 0 := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hroot
  have hholds := checkNormalCert_sound entries hcert rootIdx hlt
  rw [heq] at hholds
  simp only [normalEntryHolds, hclaim, Bool.false_eq_true, ↓reduceIte, hpos, hg] at hholds
  have h0 : ¬ HasNimber (startPos n) 0 := fun h =>
    hholds ((normalizePos_bisim (startPos n)).preserves_hasNimber.mp h)
  exact ⟨(normalWin_iff_not_nimber_zero (startPos n)).mpr h0, h0⟩

/-! ### 3. Misère-Play Certificate Structures & Pure-Kernel Checker -/

inductive MisereJust where
  | move (spec : MoveSpec) (ref : Nat) : MisereJust
  | all (childRefs : List (Option Nat)) : MisereJust
deriving Repr, DecidableEq

structure MisereEntry where
  pos : Pos
  isWin : Bool
  just : MisereJust
deriving Repr, DecidableEq

def checkMisereChild (t : BraunTree MisereEntry) (idx : Nat) (mv : Pos) (oref : Option Nat) : Bool :=
  let r := misereReduce mv
  match oref with
  | none => r.isEmpty
  | some ref =>
    if ref < idx then
      match t.get? ref with
      | some e' => e'.pos == r && e'.isWin
      | none => false
    else false

def checkMisereChildren (t : BraunTree MisereEntry) (idx : Nat) :
    List Pos → List (Option Nat) → Bool
  | [], [] => true
  | mv :: mvs, oref :: orefs =>
    checkMisereChild t idx mv oref && checkMisereChildren t idx mvs orefs
  | _, _ => false

def checkMisereEntry (t : BraunTree MisereEntry) (idx : Nat) (e : MisereEntry) : Bool :=
  if e.isWin then
    match e.just with
    | .move spec ref =>
      match stepWitness e.pos spec with
      | none => false
      | some q =>
        let r := misereReduce q
        if ref < idx then
          match t.get? ref with
          | some e' => e'.pos == r && !e'.isWin
          | none => false
        else false
    | .all childRefs =>
      (execMoves e.pos).isEmpty && childRefs.isEmpty
  else
    match e.just with
    | .move _ _ => false
    | .all childRefs =>
      let mvs := execMoves e.pos
      !mvs.isEmpty && checkMisereChildren t idx mvs childRefs

def checkMisereRange (t : BraunTree MisereEntry) : List MisereEntry → Nat → Bool
  | [], _ => true
  | e :: es, idx => checkMisereEntry t idx e && checkMisereRange t es (idx + 1)

def checkMisereCert (entries : List MisereEntry) : Bool :=
  checkMisereRange (BraunTree.ofList entries) entries 0

theorem checkMisereRange_append (t : BraunTree MisereEntry) (xs ys : List MisereEntry) (k : Nat) :
    checkMisereRange t (xs ++ ys) k = true ↔
      checkMisereRange t xs k = true ∧ checkMisereRange t ys (k + xs.length) = true := by
  induction xs generalizing k with
  | nil =>
    simp [checkMisereRange]
  | cons x xs ih =>
    simp only [List.cons_append, checkMisereRange, Bool.and_eq_true, ih, List.length_cons]
    have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rw [hadd, and_assoc]

private theorem checkMisereRange_getElem (t : BraunTree MisereEntry) (es : List MisereEntry) (k : Nat)
    (h : checkMisereRange t es k = true) :
    ∀ i (hi : i < es.length), checkMisereEntry t (k + i) es[i] = true := by
  induction es generalizing k with
  | nil =>
    intro i hi; simp at hi
  | cons e es ih =>
    simp only [checkMisereRange, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero =>
      simpa using h.1
    | succ m =>
      simp only [List.length_cons] at hi
      have hrec := ih (k + 1) h.2 m (by omega)
      have hadd : k + 1 + m = k + (m + 1) := by omega
      rwa [hadd] at hrec

/-! #### 3.1 Soundness Lemmas for Misère-Play Helpers -/

def misereEntryHolds (e : MisereEntry) : Prop :=
  if e.isWin then MisereWin e.pos else ¬ MisereWin e.pos

private theorem not_rawStep_nil (q : Pos) : ¬ RawStep [] q := by
  intro h
  generalize hp : ([] : Pos) = p at h
  cases h with
  | merge rPre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases rPre <;> simp at hp
  | selfLoop rPre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases rPre <;> simp at hp
  | sameSplit rPre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases rPre <;> simp at hp

private theorem misereWin_nil : MisereWin [] :=
  (misereWin_iff []).mpr (Or.inl not_rawStep_nil)

private theorem checkMisereChild_sound {t : BraunTree MisereEntry} {idx : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → misereEntryHolds e')
    {mv : Pos} {oref : Option Nat}
    (h : checkMisereChild t idx mv oref = true) :
    MisereWin mv := by
  unfold checkMisereChild at h
  dsimp only at h
  cases oref with
  | none =>
    have hnil : misereReduce mv = [] := List.isEmpty_iff.mp h
    have hw : MisereWin (misereReduce mv) := by rw [hnil]; exact misereWin_nil
    exact (misereWin_misereReduce mv).mp hw
  | some ref =>
    dsimp only at h
    split at h
    · next href =>
      cases hget : t.get? ref with
      | none => rw [hget] at h; cases h
      | some e' =>
        rw [hget] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hh := ht ref href e' hget
        simp only [misereEntryHolds, h.2, ↓reduceIte, h.1] at hh
        exact (misereWin_misereReduce mv).mp hh
    · cases h

private theorem checkMisereChildren_sound {t : BraunTree MisereEntry} {idx : Nat}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → misereEntryHolds e')
    {mvs : List Pos} {orefs : List (Option Nat)}
    (h : checkMisereChildren t idx mvs orefs = true) :
    ∀ mv ∈ mvs, MisereWin mv := by
  induction mvs generalizing orefs with
  | nil =>
    intro mv hmv; cases hmv
  | cons mv mvs ih =>
    cases orefs with
    | nil => simp [checkMisereChildren] at h
    | cons oref orefs =>
      simp only [checkMisereChildren, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact checkMisereChild_sound ht h.1
      · exact ih h.2 x hx'

private theorem checkMisereEntry_sound {t : BraunTree MisereEntry} {idx : Nat} {e : MisereEntry}
    (ht : ∀ ref < idx, ∀ e', t.get? ref = some e' → misereEntryHolds e')
    (h : checkMisereEntry t idx e = true) :
    misereEntryHolds e := by
  unfold checkMisereEntry at h
  unfold misereEntryHolds
  cases hwin : e.isWin with
  | true =>
    simp only [hwin, ↓reduceIte] at h ⊢
    cases hjust : e.just with
    | move spec ref =>
      rw [hjust] at h
      dsimp only at h
      cases hsw : stepWitness e.pos spec with
      | none => rw [hsw] at h; cases h
      | some q =>
        rw [hsw] at h
        dsimp only at h
        split at h
        · next href =>
          cases hget : t.get? ref with
          | none => rw [hget] at h; cases h
          | some e' =>
            rw [hget] at h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
            have hh := ht ref href e' hget
            simp only [misereEntryHolds, h.2, Bool.false_eq_true, ↓reduceIte, h.1] at hh
            have hq : ¬ MisereWin q := fun hw => hh ((misereWin_misereReduce q).mpr hw)
            obtain ⟨q', hstep, hbis⟩ := stepWitness_sound hsw
            have hq' : ¬ MisereWin q' := fun hw => hq (hbis.preserves_misereWin.mp hw)
            exact (misereWin_iff e.pos).mpr (Or.inr ⟨q', hstep, hq'⟩)
        · cases h
    | all childRefs =>
      rw [hjust] at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      refine (misereWin_iff e.pos).mpr (Or.inl ?_)
      intro q hstep
      obtain ⟨mv, hmv, _⟩ := execMoves_complete hstep
      rw [h.1] at hmv
      cases hmv
  | false =>
    simp only [hwin, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hjust : e.just with
    | move _ _ => rw [hjust] at h; cases h
    | all childRefs =>
      rw [hjust] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hall := checkMisereChildren_sound ht h.2
      intro hw
      rcases (misereWin_iff e.pos).mp hw with hterm | ⟨q, hstep, hnq⟩
      · cases hmvs : execMoves e.pos with
        | nil => rw [hmvs] at h; cases h.1
        | cons mv _ =>
          obtain ⟨q', hstep, _⟩ := execMoves_sound (hmvs ▸ List.mem_cons_self)
          exact hterm q' hstep
      · obtain ⟨mv, hmv, hbis⟩ := execMoves_complete hstep
        exact hnq (hbis.preserves_misereWin.mpr (hall mv hmv))

/-! #### 3.2 Headline Theorem 2 & Corollaries (Misère Play) -/

/-- **Headline Theorem 2**: Every entry in a Misère-play certificate verified by
    `checkMisereCert` holds in the exact planar Sprouts game semantics. -/
theorem checkMisereCert_sound (entries : List MisereEntry)
    (h : checkMisereCert entries = true) :
    ∀ i (hi : i < entries.length), misereEntryHolds entries[i] := by
  have hall := checkMisereRange_getElem (BraunTree.ofList entries) entries 0 h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hcheck : checkMisereEntry (BraunTree.ofList entries) i entries[i] = true := by
      simpa using hall i hi
    refine checkMisereEntry_sound ?_ hcheck
    intro ref href e' hget
    rw [BraunTree.get?_ofList] at hget
    have href_len : ref < entries.length := Nat.lt_trans href hi
    rw [List.getElem?_eq_getElem href_len, Option.some.injEq] at hget
    rw [← hget]
    exact ih ref href href_len

/-- Headline Corollary: Certifying that Misère-play `n`-spot Sprouts is a first-player win. -/
theorem misereWin_of_cert (n : Nat) (entries : List MisereEntry) (rootIdx : Nat) (e : MisereEntry)
    (hcert : checkMisereCert entries = true)
    (hroot : entries[rootIdx]? = some e)
    (hpos : e.pos = misereReduce (startPos n))
    (hwin : e.isWin = true) :
    MisereWin (startPos n) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hroot
  have hholds := checkMisereCert_sound entries hcert rootIdx hlt
  rw [heq] at hholds
  simp only [misereEntryHolds, hwin, ↓reduceIte, hpos] at hholds
  exact (misereWin_misereReduce (startPos n)).mp hholds

/-- Headline Corollary: Certifying that Misère-play `n`-spot Sprouts is a second-player win. -/
theorem misereLoss_of_cert (n : Nat) (entries : List MisereEntry) (rootIdx : Nat) (e : MisereEntry)
    (hcert : checkMisereCert entries = true)
    (hroot : entries[rootIdx]? = some e)
    (hpos : e.pos = misereReduce (startPos n))
    (hwin : e.isWin = false) :
    ¬ MisereWin (startPos n) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hroot
  have hholds := checkMisereCert_sound entries hcert rootIdx hlt
  rw [heq] at hholds
  simp only [misereEntryHolds, hwin, Bool.false_eq_true, ↓reduceIte, hpos] at hholds
  intro hw
  exact hholds ((misereWin_misereReduce (startPos n)).mpr hw)

/-! ### 4. Built-in Pure-Kernel Smoke Tests (`n = 1`, Normal & Misère) -/

private def normalN1Cert : List NormalEntry :=
  [ { pos := [[[3, 4]], [[3, 4]]]
      g := 0
      claim := false
      just := .move (.sameSplit 0 0 0 1 []) [] }
  , { pos := [[[0]]]
      g := 0
      claim := true
      just := .all [] [.split 0 [0]] } ]

theorem normal_n1_loss_smoke : HasNimber (startPos 1) 0 ∧ ¬ NormalWin (startPos 1) :=
  normalLoss_of_cert 1 normalN1Cert 1
    { pos := [[[0]]], g := 0, claim := true, just := .all [] [.split 0 [0]] }
    (by decide) rfl rfl rfl rfl

private def misereN1Cert : List MisereEntry :=
  [ { pos := [[[3, 4]], [[3, 4]]]
      isWin := false
      just := .all [none] }
  , { pos := [[[0]]]
      isWin := true
      just := .move (.selfLoop 0 0 0 []) 0 } ]

theorem misere_n1_win_smoke : MisereWin (startPos 1) :=
  misereWin_of_cert 1 misereN1Cert 1
    { pos := [[[0]]], isWin := true, just := .move (.selfLoop 0 0 0 []) 0 }
    (by decide) rfl rfl rfl

end Sprouts.CertChecker
