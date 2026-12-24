/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Sprouts.PlanarSemantics

/-!
# Canonicalization Soundness, Move Enumeration, Land Splitting & Misère Reduction

Zero-dependency Lean 4 formalization on top of `Sprouts.PlanarSemantics`:
1. Executable fast canonicalization `normalizePos : Pos → Pos` and unconditional
   strong bisimulation `normalizePos_bisim : PosBisim p (normalizePos p)`.
2. Single-move witness verifier (`MoveSpec`, `stepWitness`, `stepWitness_sound`) and
   full canonicalized move generator (`multisetBipartitions`, `execMoves`,
   `execMoves_complete`, `execMoves_sound`).
3. Connected-component land splitting (`splitLands`), identical-land pair cancellation
   (`cancelPairs`, `reducedLands`), Sprague–Grundy nimber composition and refutation
   (`hasNimber_of_reducedLands`, `not_hasNimber_of_reducedLands`), and Misère `*-pair`
   reduction (`misereReduce`, `misereWin_misereReduce`).
-/

namespace Sprouts.CanonicalSoundness

open Sprouts.PlanarSemantics

/-! ### 1. Executable Comparisons, Sorting, and Canonical Normalization -/

/-- Lexicographic comparison on `List Nat`. -/
def cmpListNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpListNat as bs
    | o => o

/-- Lexicographic comparison on `Region := List Boundary`. -/
def cmpRegion : Region → Region → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpListNat a b with
    | .eq => cmpRegion as bs
    | o => o

/-- Lexicographic comparison on `Pos := List Region`. -/
def cmpPos : Pos → Pos → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpRegion a b with
    | .eq => cmpPos as bs
    | o => o

/-- Insertion sort using a comparison function. -/
def insertBy {α : Type} (cmp : α → α → Ordering) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    match cmp x y with
    | .gt => y :: insertBy cmp x ys
    | _ => x :: y :: ys

def sortBy {α : Type} (cmp : α → α → Ordering) : List α → List α
  | [] => []
  | x :: xs => insertBy cmp x (sortBy cmp xs)

/-- Remove consecutive duplicates from a sorted list. -/
def dedupSorted {α : Type} [BEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

def sortDedupPos (ps : List Pos) : List Pos :=
  dedupSorted (sortBy cmpPos ps)

/-- Count lives in a single region (`0 ↦ 3`, `1 ↦ 2`, `2 ↦ 1`, distinct `v ≥ 3` counted once as `1`). -/
def regLives (r : Region) : Nat :=
  let rec goB (seen : List Nat) (acc : Nat) : List Vertex → List Nat × Nat
    | [] => (seen, acc)
    | v :: vs =>
      if v == 0 then goB seen (acc + 3) vs
      else if v == 1 then goB seen (acc + 2) vs
      else if v == 2 then goB seen (acc + 1) vs
      else if seen.contains v then goB seen acc vs
      else goB (v :: seen) (acc + 1) vs
  let rec goBs (seen : List Nat) (acc : Nat) : List Boundary → Nat
    | [] => acc
    | b :: rest =>
      let (seen', acc') := goB seen acc b
      goBs seen' acc' rest
  goBs [] 0 r

/-- Count occurrences of vertex `v` across all boundaries of all regions. -/
def countOcc (regs : Pos) (v : Vertex) : Nat :=
  regs.foldl (fun acc r =>
    r.foldl (fun acc2 b =>
      b.foldl (fun acc3 x => if x == v then acc3 + 1 else acc3) acc2) acc) 0

/-- Drop empty boundaries and dead regions (`regLives ≤ 1`). -/
def dropDead (regs : Pos) : Pos :=
  regs.filterMap fun r =>
    let nb := r.filter (fun b => !b.isEmpty)
    if !nb.isEmpty && regLives nb > 1 then some nb else none

/-- Replace any paired vertex `v ≥ 3` occurring exactly once in `regs` by `vLONE` (`2`). -/
def demoteSingletons (regs : Pos) : Pos :=
  regs.map fun r =>
    r.map fun b =>
      b.map fun v =>
        if v ≥ 3 && countOcc regs v == 1 then vLONE else v

/-- Replace any pure 2-life region with all vertices `< 3` by the canonical `*` region `[[2, 2]]`. -/
def simplifyStarRegs (regs : Pos) : Pos :=
  regs.map fun r =>
    if regLives r == 2 && r.all (fun b => b.all (fun v => v < 3)) then [[2, 2]] else r

/-- Minimal cyclic rotation of a boundary. -/
def minRot (b : Boundary) : Boundary :=
  let n := b.length
  if n ≤ 1 then b
  else
    let rec go : Nat → Boundary → Boundary → Boundary
      | 0, _, best => best
      | k + 1, cur, best =>
        let best' := match cmpListNat cur best with | .lt => cur | _ => best
        match cur with
        | [] => best'
        | x :: xs => go k (xs ++ [x]) best'
    go n b b

/-- Mask paired vertices (`v ≥ 3`) to `3` for structural tie-breaking before relabeling. -/
def maskBound (b : Boundary) : Boundary :=
  b.map (fun v => if v ≥ 3 then 3 else v)

/-- Best cyclic rotation of `b` ordered first by masked shape, then raw vertices. -/
def bestMaskedRot (b : Boundary) : Boundary :=
  let n := b.length
  if n ≤ 1 then b
  else
    let rec go : Nat → Boundary → Boundary → Boundary
      | 0, _, best => best
      | k + 1, cur, best =>
        let best' :=
          match cmpListNat (maskBound cur) (maskBound best) with
          | .lt => cur
          | .eq => match cmpListNat cur best with | .lt => cur | _ => best
          | .gt => best
        match cur with
        | [] => best'
        | x :: xs => go k (xs ++ [x]) best'
    go n b b

def cmpMaskedBound (b1 b2 : Boundary) : Ordering :=
  match compare b1.length b2.length with
  | .eq => cmpListNat (maskBound b1) (maskBound b2)
  | o => o

/-- Structurally pre-canonicalize a planar region up to rotations, boundary order, and global reversal. -/
def preCanonRegion (r : Region) : Region :=
  let o1 := sortBy cmpMaskedBound (r.map bestMaskedRot)
  let o2 := sortBy cmpMaskedBound (r.map (fun b => bestMaskedRot b.reverse))
  match cmpRegion (o1.map maskBound) (o2.map maskBound) with
  | .gt => o2
  | _ => o1

def cmpPreRegion (r1 r2 : Region) : Ordering :=
  match compare r1.length r2.length with
  | .eq => cmpRegion (r1.map maskBound) (r2.map maskBound)
  | o => o

/-- Canonicalize a planar region up to boundary rotations, boundary order, and global reversal. -/
def canonOrientRegion (r : Region) : Region :=
  let bs1 := sortBy cmpListNat (r.map minRot)
  let bs2 := sortBy cmpListNat (r.map (fun b => minRot b.reverse))
  match cmpRegion bs1 bs2 with
  | .gt => bs2
  | _ => bs1

private def relabelLookup (mp : List (Nat × Nat)) (nxt : Nat) (v : Nat) : List (Nat × Nat) × Nat × Nat :=
  match mp.find? (fun p => p.1 == v) with
  | some (_, id) => (mp, nxt, id)
  | none => ((v, nxt) :: mp, nxt + 1, nxt)

private def relabelGoV (mp : List (Nat × Nat)) (nxt : Nat) : List Vertex → List (Nat × Nat) × Nat × List Vertex
  | [] => (mp, nxt, [])
  | v :: vs =>
    if v < 3 then
      let (mp', nxt', vs') := relabelGoV mp nxt vs
      (mp', nxt', v :: vs')
    else
      let (mp1, nxt1, v') := relabelLookup mp nxt v
      let (mp2, nxt2, vs') := relabelGoV mp1 nxt1 vs
      (mp2, nxt2, v' :: vs')

private def relabelGoBs (mp : List (Nat × Nat)) (nxt : Nat) : List Boundary → List (Nat × Nat) × Nat × List Boundary
  | [] => (mp, nxt, [])
  | b :: bs =>
    let (mp1, nxt1, b') := relabelGoV mp nxt b
    let (mp2, nxt2, bs') := relabelGoBs mp1 nxt1 bs
    (mp2, nxt2, b' :: bs')

private def relabelGoRs (mp : List (Nat × Nat)) (nxt : Nat) : Pos → Pos
  | [] => []
  | r :: rs =>
    let (mp1, nxt1, r') := relabelGoBs mp nxt r
    r' :: relabelGoRs mp1 nxt1 rs

/-- Relabel all paired vertices (`v ≥ 3`) sequentially as `3, 4, ...` by first appearance. -/
def relabelPos (regs : Pos) : Pos :=
  relabelGoRs [] 3 regs

/-- Full canonical normalization of a planar Sprouts position. -/
def normalizePos (regs : Pos) : Pos :=
  let live := dropDead regs
  if live.isEmpty then []
  else
    let cleaned := demoteSingletons live
    let simp := simplifyStarRegs cleaned
    let pre := sortBy cmpPreRegion (simp.map preCanonRegion)
    let rel := relabelPos pre
    let fin := sortBy cmpRegion (rel.map canonOrientRegion)
    relabelPos fin

/-! ### 2. `VertPerm` Helpers & Paired-Vertex Renaming Bisimulation -/

private def vpInj (π : VertPerm) {x y : Nat} (h : π.toFun x = π.toFun y) : x = y := by
  have := congrArg π.invFun h
  simpa [π.left_inv] using this

private def vpSymm (π : VertPerm) : VertPerm where
  toFun := π.invFun
  invFun := π.toFun
  fix_lt3 := fun x hx => by
    have h := congrArg π.invFun (π.fix_lt3 x hx)
    simpa [π.left_inv] using h.symm
  left_inv := π.right_inv
  right_inv := π.left_inv

private def vpComp (π2 π1 : VertPerm) : VertPerm where
  toFun := fun x => π2.toFun (π1.toFun x)
  invFun := fun x => π1.invFun (π2.invFun x)
  fix_lt3 := fun x hx => by rw [π1.fix_lt3 x hx, π2.fix_lt3 x hx]
  left_inv := fun x => by simp [π2.left_inv, π1.left_inv]
  right_inv := fun x => by simp [π1.right_inv, π2.right_inv]

private def vpId : VertPerm where
  toFun := id
  invFun := id
  fix_lt3 := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def swapNat (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private def vpSwap (a b : Nat) (ha : a ≥ 3) (hb : b ≥ 3) : VertPerm where
  toFun := swapNat a b
  invFun := swapNat a b
  fix_lt3 := fun x hx => by
    unfold swapNat
    have h1 : x ≠ a := by omega
    have h2 : x ≠ b := by omega
    simp [h1, h2]
  left_inv := fun x => by
    unfold swapNat
    by_cases h1 : x = a
    · subst h1; simp
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv := fun x => by
    unfold swapNat
    by_cases h1 : x = a
    · subst h1; simp
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem vpGe3_iff (π : VertPerm) (x : Nat) : π.toFun x ≥ 3 ↔ x ≥ 3 := by
  constructor
  · intro h
    exact Classical.byContradiction fun hlt => by
      have hx : x < 3 := by omega
      rw [π.fix_lt3 x hx] at h
      omega
  · intro h
    exact Classical.byContradiction fun hlt => by
      have hfx : π.toFun x < 3 := by omega
      have h1 := (vpSymm π).fix_lt3 (π.toFun x) hfx
      simp only [vpSymm, π.left_inv] at h1
      omega

private theorem vpEqConst_iff (π : VertPerm) {k : Nat} (hk : k < 3) (x : Nat) :
    π.toFun x = k ↔ x = k := by
  constructor
  · intro h; exact vpInj π (h.trans (π.fix_lt3 k hk).symm)
  · intro h; rw [h]; exact π.fix_lt3 k hk

private def renameBoundary (f : Nat → Nat) (b : Boundary) : Boundary := b.map f
private def renameRegion (f : Nat → Nat) (r : Region) : Region := r.map (renameBoundary f)
private def renamePos (f : Nat → Nat) (p : Pos) : Pos := p.map (renameRegion f)

private theorem renameBoundary_id (b : Boundary) : renameBoundary id b = b := by
  simp [renameBoundary]

private theorem renameRegion_id (r : Region) : renameRegion id r = r := by
  unfold renameRegion
  have h : renameBoundary id = id := funext renameBoundary_id
  rw [h]; simp

private theorem renamePos_id (p : Pos) : renamePos id p = p := by
  unfold renamePos
  have h : renameRegion id = id := funext renameRegion_id
  rw [h]; simp

private theorem renamePos_comp (f g : Nat → Nat) (p : Pos) :
    renamePos (fun x => f (g x)) p = renamePos f (renamePos g p) := by
  unfold renamePos renameRegion renameBoundary
  rw [List.map_map]
  apply List.map_congr_left; intro r _
  simp only [Function.comp_def, List.map_map]

private theorem renamePos_inv (π : VertPerm) (p : Pos) :
    renamePos π.invFun (renamePos π.toFun p) = p := by
  rw [← renamePos_comp]
  have h : (fun x => π.invFun (π.toFun x)) = id := funext π.left_inv
  rw [h, renamePos_id]

private theorem renamePos_eq_of_eq_on {f g : Nat → Nat} {p : Pos}
    (h : ∀ r ∈ p, ∀ b ∈ r, ∀ v ∈ b, f v = g v) :
    renamePos f p = renamePos g p := by
  unfold renamePos renameRegion renameBoundary
  apply List.map_congr_left
  intro r hr
  apply List.map_congr_left
  intro b hb
  apply List.map_congr_left
  intro v hv
  exact h r hr b hb v hv

private theorem Bipartition_map {α β : Type} (f : α → β) {xs l r : List α}
    (h : Bipartition xs l r) : Bipartition (xs.map f) (l.map f) (r.map f) := by
  induction h with
  | nil => exact Bipartition.nil
  | left _ ih => exact Bipartition.left ih
  | right _ ih => exact Bipartition.right ih

private theorem mem_pairedVerts_rename {π : VertPerm} {p : Pos} {v : Nat} :
    π.toFun v ∈ pairedVerts (renamePos π.toFun p) ↔ v ∈ pairedVerts p := by
  rw [mem_pairedVerts_iff, mem_pairedVerts_iff]
  unfold renamePos renameRegion renameBoundary
  constructor
  · rintro ⟨r', hr', b', hb', hvb', hv3⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨w, hwb, hwf⟩ := List.mem_map.mp hvb'
    have hweq : w = v := vpInj π hwf
    subst hweq
    exact ⟨r, hr, b, hb, hwb, (vpGe3_iff π w).mp hv3⟩
  · rintro ⟨r, hr, b, hb, hvb, hv3⟩
    exact ⟨r.map (List.map π.toFun), List.mem_map_of_mem hr,
      b.map π.toFun, List.mem_map_of_mem hb,
      List.mem_map_of_mem hvb, (vpGe3_iff π v).mpr hv3⟩

private theorem FreshIn_rename (π : VertPerm) {w : Nat} {p : Pos} (hw : FreshIn w p) :
    FreshIn (π.toFun w) (renamePos π.toFun p) :=
  ⟨(vpGe3_iff π w).mpr hw.1, fun h => hw.2 (mem_pairedVerts_rename.mp h)⟩

private theorem renamePos_removeDead (π : VertPerm) (dead : List Nat) (p : Pos) :
    renamePos π.toFun (removeDead dead p) =
      removeDead (dead.map π.toFun) (renamePos π.toFun p) := by
  unfold renamePos renameRegion renameBoundary removeDead removeDeadRegion removeDeadBoundary
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro r _
  dsimp only [Function.comp_def]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro b hb
  clear hb
  dsimp only [Function.comp_def]
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    have hmem : (dead.map π.toFun).contains (π.toFun x) = dead.contains x := by
      cases hc : dead.contains x with
      | true =>
        exact List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hc))
      | false =>
        cases hc2 : (dead.map π.toFun).contains (π.toFun x) with
        | false => rfl
        | true =>
          obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc2)
          have hdx := vpInj π hdeq
          subst hdx
          rw [List.contains_iff_mem.mpr hd] at hc
          cases hc
    rw [hmem]
    cases dead.contains x
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, ih]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]

private theorem walkMerge_rename (π : VertPerm) (u : Vertex) (pre suf : Boundary) (uNew : Vertex) :
    walkMerge (π.toFun u) (pre.map π.toFun) (suf.map π.toFun) (π.toFun uNew) =
      ((walkMerge u pre suf uNew).1.map π.toFun, (walkMerge u pre suf uNew).2.map π.toFun) := by
  unfold walkMerge
  have h0 : π.toFun u = 0 ↔ u = 0 := vpEqConst_iff π (by omega) u
  have h1 : π.toFun u = 1 ↔ u = 1 := vpEqConst_iff π (by omega) u
  have h2 : π.toFun u = 2 ↔ u = 2 := vpEqConst_iff π (by omega) u
  by_cases hu0 : u = 0
  · subst hu0; simp [π.fix_lt3 0 (by omega), π.fix_lt3 1 (by omega)]
  · have hf0 : π.toFun u ≠ 0 := fun h => hu0 (h0.mp h)
    by_cases hu1 : u = 1
    · subst hu1; simp [π.fix_lt3 1 (by omega)]
    · have hf1 : π.toFun u ≠ 1 := fun h => hu1 (h1.mp h)
      by_cases hu2 : u = 2
      · subst hu2; simp [π.fix_lt3 2 (by omega)]
      · have hf2 : π.toFun u ≠ 2 := fun h => hu2 (h2.mp h)
        simp [hu0, hu1, hu2, hf0, hf1, hf2]

private theorem splitKeep_rename (π : VertPerm) (u uNew : Vertex) :
    splitKeep (π.toFun u) (π.toFun uNew) =
      ((splitKeep u uNew).1.map π.toFun, (splitKeep u uNew).2.map π.toFun) := by
  unfold splitKeep
  have h1 : π.toFun u = 1 ↔ u = 1 := vpEqConst_iff π (by omega) u
  have h3 : π.toFun u ≥ 3 ↔ u ≥ 3 := vpGe3_iff π u
  by_cases hu1 : u = 1
  · subst hu1; simp [π.fix_lt3 1 (by omega)]
  · have hf1 : π.toFun u ≠ 1 := fun h => hu1 (h1.mp h)
    by_cases hu3 : u ≥ 3
    · have hf3 : π.toFun u ≥ 3 := h3.mpr hu3
      simp [hu1, hu3, hf1, hf3]
    · have hf3 : ¬ π.toFun u ≥ 3 := fun h => hu3 (h3.mp h)
      simp [hu1, hu3, hf1, hf3]

private theorem RawStep_rename (π : VertPerm) {p q : Pos} (h : RawStep p q) :
    RawStep (renamePos π.toFun p) (renamePos π.toFun q) := by
  cases h with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    have hu0' : π.toFun u = 0 → pPre.map π.toFun = [] ∧ pSuf.map π.toFun = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 ((vpEqConst_iff π (by omega) u).mp h); simp [h1, h2]
    have hv0' : π.toFun v = 0 → qPre.map π.toFun = [] ∧ qSuf.map π.toFun = [] := by
      intro h; obtain ⟨h1, h2⟩ := hv0 ((vpEqConst_iff π (by omega) v).mp h); simp [h1, h2]
    have hneq' : ¬ (π.toFun u ≥ 3 ∧ π.toFun u = π.toFun v) := by
      rintro ⟨h1, h2⟩; exact hneq ⟨(vpGe3_iff π u).mp h1, vpInj π h2⟩
    have hstep := RawStep.merge
      (renamePos π.toFun rPre) (renamePos π.toFun rSuf)
      (renameRegion π.toFun bPre) (renameRegion π.toFun bMid) (renameRegion π.toFun bSuf)
      (pPre.map π.toFun) (pSuf.map π.toFun) (qPre.map π.toFun) (qSuf.map π.toFun)
      (π.toFun u) (π.toFun v) (π.toFun c) (π.toFun uNew) (π.toFun vNew)
      hu0' hv0' hneq'
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π hc)
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π huNew)
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π hvNew)
      (fun h => hcu (vpInj π h)) (fun h => hcv (vpInj π h)) (fun h => huv (vpInj π h))
    have hwmP := walkMerge_rename π u pPre pSuf uNew
    have hwmQ := walkMerge_rename π v qPre qSuf vNew
    rw [renamePos_removeDead]
    simpa [renamePos, renameRegion, renameBoundary, hwmP, hwmQ, List.map_append,
      List.map_cons, List.map_nil] using hstep
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew
      hu hu0 hbip hc huNew hcu =>
    have hu' : π.toFun u = 0 ∨ π.toFun u = 1 := by
      rcases hu with rfl | rfl
      · left; exact π.fix_lt3 0 (by omega)
      · right; exact π.fix_lt3 1 (by omega)
    have hu0' : π.toFun u = 0 → pPre.map π.toFun = [] ∧ pSuf.map π.toFun = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 ((vpEqConst_iff π (by omega) u).mp h); simp [h1, h2]
    have hbip' : Bipartition (renameRegion π.toFun bPre ++ renameRegion π.toFun bSuf)
        (renameRegion π.toFun o1) (renameRegion π.toFun o2) := by
      simpa [renameRegion, List.map_append] using Bipartition_map (renameBoundary π.toFun) hbip
    have hstep := RawStep.selfLoop
      (renamePos π.toFun rPre) (renamePos π.toFun rSuf)
      (renameRegion π.toFun bPre) (renameRegion π.toFun bSuf)
      (renameRegion π.toFun o1) (renameRegion π.toFun o2)
      (pPre.map π.toFun) (pSuf.map π.toFun) (π.toFun u) (π.toFun c) (π.toFun uNew)
      hu' hu0' hbip'
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π hc)
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π huNew)
      (fun h => hcu (vpInj π h))
    have h0iff : π.toFun u = 0 ↔ u = 0 := vpEqConst_iff π (by omega) u
    by_cases h0 : u = 0
    · subst h0
      simpa [renamePos, renameRegion, renameBoundary, π.fix_lt3 0 (by omega)] using hstep
    · have hf0 : π.toFun u ≠ 0 := fun h => h0 (h0iff.mp h)
      simpa [renamePos, renameRegion, renameBoundary, h0, hf0] using hstep
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    have hu0' : π.toFun u ≠ 0 := fun h => hu0 ((vpEqConst_iff π (by omega) u).mp h)
    have hv0' : π.toFun v ≠ 0 := fun h => hv0 ((vpEqConst_iff π (by omega) v).mp h)
    have hneq' : ¬ (π.toFun u ≥ 3 ∧ π.toFun u = π.toFun v) := by
      rintro ⟨h1, h2⟩; exact hneq ⟨(vpGe3_iff π u).mp h1, vpInj π h2⟩
    have hbip' : Bipartition (renameRegion π.toFun bPre ++ renameRegion π.toFun bSuf)
        (renameRegion π.toFun o1) (renameRegion π.toFun o2) := by
      simpa [renameRegion, List.map_append] using Bipartition_map (renameBoundary π.toFun) hbip
    have hstep := RawStep.sameSplit
      (renamePos π.toFun rPre) (renamePos π.toFun rSuf)
      (renameRegion π.toFun bPre) (renameRegion π.toFun bSuf)
      (renameRegion π.toFun o1) (renameRegion π.toFun o2)
      (pPre.map π.toFun) (pMid.map π.toFun) (pSuf.map π.toFun)
      (π.toFun u) (π.toFun v) (π.toFun c) (π.toFun uNew) (π.toFun vNew)
      hu0' hv0' hneq' hbip'
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π hc)
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π huNew)
      (by simpa [renamePos, renameRegion, renameBoundary] using FreshIn_rename π hvNew)
      (fun h => hcu (vpInj π h)) (fun h => hcv (vpInj π h)) (fun h => huv (vpInj π h))
    have hskU := splitKeep_rename π u uNew
    have hskV := splitKeep_rename π v vNew
    rw [renamePos_removeDead]
    simpa [renamePos, renameRegion, renameBoundary, hskU, hskV, List.map_append,
      List.map_cons, List.map_nil] using hstep

private theorem posBisim_rename (π : VertPerm) (p : Pos) :
    PosBisim p (renamePos π.toFun p) := by
  let R : Pos → Pos → Prop := fun a b => b = renamePos π.toFun a
  refine ⟨R, ⟨?_, ?_⟩, rfl⟩
  · rintro a b a' rfl h
    exact ⟨renamePos π.toFun a', RawStep_rename π h, rfl⟩
  · rintro a b b' rfl h
    refine ⟨renamePos π.invFun b', ?_, ?_⟩
    · have h1 := RawStep_rename (vpSymm π) h
      simpa [vpSymm, renamePos_inv] using h1
    · dsimp only [R]
      rw [← renamePos_comp]
      have hid : (fun x => π.toFun (π.invFun x)) = id := funext π.right_inv
      rw [hid, renamePos_id]

/-- Build a `VertPerm` that sends `a1 ↦ b1`, `a2 ↦ b2` (all `≥ 3`, distinct on each side)
    and fixes all vertices in `avoid`. -/
private theorem exists_vertPerm_two (a1 a2 b1 b2 : Nat)
    (ha1 : a1 ≥ 3) (ha2 : a2 ≥ 3) (hb1 : b1 ≥ 3) (hb2 : b2 ≥ 3)
    (ha12 : a1 ≠ a2) (hb12 : b1 ≠ b2)
    (avoid : List Nat) (h1 : a1 ∉ avoid) (h2 : a2 ∉ avoid) (k1 : b1 ∉ avoid) (k2 : b2 ∉ avoid) :
    ∃ π : VertPerm, π.toFun a1 = b1 ∧ π.toFun a2 = b2 ∧ ∀ x ∈ avoid, π.toFun x = x := by
  let π1 := vpSwap a1 b1 ha1 hb1
  have hπ1_fix : ∀ x ∈ avoid, π1.toFun x = x := fun x hx => by
    simp only [π1, vpSwap, swapNat]
    have hxa : x ≠ a1 := fun heq => h1 (heq ▸ hx)
    have hxb : x ≠ b1 := fun heq => k1 (heq ▸ hx)
    simp [hxa, hxb]
  let a2' := π1.toFun a2
  have ha2'_ge : a2' ≥ 3 := (vpGe3_iff π1 a2).mpr ha2
  have ha2'_ne_b1 : a2' ≠ b1 := by
    intro heq
    have h1eq : π1.toFun a1 = b1 := by simp [π1, vpSwap, swapNat]
    exact ha12 (vpInj π1 (h1eq.trans heq.symm))
  have ha2'_avoid : a2' ∉ avoid := by
    intro hmem
    have heq : π1.toFun a2' = a2' := hπ1_fix a2' hmem
    have hinv : π1.toFun a2' = a2 := π1.left_inv a2
    exact h2 ((heq.symm.trans hinv) ▸ hmem)
  let π2 := vpComp (vpSwap a2' b2 ha2'_ge hb2) π1
  refine ⟨π2, ?_, ?_, ?_⟩
  · simp only [π2, vpComp, π1, vpSwap, swapNat, ↓reduceIte]
    simp [Ne.symm ha2'_ne_b1, hb12]
  · simp only [π2, vpComp, vpSwap, swapNat, a2', ↓reduceIte]
  · intro x hx
    simp only [π2, vpComp, hπ1_fix x hx, vpSwap, swapNat]
    have hxa : x ≠ a2' := fun heq => ha2'_avoid (heq ▸ hx)
    have hxb : x ≠ b2 := fun heq => k2 (heq ▸ hx)
    simp [hxa, hxb]

/-- Build a `VertPerm` that sends `a1 ↦ b1`, `a2 ↦ b2`, `a3 ↦ b3` (all `≥ 3`, pairwise distinct
    on each side) and fixes all vertices in `avoid`. -/
private theorem exists_vertPerm_three (a1 a2 a3 b1 b2 b3 : Nat)
    (ha1 : a1 ≥ 3) (ha2 : a2 ≥ 3) (ha3 : a3 ≥ 3)
    (hb1 : b1 ≥ 3) (hb2 : b2 ≥ 3) (hb3 : b3 ≥ 3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (avoid : List Nat)
    (h1 : a1 ∉ avoid) (h2 : a2 ∉ avoid) (h3 : a3 ∉ avoid)
    (k1 : b1 ∉ avoid) (k2 : b2 ∉ avoid) (k3 : b3 ∉ avoid) :
    ∃ π : VertPerm, π.toFun a1 = b1 ∧ π.toFun a2 = b2 ∧ π.toFun a3 = b3 ∧
      ∀ x ∈ avoid, π.toFun x = x := by
  let π1 := vpSwap a1 b1 ha1 hb1
  have hπ1_fix : ∀ x ∈ avoid, π1.toFun x = x := fun x hx => by
    simp only [π1, vpSwap, swapNat]
    have hxa : x ≠ a1 := fun heq => h1 (heq ▸ hx)
    have hxb : x ≠ b1 := fun heq => k1 (heq ▸ hx)
    simp [hxa, hxb]
  let a2' := π1.toFun a2
  have ha2'_ge : a2' ≥ 3 := (vpGe3_iff π1 a2).mpr ha2
  have ha2'_ne_b1 : a2' ≠ b1 := by
    intro heq
    have h1eq : π1.toFun a1 = b1 := by simp [π1, vpSwap, swapNat]
    exact ha12 (vpInj π1 (h1eq.trans heq.symm))
  have ha2'_avoid : a2' ∉ avoid := by
    intro hmem
    have heq : π1.toFun a2' = a2' := hπ1_fix a2' hmem
    have hinv : π1.toFun a2' = a2 := π1.left_inv a2
    have ha2eq : a2' = a2 := heq.symm.trans hinv
    exact h2 (ha2eq ▸ hmem)
  let π2 := vpComp (vpSwap a2' b2 ha2'_ge hb2) π1
  have hπ2_fix : ∀ x ∈ avoid, π2.toFun x = x := fun x hx => by
    simp only [π2, vpComp, hπ1_fix x hx, vpSwap, swapNat]
    have hxa : x ≠ a2' := fun heq => ha2'_avoid (heq ▸ hx)
    have hxb : x ≠ b2 := fun heq => k2 (heq ▸ hx)
    simp [hxa, hxb]
  have hπ2_a1 : π2.toFun a1 = b1 := by
    simp only [π2, vpComp, π1, vpSwap, swapNat, ↓reduceIte]
    have hne1 : b1 ≠ a2' := Ne.symm ha2'_ne_b1
    simp [hne1, hb12]
  have hπ2_a2 : π2.toFun a2 = b2 := by
    simp only [π2, vpComp, vpSwap, swapNat, a2', ↓reduceIte]
  let a3' := π2.toFun a3
  have ha3'_ge : a3' ≥ 3 := (vpGe3_iff π2 a3).mpr ha3
  have ha3'_ne_b1 : a3' ≠ b1 := fun heq => ha13 (vpInj π2 (hπ2_a1.trans heq.symm))
  have ha3'_ne_b2 : a3' ≠ b2 := fun heq => ha23 (vpInj π2 (hπ2_a2.trans heq.symm))
  have ha3'_avoid : a3' ∉ avoid := by
    intro hmem
    have hfx := hπ2_fix a3' hmem
    have heq := vpInj π2 hfx
    exact h3 (heq ▸ hmem)
  let π3 := vpComp (vpSwap a3' b3 ha3'_ge hb3) π2
  refine ⟨π3, ?_, ?_, ?_, ?_⟩
  · simp only [π3, vpComp, hπ2_a1, vpSwap, swapNat]
    simp [Ne.symm ha3'_ne_b1, hb13]
  · simp only [π3, vpComp, hπ2_a2, vpSwap, swapNat]
    simp [Ne.symm ha3'_ne_b2, hb23]
  · simp only [π3, vpComp, vpSwap, swapNat, a3', ↓reduceIte]
  · intro x hx
    simp only [π3, vpComp, hπ2_fix x hx, vpSwap, swapNat]
    have hxa : x ≠ a3' := fun heq => ha3'_avoid (heq ▸ hx)
    have hxb : x ≠ b3 := fun heq => k3 (heq ▸ hx)
    simp [hxa, hxb]

private def maxVertPos (p : Pos) : Nat :=
  p.foldl (fun acc r =>
    r.foldl (fun acc2 b =>
      b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) acc) 2

/-- Fresh ID strictly larger than all vertex IDs in `pos` and `≥ 3`. -/
def freshId (pos : Pos) : Nat := maxVertPos pos + 1

private theorem foldl_max_ge (l : List Nat) (init : Nat) :
    init ≤ l.foldl (fun acc v => if v > acc then v else acc) init ∧
    ∀ v ∈ l, v ≤ l.foldl (fun acc v => if v > acc then v else acc) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    let next := if x > init then x else init
    have ⟨hge, hmem⟩ := ih next
    have hinit_le : init ≤ next := by unfold next; split <;> omega
    have hx_le : x ≤ next := by unfold next; split <;> omega
    refine ⟨Nat.le_trans hinit_le hge, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Nat.le_trans hx_le hge
    · exact hmem v hv'

private theorem foldl_max_reg_ge (r : Region) (init : Nat) :
    init ≤ r.foldl (fun acc2 b => b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) init ∧
    ∀ b ∈ r, ∀ v ∈ b, v ≤ r.foldl (fun acc2 b => b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) init := by
  induction r generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have ⟨h1, h2⟩ := foldl_max_ge b init
    have ⟨h3, h4⟩ := ih (b.foldl (fun acc3 v => if v > acc3 then v else acc3) init)
    refine ⟨Nat.le_trans h1 h3, fun b' hb' v hv => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb''
    · exact Nat.le_trans (h2 v hv) h3
    · exact h4 b' hb'' v hv

private theorem foldl_max_pos_ge (p : Pos) (init : Nat) :
    init ≤ p.foldl (fun acc r => r.foldl (fun acc2 b => b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) acc) init ∧
    ∀ r ∈ p, ∀ b ∈ r, ∀ v ∈ b,
      v ≤ p.foldl (fun acc r => r.foldl (fun acc2 b => b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) acc) init := by
  induction p generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    have ⟨h1, h2⟩ := foldl_max_reg_ge r init
    have ⟨h3, h4⟩ := ih (r.foldl (fun acc2 b => b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) init)
    refine ⟨Nat.le_trans h1 h3, fun r' hr' b hb v hv => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr''
    · exact Nat.le_trans (h2 b hb v hv) h3
    · exact h4 r' hr'' b hb v hv

private theorem freshId_ge3 (p : Pos) : freshId p ≥ 3 := by
  unfold freshId maxVertPos
  have h := (foldl_max_pos_ge p 2).1
  omega

private theorem freshId_gt_mem (p : Pos) {r : Region} {b : Boundary} {v : Nat}
    (hr : r ∈ p) (hb : b ∈ r) (hv : v ∈ b) : v < freshId p := by
  unfold freshId maxVertPos
  exact Nat.lt_succ_of_le ((foldl_max_pos_ge p 2).2 r hr b hb v hv)

private theorem freshId_add_freshIn (p : Pos) (k : Nat) : FreshIn (freshId p + k) p := by
  refine ⟨by have := freshId_ge3 p; omega, ?_⟩
  intro hmem
  rw [mem_pairedVerts_iff] at hmem
  obtain ⟨r, hr, b, hb, hvb, _⟩ := hmem
  have hlt := freshId_gt_mem p hr hb hvb
  omega

/-! ### 3. `regLives`, `dropDead_bisim`, `demoteSingletons_bisim`, `simplifyStarRegs_bisim` -/

private theorem mem_dedup {x : Nat} {l : List Nat} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    split
    · next h =>
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact h
        · exact hmem
    · simp [ih]

private theorem nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    split
    · exact ih
    · next h =>
      rw [List.nodup_cons]
      exact ⟨fun hm => h (mem_dedup.mp hm), ih⟩

private theorem nodup_length_le_of_subset {l1 l2 : List Nat}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hlen : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hl2_pos : l2.length ≥ 1 := by
      cases l2 with
      | nil => simp at ha
      | cons _ _ => simp
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

private theorem dedup_length_le_of_subset {l1 l2 : List Nat}
    (hsub : ∀ x ∈ l1, x ∈ l2) : (dedup l1).length ≤ (dedup l2).length :=
  nodup_length_le_of_subset (nodup_dedup l1) fun x hx => mem_dedup.mpr (hsub x (mem_dedup.mp hx))

private theorem dedup_length_eq_of_mem_iff {l1 l2 : List Nat}
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) : (dedup l1).length = (dedup l2).length :=
  Nat.le_antisymm
    (dedup_length_le_of_subset fun x hx => (h x).mp hx)
    (dedup_length_le_of_subset fun x hx => (h x).mpr hx)

private theorem list_map_eq_self {α : Type} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a List.mem_cons_self]
    exact congrArg (a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem regLives_goB_spec (seen : List Nat) (acc : Nat) (b : Boundary) :
    (∀ x, x ∈ (regLives.goB seen acc b).1 ↔ x ∈ seen ∨ x ∈ boundaryPairedVerts b) ∧
    (regLives.goB seen acc b).2 + (dedup seen).length =
      acc + localBoundaryLives b + (dedup (regLives.goB seen acc b).1).length := by
  induction b generalizing seen acc with
  | nil =>
    simp [regLives.goB, boundaryPairedVerts, localBoundaryLives]
  | cons v vs ih =>
    simp only [regLives.goB, localBoundaryLives, localVertexLives, boundaryPairedVerts, List.filter_cons]
    by_cases h0 : v = 0
    · subst h0
      have ⟨hmem, hlen⟩ := ih seen (acc + 3)
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨fun x => by simpa [boundaryPairedVerts] using hmem x, by omega⟩
    · have h0b : (v == 0) = false := beq_false_of_ne h0
      by_cases h1 : v = 1
      · subst h1
        have ⟨hmem, hlen⟩ := ih seen (acc + 2)
        simp only [h0, h0b, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        refine ⟨fun x => by simpa [boundaryPairedVerts] using hmem x, by omega⟩
      · have h1b : (v == 1) = false := beq_false_of_ne h1
        by_cases h2 : v = 2
        · subst h2
          have ⟨hmem, hlen⟩ := ih seen (acc + 1)
          simp only [h0, h1, h0b, h1b, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
          refine ⟨fun x => by simpa [boundaryPairedVerts] using hmem x, by omega⟩
        · have h2b : (v == 2) = false := beq_false_of_ne h2
          have hv3 : v ≥ 3 := by
            match v with
            | 0 => exact absurd rfl h0
            | 1 => exact absurd rfl h1
            | 2 => exact absurd rfl h2
            | _ + 3 => exact Nat.le_add_left 3 _
          simp only [h0, h1, h2, h0b, h1b, h2b, ↓reduceIte, Bool.false_eq_true, decide_eq_true hv3]
          cases hc : seen.contains v with
          | true =>
            simp only [↓reduceIte]
            have hv_seen : v ∈ seen := List.contains_iff_mem.mp hc
            have ⟨hmem, hlen⟩ := ih seen acc
            refine ⟨fun x => ?_, by omega⟩
            rw [hmem x]
            simp only [List.mem_cons, boundaryPairedVerts]
            constructor
            · rintro (hs | hvs)
              · exact Or.inl hs
              · exact Or.inr (Or.inr hvs)
            · rintro (hs | rfl | hvs)
              · exact Or.inl hs
              · exact Or.inl hv_seen
              · exact Or.inr hvs
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hv_nseen : v ∉ seen := fun hm => by
              rw [List.contains_iff_mem.mpr hm] at hc; cases hc
            have ⟨hmem, hlen⟩ := ih (v :: seen) (acc + 1)
            have hdedup : (dedup (v :: seen)).length = (dedup seen).length + 1 := by
              simp [dedup, hv_nseen]
            refine ⟨fun x => ?_, by omega⟩
            rw [hmem x]
            simp only [List.mem_cons, boundaryPairedVerts]
            constructor
            · rintro ((rfl | hs) | hvs)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl hs
              · exact Or.inr (Or.inr hvs)
            · rintro (hs | rfl | hvs)
              · exact Or.inl (Or.inr hs)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr hvs

private theorem regLives_goBs_spec (seen : List Nat) (acc : Nat) (r : Region) :
    regLives.goBs seen acc r + (dedup seen).length =
      acc + localRegionLives r + (dedup (seen ++ regionPairedVerts r)).length := by
  induction r generalizing seen acc with
  | nil =>
    simp [regLives.goBs, localRegionLives, regionPairedVerts]
  | cons b bs ih =>
    simp only [regLives.goBs, localRegionLives, regionPairedVerts, List.flatMap_cons]
    have ⟨hmem, hlen⟩ := regLives_goB_spec seen acc b
    have hih := ih (regLives.goB seen acc b).1 (regLives.goB seen acc b).2
    have hded : (dedup ((regLives.goB seen acc b).1 ++ bs.flatMap boundaryPairedVerts)).length =
        (dedup (seen ++ (boundaryPairedVerts b ++ bs.flatMap boundaryPairedVerts))).length := by
      apply dedup_length_eq_of_mem_iff
      intro x
      simp only [List.mem_append, hmem x]
      exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
        fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
    have hih' : regLives.goBs (regLives.goB seen acc b).1 (regLives.goB seen acc b).2 bs +
        (dedup (regLives.goB seen acc b).1).length =
        (regLives.goB seen acc b).2 + localRegionLives bs +
          (dedup (seen ++ (boundaryPairedVerts b ++ bs.flatMap boundaryPairedVerts))).length := by
      rw [← hded]; exact hih
    omega

private theorem regLives_eq (r : Region) :
    regLives r = localRegionLives r + (dedup (regionPairedVerts r)).length := by
  unfold regLives
  have h := regLives_goBs_spec [] 0 r
  simp [dedup] at h
  exact h

private theorem regLives_eq_totalLives (r : Region) : regLives r = totalLives [r] := by
  rw [regLives_eq]
  simp [totalLives, localPosLives, pairedVerts]

private theorem localBoundaryLives_append (b1 b2 : Boundary) :
    localBoundaryLives (b1 ++ b2) = localBoundaryLives b1 + localBoundaryLives b2 := by
  induction b1 with
  | nil => simp [localBoundaryLives]
  | cons x xs ih => simp [localBoundaryLives, ih, Nat.add_assoc]

private theorem localRegionLives_append (r1 r2 : Region) :
    localRegionLives (r1 ++ r2) = localRegionLives r1 + localRegionLives r2 := by
  induction r1 with
  | nil => simp [localRegionLives]
  | cons b bs ih => simp [localRegionLives, ih, Nat.add_assoc]

private theorem localBoundaryLives_filter_le (p : Vertex → Bool) (b : Boundary) :
    localBoundaryLives (b.filter p) ≤ localBoundaryLives b := by
  induction b with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter_cons, localBoundaryLives]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, localBoundaryLives]; omega

private theorem localRegionLives_removeDead_le (dead : List Nat) (r : Region) :
    localRegionLives (removeDeadRegion dead r) ≤ localRegionLives r := by
  induction r with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    simp only [removeDeadRegion, List.map_cons, localRegionLives, removeDeadBoundary]
    have h1 := localBoundaryLives_filter_le (fun v => !dead.contains v) b
    exact Nat.add_le_add h1 ih

private theorem regLives_removeDeadRegion_le (dead : List Nat) (r : Region) :
    regLives (removeDeadRegion dead r) ≤ regLives r := by
  rw [regLives_eq, regLives_eq]
  have h1 := localRegionLives_removeDead_le dead r
  have h2 : (dedup (regionPairedVerts (removeDeadRegion dead r))).length ≤
      (dedup (regionPairedVerts r)).length := by
    apply dedup_length_le_of_subset
    intro x hx
    simp only [regionPairedVerts, removeDeadRegion, removeDeadBoundary, boundaryPairedVerts,
      List.mem_flatMap, List.mem_map, List.mem_filter] at hx ⊢
    obtain ⟨b', ⟨b, hb, rfl⟩, hxb', hx3⟩ := hx
    exact ⟨b, hb, (List.mem_filter.mp hxb').1, hx3⟩
  omega

private theorem localBoundaryLives_rename (π : VertPerm) (b : Boundary) :
    localBoundaryLives (b.map π.toFun) = localBoundaryLives b := by
  induction b with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, localBoundaryLives, localVertexLives, ih]
    by_cases h0 : v = 0
    · subst h0; simp [π.fix_lt3 0 (by omega)]
    · have hf0 : π.toFun v ≠ 0 := fun h => h0 ((vpEqConst_iff π (by omega) v).mp h)
      by_cases h1 : v = 1
      · subst h1; simp [π.fix_lt3 1 (by omega)]
      · have hf1 : π.toFun v ≠ 1 := fun h => h1 ((vpEqConst_iff π (by omega) v).mp h)
        by_cases h2 : v = 2
        · subst h2; simp [π.fix_lt3 2 (by omega)]
        · have hf2 : π.toFun v ≠ 2 := fun h => h2 ((vpEqConst_iff π (by omega) v).mp h)
          simp [h0, h1, h2, hf0, hf1, hf2]

private theorem localRegionLives_rename (π : VertPerm) (r : Region) :
    localRegionLives (renameRegion π.toFun r) = localRegionLives r := by
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [renameRegion, List.map_cons, localRegionLives, renameBoundary]
    rw [localBoundaryLives_rename]
    exact congrArg (localBoundaryLives b + ·) ih

private theorem dedup_map_inj {f : Nat → Nat} (hinj : ∀ x y, f x = f y → x = y) (l : List Nat) :
    (dedup (l.map f)).length = (dedup l).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, dedup]
    have hmem : f x ∈ xs.map f ↔ x ∈ xs := by
      constructor
      · intro h; obtain ⟨y, hy, hfy⟩ := List.mem_map.mp h; exact (hinj y x hfy) ▸ hy
      · intro h; exact List.mem_map_of_mem h
    by_cases hx : x ∈ xs
    · simp [hx, hmem.mpr hx, ih]
    · have hfx : f x ∉ xs.map f := fun h => hx (hmem.mp h)
      simp [hx, hfx, ih]

private theorem regLives_renameRegion (π : VertPerm) (r : Region) :
    regLives (renameRegion π.toFun r) = regLives r := by
  rw [regLives_eq, regLives_eq, localRegionLives_rename]
  have hmap : regionPairedVerts (renameRegion π.toFun r) = (regionPairedVerts r).map π.toFun := by
    unfold regionPairedVerts renameRegion renameBoundary boundaryPairedVerts
    induction r with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
      congr 1
      clear ih
      induction b with
      | nil => rfl
      | cons v vs ihb =>
        simp only [List.map_cons, List.filter_cons]
        have hge : π.toFun v ≥ 3 ↔ v ≥ 3 := vpGe3_iff π v
        by_cases hv : v ≥ 3
        · simp [hv, hge.mpr hv, ihb]
        · have hfv : ¬ π.toFun v ≥ 3 := fun h => hv (hge.mp h)
          simp [hv, hfv, ihb]
  have h1 := dedup_map_inj (fun _ _ h => vpInj π h) (regionPairedVerts r)
  rw [hmap, h1]

private theorem dedup_length_ge_one_of_mem {x : Nat} {l : List Nat} (hx : x ∈ l) :
    1 ≤ (dedup l).length := by
  have hm : x ∈ dedup l := mem_dedup.mpr hx
  cases hd : dedup l with
  | nil => rw [hd] at hm; cases hm
  | cons _ _ => simp

private theorem dedup_length_ge_two_of_mem {x y : Nat} {l : List Nat}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : 2 ≤ (dedup l).length := by
  have h1 : [x, y].Nodup := by simp [hne]
  have h2 : ∀ z ∈ [x, y], z ∈ dedup l := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact mem_dedup.mpr hx
    · exact mem_dedup.mpr hy
  exact nodup_length_le_of_subset h1 h2

private theorem localVertexLives_ge1_of_lt3 (v : Nat) (h : ¬ v ≥ 3) :
    localVertexLives v ≥ 1 := by
  unfold localVertexLives
  by_cases h0 : v = 0
  · simp [h0]
  · by_cases h1 : v = 1
    · simp [h1]
    · have h2 : v = 2 := by omega
      simp [h2]

private theorem regLives_ge2_of_two_verts (r : Region) (u v : Nat)
    (hneq : ¬ (u ≥ 3 ∧ u = v))
    (hlocal : localVertexLives u + localVertexLives v ≤ localRegionLives r)
    (hu_paired : u ≥ 3 → u ∈ regionPairedVerts r)
    (hv_paired : v ≥ 3 → v ∈ regionPairedVerts r) : regLives r > 1 := by
  rw [regLives_eq]
  by_cases hu3 : u ≥ 3
  · by_cases hv3 : v ≥ 3
    · have huv : u ≠ v := fun heq => hneq ⟨hu3, heq⟩
      have hd := dedup_length_ge_two_of_mem (hu_paired hu3) (hv_paired hv3) huv
      omega
    · have hv_loc := localVertexLives_ge1_of_lt3 v hv3
      have hd := dedup_length_ge_one_of_mem (hu_paired hu3)
      omega
  · by_cases hv3 : v ≥ 3
    · have hu_loc := localVertexLives_ge1_of_lt3 u hu3
      have hd := dedup_length_ge_one_of_mem (hv_paired hv3)
      omega
    · have hu_loc := localVertexLives_ge1_of_lt3 u hu3
      have hv_loc := localVertexLives_ge1_of_lt3 v hv3
      omega

private theorem regLives_gt_one_merge (bPre bMid bSuf : Region) (pPre pSuf qPre qSuf : Boundary)
    (u v : Vertex) (hneq : ¬ (u ≥ 3 ∧ u = v)) :
    regLives (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) > 1 := by
  apply regLives_ge2_of_two_verts _ u v hneq
  · simp only [localRegionLives_append, localRegionLives, localBoundaryLives_append, localBoundaryLives]
    omega
  · intro hu3
    simp only [regionPairedVerts, boundaryPairedVerts, List.mem_flatMap, List.mem_filter]
    exact ⟨pPre ++ [u] ++ pSuf, by simp, by simp, by simpa using hu3⟩
  · intro hv3
    simp only [regionPairedVerts, boundaryPairedVerts, List.mem_flatMap, List.mem_filter]
    exact ⟨qPre ++ [v] ++ qSuf, by simp, by simp, by simpa using hv3⟩

private theorem regLives_gt_one_selfLoop (bPre bSuf : Region) (pPre pSuf : Boundary)
    (u : Vertex) (hu : u = 0 ∨ u = 1) :
    regLives (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) > 1 := by
  rw [regLives_eq]
  have hloc : localVertexLives u ≥ 2 := by
    rcases hu with rfl | rfl <;> simp [localVertexLives]
  simp only [localRegionLives_append, localRegionLives, localBoundaryLives_append, localBoundaryLives]
  omega

private theorem regLives_gt_one_sameSplit (bPre bSuf : Region) (pPre pMid pSuf : Boundary)
    (u v : Vertex) (hneq : ¬ (u ≥ 3 ∧ u = v)) :
    regLives (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) > 1 := by
  apply regLives_ge2_of_two_verts _ u v hneq
  · simp only [localRegionLives_append, localRegionLives, localBoundaryLives_append, localBoundaryLives]
    omega
  · intro hu3
    simp only [regionPairedVerts, boundaryPairedVerts, List.mem_flatMap, List.mem_filter]
    exact ⟨pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp, by simp, by simpa using hu3⟩
  · intro hv3
    simp only [regionPairedVerts, boundaryPairedVerts, List.mem_flatMap, List.mem_filter]
    exact ⟨pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp, by simp, by simpa using hv3⟩

private theorem no_rawStep_of_all_regLives_le_one {p : Pos}
    (h : ∀ r ∈ p, regLives r ≤ 1) : ∀ q, ¬ RawStep p q := by
  intro q hstep
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v _ _ _ _ _ hneq _ _ _ _ _ _ =>
    have hgt := regLives_gt_one_merge bPre bMid bSuf pPre pSuf qPre qSuf u v hneq
    have hle := h (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) (by simp)
    omega
  | selfLoop rPre rSuf bPre bSuf _ _ pPre pSuf u _ _ hu _ _ _ _ _ =>
    have hgt := regLives_gt_one_selfLoop bPre bSuf pPre pSuf u hu
    have hle := h (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) (by simp)
    omega
  | sameSplit rPre rSuf bPre bSuf _ _ pPre pMid pSuf u v _ _ _ _ _ hneq _ _ _ _ _ _ _ =>
    have hgt := regLives_gt_one_sameSplit bPre bSuf pPre pMid pSuf u v hneq
    have hle := h (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) (by simp)
    omega

/-! #### 3.1 `stripEmptyBounds_bisim` -/

private def stripEmptyRegion (r : Region) : Region :=
  r.filter (fun b => !b.isEmpty)

private def stripEmptyBounds (p : Pos) : Pos :=
  p.map stripEmptyRegion

private theorem filter_split_gen {α : Type} (P : α → Bool) {xs : List α} {x : α} {pre suf : List α}
    (heq : xs.filter P = pre ++ x :: suf) :
    ∃ pre' suf', xs = pre' ++ x :: suf' ∧ pre'.filter P = pre ∧ suf'.filter P = suf := by
  induction xs generalizing pre with
  | nil => cases pre <;> simp at heq
  | cons a as ih =>
    simp only [List.filter_cons] at heq
    cases ha : P a with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at heq
      obtain ⟨pre', suf', rfl, hp, hs⟩ := ih heq
      exact ⟨a :: pre', suf', rfl, by simp [ha, hp], hs⟩
    | true =>
      simp only [ha, ↓reduceIte] at heq
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨[], as, rfl, rfl, rfl⟩
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, htail⟩ := heq
        obtain ⟨pre', suf', rfl, hp, hs⟩ := ih htail
        exact ⟨a :: pre', suf', rfl, by simp [ha, hp], hs⟩

private theorem Bipartition_filter {α : Type} (P : α → Bool) {xs l r : List α}
    (h : Bipartition xs l r) : Bipartition (xs.filter P) (l.filter P) (r.filter P) := by
  induction h with
  | nil => exact Bipartition.nil
  | left _ ih =>
    simp only [List.filter_cons]
    split
    · exact Bipartition.left ih
    · exact ih
  | right _ ih =>
    simp only [List.filter_cons]
    split
    · exact Bipartition.right ih
    · exact ih

private theorem Bipartition_lift_filter {α : Type} (P : α → Bool) {xs l' r' : List α}
    (h : Bipartition (xs.filter P) l' r') :
    ∃ l r, Bipartition xs l r ∧ l.filter P = l' ∧ r.filter P = r' := by
  induction xs generalizing l' r' with
  | nil =>
    simp only [List.filter_nil] at h
    cases h
    exact ⟨[], [], Bipartition.nil, rfl, rfl⟩
  | cons a as ih =>
    simp only [List.filter_cons] at h
    cases ha : P a with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨l, r, hb, hl, hr⟩ := ih h
      exact ⟨a :: l, r, Bipartition.left hb, by simp [ha, hl], hr⟩
    | true =>
      simp only [ha, ↓reduceIte] at h
      cases h with
      | left hsub =>
        obtain ⟨l, r, hb, hl, hr⟩ := ih hsub
        exact ⟨a :: l, r, Bipartition.left hb, by simp [ha, hl], hr⟩
      | right hsub =>
        obtain ⟨l, r, hb, hl, hr⟩ := ih hsub
        exact ⟨l, a :: r, Bipartition.right hb, hl, by simp [ha, hr]⟩

private theorem pairedVerts_stripEmptyBounds (p : Pos) :
    pairedVerts (stripEmptyBounds p) = pairedVerts p := by
  unfold pairedVerts stripEmptyBounds stripEmptyRegion regionPairedVerts boundaryPairedVerts
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    congr 1
    clear ih
    induction r with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.filter_cons, List.flatMap_cons]
      cases b with
      | nil => simp [ihb]
      | cons v vs => simp [ihb]

private theorem stripEmptyBounds_removeDead (dead : List Nat) (p : Pos) :
    stripEmptyBounds (removeDead dead p) =
      stripEmptyBounds (removeDead dead (stripEmptyBounds p)) := by
  unfold stripEmptyBounds stripEmptyRegion removeDead removeDeadRegion removeDeadBoundary
  rw [List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left; intro r hr
  clear hr
  dsimp only [Function.comp_def]
  induction r with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | nil =>
      simp only [List.map_cons, List.filter_cons, List.filter_nil, List.isEmpty_nil,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
    | cons v vs =>
      simp only [List.map_cons, List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte, ih]

private theorem stripEmptyBounds_idemp (p : Pos) :
    stripEmptyBounds (stripEmptyBounds p) = stripEmptyBounds p := by
  unfold stripEmptyBounds stripEmptyRegion
  rw [List.map_map]
  apply List.map_congr_left; intro r hr
  clear hr
  dsimp only [Function.comp_def]
  induction r with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | nil => simp [ih]
    | cons v vs => simp [ih]

private theorem RawStep_stripEmpty_sim {a b a' : Pos}
    (heq : stripEmptyBounds a = stripEmptyBounds b) (hstep : RawStep a a') :
    ∃ b', RawStep b b' ∧ stripEmptyBounds a' = stripEmptyBounds b' := by
  have hfresh : ∀ w, FreshIn w a → FreshIn w b := fun w ⟨h1, h2⟩ =>
    ⟨h1, fun hm => h2 (by
      rw [← pairedVerts_stripEmptyBounds a, heq, pairedVerts_stripEmptyBounds b]; exact hm)⟩
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    have hmap : stripEmptyBounds (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf) =
        stripEmptyBounds rPre ++
          stripEmptyRegion (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) ::
          stripEmptyBounds rSuf := by
      simp [stripEmptyBounds]
    rw [hmap] at heq
    have hblt : rPre.length < b.length := by
      have := congrArg List.length heq
      simp [stripEmptyBounds] at this
      omega
    let rPre2 := b.take rPre.length
    let reg2 := b[rPre.length]
    let rSuf2 := b.drop (rPre.length + 1)
    have hb_eq : b = rPre2 ++ reg2 :: rSuf2 := by
      simp [rPre2, reg2, rSuf2]
    have hmap2 : stripEmptyBounds b = stripEmptyBounds rPre2 ++ stripEmptyRegion reg2 :: stripEmptyBounds rSuf2 := by
      rw [hb_eq]; simp [stripEmptyBounds]
    rw [hmap2] at heq
    have hpre_len : (stripEmptyBounds rPre).length = (stripEmptyBounds rPre2).length := by
      simp [stripEmptyBounds, rPre2, Nat.min_eq_left (Nat.le_of_lt hblt)]
    have ⟨hpre_eq, htail_eq⟩ := List.append_inj heq hpre_len
    simp only [List.cons.injEq] at htail_eq
    obtain ⟨hreg_eq, hsuf_eq⟩ := htail_eq
    have hp_ne : !((pPre ++ [u] ++ pSuf).isEmpty) = true := by
      cases pPre <;> simp
    have hq_ne : !((qPre ++ [v] ++ qSuf).isEmpty) = true := by
      cases qPre <;> simp
    have hreg_str : stripEmptyRegion reg2 =
        stripEmptyRegion bPre ++ (pPre ++ [u] ++ pSuf) ::
          (stripEmptyRegion bMid ++ (qPre ++ [v] ++ qSuf) :: stripEmptyRegion bSuf) := by
      rw [← hreg_eq]
      simp [stripEmptyRegion, List.filter_append]
    obtain ⟨bPre2, rest2, hreg2_1, hbPre_eq, hrest2_eq⟩ := filter_split_gen _ hreg_str
    obtain ⟨bMid2, bSuf2, hrest2_2, hbMid_eq, hbSuf_eq⟩ := filter_split_gen _ hrest2_eq
    subst hrest2_2
    have hb_full : b = rPre2 ++ (bPre2 ++ (pPre ++ [u] ++ pSuf) :: bMid2 ++ (qPre ++ [v] ++ qSuf) :: bSuf2) :: rSuf2 := by
      rw [hb_eq, hreg2_1]; simp [List.append_assoc]
    have hstep2 := RawStep.merge rPre2 rSuf2 bPre2 bMid2 bSuf2 pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq (hb_full ▸ hfresh c hc) (hb_full ▸ hfresh uNew huNew) (hb_full ▸ hfresh vNew hvNew)
      hcu hcv huv
    refine ⟨_, hb_full ▸ hstep2, ?_⟩
    rw [stripEmptyBounds_removeDead, stripEmptyBounds_removeDead (p := rPre2 ++ _ :: rSuf2)]
    congr 2
    simp only [stripEmptyBounds, List.map_append, List.map_cons, stripEmptyRegion,
      List.filter_append, List.filter_cons, List.filter_nil] at hpre_eq hsuf_eq hbPre_eq hbMid_eq hbSuf_eq ⊢
    rw [hpre_eq, hsuf_eq, hbPre_eq, hbMid_eq, hbSuf_eq]
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    have hmap : stripEmptyBounds (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf) =
        stripEmptyBounds rPre ++ stripEmptyRegion (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: stripEmptyBounds rSuf := by
      simp [stripEmptyBounds]
    rw [hmap] at heq
    have hblt : rPre.length < b.length := by
      have := congrArg List.length heq
      simp [stripEmptyBounds] at this
      omega
    let rPre2 := b.take rPre.length
    let reg2 := b[rPre.length]
    let rSuf2 := b.drop (rPre.length + 1)
    have hb_eq : b = rPre2 ++ reg2 :: rSuf2 := by simp [rPre2, reg2, rSuf2]
    have hmap2 : stripEmptyBounds b = stripEmptyBounds rPre2 ++ stripEmptyRegion reg2 :: stripEmptyBounds rSuf2 := by
      rw [hb_eq]; simp [stripEmptyBounds]
    rw [hmap2] at heq
    have hpre_len : (stripEmptyBounds rPre).length = (stripEmptyBounds rPre2).length := by
      simp [stripEmptyBounds, rPre2, Nat.min_eq_left (Nat.le_of_lt hblt)]
    have ⟨hpre_eq, htail_eq⟩ := List.append_inj heq hpre_len
    simp only [List.cons.injEq] at htail_eq
    obtain ⟨hreg_eq, hsuf_eq⟩ := htail_eq
    have hp_ne : !((pPre ++ [u] ++ pSuf).isEmpty) = true := by cases pPre <;> simp
    have hreg_str : stripEmptyRegion reg2 =
        stripEmptyRegion bPre ++ (pPre ++ [u] ++ pSuf) :: stripEmptyRegion bSuf := by
      rw [← hreg_eq]; simp [stripEmptyRegion, List.filter_append]
    obtain ⟨bPre2, bSuf2, hreg2_eq, hbPre_eq, hbSuf_eq⟩ := filter_split_gen _ hreg_str
    have hbip_f : Bipartition ((bPre2 ++ bSuf2).filter (fun b => !b.isEmpty))
        (o1.filter (fun b => !b.isEmpty)) (o2.filter (fun b => !b.isEmpty)) := by
      have h1 := Bipartition_filter (fun b => !b.isEmpty) hbip
      simp only [List.filter_append] at h1 ⊢
      simpa [stripEmptyRegion, hbPre_eq, hbSuf_eq] using h1
    obtain ⟨o1', o2', hbip2, ho1_eq, ho2_eq⟩ := Bipartition_lift_filter _ hbip_f
    have hb_full : b = rPre2 ++ (bPre2 ++ (pPre ++ [u] ++ pSuf) :: bSuf2) :: rSuf2 := by
      rw [hb_eq, hreg2_eq]
    have hstep2 := RawStep.selfLoop rPre2 rSuf2 bPre2 bSuf2 o1' o2' pPre pSuf u c uNew
      hu hu0 hbip2 (hb_full ▸ hfresh c hc) (hb_full ▸ hfresh uNew huNew) hcu
    refine ⟨_, hb_full ▸ hstep2, ?_⟩
    simp only [stripEmptyBounds, List.map_append, List.map_cons, stripEmptyRegion,
      List.filter_cons] at hpre_eq hsuf_eq ⊢
    rw [hpre_eq, hsuf_eq, ho1_eq, ho2_eq]
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    have hmap : stripEmptyBounds (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf) =
        stripEmptyBounds rPre ++ stripEmptyRegion (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: stripEmptyBounds rSuf := by
      simp [stripEmptyBounds]
    rw [hmap] at heq
    have hblt : rPre.length < b.length := by
      have := congrArg List.length heq
      simp [stripEmptyBounds] at this
      omega
    let rPre2 := b.take rPre.length
    let reg2 := b[rPre.length]
    let rSuf2 := b.drop (rPre.length + 1)
    have hb_eq : b = rPre2 ++ reg2 :: rSuf2 := by simp [rPre2, reg2, rSuf2]
    have hmap2 : stripEmptyBounds b = stripEmptyBounds rPre2 ++ stripEmptyRegion reg2 :: stripEmptyBounds rSuf2 := by
      rw [hb_eq]; simp [stripEmptyBounds]
    rw [hmap2] at heq
    have hpre_len : (stripEmptyBounds rPre).length = (stripEmptyBounds rPre2).length := by
      simp [stripEmptyBounds, rPre2, Nat.min_eq_left (Nat.le_of_lt hblt)]
    have ⟨hpre_eq, htail_eq⟩ := List.append_inj heq hpre_len
    simp only [List.cons.injEq] at htail_eq
    obtain ⟨hreg_eq, hsuf_eq⟩ := htail_eq
    have hp_ne : !((pPre ++ [u] ++ pMid ++ [v] ++ pSuf).isEmpty) = true := by cases pPre <;> simp
    have hreg_str : stripEmptyRegion reg2 =
        stripEmptyRegion bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: stripEmptyRegion bSuf := by
      rw [← hreg_eq]; simp [stripEmptyRegion, List.filter_append]
    obtain ⟨bPre2, bSuf2, hreg2_eq, hbPre_eq, hbSuf_eq⟩ := filter_split_gen _ hreg_str
    have hbip_f : Bipartition ((bPre2 ++ bSuf2).filter (fun b => !b.isEmpty))
        (o1.filter (fun b => !b.isEmpty)) (o2.filter (fun b => !b.isEmpty)) := by
      have h1 := Bipartition_filter (fun b => !b.isEmpty) hbip
      simp only [List.filter_append] at h1 ⊢
      simpa [stripEmptyRegion, hbPre_eq, hbSuf_eq] using h1
    obtain ⟨o1', o2', hbip2, ho1_eq, ho2_eq⟩ := Bipartition_lift_filter _ hbip_f
    have hb_full : b = rPre2 ++ (bPre2 ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf2) :: rSuf2 := by
      rw [hb_eq, hreg2_eq]
    have hstep2 := RawStep.sameSplit rPre2 rSuf2 bPre2 bSuf2 o1' o2' pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip2 (hb_full ▸ hfresh c hc) (hb_full ▸ hfresh uNew huNew) (hb_full ▸ hfresh vNew hvNew)
      hcu hcv huv
    refine ⟨_, hb_full ▸ hstep2, ?_⟩
    rw [stripEmptyBounds_removeDead,
      stripEmptyBounds_removeDead (p := rPre2 ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1') ::
        (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2') :: rSuf2)]
    congr 2
    simp only [stripEmptyBounds, List.map_append, List.map_cons, stripEmptyRegion,
      List.filter_cons] at hpre_eq hsuf_eq ⊢
    rw [hpre_eq, hsuf_eq, ho1_eq, ho2_eq]

private theorem stripEmptyBounds_bisim (p : Pos) : PosBisim p (stripEmptyBounds p) := by
  let R : Pos → Pos → Prop := fun a b => stripEmptyBounds a = stripEmptyBounds b
  refine ⟨R, ⟨?_, ?_⟩, (stripEmptyBounds_idemp p).symm⟩
  · intro a b a' hab hstep
    exact RawStep_stripEmpty_sim hab hstep
  · intro a b b' hab hstep
    obtain ⟨a', ha', heq⟩ := RawStep_stripEmpty_sim hab.symm hstep
    exact ⟨a', ha', heq.symm⟩

/-! #### 3.2 `filterLiveRegs_bisim` and `dropDead_bisim` -/

private def filterLiveRegs (p : Pos) : Pos :=
  p.filter (fun r => decide (regLives r > 1))

private theorem filterLiveRegs_rename (π : VertPerm) (p : Pos) :
    filterLiveRegs (renamePos π.toFun p) = renamePos π.toFun (filterLiveRegs p) := by
  unfold filterLiveRegs renamePos
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, regLives_renameRegion]
    split <;> simp [ih]

private theorem filterLiveRegs_removeDead_eq {dead : List Nat} {p q : Pos}
    (h : filterLiveRegs p = filterLiveRegs q) :
    filterLiveRegs (removeDead dead p) = filterLiveRegs (removeDead dead q) := by
  suffices ∀ x, filterLiveRegs (removeDead dead x) = filterLiveRegs (removeDead dead (filterLiveRegs x)) by
    rw [this p, this q, h]
  intro x
  unfold filterLiveRegs removeDead
  induction x with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hr : regLives r > 1
    · simp only [decide_eq_true hr, ↓reduceIte, List.map_cons, List.filter_cons, ih]
    · have hle : regLives (removeDeadRegion dead r) ≤ 1 := by
        have := regLives_removeDeadRegion_le dead r; omega
      have hfalse1 : decide (regLives r > 1) = false := decide_eq_false (by omega)
      have hfalse2 : decide (regLives (removeDeadRegion dead r) > 1) = false := decide_eq_false (by omega)
      simp only [hfalse1, hfalse2, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filterLiveRegs_idemp (p : Pos) :
    filterLiveRegs (filterLiveRegs p) = filterLiveRegs p := by
  unfold filterLiveRegs
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons]
    cases hr : decide (regLives r > 1) <;> simp [hr, ih]

private theorem bipartition_mem_left {α : Type} {xs l r : List α}
    (h : Bipartition xs l r) {z : α} (hz : z ∈ l) : z ∈ xs := by
  induction h with
  | nil => cases hz
  | left _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hz')
  | right _ ih => exact List.mem_cons_of_mem _ (ih hz)

private theorem bipartition_mem_right {α : Type} {xs l r : List α}
    (h : Bipartition xs l r) {z : α} (hz : z ∈ r) : z ∈ xs := by
  induction h with
  | nil => cases hz
  | left _ ih => exact List.mem_cons_of_mem _ (ih hz)
  | right _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hz')

private theorem renamePos_append (f : Nat → Nat) (p1 p2 : Pos) :
    renamePos f (p1 ++ p2) = renamePos f p1 ++ renamePos f p2 := List.map_append

private theorem renamePos_cons (f : Nat → Nat) (r : Region) (p : Pos) :
    renamePos f (r :: p) = renameRegion f r :: renamePos f p := rfl

private theorem RawStep_filterLive_sim_id {a0 b a0' : Pos}
    (heq0 : filterLiveRegs a0 = filterLiveRegs b) (hstep0 : RawStep a0 a0') :
    ∃ (b' : Pos) (σ : VertPerm), RawStep b b' ∧
      filterLiveRegs a0' = renamePos σ.toFun (filterLiveRegs b') := by
  let base := max (freshId a0) (freshId b)
  let c1 := base
  let u1 := base + 1
  let v1 := base + 2
  have hc1_a : FreshIn c1 a0 := by
    refine ⟨by have := freshId_ge3 a0; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem a0 hr hbd hvb; omega
  have hu1_a : FreshIn u1 a0 := by
    refine ⟨by have := freshId_ge3 a0; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem a0 hr hbd hvb; omega
  have hv1_a : FreshIn v1 a0 := by
    refine ⟨by have := freshId_ge3 a0; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem a0 hr hbd hvb; omega
  have hc1_b : FreshIn c1 b := by
    refine ⟨by have := freshId_ge3 b; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem b hr hbd hvb; omega
  have hu1_b : FreshIn u1 b := by
    refine ⟨by have := freshId_ge3 b; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem b hr hbd hvb; omega
  have hv1_b : FreshIn v1 b := by
    refine ⟨by have := freshId_ge3 b; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem b hr hbd hvb; omega
  have hc1_ne_u1 : c1 ≠ u1 := by dsimp only [c1, u1]; omega
  have hc1_ne_v1 : c1 ≠ v1 := by dsimp only [c1, v1]; omega
  have hu1_ne_v1 : u1 ≠ v1 := by dsimp only [u1, v1]; omega
  cases hstep0 with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    let reg := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
    have hgt : regLives reg > 1 := regLives_gt_one_merge bPre bMid bSuf pPre pSuf qPre qSuf u v hneq
    have hfl_eq : b.filter (fun r => decide (regLives r > 1)) =
        filterLiveRegs rPre ++ reg :: filterLiveRegs rSuf := by
      change filterLiveRegs b = _
      rw [← heq0]
      simp only [filterLiveRegs, List.filter_append, List.filter_cons, reg, decide_eq_true hgt, ↓reduceIte]
    obtain ⟨rPre2, rSuf2, hb_eq, hpre_eq, hsuf_eq⟩ := filter_split_gen _ hfl_eq
    have hstep_b := RawStep.merge rPre2 rSuf2 bPre bMid bSuf pPre pSuf qPre qSuf u v c1 u1 v1
      hu0 hv0 hneq (hb_eq ▸ hc1_b) (hb_eq ▸ hu1_b) (hb_eq ▸ hv1_b) hc1_ne_u1 hc1_ne_v1 hu1_ne_v1
    obtain ⟨σ, hσc, hσu, hσv, hσfix⟩ := exists_vertPerm_three c1 u1 v1 c uNew vNew
      hc1_a.1 hu1_a.1 hv1_a.1 hc.1 huNew.1 hvNew.1 hc1_ne_u1 hc1_ne_v1 hu1_ne_v1 hcu hcv huv
      (pairedVerts (rPre ++ reg :: rSuf)) hc1_a.2 hu1_a.2 hv1_a.2 hc.2 huNew.2 hvNew.2
    have hσ_fix_a0 : ∀ r ∈ (rPre ++ reg :: rSuf), ∀ bd ∈ r, ∀ x ∈ bd, σ.toFun x = x := by
      intro r hr bd hbd x hx
      by_cases hx3 : x ≥ 3
      · exact hσfix x (mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hx3⟩)
      · exact σ.fix_lt3 x (Nat.lt_of_not_ge hx3)
    have hσ_rPre : renamePos σ.toFun rPre = rPre := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_fix_a0 r (by simp [hr]) bd hbd x hx),
        renamePos_id]
    have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_fix_a0 r (by simp [hr]) bd hbd x hx),
        renamePos_id]
    have hσ_u : σ.toFun u = u := hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pSuf) (by simp [reg]) u (by simp)
    have hσ_v : σ.toFun v = v := hσ_fix_a0 reg (by simp) (qPre ++ [v] ++ qSuf) (by simp [reg]) v (by simp)
    have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_qPre : qPre.map σ.toFun = qPre := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (qPre ++ [v] ++ qSuf) (by simp [reg]) x (by simp [hx])
    have hσ_qSuf : qSuf.map σ.toFun = qSuf := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (qPre ++ [v] ++ qSuf) (by simp [reg]) x (by simp [hx])
    have hσ_bPre : renameRegion σ.toFun bPre = bPre := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx =>
        hσ_fix_a0 reg (by simp) bd (by simp [reg, hbd]) x hx
    have hσ_bMid : renameRegion σ.toFun bMid = bMid := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx =>
        hσ_fix_a0 reg (by simp) bd (by simp [reg, hbd]) x hx
    have hσ_bSuf : renameRegion σ.toFun bSuf = bSuf := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx =>
        hσ_fix_a0 reg (by simp) bd (by simp [reg, hbd]) x hx
    refine ⟨_, σ, hb_eq ▸ hstep_b, ?_⟩
    rw [← filterLiveRegs_rename, renamePos_removeDead]
    have hwmP := walkMerge_rename σ u pPre pSuf u1
    have hwmQ := walkMerge_rename σ v qPre qSuf v1
    rw [hσ_u, hσ_pPre, hσ_pSuf, hσu] at hwmP
    rw [hσ_v, hσ_qPre, hσ_qSuf, hσv] at hwmQ
    have hdead : ((walkMerge u pPre pSuf u1).2 ++ (walkMerge v qPre qSuf v1).2).map σ.toFun =
        (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2 := by
      simp only [List.map_append]
      have h1 : (walkMerge u pPre pSuf u1).2.map σ.toFun = (walkMerge u pPre pSuf uNew).2 := by
        simpa using (congrArg Prod.snd hwmP).symm
      have h2 : (walkMerge v qPre qSuf v1).2.map σ.toFun = (walkMerge v qPre qSuf vNew).2 := by
        simpa using (congrArg Prod.snd hwmQ).symm
      rw [h1, h2]
    rw [hdead]
    apply filterLiveRegs_removeDead_eq
    rw [filterLiveRegs_rename]
    have hfl_rPre : renamePos σ.toFun (filterLiveRegs rPre) = filterLiveRegs rPre := by
      rw [← filterLiveRegs_rename, hσ_rPre]
    have hfl_rSuf : renamePos σ.toFun (filterLiveRegs rSuf) = filterLiveRegs rSuf := by
      rw [← filterLiveRegs_rename, hσ_rSuf]
    have hm_eq : renameRegion σ.toFun (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf u1).1 ++ [c1] ++ (walkMerge v qPre qSuf v1).1 ++ [c1]]) =
        bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]] := by
      simp only [renameRegion, List.map_append, List.map_cons, List.map_nil]
      have h1 : bPre.map (renameBoundary σ.toFun) = bPre := hσ_bPre
      have h2 : bMid.map (renameBoundary σ.toFun) = bMid := hσ_bMid
      have h3 : bSuf.map (renameBoundary σ.toFun) = bSuf := hσ_bSuf
      rw [h1, h2, h3]
      congr 1; congr 1
      simp only [renameBoundary, List.map_append, List.map_cons, List.map_nil, hσc]
      have hp1 : (walkMerge u pPre pSuf u1).1.map σ.toFun = (walkMerge u pPre pSuf uNew).1 := by
        simpa using (congrArg Prod.fst hwmP).symm
      have hq1 : (walkMerge v qPre qSuf v1).1.map σ.toFun = (walkMerge v qPre qSuf vNew).1 := by
        simpa using (congrArg Prod.fst hwmQ).symm
      rw [hp1, hq1]
    have hrl : regLives (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf u1).1 ++ [c1] ++ (walkMerge v qPre qSuf v1).1 ++ [c1]]) =
        regLives (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) := by
      rw [← hm_eq, regLives_renameRegion]
    have hpre_eq' : filterLiveRegs rPre2 = filterLiveRegs rPre := hpre_eq
    have hsuf_eq' : filterLiveRegs rSuf2 = filterLiveRegs rSuf := hsuf_eq
    change filterLiveRegs (rPre ++ (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) :: rSuf) =
      renamePos σ.toFun (filterLiveRegs (rPre2 ++ (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf u1).1 ++ [c1] ++ (walkMerge v qPre qSuf v1).1 ++ [c1]]) :: rSuf2))
    simp only [filterLiveRegs, List.filter_append, List.filter_cons] at hpre_eq' hsuf_eq' ⊢
    rw [hpre_eq', hsuf_eq', hrl]
    by_cases hcond : regLives (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) > 1
    · simp only [decide_eq_true hcond, ↓reduceIte]
      rw [renamePos_append, renamePos_cons, hm_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte]
      rw [renamePos_append]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    let reg := bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf
    have hgt : regLives reg > 1 := regLives_gt_one_selfLoop bPre bSuf pPre pSuf u hu
    have hfl_eq : b.filter (fun r => decide (regLives r > 1)) =
        filterLiveRegs rPre ++ reg :: filterLiveRegs rSuf := by
      change filterLiveRegs b = _
      rw [← heq0]
      simp only [filterLiveRegs, List.filter_append, List.filter_cons, reg, decide_eq_true hgt, ↓reduceIte]
    obtain ⟨rPre2, rSuf2, hb_eq, hpre_eq, hsuf_eq⟩ := filter_split_gen _ hfl_eq
    have hstep_b := RawStep.selfLoop rPre2 rSuf2 bPre bSuf o1 o2 pPre pSuf u c1 u1
      hu hu0 hbip (hb_eq ▸ hc1_b) (hb_eq ▸ hu1_b) hc1_ne_u1
    obtain ⟨σ, hσc, hσu, hσfix⟩ := exists_vertPerm_two c1 u1 c uNew
      hc1_a.1 hu1_a.1 hc.1 huNew.1 hc1_ne_u1 hcu
      (pairedVerts (rPre ++ reg :: rSuf)) hc1_a.2 hu1_a.2 hc.2 huNew.2
    have hσ_fix_a0 : ∀ r ∈ (rPre ++ reg :: rSuf), ∀ bd ∈ r, ∀ x ∈ bd, σ.toFun x = x := by
      intro r hr bd hbd x hx
      by_cases hx3 : x ≥ 3
      · exact hσfix x (mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hx3⟩)
      · exact σ.fix_lt3 x (Nat.lt_of_not_ge hx3)
    have hσ_rPre : renamePos σ.toFun rPre = rPre := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_fix_a0 r (by simp [hr]) bd hbd x hx),
        renamePos_id]
    have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_fix_a0 r (by simp [hr]) bd hbd x hx),
        renamePos_id]
    have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_o1 : renameRegion σ.toFun o1 = o1 := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h1]) x hx
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h2]) x hx
    have hσ_o2 : renameRegion σ.toFun o2 = o2 := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h1]) x hx
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h2]) x hx
    refine ⟨_, σ, hb_eq ▸ hstep_b, ?_⟩
    have hfl_rPre : renamePos σ.toFun (filterLiveRegs rPre) = filterLiveRegs rPre := by
      rw [← filterLiveRegs_rename, hσ_rPre]
    have hfl_rSuf : renamePos σ.toFun (filterLiveRegs rSuf) = filterLiveRegs rSuf := by
      rw [← filterLiveRegs_rename, hσ_rSuf]
    have hb1_eq : renameRegion σ.toFun ((if u = 0 then [u1, c1] else pSuf ++ pPre ++ [c1]) :: o1) =
        (if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]) :: o1 := by
      simp only [renameRegion, List.map_cons]
      rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1]
      congr 1
      by_cases h0 : u = 0
      · simp [h0, renameBoundary, hσu, hσc]
      · simp [h0, renameBoundary, hσ_pSuf, hσ_pPre, hσc]
    have hb2_eq : renameRegion σ.toFun ((if u = 0 then [u1, c1] else [c1]) :: o2) =
        (if u = 0 then [uNew, c] else [c]) :: o2 := by
      simp only [renameRegion, List.map_cons]
      rw [show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
      congr 1
      by_cases h0 : u = 0
      · simp [h0, renameBoundary, hσu, hσc]
      · simp [h0, renameBoundary, hσc]
    have hrl1 : regLives ((if u = 0 then [u1, c1] else pSuf ++ pPre ++ [c1]) :: o1) =
        regLives ((if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]) :: o1) := by
      rw [← hb1_eq, regLives_renameRegion]
    have hrl2 : regLives ((if u = 0 then [u1, c1] else [c1]) :: o2) =
        regLives ((if u = 0 then [uNew, c] else [c]) :: o2) := by
      rw [← hb2_eq, regLives_renameRegion]
    have hpre_eq' : filterLiveRegs rPre2 = filterLiveRegs rPre := hpre_eq
    have hsuf_eq' : filterLiveRegs rSuf2 = filterLiveRegs rSuf := hsuf_eq
    simp only [filterLiveRegs, List.filter_append, List.filter_cons] at hpre_eq' hsuf_eq' ⊢
    rw [hpre_eq', hsuf_eq', hrl1, hrl2]
    by_cases hc1 : regLives ((if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]) :: o1) > 1 <;>
    by_cases hc2 : regLives ((if u = 0 then [uNew, c] else [c]) :: o2) > 1
    · simp only [decide_eq_true hc1, decide_eq_true hc2, ↓reduceIte]
      rw [renamePos_append, renamePos_cons, renamePos_cons, hb1_eq, hb2_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_true hc1, decide_eq_false hc2, ↓reduceIte, Bool.false_eq_true]
      rw [renamePos_append, renamePos_cons, hb1_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_false hc1, decide_eq_true hc2, ↓reduceIte, Bool.false_eq_true]
      rw [renamePos_append, renamePos_cons, hb2_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_false hc1, decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      rw [renamePos_append]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    let reg := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
    have hgt : regLives reg > 1 := regLives_gt_one_sameSplit bPre bSuf pPre pMid pSuf u v hneq
    have hfl_eq : b.filter (fun r => decide (regLives r > 1)) =
        filterLiveRegs rPre ++ reg :: filterLiveRegs rSuf := by
      change filterLiveRegs b = _
      rw [← heq0]
      simp only [filterLiveRegs, List.filter_append, List.filter_cons, reg, decide_eq_true hgt, ↓reduceIte]
    obtain ⟨rPre2, rSuf2, hb_eq, hpre_eq, hsuf_eq⟩ := filter_split_gen _ hfl_eq
    have hstep_b := RawStep.sameSplit rPre2 rSuf2 bPre bSuf o1 o2 pPre pMid pSuf u v c1 u1 v1
      hu0 hv0 hneq hbip (hb_eq ▸ hc1_b) (hb_eq ▸ hu1_b) (hb_eq ▸ hv1_b) hc1_ne_u1 hc1_ne_v1 hu1_ne_v1
    obtain ⟨σ, hσc, hσu, hσv, hσfix⟩ := exists_vertPerm_three c1 u1 v1 c uNew vNew
      hc1_a.1 hu1_a.1 hv1_a.1 hc.1 huNew.1 hvNew.1 hc1_ne_u1 hc1_ne_v1 hu1_ne_v1 hcu hcv huv
      (pairedVerts (rPre ++ reg :: rSuf)) hc1_a.2 hu1_a.2 hv1_a.2 hc.2 huNew.2 hvNew.2
    have hσ_fix_a0 : ∀ r ∈ (rPre ++ reg :: rSuf), ∀ bd ∈ r, ∀ x ∈ bd, σ.toFun x = x := by
      intro r hr bd hbd x hx
      by_cases hx3 : x ≥ 3
      · exact hσfix x (mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hx3⟩)
      · exact σ.fix_lt3 x (Nat.lt_of_not_ge hx3)
    have hσ_rPre : renamePos σ.toFun rPre = rPre := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_fix_a0 r (by simp [hr]) bd hbd x hx),
        renamePos_id]
    have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_fix_a0 r (by simp [hr]) bd hbd x hx),
        renamePos_id]
    have hσ_u : σ.toFun u = u := hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [reg]) u (by simp)
    have hσ_v : σ.toFun v = v := hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [reg]) v (by simp)
    have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_pMid : pMid.map σ.toFun = pMid := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx =>
      hσ_fix_a0 reg (by simp) (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [reg]) x (by simp [hx])
    have hσ_o1 : renameRegion σ.toFun o1 = o1 := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h1]) x hx
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h2]) x hx
    have hσ_o2 : renameRegion σ.toFun o2 = o2 := by
      unfold renameRegion renameBoundary
      exact list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h1]) x hx
        · exact hσ_fix_a0 reg (by simp) bd (by simp [reg, h2]) x hx
    refine ⟨_, σ, hb_eq ▸ hstep_b, ?_⟩
    rw [← filterLiveRegs_rename, renamePos_removeDead]
    have hskU := splitKeep_rename σ u u1
    have hskV := splitKeep_rename σ v v1
    rw [hσ_u, hσu] at hskU
    rw [hσ_v, hσv] at hskV
    have hdead : ((splitKeep u u1).2 ++ (splitKeep v v1).2).map σ.toFun =
        (splitKeep u uNew).2 ++ (splitKeep v vNew).2 := by
      simp only [List.map_append]
      have h1 : (splitKeep u u1).2.map σ.toFun = (splitKeep u uNew).2 := by
        simpa using (congrArg Prod.snd hskU).symm
      have h2 : (splitKeep v v1).2.map σ.toFun = (splitKeep v vNew).2 := by
        simpa using (congrArg Prod.snd hskV).symm
      rw [h1, h2]
    rw [hdead]
    apply filterLiveRegs_removeDead_eq
    rw [filterLiveRegs_rename]
    have hfl_rPre : renamePos σ.toFun (filterLiveRegs rPre) = filterLiveRegs rPre := by
      rw [← filterLiveRegs_rename, hσ_rPre]
    have hfl_rSuf : renamePos σ.toFun (filterLiveRegs rSuf) = filterLiveRegs rSuf := by
      rw [← filterLiveRegs_rename, hσ_rSuf]
    have hku1 : (splitKeep u u1).1.map σ.toFun = (splitKeep u uNew).1 := by
      simpa using (congrArg Prod.fst hskU).symm
    have hkv1 : (splitKeep v v1).1.map σ.toFun = (splitKeep v vNew).1 := by
      simpa using (congrArg Prod.fst hskV).symm
    have hb1_eq : renameRegion σ.toFun (((splitKeep v v1).1 ++ pSuf ++ pPre ++ (splitKeep u u1).1 ++ [c1]) :: o1) =
        ((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1 := by
      simp only [renameRegion, List.map_cons]
      rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1]
      congr 1
      simp only [renameBoundary, List.map_append, List.map_cons, List.map_nil, hσ_pSuf, hσ_pPre, hσc, hku1, hkv1]
    have hb2_eq : renameRegion σ.toFun (((splitKeep u u1).1 ++ pMid ++ (splitKeep v v1).1 ++ [c1]) :: o2) =
        ((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2 := by
      simp only [renameRegion, List.map_cons]
      rw [show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
      congr 1
      simp only [renameBoundary, List.map_append, List.map_cons, List.map_nil, hσ_pMid, hσc, hku1, hkv1]
    have hrl1 : regLives (((splitKeep v v1).1 ++ pSuf ++ pPre ++ (splitKeep u u1).1 ++ [c1]) :: o1) =
        regLives (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) := by
      rw [← hb1_eq, regLives_renameRegion]
    have hrl2 : regLives (((splitKeep u u1).1 ++ pMid ++ (splitKeep v v1).1 ++ [c1]) :: o2) =
        regLives (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) := by
      rw [← hb2_eq, regLives_renameRegion]
    have hpre_eq' : filterLiveRegs rPre2 = filterLiveRegs rPre := hpre_eq
    have hsuf_eq' : filterLiveRegs rSuf2 = filterLiveRegs rSuf := hsuf_eq
    change filterLiveRegs (rPre ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) ::
        (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) :: rSuf) =
      renamePos σ.toFun (filterLiveRegs (rPre2 ++ (((splitKeep v v1).1 ++ pSuf ++ pPre ++ (splitKeep u u1).1 ++ [c1]) :: o1) ::
        (((splitKeep u u1).1 ++ pMid ++ (splitKeep v v1).1 ++ [c1]) :: o2) :: rSuf2))
    simp only [filterLiveRegs, List.filter_append, List.filter_cons] at hpre_eq' hsuf_eq' ⊢
    rw [hpre_eq', hsuf_eq', hrl1, hrl2]
    by_cases hc1 : regLives (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) > 1 <;>
    by_cases hc2 : regLives (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) > 1
    · simp only [decide_eq_true hc1, decide_eq_true hc2, ↓reduceIte]
      rw [renamePos_append, renamePos_cons, renamePos_cons, hb1_eq, hb2_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_true hc1, decide_eq_false hc2, ↓reduceIte, Bool.false_eq_true]
      rw [renamePos_append, renamePos_cons, hb1_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_false hc1, decide_eq_true hc2, ↓reduceIte, Bool.false_eq_true]
      rw [renamePos_append, renamePos_cons, hb2_eq]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ _ :: renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl
    · simp only [decide_eq_false hc1, decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      rw [renamePos_append]
      change _ = renamePos σ.toFun (filterLiveRegs rPre) ++ renamePos σ.toFun (filterLiveRegs rSuf)
      rw [hfl_rPre, hfl_rSuf]; rfl

private theorem RawStep_filterLive_sim {a b a' : Pos} {π : VertPerm}
    (heq : filterLiveRegs a = renamePos π.toFun (filterLiveRegs b)) (hstep : RawStep a a') :
    ∃ (b' : Pos) (π' : VertPerm), RawStep b b' ∧
      filterLiveRegs a' = renamePos π'.toFun (filterLiveRegs b') := by
  have hstep0 : RawStep (renamePos π.invFun a) (renamePos π.invFun a') :=
    RawStep_rename (vpSymm π) hstep
  have heq0 : filterLiveRegs (renamePos π.invFun a) = filterLiveRegs b := by
    have h1 := filterLiveRegs_rename (vpSymm π) a
    simp only [vpSymm] at h1
    rw [h1, heq, renamePos_inv]
  obtain ⟨b', σ, hb', hfl⟩ := RawStep_filterLive_sim_id heq0 hstep0
  refine ⟨b', vpComp π σ, hb', ?_⟩
  have ha'_eq : a' = renamePos π.toFun (renamePos π.invFun a') := by
    rw [← renamePos_comp]
    have hid : (fun x => π.toFun (π.invFun x)) = id := funext π.right_inv
    rw [hid, renamePos_id]
  calc filterLiveRegs a'
      = filterLiveRegs (renamePos π.toFun (renamePos π.invFun a')) := congrArg filterLiveRegs ha'_eq
    _ = renamePos π.toFun (filterLiveRegs (renamePos π.invFun a')) := filterLiveRegs_rename π _
    _ = renamePos π.toFun (renamePos σ.toFun (filterLiveRegs b')) := congrArg (renamePos π.toFun) hfl
    _ = renamePos (vpComp π σ).toFun (filterLiveRegs b') := (renamePos_comp π.toFun σ.toFun _).symm

private theorem filterLiveRegs_bisim (p : Pos) : PosBisim p (filterLiveRegs p) := by
  let R : Pos → Pos → Prop := fun a b =>
    ∃ π : VertPerm, filterLiveRegs a = renamePos π.toFun (filterLiveRegs b)
  refine ⟨R, ⟨?_, ?_⟩, vpId, by simp [filterLiveRegs_idemp, vpId, renamePos_id]⟩
  · rintro a b a' ⟨π, hab⟩ hstep
    obtain ⟨b', π', hb', heq'⟩ := RawStep_filterLive_sim hab hstep
    exact ⟨b', hb', π', heq'⟩
  · rintro a b b' ⟨π, hab⟩ hstep
    have hab' : filterLiveRegs b = renamePos (vpSymm π).toFun (filterLiveRegs a) := by
      simp [vpSymm, hab, renamePos_inv]
    obtain ⟨a', π', ha', heq'⟩ := RawStep_filterLive_sim hab' hstep
    refine ⟨a', ha', vpSymm π', ?_⟩
    simp [vpSymm, heq', renamePos_inv]

private theorem dropDead_eq (p : Pos) : dropDead p = filterLiveRegs (stripEmptyBounds p) := by
  unfold dropDead filterLiveRegs stripEmptyBounds stripEmptyRegion
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons, ih]
    by_cases hgt : regLives (r.filter (fun b => !b.isEmpty)) > 1
    · have hne : (!(r.filter (fun b => !b.isEmpty)).isEmpty) = true := by
        cases hnb : r.filter (fun b => !b.isEmpty) with
        | nil => rw [hnb] at hgt; simp [regLives, regLives.goBs] at hgt
        | cons _ _ => rfl
      simp only [decide_eq_true hgt, hne, Bool.and_self, ↓reduceIte]
    · have hfalse : decide (regLives (r.filter (fun b => !b.isEmpty)) > 1) = false := decide_eq_false hgt
      simp only [hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem dropDead_bisim (p : Pos) : PosBisim p (dropDead p) := by
  rw [dropDead_eq]
  exact (stripEmptyBounds_bisim p).trans (filterLiveRegs_bisim (stripEmptyBounds p))

/-! #### 3.3 `simplifyStarRegs_bisim` -/

private def isStarSimple (r : Region) : Bool :=
  regLives r == 2 && r.all (fun b => b.all (fun v => v < 3))

private theorem posBisim_of_isStarLand {s₁ s₂ : Pos}
    (h1 : IsStarLand s₁) (h2 : IsStarLand s₂) : PosBisim s₁ s₂ := by
  let R : Pos → Pos → Prop := fun a b =>
    (a = s₁ ∧ b = s₂) ∨ ((∀ x, ¬ RawStep a x) ∧ (∀ y, ¬ RawStep b y))
  refine ⟨R, ⟨?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
  · rintro a b a' (⟨rfl, rfl⟩ | ⟨ha, _⟩) hstep
    · obtain ⟨b', hb'⟩ := h2.1
      exact ⟨b', hb', Or.inr ⟨h1.2 a' hstep, h2.2 b' hb'⟩⟩
    · exact absurd hstep (ha a')
  · rintro a b b' (⟨rfl, rfl⟩ | ⟨_, hb⟩) hstep
    · obtain ⟨a', ha'⟩ := h1.1
      exact ⟨a', ha', Or.inr ⟨h1.2 a' ha', h2.2 b' hstep⟩⟩
    · exact absurd hstep (hb b')

private theorem regLives_le_totalLives_of_mem {r : Region} {p : Pos} (hr : r ∈ p) :
    regLives r ≤ totalLives p := by
  rw [regLives_eq]
  unfold totalLives
  have h1 : localRegionLives r ≤ localPosLives p := by
    induction p with
    | nil => cases hr
    | cons a as ih =>
      simp only [localPosLives]
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · have := ih hr'; omega
  have h2 : (dedup (regionPairedVerts r)).length ≤ (dedup (pairedVerts p)).length := by
    apply dedup_length_le_of_subset
    intro x hx
    exact List.mem_flatMap.mpr ⟨r, hr, hx⟩
  omega

private theorem bip_all_right {α : Type} (xs : List α) : Bipartition xs [] xs := by
  induction xs with
  | nil => exact Bipartition.nil
  | cons _ _ ih => exact Bipartition.right ih

private theorem boundary_split_of_localLives_ge2 {b : Boundary}
    (hlt : ∀ v ∈ b, v < 3) (hge : localBoundaryLives b = 2) :
    (∃ pre suf, b = pre ++ [1] ++ suf) ∨ (∃ pre mid suf, b = pre ++ [2] ++ mid ++ [2] ++ suf) := by
  induction b with
  | nil => simp [localBoundaryLives] at hge
  | cons v vs ih =>
    have hv : v < 3 := hlt v List.mem_cons_self
    have hlt' : ∀ w ∈ vs, w < 3 := fun w hw => hlt w (List.mem_cons_of_mem v hw)
    simp only [localBoundaryLives, localVertexLives] at hge
    match v with
    | 0 => simp at hge; omega
    | 1 => exact Or.inl ⟨[], vs, rfl⟩
    | 2 =>
      simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte] at hge
      have hvs1 : localBoundaryLives vs = 1 := by omega
      have hex2 : ∃ mid suf, vs = mid ++ [2] ++ suf := by
        clear ih hlt hge
        induction vs with
        | nil => simp [localBoundaryLives] at hvs1
        | cons w ws _ =>
          have hw : w < 3 := hlt' w List.mem_cons_self
          simp only [localBoundaryLives, localVertexLives] at hvs1
          match w with
          | 0 => simp at hvs1; omega
          | 1 => simp at hvs1; omega
          | 2 => exact ⟨[], ws, rfl⟩
          | _ + 3 => exact absurd hw (Nat.not_lt.mpr (Nat.le_add_left 3 _))
      obtain ⟨mid, suf, rfl⟩ := hex2
      exact Or.inr ⟨[], mid, suf, rfl⟩
    | _ + 3 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 3 _))

private theorem boundary_has_two_of_localLives_eq1 {b : Boundary}
    (hlt : ∀ v ∈ b, v < 3) (h1 : localBoundaryLives b = 1) :
    ∃ pre suf, b = pre ++ [2] ++ suf := by
  induction b with
  | nil => simp [localBoundaryLives] at h1
  | cons v vs _ =>
    have hv : v < 3 := hlt v List.mem_cons_self
    simp only [localBoundaryLives, localVertexLives] at h1
    match v with
    | 0 => simp at h1; omega
    | 1 => simp at h1; omega
    | 2 => exact ⟨[], vs, rfl⟩
    | _ + 3 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 3 _))

private theorem regionPairedVerts_eq_nil_of_lt3 {r : Region} (hlt : ∀ b ∈ r, ∀ v ∈ b, v < 3) :
    regionPairedVerts r = [] := by
  unfold regionPairedVerts
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons]
    have hb : boundaryPairedVerts b = [] := by
      unfold boundaryPairedVerts
      have hltb : ∀ v ∈ b, v < 3 := fun v hv => hlt b List.mem_cons_self v hv
      clear ih hlt
      induction b with
      | nil => rfl
      | cons v vs ihb =>
        simp only [List.filter_cons]
        have hv : v < 3 := hltb v List.mem_cons_self
        have hfalse : decide (v ≥ 3) = false := decide_eq_false (Nat.not_le_of_lt hv)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ihb fun w hw => hltb w (List.mem_cons_of_mem v hw)
    rw [hb, List.nil_append]
    exact ih fun b' hb' => hlt b' (List.mem_cons_of_mem b hb')

private theorem region_has_move_of_localLives_eq2 {r : Region}
    (hlt : ∀ b ∈ r, ∀ v ∈ b, v < 3) (h2 : localRegionLives r = 2) :
    ∃ q, RawStep [r] q := by
  have hpv : pairedVerts [r] = [] := by
    simp only [pairedVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact regionPairedVerts_eq_nil_of_lt3 hlt
  have hfresh : ∀ w, w ≥ 3 → FreshIn w [r] := fun w hw => ⟨hw, by rw [hpv]; simp⟩
  have hcases : (∃ bPre b bSuf, r = bPre ++ b :: bSuf ∧ localBoundaryLives b = 2) ∨
      (∃ bPre b1 bMid b2 bSuf, r = bPre ++ b1 :: bMid ++ b2 :: bSuf ∧
        localBoundaryLives b1 = 1 ∧ localBoundaryLives b2 = 1) := by
    clear hpv hfresh
    induction r with
    | nil => simp [localRegionLives] at h2
    | cons b bs ih =>
      simp only [localRegionLives] at h2
      by_cases hb0 : localBoundaryLives b = 0
      · have hih := ih (fun b' hb' => hlt b' (List.mem_cons_of_mem b hb')) (by omega)
        rcases hih with ⟨bPre, b0, bSuf, rfl, h0⟩ | ⟨bPre, b1, bMid, b2, bSuf, rfl, h1, h2'⟩
        · exact Or.inl ⟨b :: bPre, b0, bSuf, rfl, h0⟩
        · exact Or.inr ⟨b :: bPre, b1, bMid, b2, bSuf, rfl, h1, h2'⟩
      · by_cases hb2 : localBoundaryLives b = 2
        · exact Or.inl ⟨[], b, bs, rfl, hb2⟩
        · have hb1 : localBoundaryLives b = 1 := by omega
          have hbs1 : localRegionLives bs = 1 := by omega
          have hex1 : ∃ bMid b2 bSuf, bs = bMid ++ b2 :: bSuf ∧ localBoundaryLives b2 = 1 := by
            clear ih h2 hb0 hb2 hb1 hlt
            induction bs with
            | nil => simp [localRegionLives] at hbs1
            | cons c cs ihc =>
              simp only [localRegionLives] at hbs1
              by_cases hc0 : localBoundaryLives c = 0
              · obtain ⟨bMid, b2, bSuf, rfl, hb2⟩ := ihc (by omega)
                exact ⟨c :: bMid, b2, bSuf, rfl, hb2⟩
              · exact ⟨[], c, cs, rfl, by omega⟩
          obtain ⟨bMid, b2, bSuf, rfl, hb2'⟩ := hex1
          exact Or.inr ⟨[], b, bMid, b2, bSuf, rfl, hb1, hb2'⟩
  rcases hcases with ⟨bPre, b, bSuf, rfl, hb2⟩ | ⟨bPre, b1, bMid, b2, bSuf, rfl, hb1, hb2⟩
  · rcases boundary_split_of_localLives_ge2 (hlt b (by simp)) hb2 with
        ⟨pPre, pSuf, rfl⟩ | ⟨pPre, pMid, pSuf, rfl⟩
    · exact ⟨_, RawStep.selfLoop [] [] bPre bSuf [] (bPre ++ bSuf) pPre pSuf 1 3 4
        (Or.inr rfl) (fun h => by cases h) (bip_all_right _)
        (hfresh 3 (by decide)) (hfresh 4 (by decide)) (by decide)⟩
    · exact ⟨_, RawStep.sameSplit [] [] bPre bSuf [] (bPre ++ bSuf) pPre pMid pSuf 2 2 3 4 5
        (by decide) (by decide) (by decide) (bip_all_right _)
        (hfresh 3 (by decide)) (hfresh 4 (by decide)) (hfresh 5 (by decide))
        (by decide) (by decide) (by decide)⟩
  · obtain ⟨pPre, pSuf, rfl⟩ := boundary_has_two_of_localLives_eq1 (hlt b1 (by simp)) hb1
    obtain ⟨qPre, qSuf, rfl⟩ := boundary_has_two_of_localLives_eq1 (hlt b2 (by simp)) hb2
    exact ⟨_, RawStep.merge [] [] bPre bMid bSuf pPre pSuf qPre qSuf 2 2 3 4 5
      (fun h => by cases h) (fun h => by cases h) (by decide)
      (hfresh 3 (by decide)) (hfresh 4 (by decide)) (hfresh 5 (by decide))
      (by decide) (by decide) (by decide)⟩

private theorem isStarLand_of_isStarSimple {r : Region} (h : isStarSimple r = true) :
    IsStarLand [r] := by
  unfold isStarSimple at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlives, hlt⟩ := h
  have hpv : regionPairedVerts r = [] := regionPairedVerts_eq_nil_of_lt3 hlt
  have hloc2 : localRegionLives r = 2 := by
    rw [regLives_eq, hpv] at hlives
    simpa [dedup] using hlives
  refine ⟨region_has_move_of_localLives_eq2 hlt hloc2, fun q hstep => ?_⟩
  apply no_rawStep_of_all_regLives_le_one
  intro reg hreg
  have hltq := RawStep_lives_lt hstep
  have hreg_le := regLives_le_totalLives_of_mem hreg
  have htot : totalLives [r] = 2 := by rw [← regLives_eq_totalLives, hlives]
  omega

private theorem isStarSimple_canonStar : isStarSimple [[2, 2]] = true := by decide

private theorem isStarLand_canonStar : IsStarLand [[[2, 2]]] :=
  isStarLand_of_isStarSimple isStarSimple_canonStar

private theorem pairedVerts_eq_nil_of_isStarSimple {r : Region} (h : isStarSimple r = true) :
    pairedVerts [r] = [] := by
  unfold isStarSimple at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  simp only [pairedVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact regionPairedVerts_eq_nil_of_lt3 h.2

private theorem disjointPaired_of_pairedVerts_nil {p q : Pos} (h : pairedVerts p = []) :
    DisjointPaired p q := by
  intro v hv; rw [h] at hv; cases hv

private theorem perm_filter_append_not {α : Type} (P : α → Bool) (l : List α) :
    l.Perm (l.filter P ++ l.filter (fun x => !P x)) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a as ih =>
    simp only [List.filter_cons]
    cases h : P a with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons a ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm

private theorem posBisim_replace_stars (stars rest : Pos)
    (hstars : ∀ r ∈ stars, isStarSimple r = true) :
    PosBisim (stars ++ rest) (List.replicate stars.length [[2, 2]] ++ rest) := by
  induction stars with
  | nil => exact PosBisim.refl rest
  | cons r rs ih =>
    have hr : isStarSimple r = true := hstars r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, isStarSimple r' = true := fun r' hr' => hstars r' (List.mem_cons_of_mem r hr')
    have hbis_r : PosBisim [r] [[[2, 2]]] :=
      posBisim_of_isStarLand (isStarLand_of_isStarSimple hr) isStarLand_canonStar
    have hd1 : DisjointPaired [r] (rs ++ rest) :=
      disjointPaired_of_pairedVerts_nil (pairedVerts_eq_nil_of_isStarSimple hr)
    have hd2 : DisjointPaired [[[2, 2]]] (List.replicate rs.length [[2, 2]] ++ rest) :=
      disjointPaired_of_pairedVerts_nil (by decide)
    have hres := PosBisim.append_disjoint hd1 hd2 hbis_r (ih hrs)
    simpa [List.replicate_succ] using hres

theorem simplifyStarRegs_bisim (p : Pos) : PosBisim p (simplifyStarRegs p) := by
  let stars := p.filter isStarSimple
  let rest := p.filter (fun r => !isStarSimple r)
  have hp1 : p.Perm (stars ++ rest) := perm_filter_append_not isStarSimple p
  have hp2 : (simplifyStarRegs p).Perm (List.replicate stars.length [[2, 2]] ++ rest) := by
    have hmap : (simplifyStarRegs p).Perm ((stars ++ rest).map (fun r => if isStarSimple r then [[2, 2]] else r)) :=
      hp1.map _
    have hstars_map : stars.map (fun r => if isStarSimple r then [[2, 2]] else r) =
        List.replicate stars.length [[2, 2]] := by
      suffices ∀ (xs : Pos), (∀ r ∈ xs, isStarSimple r = true) →
          xs.map (fun r => if isStarSimple r then [[2, 2]] else r) = List.replicate xs.length [[2, 2]] from
        this stars (fun r hr => (List.mem_filter.mp hr).2)
      intro xs hall
      induction xs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, hall r List.mem_cons_self, ↓reduceIte, List.length_cons,
          List.replicate_succ]
        exact congrArg ([[2, 2]] :: ·) (ih fun r' hr' => hall r' (List.mem_cons_of_mem r hr'))
    have hrest_map : rest.map (fun r => if isStarSimple r then [[2, 2]] else r) = rest := by
      apply list_map_eq_self
      intro r hr
      have hf := (List.mem_filter.mp hr).2
      cases h : isStarSimple r
      · rfl
      · rw [h] at hf; cases hf
    rw [List.map_append, hstars_map, hrest_map] at hmap
    exact hmap
  have hmid : PosBisim (stars ++ rest) (List.replicate stars.length [[2, 2]] ++ rest) :=
    posBisim_replace_stars stars rest (fun r hr => (List.mem_filter.mp hr).2)
  exact ((posBisim_perm_regions hp1).trans hmid).trans (posBisim_perm_regions hp2.symm)

/-! #### 3.4 `demoteSingletons_bisim` -/

private def occReg (r : Region) (v : Nat) : Nat :=
  (r.map (fun b => b.count v)).sum

private def occPos (p : Pos) (v : Nat) : Nat :=
  (p.map (fun r => occReg r v)).sum

private theorem occReg_cons (b : Boundary) (bs : Region) (v : Nat) :
    occReg (b :: bs) v = b.count v + occReg bs v := rfl

private theorem occPos_cons (r : Region) (rs : Pos) (v : Nat) :
    occPos (r :: rs) v = occReg r v + occPos rs v := rfl

private theorem foldl_count_bound (b : Boundary) (v acc : Nat) :
    b.foldl (fun a x => if x == v then a + 1 else a) acc = acc + b.count v := by
  induction b generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.count_cons]
    by_cases h : x = v
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, ih]; omega
    · have h1 : (x == v) = false := beq_false_of_ne h
      simp only [h1, Bool.false_eq_true, ↓reduceIte, ih]; omega

private theorem foldl_count_reg (r : Region) (v acc : Nat) :
    r.foldl (fun acc2 b => b.foldl (fun acc3 x => if x == v then acc3 + 1 else acc3) acc2) acc =
      acc + occReg r v := by
  induction r generalizing acc with
  | nil => simp [occReg]
  | cons b bs ih =>
    simp only [List.foldl_cons, occReg_cons]
    rw [foldl_count_bound, ih]
    omega

private theorem countOcc_eq_occPos (p : Pos) (v : Nat) : countOcc p v = occPos p v := by
  unfold countOcc
  suffices ∀ (acc : Nat),
      p.foldl (fun acc r => r.foldl (fun acc2 b => b.foldl (fun acc3 x => if x == v then acc3 + 1 else acc3) acc2) acc) acc =
        acc + occPos p v by
    simpa using this 0
  induction p with
  | nil => intro acc; simp [occPos]
  | cons r rs ih =>
    intro acc
    simp only [List.foldl_cons, occPos_cons]
    rw [foldl_count_reg, ih]
    omega

private theorem occReg_append (r1 r2 : Region) (v : Nat) :
    occReg (r1 ++ r2) v = occReg r1 v + occReg r2 v := by
  simp [occReg, List.map_append]

private theorem occPos_append (p1 p2 : Pos) (v : Nat) :
    occPos (p1 ++ p2) v = occPos p1 v + occPos p2 v := by
  simp [occPos, List.map_append]

private theorem occReg_bipartition {xs l r : Region} (h : Bipartition xs l r) (v : Nat) :
    occReg l v + occReg r v = occReg xs v := by
  induction h with
  | nil => simp [occReg]
  | left _ ih => simp [occReg] at ih ⊢; omega
  | right _ ih => simp [occReg] at ih ⊢; omega

private theorem occPos_removeDead_le (dead : List Nat) (p : Pos) (v : Nat) :
    occPos (removeDead dead p) v ≤ occPos p v := by
  have hb : ∀ b : Boundary, (removeDeadBoundary dead b).count v ≤ b.count v := by
    intro b
    unfold removeDeadBoundary
    induction b with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.filter_cons, List.count_cons]
      cases (!dead.contains x)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.count_cons]; omega
  have hr : ∀ r : Region, occReg (removeDeadRegion dead r) v ≤ occReg r v := by
    intro r
    induction r with
    | nil => exact Nat.le_refl 0
    | cons b bs ih =>
      simp only [removeDeadRegion, occReg_cons, List.map_cons]
      exact Nat.add_le_add (hb b) ih
  induction p with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    simp only [removeDead, occPos_cons, List.map_cons]
    exact Nat.add_le_add (hr r) ih

private theorem occPos_pos_of_mem {p : Pos} {r : Region} {b : Boundary} {v : Nat}
    (hr : r ∈ p) (hb : b ∈ r) (hv : v ∈ b) : 0 < occPos p v := by
  have h1 : 0 < b.count v := List.count_pos_iff.mpr hv
  have h2 : b.count v ≤ occReg r v := by
    clear hr
    induction r with
    | nil => cases hb
    | cons a as ih =>
      simp only [occReg_cons]
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact Nat.le_trans (ih hb') (Nat.le_add_left _ _)
  have h3 : occReg r v ≤ occPos p v := by
    clear hb hv h1 h2
    induction p with
    | nil => cases hr
    | cons a as ih =>
      simp only [occPos_cons]
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · exact Nat.le_trans (ih hr') (Nat.le_add_left _ _)
  omega

private theorem not_mem_of_count_zero {b : Boundary} {v : Nat} (h : b.count v = 0) : v ∉ b := by
  intro hm
  have hpos : 0 < b.count v := List.count_pos_iff.mpr hm
  omega

private theorem removeDeadBoundary_eq_self_of_count_zero {b : Boundary} {dead : List Nat}
    (h : ∀ d ∈ dead, b.count d = 0) : removeDeadBoundary dead b = b := by
  unfold removeDeadBoundary
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hx : (!dead.contains x) = true := by
      cases hc : dead.contains x with
      | false => rfl
      | true =>
        have hmem := List.contains_iff_mem.mp hc
        have h0 := h x hmem
        simp at h0
    simp only [hx, ↓reduceIte]
    exact congrArg (x :: ·) (ih fun d hd => by
      have h0 := h d hd; simp [List.count_cons] at h0; omega)

private theorem removeDeadRegion_eq_self_of_occReg_zero {r : Region} {dead : List Nat}
    (h : ∀ d ∈ dead, occReg r d = 0) : removeDeadRegion dead r = r := by
  unfold removeDeadRegion
  apply list_map_eq_self
  intro b hb
  apply removeDeadBoundary_eq_self_of_count_zero
  intro d hd
  have h0 := h d hd
  have hle : b.count d ≤ occReg r d := by
    unfold occReg
    clear h h0
    induction r with
    | nil => cases hb
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · have := ih hb'; omega
  omega

private theorem removeDead_eq_self_of_occPos_zero {p : Pos} {dead : List Nat}
    (h : ∀ d ∈ dead, occPos p d = 0) : removeDead dead p = p := by
  unfold removeDead
  apply list_map_eq_self
  intro r hr
  apply removeDeadRegion_eq_self_of_occReg_zero
  intro d hd
  have h0 := h d hd
  have hle : occReg r d ≤ occPos p d := by
    unfold occPos
    clear h h0
    induction p with
    | nil => cases hr
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · have := ih hr'; omega
  omega

private def demoteFn (S : List Nat) (v : Nat) : Nat :=
  if S.contains v then 2 else v

private def demoteBy (S : List Nat) (p : Pos) : Pos :=
  renamePos (demoteFn S) p

private theorem demoteFn_lt3 {S : List Nat} (hS : ∀ v ∈ S, v ≥ 3) {v : Nat} (hv : v < 3) :
    demoteFn S v = v := by
  unfold demoteFn
  cases hc : S.contains v with
  | false => rfl
  | true =>
    have := hS v (List.contains_iff_mem.mp hc)
    omega

private theorem demoteFn_eq_const_iff {S : List Nat} (hS : ∀ v ∈ S, v ≥ 3) {k : Nat} (hk : k < 2) (v : Nat) :
    demoteFn S v = k ↔ v = k := by
  unfold demoteFn
  cases hc : S.contains v with
  | false => simp
  | true =>
    have hge := hS v (List.contains_iff_mem.mp hc)
    simp only [↓reduceIte]
    omega

private theorem demoteFn_ge3_iff {S : List Nat} (_hS : ∀ v ∈ S, v ≥ 3) (v : Nat) :
    demoteFn S v ≥ 3 ↔ v ≥ 3 ∧ v ∉ S := by
  unfold demoteFn
  cases hc : S.contains v with
  | false =>
    have hnot : v ∉ S := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; cases hc
    simp [hnot]
  | true =>
    have hmem : v ∈ S := List.contains_iff_mem.mp hc
    simp [hmem]

private theorem FreshIn_demoteBy {S : List Nat} (hS : ∀ v ∈ S, v ≥ 3) {w : Nat} {p : Pos}
    (hw : FreshIn w p) : FreshIn w (demoteBy S p) := by
  refine ⟨hw.1, fun hm => hw.2 ?_⟩
  rw [mem_pairedVerts_iff] at hm ⊢
  obtain ⟨r', hr', b', hb', hwb', hw3⟩ := hm
  unfold demoteBy renamePos renameRegion renameBoundary at hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
  obtain ⟨v, hvb, hfv⟩ := List.mem_map.mp hwb'
  have hge := (demoteFn_ge3_iff hS v).mp (hfv ▸ hw3)
  have hveq : demoteFn S v = v := by
    unfold demoteFn
    cases hc : S.contains v with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hge.2
  rw [hveq] at hfv; subst hfv
  exact ⟨r, hr, b, hb, hvb, hge.1⟩

private theorem demoteBy_removeDead {S : List Nat} {dead : List Nat} {p : Pos}
    (hdead : ∀ d ∈ dead, d ≥ 3)
    (hzero : ∀ d ∈ dead, d ∈ S → occPos p d = 0) :
    demoteBy S (removeDead dead p) =
      removeDead (dead.filter (fun d => !S.contains d)) (demoteBy S p) := by
  have hsplit : removeDead dead p = removeDead (dead.filter (fun d => !S.contains d)) p := by
    unfold removeDead removeDeadRegion removeDeadBoundary
    apply List.map_congr_left; intro r hr
    apply List.map_congr_left; intro b hb
    apply List.filter_congr; intro x hx
    have hcont : dead.contains x = (dead.filter (fun d => !S.contains d)).contains x := by
      cases hc : dead.contains x with
      | false =>
        cases hc2 : (dead.filter (fun d => !S.contains d)).contains x with
        | false => rfl
        | true =>
          have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc2)).1
          rw [List.contains_iff_mem.mpr hm] at hc; cases hc
      | true =>
        have hm := List.contains_iff_mem.mp hc
        cases hs : S.contains x with
        | false =>
          have hmem2 : x ∈ dead.filter (fun d => !S.contains d) :=
            List.mem_filter.mpr ⟨hm, by simp only [hs, Bool.not_false]⟩
          exact (List.contains_iff_mem.mpr hmem2).symm
        | true =>
          exfalso
          have h0 := hzero x hm (List.contains_iff_mem.mp hs)
          have hpos := occPos_pos_of_mem hr hb hx
          omega
    exact congrArg (!·) hcont
  rw [hsplit]
  let dead' := dead.filter (fun d => !S.contains d)
  unfold demoteBy renamePos renameRegion renameBoundary removeDead removeDeadRegion removeDeadBoundary
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro r _
  dsimp only [Function.comp_def]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro b hb
  clear hb
  dsimp only [Function.comp_def]
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    have hcont : dead'.contains (demoteFn S x) = dead'.contains x := by
      cases hs : S.contains x with
      | false =>
        simp only [demoteFn, hs, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [demoteFn, hs, ↓reduceIte]
        have h2 : dead'.contains 2 = false := by
          cases hc : dead'.contains 2 with
          | false => rfl
          | true =>
            have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
            have := hdead 2 hm; omega
        have hx : dead'.contains x = false := by
          cases hc : dead'.contains x with
          | false => rfl
          | true =>
            have hnf := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).2
            rw [hs] at hnf; cases hnf
        rw [h2, hx]
    rw [hcont]
    cases dead'.contains x
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, ih]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]

private theorem map_split_at {α β : Type} {f : α → β} {l : List α} {pre suf : List β} {x : β}
    (h : l.map f = pre ++ x :: suf) :
    ∃ pre' x' suf', l = pre' ++ x' :: suf' ∧ pre'.map f = pre ∧ f x' = x ∧ suf'.map f = suf := by
  induction l generalizing pre with
  | nil => cases pre <;> simp at h
  | cons a as ih =>
    simp only [List.map_cons] at h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨[], a, as, rfl, rfl, h.1, h.2⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨pre', x', suf', rfl, hpre, hx, hsuf⟩ := ih h.2
      exact ⟨a :: pre', x', suf', rfl, by simp [h.1, hpre], hx, hsuf⟩

private theorem walkMerge_demote {S : List Nat} (hS : ∀ v ∈ S, v ≥ 3)
    (u : Vertex) (pre suf : Boundary) (uNew : Vertex) (huNew : uNew ∉ S) :
    walkMerge (demoteFn S u) (pre.map (demoteFn S)) (suf.map (demoteFn S)) uNew =
      ((walkMerge u pre suf uNew).1.map (demoteFn S),
       (walkMerge u pre suf uNew).2.filter (fun d => !S.contains d)) := by
  unfold walkMerge
  have huNew_eq : demoteFn S uNew = uNew := by
    unfold demoteFn
    cases hc : S.contains uNew with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) huNew
  have hd0 : demoteFn S 0 = 0 := demoteFn_lt3 hS (by decide)
  have hd1 : demoteFn S 1 = 1 := demoteFn_lt3 hS (by decide)
  have hd2 : demoteFn S 2 = 2 := demoteFn_lt3 hS (by decide)
  by_cases h0 : u = 0
  · subst h0; simp [hd0, hd1]
  · by_cases h1 : u = 1
    · subst h1; simp [hd1, huNew_eq]
    · by_cases h2 : u = 2
      · subst h2; simp [hd2]
      · cases hc : S.contains u with
        | true =>
          have hfu : demoteFn S u = 2 := by simp only [demoteFn, hc, ↓reduceIte]
          simp only [h0, h1, h2, hfu, ↓reduceIte, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, List.map_append, List.filter_cons, hc, Bool.not_true,
            Bool.false_eq_true, List.filter_nil]
        | false =>
          have hfu : demoteFn S u = u := by simp only [demoteFn, hc, Bool.false_eq_true, ↓reduceIte]
          simp only [h0, h1, h2, hfu, ↓reduceIte, List.map_append, List.filter_cons, hc,
            Bool.not_false, List.filter_nil]

private theorem splitKeep_demote {S : List Nat} (hS : ∀ v ∈ S, v ≥ 3)
    (u uNew : Vertex) (huNew : uNew ∉ S) :
    splitKeep (demoteFn S u) uNew =
      ((splitKeep u uNew).1.map (demoteFn S),
       (splitKeep u uNew).2.filter (fun d => !S.contains d)) := by
  unfold splitKeep
  have huNew_eq : demoteFn S uNew = uNew := by
    unfold demoteFn
    cases hc : S.contains uNew with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) huNew
  have hd1 : demoteFn S 1 = 1 := demoteFn_lt3 hS (by decide)
  by_cases h1 : u = 1
  · subst h1; simp [hd1, huNew_eq]
  · by_cases h3 : u ≥ 3
    · cases hc : S.contains u with
      | true =>
        have hfu : demoteFn S u = 2 := by simp only [demoteFn, hc, ↓reduceIte]
        simp only [h1, h3, hfu, ↓reduceIte, show (2 : Nat) ≠ 1 by decide,
          show ¬ ((2 : Nat) ≥ 3) by decide, List.map_nil, List.filter_cons, hc, Bool.not_true,
          Bool.false_eq_true, List.filter_nil]
      | false =>
        have hfu : demoteFn S u = u := by simp only [demoteFn, hc, Bool.false_eq_true, ↓reduceIte]
        simp only [h1, h3, hfu, ↓reduceIte, List.map_nil, List.filter_cons, hc,
          Bool.not_false, List.filter_nil]
    · have hfu : demoteFn S u = u := demoteFn_lt3 hS (Nat.lt_of_not_ge h3)
      simp [h1, h3, hfu]

private theorem demoteBy_filter_unused {S : List Nat} {p : Pos} {P : Nat → Bool}
    (h : ∀ v ∈ S, P v = false → occPos p v = 0) :
    demoteBy (S.filter P) p = demoteBy S p := by
  apply renamePos_eq_of_eq_on
  intro r hr b hb v hv
  unfold demoteFn
  cases hc : S.contains v with
  | false =>
    have hnot : (S.filter P).contains v = false := by
      cases hc2 : (S.filter P).contains v with
      | false => rfl
      | true =>
        have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc2)).1
        rw [List.contains_iff_mem.mpr hm] at hc; cases hc
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hm := List.contains_iff_mem.mp hc
    cases hp : P v with
    | true =>
      have hm2 : (S.filter P).contains v = true :=
        List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hm, hp⟩)
      simp only [hm2, ↓reduceIte]
    | false =>
      exfalso
      have h0 := h v hm hp
      have hpos := occPos_pos_of_mem hr hb hv
      omega

private theorem occPos_zero_of_freshIn {p : Pos} {w : Nat} (hw : FreshIn w p) :
    occPos p w = 0 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < occPos p w := Nat.pos_of_ne_zero hne
    have hex : ∃ r ∈ p, ∃ b ∈ r, w ∈ b := by
      clear hw hne
      induction p with
      | nil => simp [occPos] at hpos
      | cons r rs ih =>
        simp only [occPos_cons] at hpos
        by_cases hr : 0 < occReg r w
        · have hexr : ∃ b ∈ r, w ∈ b := by
            clear ih hpos
            induction r with
            | nil => simp [occReg] at hr
            | cons b bs ihb =>
              simp only [occReg_cons] at hr
              by_cases hb : 0 < b.count w
              · exact ⟨b, List.mem_cons_self, List.count_pos_iff.mp hb⟩
              · obtain ⟨b', hb', hw'⟩ := ihb (by omega)
                exact ⟨b', List.mem_cons_of_mem b hb', hw'⟩
          obtain ⟨b, hb, hwb⟩ := hexr
          exact ⟨r, List.mem_cons_self, b, hb, hwb⟩
        · obtain ⟨r', hr', b, hb, hwb⟩ := ih (by omega)
          exact ⟨r', List.mem_cons_of_mem r hr', b, hb, hwb⟩
    obtain ⟨r, hr, b, hb, hwb⟩ := hex
    exact hw.2 (mem_pairedVerts_iff.mpr ⟨r, hr, b, hb, hwb, hw.1⟩)

private theorem Bipartition_lift_map {α β : Type} {f : α → β} {xs : List α} {l' r' : List β}
    (h : Bipartition (xs.map f) l' r') :
    ∃ l r, Bipartition xs l r ∧ l.map f = l' ∧ r.map f = r' := by
  induction xs generalizing l' r' with
  | nil =>
    simp only [List.map_nil] at h; cases h
    exact ⟨[], [], Bipartition.nil, rfl, rfl⟩
  | cons a as ih =>
    simp only [List.map_cons] at h
    cases h with
    | left hsub =>
      obtain ⟨l, r, hb, hl, hr⟩ := ih hsub
      exact ⟨a :: l, r, Bipartition.left hb, by simp [hl], hr⟩
    | right hsub =>
      obtain ⟨l, r, hb, hl, hr⟩ := ih hsub
      exact ⟨l, a :: r, Bipartition.right hb, hl, by simp [hr]⟩

private theorem renamePos_fix_of_pairedVerts {σ : VertPerm} {p : Pos}
    (hfix : ∀ x ∈ pairedVerts p, σ.toFun x = x) :
    ∀ r ∈ p, ∀ b ∈ r, ∀ v ∈ b, σ.toFun v = v := by
  intro r hr b hb v hv
  by_cases hv3 : v ≥ 3
  · exact hfix v (mem_pairedVerts_iff.mpr ⟨r, hr, b, hb, hv, hv3⟩)
  · exact σ.fix_lt3 v (Nat.lt_of_not_ge hv3)

private theorem demote_merge_eq
    (rPre rSuf : Pos) (bPre bMid bSuf : Region) (pPre pSuf qPre qSuf : Boundary)
    (u v c uNew vNew : Vertex) (S : List Nat)
    (hS : ∀ x ∈ S, x ≥ 3 ∧ occPos (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf) x ≤ 1)
    (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
    (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
    (hvNew : FreshIn vNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf)) :
    let S' := S.filter (fun x => x != c && x != uNew && x != vNew)
    let a' := removeDead ((walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2)
      (rPre ++ (bPre ++ bMid ++ bSuf ++
        [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) :: rSuf)
    let b' := removeDead ((walkMerge (demoteFn S u) (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) uNew).2 ++
        (walkMerge (demoteFn S v) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S)) vNew).2)
      (demoteBy S rPre ++ (renameRegion (demoteFn S) bPre ++ renameRegion (demoteFn S) bMid ++ renameRegion (demoteFn S) bSuf ++
        [(walkMerge (demoteFn S u) (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) uNew).1 ++ [c] ++
         (walkMerge (demoteFn S v) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S)) vNew).1 ++ [c]]) :: demoteBy S rSuf)
    (∀ x ∈ S', x ≥ 3 ∧ occPos a' x ≤ 1) ∧ demoteBy S' a' = b' := by
  intro S' a' b'
  have hS3 : ∀ x ∈ S, x ≥ 3 := fun x hx => (hS x hx).1
  have hS'3 : ∀ x ∈ S', x ≥ 3 := fun x hx => hS3 x (List.mem_filter.mp hx).1
  have hc_nS' : c ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
  have hu_nS' : uNew ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
  have hv_nS' : vNew ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
  have hS'eq : demoteBy S' (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf) =
      demoteBy S (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf) := by
    apply demoteBy_filter_unused
    intro x _ hfalse
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hfalse
    rcases hfalse with (rfl | rfl) | rfl
    · exact occPos_zero_of_freshIn hc
    · exact occPos_zero_of_freshIn huNew
    · exact occPos_zero_of_freshIn hvNew
  have hS'_eq_on : ∀ r ∈ (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf),
      ∀ bd ∈ r, ∀ x ∈ bd, demoteFn S' x = demoteFn S x := by
    intro r hr bd hbd x hx
    unfold demoteFn
    cases h1 : S.contains x with
    | false =>
      have h2 : S'.contains x = false := by
        cases hc2 : S'.contains x with
        | false => rfl
        | true =>
          have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc2)).1
          rw [List.contains_iff_mem.mpr hm] at h1; cases h1
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hm := List.contains_iff_mem.mp h1
      have hxc : x ≠ c := fun h => hc.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
      have hxu : x ≠ uNew := fun h => huNew.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
      have hxv : x ≠ vNew := fun h => hvNew.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
      have h2 : S'.contains x = true :=
        List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hm, by simp [hxc, hxu, hxv]⟩)
      simp only [h2, ↓reduceIte]
  constructor
  · intro x hx
    have hxS := (List.mem_filter.mp hx).1
    have ⟨hx3, hxocc⟩ := hS x hxS
    refine ⟨hx3, Nat.le_trans (occPos_removeDead_le _ _ x) ?_⟩
    have hxc : c ≠ x := fun h => hc_nS' (h.symm ▸ hx)
    have hxu : uNew ≠ x := fun h => hu_nS' (h.symm ▸ hx)
    have hxv : vNew ≠ x := fun h => hv_nS' (h.symm ▸ hx)
    have hwm_cnt : ∀ (w : Vertex) (pre suf : Boundary) (wNew : Vertex),
        wNew ≠ x → (walkMerge w pre suf wNew).1.count x ≤ (pre ++ [w] ++ suf).count x := by
      intro w pre suf wNew hxw
      unfold walkMerge
      have hx1 : (1 : Nat) ≠ x := by omega
      by_cases h0 : w = 0
      · simp [h0, List.count_cons, beq_false_of_ne hx1]
      · by_cases h1 : w = 1
        · simp [h1, List.count_cons, List.count_append, beq_false_of_ne hxw]; omega
        · by_cases h2 : w = 2
          · simp [h2, List.count_append, List.count_cons]; omega
          · simp [h0, h1, h2, List.count_append, List.count_cons]; omega
    have h1 := hwm_cnt u pPre pSuf uNew hxu
    have h2 := hwm_cnt v qPre qSuf vNew hxv
    simp only [occPos_append, occPos_cons, occReg_append, occReg_cons,
      List.count_append, List.count_cons, List.count_nil,
      beq_false_of_ne hxc, ↓reduceIte, Bool.false_eq_true] at h1 h2 hxocc ⊢
    have hnilR : occReg [] x = 0 := rfl
    rw [hnilR] at ⊢
    omega
  · have hwmP := walkMerge_demote hS'3 u pPre pSuf uNew hu_nS'
    have hwmQ := walkMerge_demote hS'3 v qPre qSuf vNew hv_nS'
    have hdead_ge3 : ∀ d ∈ (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2, d ≥ 3 := by
      intro d hd
      have hwm_d : ∀ (w : Vertex) (pre suf : Boundary) (wNew : Vertex), d ∈ (walkMerge w pre suf wNew).2 → d = w ∧ d ≥ 3 := by
        intro w pre suf wNew hdm
        unfold walkMerge at hdm
        by_cases h0 : w = 0
        · simp [h0] at hdm
        · by_cases h1 : w = 1
          · simp [h1] at hdm
          · by_cases h2 : w = 2
            · simp [h2] at hdm
            · simp [h0, h1, h2] at hdm; subst hdm
              exact ⟨rfl, match d with | 0 => absurd rfl h0 | 1 => absurd rfl h1 | 2 => absurd rfl h2 | _ + 3 => Nat.le_add_left 3 _⟩
      rcases List.mem_append.mp hd with h1 | h2
      · exact (hwm_d u pPre pSuf uNew h1).2
      · exact (hwm_d v qPre qSuf vNew h2).2
    have hzero : ∀ d ∈ (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2, d ∈ S' →
        occPos (rPre ++ (bPre ++ bMid ++ bSuf ++
          [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) :: rSuf) d = 0 := by
      intro d hd hdS'
      have hdS := (List.mem_filter.mp hdS').1
      have hdocc := (hS d hdS).2
      have hdc : c ≠ d := fun h => hc_nS' (h.symm ▸ hdS')
      have hdu : uNew ≠ d := fun h => hu_nS' (h.symm ▸ hdS')
      have hdv : vNew ≠ d := fun h => hv_nS' (h.symm ▸ hdS')
      have hwm_d : ∀ (w : Vertex) (pre suf : Boundary) (wNew : Vertex), d ∈ (walkMerge w pre suf wNew).2 → d = w := by
        intro w pre suf wNew hdm
        unfold walkMerge at hdm
        by_cases h0 : w = 0
        · simp [h0] at hdm
        · by_cases h1 : w = 1
          · simp [h1] at hdm
          · by_cases h2 : w = 2
            · simp [h2] at hdm
            · simp [h0, h1, h2] at hdm; exact hdm
      have hwm_cnt : ∀ (w : Vertex) (pre suf : Boundary) (wNew : Vertex),
          wNew ≠ d → (walkMerge w pre suf wNew).1.count d ≤ (pre ++ suf).count d := by
        intro w pre suf wNew hdw
        unfold walkMerge
        have hd1 : (1 : Nat) ≠ d := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) (hS'3 d hdS'))
        by_cases h0 : w = 0
        · simp [h0, List.count_cons, beq_false_of_ne hd1]
        · by_cases h1 : w = 1
          · simp [h1, List.count_cons, List.count_append, beq_false_of_ne hdw]; omega
          · by_cases h2 : w = 2
            · simp [h2, List.count_append]; omega
            · simp [h0, h1, h2, List.count_append]; omega
      have h1 := hwm_cnt u pPre pSuf uNew hdu
      have h2 := hwm_cnt v qPre qSuf vNew hdv
      simp only [occPos_append, occPos_cons, occReg_append, occReg_cons,
        List.count_append, List.count_cons, List.count_nil,
        beq_false_of_ne hdc, ↓reduceIte, Bool.false_eq_true] at h1 h2 hdocc ⊢
      have hnilR : occReg [] d = 0 := rfl
      rw [hnilR]
      rcases List.mem_append.mp hd with hd1 | hd2
      · have heq := hwm_d u pPre pSuf uNew hd1
        rw [← heq, beq_self_eq_true] at hdocc; simp only [↓reduceIte] at hdocc; omega
      · have heq := hwm_d v qPre qSuf vNew hd2
        rw [← heq, beq_self_eq_true] at hdocc; simp only [↓reduceIte] at hdocc; omega
    dsimp only [a', b']
    rw [demoteBy_removeDead hdead_ge3 hzero]
    have hfc : demoteFn S' c = c := by
      unfold demoteFn; cases hc' : S'.contains c with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hc_nS'
    let regM := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
    have hregM : regM ∈ rPre ++ regM :: rSuf := by simp
    have hu_eq : demoteFn S' u = demoteFn S u :=
      hS'_eq_on regM hregM (pPre ++ [u] ++ pSuf) (by simp [regM]) u (by simp)
    have hv_eq : demoteFn S' v = demoteFn S v :=
      hS'_eq_on regM hregM (qPre ++ [v] ++ qSuf) (by simp [regM]) v (by simp)
    have hpPre_eq : pPre.map (demoteFn S') = pPre.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regM hregM (pPre ++ [u] ++ pSuf) (by simp [regM]) x (by simp [hx])
    have hpSuf_eq : pSuf.map (demoteFn S') = pSuf.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regM hregM (pPre ++ [u] ++ pSuf) (by simp [regM]) x (by simp [hx])
    have hqPre_eq : qPre.map (demoteFn S') = qPre.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regM hregM (qPre ++ [v] ++ qSuf) (by simp [regM]) x (by simp [hx])
    have hqSuf_eq : qSuf.map (demoteFn S') = qSuf.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regM hregM (qPre ++ [v] ++ qSuf) (by simp [regM]) x (by simp [hx])
    have hrPre_eq : demoteBy S' rPre = demoteBy S rPre :=
      renamePos_eq_of_eq_on fun r hr bd hbd x hx => hS'_eq_on r (by simp [hr]) bd hbd x hx
    have hrSuf_eq : demoteBy S' rSuf = demoteBy S rSuf :=
      renamePos_eq_of_eq_on fun r hr bd hbd x hx => hS'_eq_on r (by simp [hr]) bd hbd x hx
    have hbPre_eq : renameRegion (demoteFn S') bPre = renameRegion (demoteFn S) bPre :=
      List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => hS'_eq_on regM hregM bd (by simp [regM, hbd]) x hx
    have hbMid_eq : renameRegion (demoteFn S') bMid = renameRegion (demoteFn S) bMid :=
      List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => hS'_eq_on regM hregM bd (by simp [regM, hbd]) x hx
    have hbSuf_eq : renameRegion (demoteFn S') bSuf = renameRegion (demoteFn S) bSuf :=
      List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => hS'_eq_on regM hregM bd (by simp [regM, hbd]) x hx
    rw [hu_eq, hpPre_eq, hpSuf_eq] at hwmP
    rw [hv_eq, hqPre_eq, hqSuf_eq] at hwmQ
    have hp1 : (walkMerge (demoteFn S u) (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) uNew).1 =
        (walkMerge u pPre pSuf uNew).1.map (demoteFn S') := by simpa using congrArg Prod.fst hwmP
    have hp2 : (walkMerge (demoteFn S u) (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) uNew).2 =
        (walkMerge u pPre pSuf uNew).2.filter (fun d => !S'.contains d) := by simpa using congrArg Prod.snd hwmP
    have hq1 : (walkMerge (demoteFn S v) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S)) vNew).1 =
        (walkMerge v qPre qSuf vNew).1.map (demoteFn S') := by simpa using congrArg Prod.fst hwmQ
    have hq2 : (walkMerge (demoteFn S v) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S)) vNew).2 =
        (walkMerge v qPre qSuf vNew).2.filter (fun d => !S'.contains d) := by simpa using congrArg Prod.snd hwmQ
    rw [hp1, hp2, hq1, hq2, ← List.filter_append]
    congr 1
    rw [← hrPre_eq, ← hrSuf_eq, ← hbPre_eq, ← hbMid_eq, ← hbSuf_eq]
    simp [demoteBy, renamePos, renameRegion, renameBoundary, hfc]

private theorem demote_sameSplit_eq
    (rPre rSuf : Pos) (bPre bSuf o1 o2 : Region) (pPre pMid pSuf : Boundary)
    (u v c uNew vNew : Vertex) (S : List Nat)
    (hS : ∀ x ∈ S, x ≥ 3 ∧ occPos (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf) x ≤ 1)
    (hbip : Bipartition (bPre ++ bSuf) o1 o2)
    (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
    (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
    (hvNew : FreshIn vNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf)) :
    let S' := S.filter (fun x => x != c && x != uNew && x != vNew)
    let a' := removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2)
      (rPre ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) ::
        (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) :: rSuf)
    let b' := removeDead ((splitKeep (demoteFn S u) uNew).2 ++ (splitKeep (demoteFn S v) vNew).2)
      (demoteBy S rPre ++
        (((splitKeep (demoteFn S v) vNew).1 ++ pSuf.map (demoteFn S) ++ pPre.map (demoteFn S) ++
            (splitKeep (demoteFn S u) uNew).1 ++ [c]) :: renameRegion (demoteFn S) o1) ::
        (((splitKeep (demoteFn S u) uNew).1 ++ pMid.map (demoteFn S) ++
            (splitKeep (demoteFn S v) vNew).1 ++ [c]) :: renameRegion (demoteFn S) o2) ::
        demoteBy S rSuf)
    (∀ x ∈ S', x ≥ 3 ∧ occPos a' x ≤ 1) ∧ demoteBy S' a' = b' := by
  intro S' a' b'
  have hS3 : ∀ x ∈ S, x ≥ 3 := fun x hx => (hS x hx).1
  have hS'3 : ∀ x ∈ S', x ≥ 3 := fun x hx => hS3 x (List.mem_filter.mp hx).1
  have hc_nS' : c ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
  have hu_nS' : uNew ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
  have hv_nS' : vNew ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
  have hS'_eq_on : ∀ r ∈ (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf),
      ∀ bd ∈ r, ∀ x ∈ bd, demoteFn S' x = demoteFn S x := by
    intro r hr bd hbd x hx
    unfold demoteFn
    cases h1 : S.contains x with
    | false =>
      have h2 : S'.contains x = false := by
        cases hc2 : S'.contains x with
        | false => rfl
        | true =>
          have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc2)).1
          rw [List.contains_iff_mem.mpr hm] at h1; cases h1
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hm := List.contains_iff_mem.mp h1
      have hxc : x ≠ c := fun h => hc.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
      have hxu : x ≠ uNew := fun h => huNew.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
      have hxv : x ≠ vNew := fun h => hvNew.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
      have h2 : S'.contains x = true :=
        List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hm, by simp [hxc, hxu, hxv]⟩)
      simp only [h2, ↓reduceIte]
  constructor
  · intro x hx
    have hxS := (List.mem_filter.mp hx).1
    have ⟨hx3, hxocc⟩ := hS x hxS
    refine ⟨hx3, Nat.le_trans (occPos_removeDead_le _ _ x) ?_⟩
    have hxc : c ≠ x := fun h => hc_nS' (h.symm ▸ hx)
    have hxu : uNew ≠ x := fun h => hu_nS' (h.symm ▸ hx)
    have hxv : vNew ≠ x := fun h => hv_nS' (h.symm ▸ hx)
    have hbip_occ := occReg_bipartition hbip x
    simp only [occReg_append] at hbip_occ
    have hsk_cnt : ∀ (w wNew : Vertex), wNew ≠ x → (splitKeep w wNew).1.count x = 0 := by
      intro w wNew hxw
      unfold splitKeep
      by_cases h1 : w = 1
      · simp [h1, List.count_cons, beq_false_of_ne hxw]
      · by_cases h3 : w ≥ 3 <;> simp [h1, h3]
    have h1 := hsk_cnt u uNew hxu
    have h2 := hsk_cnt v vNew hxv
    simp only [occPos_append, occPos_cons, occReg_append, occReg_cons,
      List.count_append, List.count_cons, List.count_nil,
      beq_false_of_ne hxc, h1, h2, ↓reduceIte, Bool.false_eq_true] at hxocc ⊢
    omega
  · have hskU := splitKeep_demote hS'3 u uNew hu_nS'
    have hskV := splitKeep_demote hS'3 v vNew hv_nS'
    have hdead_ge3 : ∀ d ∈ (splitKeep u uNew).2 ++ (splitKeep v vNew).2, d ≥ 3 := by
      intro d hd
      have hsk_d : ∀ (w wNew : Vertex), d ∈ (splitKeep w wNew).2 → d = w ∧ d ≥ 3 := by
        intro w wNew hdm
        unfold splitKeep at hdm
        by_cases h1 : w = 1
        · simp [h1] at hdm
        · by_cases h3 : w ≥ 3
          · simp [h1, h3] at hdm; subst hdm; exact ⟨rfl, h3⟩
          · simp [h1, h3] at hdm
      rcases List.mem_append.mp hd with h1 | h2
      · exact (hsk_d u uNew h1).2
      · exact (hsk_d v vNew h2).2
    have hzero : ∀ d ∈ (splitKeep u uNew).2 ++ (splitKeep v vNew).2, d ∈ S' →
        occPos (rPre ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) ::
          (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) :: rSuf) d = 0 := by
      intro d hd hdS'
      have hdS := (List.mem_filter.mp hdS').1
      have hdocc := (hS d hdS).2
      have hdc : c ≠ d := fun h => hc_nS' (h.symm ▸ hdS')
      have hdu : uNew ≠ d := fun h => hu_nS' (h.symm ▸ hdS')
      have hdv : vNew ≠ d := fun h => hv_nS' (h.symm ▸ hdS')
      have hbip_occ := occReg_bipartition hbip d
      simp only [occReg_append] at hbip_occ
      have hsk_d : ∀ (w wNew : Vertex), d ∈ (splitKeep w wNew).2 → d = w := by
        intro w wNew hdm
        unfold splitKeep at hdm
        by_cases h1 : w = 1
        · simp [h1] at hdm
        · by_cases h3 : w ≥ 3
          · simp [h1, h3] at hdm; exact hdm
          · simp [h1, h3] at hdm
      have hsk_cnt : ∀ (w wNew : Vertex), wNew ≠ d → (splitKeep w wNew).1.count d = 0 := by
        intro w wNew hdw
        unfold splitKeep
        by_cases h1 : w = 1
        · simp [h1, List.count_cons, beq_false_of_ne hdw]
        · by_cases h3 : w ≥ 3 <;> simp [h1, h3]
      have h1 := hsk_cnt u uNew hdu
      have h2 := hsk_cnt v vNew hdv
      simp only [occPos_append, occPos_cons, occReg_append, occReg_cons,
        List.count_append, List.count_cons, List.count_nil,
        beq_false_of_ne hdc, h1, h2, ↓reduceIte, Bool.false_eq_true] at hdocc ⊢
      rcases List.mem_append.mp hd with hd1 | hd2
      · have heq := hsk_d u uNew hd1
        rw [← heq, beq_self_eq_true] at hdocc; simp only [↓reduceIte] at hdocc; omega
      · have heq := hsk_d v vNew hd2
        rw [← heq, beq_self_eq_true] at hdocc; simp only [↓reduceIte] at hdocc; omega
    dsimp only [a', b']
    rw [demoteBy_removeDead hdead_ge3 hzero]
    have hfc : demoteFn S' c = c := by
      unfold demoteFn; cases hc' : S'.contains c with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hc_nS'
    let regS := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
    have hregS : regS ∈ rPre ++ regS :: rSuf := by simp
    have hu_eq : demoteFn S' u = demoteFn S u :=
      hS'_eq_on regS hregS (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regS]) u (by simp)
    have hv_eq : demoteFn S' v = demoteFn S v :=
      hS'_eq_on regS hregS (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regS]) v (by simp)
    have hpPre_eq : pPre.map (demoteFn S') = pPre.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regS hregS (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regS]) x (by simp [hx])
    have hpMid_eq : pMid.map (demoteFn S') = pMid.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regS hregS (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regS]) x (by simp [hx])
    have hpSuf_eq : pSuf.map (demoteFn S') = pSuf.map (demoteFn S) :=
      List.map_congr_left fun x hx => hS'_eq_on regS hregS (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regS]) x (by simp [hx])
    have hrPre_eq : demoteBy S' rPre = demoteBy S rPre :=
      renamePos_eq_of_eq_on fun r hr bd hbd x hx => hS'_eq_on r (by simp [hr]) bd hbd x hx
    have hrSuf_eq : demoteBy S' rSuf = demoteBy S rSuf :=
      renamePos_eq_of_eq_on fun r hr bd hbd x hx => hS'_eq_on r (by simp [hr]) bd hbd x hx
    have ho1_eq : renameRegion (demoteFn S') o1 = renameRegion (demoteFn S) o1 :=
      List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
        · exact hS'_eq_on regS hregS bd (by simp [regS, h1]) x hx
        · exact hS'_eq_on regS hregS bd (by simp [regS, h2]) x hx
    have ho2_eq : renameRegion (demoteFn S') o2 = renameRegion (demoteFn S) o2 :=
      List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
        · exact hS'_eq_on regS hregS bd (by simp [regS, h1]) x hx
        · exact hS'_eq_on regS hregS bd (by simp [regS, h2]) x hx
    rw [hu_eq] at hskU; rw [hv_eq] at hskV
    have hu1 : (splitKeep (demoteFn S u) uNew).1 = (splitKeep u uNew).1.map (demoteFn S') := by
      simpa using congrArg Prod.fst hskU
    have hu2 : (splitKeep (demoteFn S u) uNew).2 = (splitKeep u uNew).2.filter (fun d => !S'.contains d) := by
      simpa using congrArg Prod.snd hskU
    have hv1 : (splitKeep (demoteFn S v) vNew).1 = (splitKeep v vNew).1.map (demoteFn S') := by
      simpa using congrArg Prod.fst hskV
    have hv2 : (splitKeep (demoteFn S v) vNew).2 = (splitKeep v vNew).2.filter (fun d => !S'.contains d) := by
      simpa using congrArg Prod.snd hskV
    rw [hu1, hu2, hv1, hv2, ← List.filter_append]
    congr 1
    rw [← hrPre_eq, ← hrSuf_eq, ← ho1_eq, ← ho2_eq, ← hpPre_eq, ← hpMid_eq, ← hpSuf_eq]
    simp [demoteBy, renamePos, renameRegion, renameBoundary, hfc]

private theorem RawStep_demote_fwd {a a' : Pos} {S : List Nat}
    (hS : ∀ v ∈ S, v ≥ 3 ∧ occPos a v ≤ 1) (hstep : RawStep a a') :
    ∃ (b' : Pos) (S' : List Nat), RawStep (demoteBy S a) b' ∧
      (∀ v ∈ S', v ≥ 3 ∧ occPos a' v ≤ 1) ∧ demoteBy S' a' = b' := by
  have hS3 : ∀ v ∈ S, v ≥ 3 := fun v hv => (hS v hv).1
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    have hu0' : demoteFn S u = 0 → pPre.map (demoteFn S) = [] ∧ pSuf.map (demoteFn S) = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 ((demoteFn_eq_const_iff hS3 (by decide) u).mp h); simp [h1, h2]
    have hv0' : demoteFn S v = 0 → qPre.map (demoteFn S) = [] ∧ qSuf.map (demoteFn S) = [] := by
      intro h; obtain ⟨h1, h2⟩ := hv0 ((demoteFn_eq_const_iff hS3 (by decide) v).mp h); simp [h1, h2]
    have hneq' : ¬ (demoteFn S u ≥ 3 ∧ demoteFn S u = demoteFn S v) := by
      rintro ⟨hge, heq⟩
      have hu' := (demoteFn_ge3_iff hS3 u).mp hge
      have hv' := (demoteFn_ge3_iff hS3 v).mp (heq ▸ hge)
      have hfu : demoteFn S u = u := by
        unfold demoteFn; cases hc' : S.contains u with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hu'.2
      have hfv : demoteFn S v = v := by
        unfold demoteFn; cases hc' : S.contains v with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hv'.2
      rw [hfu, hfv] at heq; exact hneq ⟨hu'.1, heq⟩
    have hstep_b := RawStep.merge
      (demoteBy S rPre) (demoteBy S rSuf)
      (renameRegion (demoteFn S) bPre) (renameRegion (demoteFn S) bMid) (renameRegion (demoteFn S) bSuf)
      (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S))
      (demoteFn S u) (demoteFn S v) c uNew vNew hu0' hv0' hneq'
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary] using FreshIn_demoteBy hS3 hc)
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary] using FreshIn_demoteBy hS3 huNew)
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary] using FreshIn_demoteBy hS3 hvNew)
      hcu hcv huv
    have hstep_b' : RawStep (demoteBy S (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (removeDead ((walkMerge (demoteFn S u) (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) uNew).2 ++
          (walkMerge (demoteFn S v) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S)) vNew).2)
        (demoteBy S rPre ++ (renameRegion (demoteFn S) bPre ++ renameRegion (demoteFn S) bMid ++ renameRegion (demoteFn S) bSuf ++
          [(walkMerge (demoteFn S u) (pPre.map (demoteFn S)) (pSuf.map (demoteFn S)) uNew).1 ++ [c] ++
           (walkMerge (demoteFn S v) (qPre.map (demoteFn S)) (qSuf.map (demoteFn S)) vNew).1 ++ [c]]) :: demoteBy S rSuf)) := by
      simpa [demoteBy, renamePos, renameRegion, renameBoundary] using hstep_b
    obtain ⟨hS'prop, hdem⟩ := demote_merge_eq rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew S hS hc huNew hvNew
    exact ⟨_, S.filter (fun x => x != c && x != uNew && x != vNew), hstep_b', hS'prop, hdem⟩
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    let S' := S.filter (fun x => x != c && x != uNew)
    have hS'3 : ∀ x ∈ S', x ≥ 3 := fun x hx => hS3 x (List.mem_filter.mp hx).1
    have hS'eq : demoteBy S' (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf) =
        demoteBy S (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf) := by
      apply demoteBy_filter_unused
      intro x _ hfalse
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hfalse
      rcases hfalse with rfl | rfl
      · exact occPos_zero_of_freshIn hc
      · exact occPos_zero_of_freshIn huNew
    have hc_nS' : c ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
    have hu_nS' : uNew ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
    have hfu : demoteFn S' u = u := demoteFn_lt3 hS'3 (by rcases hu with rfl | rfl <;> decide)
    have hfc : demoteFn S' c = c := by
      unfold demoteFn; cases hc' : S'.contains c with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hc_nS'
    have hfuNew : demoteFn S' uNew = uNew := by
      unfold demoteFn; cases hc' : S'.contains uNew with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hu_nS'
    have hu0' : u = 0 → pPre.map (demoteFn S') = [] ∧ pSuf.map (demoteFn S') = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 h; simp [h1, h2]
    have hbip' : Bipartition (renameRegion (demoteFn S') bPre ++ renameRegion (demoteFn S') bSuf)
        (renameRegion (demoteFn S') o1) (renameRegion (demoteFn S') o2) := by
      simpa [renameRegion, List.map_append] using Bipartition_map (renameBoundary (demoteFn S')) hbip
    have hstep_b := RawStep.selfLoop
      (demoteBy S' rPre) (demoteBy S' rSuf)
      (renameRegion (demoteFn S') bPre) (renameRegion (demoteFn S') bSuf)
      (renameRegion (demoteFn S') o1) (renameRegion (demoteFn S') o2)
      (pPre.map (demoteFn S')) (pSuf.map (demoteFn S')) u c uNew hu hu0' hbip'
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary, hfu] using FreshIn_demoteBy hS'3 hc)
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary, hfu] using FreshIn_demoteBy hS'3 huNew)
      hcu
    rw [← hS'eq]
    have hstep_b' : RawStep (demoteBy S' (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf))
      (demoteBy S' rPre ++
        ((if u = 0 then [uNew, c] else pSuf.map (demoteFn S') ++ pPre.map (demoteFn S') ++ [c]) :: renameRegion (demoteFn S') o1) ::
        ((if u = 0 then [uNew, c] else [c]) :: renameRegion (demoteFn S') o2) :: demoteBy S' rSuf) := by
      simpa [demoteBy, renamePos, renameRegion, renameBoundary, hfu] using hstep_b
    refine ⟨_, S', hstep_b', ?_, ?_⟩
    · intro x hx
      have hxS := (List.mem_filter.mp hx).1
      have ⟨hx3, hxocc⟩ := hS x hxS
      have hxc : c ≠ x := fun h => hc_nS' (h.symm ▸ hx)
      have hxu : uNew ≠ x := fun h => hu_nS' (h.symm ▸ hx)
      have hbip_occ := occReg_bipartition hbip x
      simp only [occReg_append] at hbip_occ
      refine ⟨hx3, ?_⟩
      by_cases h0 : u = 0
      · simp only [h0, ↓reduceIte, occPos_append, occPos_cons, occReg_append, occReg_cons,
          List.count_append, List.count_cons, List.count_nil,
          beq_false_of_ne hxc, beq_false_of_ne hxu, Bool.false_eq_true] at hxocc ⊢; omega
      · simp only [h0, ↓reduceIte, occPos_append, occPos_cons, occReg_append, occReg_cons,
          List.count_append, List.count_cons, List.count_nil,
          beq_false_of_ne hxc, Bool.false_eq_true] at hxocc ⊢; omega
    · by_cases h0 : u = 0
      · simp [h0, demoteBy, renamePos, renameRegion, renameBoundary, hfc, hfuNew]
      · simp [h0, demoteBy, renamePos, renameRegion, renameBoundary, hfc]
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    have hu0' : demoteFn S u ≠ 0 := fun h => hu0 ((demoteFn_eq_const_iff hS3 (by decide) u).mp h)
    have hv0' : demoteFn S v ≠ 0 := fun h => hv0 ((demoteFn_eq_const_iff hS3 (by decide) v).mp h)
    have hneq' : ¬ (demoteFn S u ≥ 3 ∧ demoteFn S u = demoteFn S v) := by
      rintro ⟨hge, heq⟩
      have hu' := (demoteFn_ge3_iff hS3 u).mp hge
      have hv' := (demoteFn_ge3_iff hS3 v).mp (heq ▸ hge)
      have hfu : demoteFn S u = u := by
        unfold demoteFn; cases hc' : S.contains u with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hu'.2
      have hfv : demoteFn S v = v := by
        unfold demoteFn; cases hc' : S.contains v with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hv'.2
      rw [hfu, hfv] at heq; exact hneq ⟨hu'.1, heq⟩
    have hbip' : Bipartition (renameRegion (demoteFn S) bPre ++ renameRegion (demoteFn S) bSuf)
        (renameRegion (demoteFn S) o1) (renameRegion (demoteFn S) o2) := by
      simpa [renameRegion, List.map_append] using Bipartition_map (renameBoundary (demoteFn S)) hbip
    have hstep_b := RawStep.sameSplit
      (demoteBy S rPre) (demoteBy S rSuf)
      (renameRegion (demoteFn S) bPre) (renameRegion (demoteFn S) bSuf)
      (renameRegion (demoteFn S) o1) (renameRegion (demoteFn S) o2)
      (pPre.map (demoteFn S)) (pMid.map (demoteFn S)) (pSuf.map (demoteFn S))
      (demoteFn S u) (demoteFn S v) c uNew vNew hu0' hv0' hneq' hbip'
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary] using FreshIn_demoteBy hS3 hc)
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary] using FreshIn_demoteBy hS3 huNew)
      (by simpa [demoteBy, renamePos, renameRegion, renameBoundary] using FreshIn_demoteBy hS3 hvNew)
      hcu hcv huv
    have hstep_b' : RawStep (demoteBy S (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (removeDead ((splitKeep (demoteFn S u) uNew).2 ++ (splitKeep (demoteFn S v) vNew).2)
        (demoteBy S rPre ++
          (((splitKeep (demoteFn S v) vNew).1 ++ pSuf.map (demoteFn S) ++ pPre.map (demoteFn S) ++
              (splitKeep (demoteFn S u) uNew).1 ++ [c]) :: renameRegion (demoteFn S) o1) ::
          (((splitKeep (demoteFn S u) uNew).1 ++ pMid.map (demoteFn S) ++
              (splitKeep (demoteFn S v) vNew).1 ++ [c]) :: renameRegion (demoteFn S) o2) ::
          demoteBy S rSuf)) := by
      simpa [demoteBy, renamePos, renameRegion, renameBoundary] using hstep_b
    obtain ⟨hS'prop, hdem⟩ := demote_sameSplit_eq rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew S hS hbip hc huNew hvNew
    exact ⟨_, S.filter (fun x => x != c && x != uNew && x != vNew), hstep_b', hS'prop, hdem⟩

private theorem RawStep_demote_bwd {a b' : Pos} {S : List Nat}
    (hS : ∀ v ∈ S, v ≥ 3 ∧ occPos a v ≤ 1) (hstep : RawStep (demoteBy S a) b') :
    ∃ (a' : Pos) (σ : VertPerm) (S' : List Nat), RawStep a a' ∧
      (∀ v ∈ S', v ≥ 3 ∧ occPos a' v ≤ 1) ∧ renamePos σ.toFun (demoteBy S' a') = b' := by
  have hS3 : ∀ v ∈ S, v ≥ 3 := fun v hv => (hS v hv).1
  let base := max (freshId a) (freshId (demoteBy S a))
  let c1 := base
  let u1 := base + 1
  let v1 := base + 2
  have hc1_a : FreshIn c1 a := by
    refine ⟨by have := freshId_ge3 a; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem a hr hbd hvb; omega
  have hu1_a : FreshIn u1 a := by
    refine ⟨by have := freshId_ge3 a; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem a hr hbd hvb; omega
  have hv1_a : FreshIn v1 a := by
    refine ⟨by have := freshId_ge3 a; omega, fun hm => ?_⟩
    rw [mem_pairedVerts_iff] at hm; obtain ⟨r, hr, bd, hbd, hvb, _⟩ := hm
    have := freshId_gt_mem a hr hbd hvb; omega
  have hc1_b : FreshIn c1 (demoteBy S a) := FreshIn_demoteBy hS3 hc1_a
  have hu1_b : FreshIn u1 (demoteBy S a) := FreshIn_demoteBy hS3 hu1_a
  have hv1_b : FreshIn v1 (demoteBy S a) := FreshIn_demoteBy hS3 hv1_a
  have hc1_ne_u1 : c1 ≠ u1 := by dsimp only [c1, u1]; omega
  have hc1_ne_v1 : c1 ≠ v1 := by dsimp only [c1, v1]; omega
  have hu1_ne_v1 : u1 ≠ v1 := by dsimp only [u1, v1]; omega
  generalize hb_def : demoteBy S a = b at hstep
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    obtain ⟨rPreA, regA, rSufA, ha_eq, hrPre, hreg, hrSuf⟩ := map_split_at hb_def
    have hreg' : regA.map (renameBoundary (demoteFn S)) = bPre ++ (pPre ++ [u] ++ pSuf) :: (bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) := by
      simpa [List.append_assoc] using hreg
    obtain ⟨bPreA, bpA, restA, hreg_eq, hbPre, hbp, hrest⟩ := map_split_at hreg'
    obtain ⟨bMidA, bqA, bSufA, hrest_eq, hbMid, hbq, hbSuf⟩ := map_split_at hrest
    obtain ⟨pPreA, uA, pSufA, hbp_eq, hpPre, huA, hpSuf⟩ := map_split_at (by simpa [List.append_assoc] using hbp)
    obtain ⟨qPreA, vA, qSufA, hbq_eq, hqPre, hvA, hqSuf⟩ := map_split_at (by simpa [List.append_assoc] using hbq)
    subst hrest_eq hreg_eq hbp_eq hbq_eq
    have ha_full : a = rPreA ++ (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bMidA ++ (qPreA ++ [vA] ++ qSufA) :: bSufA) :: rSufA := by
      rw [ha_eq]; simp [List.append_assoc]
    have hu0A : uA = 0 → pPreA = [] ∧ pSufA = [] := by
      intro h; subst h
      have hu0' : u = 0 := by rw [← huA, demoteFn_lt3 hS3 (by omega)]
      obtain ⟨h1, h2⟩ := hu0 hu0'
      exact ⟨List.map_eq_nil_iff.mp (hpPre.trans h1), List.map_eq_nil_iff.mp (hpSuf.trans h2)⟩
    have hv0A : vA = 0 → qPreA = [] ∧ qSufA = [] := by
      intro h; subst h
      have hv0' : v = 0 := by rw [← hvA, demoteFn_lt3 hS3 (by omega)]
      obtain ⟨h1, h2⟩ := hv0 hv0'
      exact ⟨List.map_eq_nil_iff.mp (hqPre.trans h1), List.map_eq_nil_iff.mp (hqSuf.trans h2)⟩
    have hneqA : ¬ (uA ≥ 3 ∧ uA = vA) := by
      rintro ⟨hu3, rfl⟩
      by_cases hmem : uA ∈ S
      · have hocc := (hS uA hmem).2
        rw [ha_full] at hocc
        simp only [occPos_append, occPos_cons, occReg_append, occReg_cons,
          List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hocc
        omega
      · have hfu : demoteFn S uA = uA := by
          unfold demoteFn; cases hc' : S.contains uA with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hmem
        exact hneq ⟨by rw [← huA, hfu]; exact hu3, by rw [← huA, ← hvA]⟩
    have hstepA : RawStep a _ := ha_full ▸ RawStep.merge rPreA rSufA bPreA bMidA bSufA
      pPreA pSufA qPreA qSufA uA vA c1 u1 v1 hu0A hv0A hneqA
      (ha_full ▸ hc1_a) (ha_full ▸ hu1_a) (ha_full ▸ hv1_a) hc1_ne_u1 hc1_ne_v1 hu1_ne_v1
    obtain ⟨hS'prop, hdem_eq⟩ := demote_merge_eq rPreA rSufA bPreA bMidA bSufA pPreA pSufA qPreA qSufA
      uA vA c1 u1 v1 S (ha_full ▸ hS) (ha_full ▸ hc1_a) (ha_full ▸ hu1_a) (ha_full ▸ hv1_a)
    obtain ⟨σ, hσc, hσu, hσv, hσfix⟩ := exists_vertPerm_three c1 u1 v1 c uNew vNew
      hc1_b.1 hu1_b.1 hv1_b.1 hc.1 huNew.1 hvNew.1 hc1_ne_u1 hc1_ne_v1 hu1_ne_v1 hcu hcv huv
      (pairedVerts (demoteBy S a)) hc1_b.2 hu1_b.2 hv1_b.2 (hb_def ▸ hc).2 (hb_def ▸ huNew).2 (hb_def ▸ hvNew).2
    have hσ_all := renamePos_fix_of_pairedVerts (hb_def ▸ hσfix)
    refine ⟨_, σ, S.filter (fun x => x != c1 && x != u1 && x != v1), hstepA, hS'prop, ?_⟩
    change renamePos σ.toFun (demoteBy _ (removeDead ((walkMerge uA pPreA pSufA u1).2 ++ (walkMerge vA qPreA qSufA v1).2)
      (rPreA ++ (bPreA ++ bMidA ++ bSufA ++ [(walkMerge uA pPreA pSufA u1).1 ++ [c1] ++ (walkMerge vA qPreA qSufA v1).1 ++ [c1]]) :: rSufA))) = _
    rw [hdem_eq]
    have hhrPre : demoteBy S rPreA = rPre := hrPre
    have hhrSuf : demoteBy S rSufA = rSuf := hrSuf
    have hhbPre : renameRegion (demoteFn S) bPreA = bPre := hbPre
    have hhbMid : renameRegion (demoteFn S) bMidA = bMid := hbMid
    have hhbSuf : renameRegion (demoteFn S) bSufA = bSuf := hbSuf
    rw [hhrPre, hhrSuf, hhbPre, hhbMid, hhbSuf, hpPre, hpSuf, hqPre, hqSuf, huA, hvA]
    rw [renamePos_removeDead]
    let regB := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
    have hregB : regB ∈ rPre ++ regB :: rSuf := by simp
    have hσ_u : σ.toFun u = u := hσ_all regB hregB (pPre ++ [u] ++ pSuf) (by simp [regB]) u (by simp)
    have hσ_v : σ.toFun v = v := hσ_all regB hregB (qPre ++ [v] ++ qSuf) (by simp [regB]) v (by simp)
    have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [u] ++ pSuf) (by simp [regB]) x (by simp [hx])
    have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [u] ++ pSuf) (by simp [regB]) x (by simp [hx])
    have hσ_qPre : qPre.map σ.toFun = qPre := list_map_eq_self fun x hx => hσ_all regB hregB (qPre ++ [v] ++ qSuf) (by simp [regB]) x (by simp [hx])
    have hσ_qSuf : qSuf.map σ.toFun = qSuf := list_map_eq_self fun x hx => hσ_all regB hregB (qPre ++ [v] ++ qSuf) (by simp [regB]) x (by simp [hx])
    have hwmP := walkMerge_rename σ u pPre pSuf u1
    have hwmQ := walkMerge_rename σ v qPre qSuf v1
    rw [hσ_u, hσ_pPre, hσ_pSuf, hσu] at hwmP
    rw [hσ_v, hσ_qPre, hσ_qSuf, hσv] at hwmQ
    have hσ_rPre : renamePos σ.toFun rPre = rPre := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_all r (by simp [hr]) bd hbd x hx), renamePos_id]
    have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_all r (by simp [hr]) bd hbd x hx), renamePos_id]
    have hσ_bPre : renameRegion σ.toFun bPre = bPre := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => hσ_all regB hregB bd (by simp [regB, hbd]) x hx
    have hσ_bMid : renameRegion σ.toFun bMid = bMid := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => hσ_all regB hregB bd (by simp [regB, hbd]) x hx
    have hσ_bSuf : renameRegion σ.toFun bSuf = bSuf := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => hσ_all regB hregB bd (by simp [regB, hbd]) x hx
    have hp1 : (walkMerge u pPre pSuf u1).1.map σ.toFun = (walkMerge u pPre pSuf uNew).1 := by simpa using (congrArg Prod.fst hwmP).symm
    have hp2 : (walkMerge u pPre pSuf u1).2.map σ.toFun = (walkMerge u pPre pSuf uNew).2 := by simpa using (congrArg Prod.snd hwmP).symm
    have hq1 : (walkMerge v qPre qSuf v1).1.map σ.toFun = (walkMerge v qPre qSuf vNew).1 := by simpa using (congrArg Prod.fst hwmQ).symm
    have hq2 : (walkMerge v qPre qSuf v1).2.map σ.toFun = (walkMerge v qPre qSuf vNew).2 := by simpa using (congrArg Prod.snd hwmQ).symm
    change removeDead (((walkMerge u pPre pSuf u1).2 ++ (walkMerge v qPre qSuf v1).2).map σ.toFun) _ =
      removeDead ((walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2) _
    rw [List.map_append, hp2, hq2]
    congr 1
    rw [renamePos_append, renamePos_cons, hσ_rPre, hσ_rSuf]
    congr 1; congr 1
    simp only [renameRegion, List.map_append, List.map_cons, List.map_nil]
    rw [show bPre.map (renameBoundary σ.toFun) = bPre from hσ_bPre,
      show bMid.map (renameBoundary σ.toFun) = bMid from hσ_bMid,
      show bSuf.map (renameBoundary σ.toFun) = bSuf from hσ_bSuf]
    congr 1; congr 1
    simp only [renameBoundary, List.map_append, List.map_cons, List.map_nil, hp1, hq1, hσc]
    rfl
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    obtain ⟨rPreA, regA, rSufA, ha_eq, hrPre, hreg, hrSuf⟩ := map_split_at hb_def
    obtain ⟨bPreA, bpA, bSufA, hreg_eq, hbPre, hbp, hbSuf⟩ := map_split_at hreg
    obtain ⟨pPreA, uA, pSufA, hbp_eq, hpPre, huA, hpSuf⟩ := map_split_at (by simpa [List.append_assoc] using hbp)
    subst hreg_eq hbp_eq
    have hbip_map : Bipartition ((bPreA ++ bSufA).map (renameBoundary (demoteFn S))) o1 o2 := by
      simpa [List.map_append, hbPre, hbSuf] using hbip
    obtain ⟨o1A, o2A, hbipA, ho1, ho2⟩ := Bipartition_lift_map hbip_map
    have huA_eq : uA = u := by
      rcases hu with rfl | rfl
      · exact (demoteFn_eq_const_iff hS3 (by omega) uA).mp huA
      · exact (demoteFn_eq_const_iff hS3 (by omega) uA).mp huA
    subst huA_eq
    have hu0A : uA = 0 → pPreA = [] ∧ pSufA = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 h
      exact ⟨List.map_eq_nil_iff.mp (hpPre.trans h1), List.map_eq_nil_iff.mp (hpSuf.trans h2)⟩
    have ha_full : a = rPreA ++ (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) :: rSufA := by
      rw [ha_eq]; simp [List.append_assoc]
    have hstepA : RawStep a _ := ha_full ▸ RawStep.selfLoop rPreA rSufA bPreA bSufA o1A o2A
      pPreA pSufA uA c1 u1 hu hu0A hbipA (ha_full ▸ hc1_a) (ha_full ▸ hu1_a) hc1_ne_u1
    obtain ⟨σ, hσc, hσu, hσfix⟩ := exists_vertPerm_two c1 u1 c uNew
      hc1_b.1 hu1_b.1 hc.1 huNew.1 hc1_ne_u1 hcu
      (pairedVerts (demoteBy S a)) hc1_b.2 hu1_b.2 (hb_def ▸ hc).2 (hb_def ▸ huNew).2
    let S' := S.filter (fun x => x != c1 && x != u1)
    have hc1_nS' : c1 ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
    have hu1_nS' : u1 ∉ S' := fun hm => by have := (List.mem_filter.mp hm).2; simp at this
    have hfc1 : demoteFn S' c1 = c1 := by
      unfold demoteFn; cases hc' : S'.contains c1 with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hc1_nS'
    have hfu1 : demoteFn S' u1 = u1 := by
      unfold demoteFn; cases hc' : S'.contains u1 with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hu1_nS'
    have hS'_eq_on : ∀ r ∈ a, ∀ bd ∈ r, ∀ x ∈ bd, demoteFn S' x = demoteFn S x := by
      intro r hr bd hbd x hx
      unfold demoteFn
      cases h1 : S.contains x with
      | false =>
        have h2 : S'.contains x = false := by
          cases hc2 : S'.contains x with
          | false => rfl
          | true =>
            have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc2)).1
            rw [List.contains_iff_mem.mpr hm] at h1; cases h1
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
      | true =>
        have hm := List.contains_iff_mem.mp h1
        have hxc : x ≠ c1 := fun h => hc1_a.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
        have hxu : x ≠ u1 := fun h => hu1_a.2 (h ▸ mem_pairedVerts_iff.mpr ⟨r, hr, bd, hbd, hx, hS3 x hm⟩)
        have h2 : S'.contains x = true :=
          List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hm, by simp [hxc, hxu]⟩)
        simp only [h2, ↓reduceIte]
    have hσ_all := renamePos_fix_of_pairedVerts (hb_def ▸ hσfix)
    refine ⟨_, σ, S', hstepA, ?_, ?_⟩
    · intro x hx
      have hxS := (List.mem_filter.mp hx).1
      have ⟨hx3, hxocc⟩ := hS x hxS
      rw [ha_full] at hxocc
      have hxc : c1 ≠ x := fun h => hc1_nS' (h.symm ▸ hx)
      have hxu : u1 ≠ x := fun h => hu1_nS' (h.symm ▸ hx)
      have hbip_occ := occReg_bipartition hbipA x
      simp only [occReg_append] at hbip_occ
      refine ⟨hx3, ?_⟩
      by_cases h0 : uA = 0
      · simp only [h0, ↓reduceIte, occPos_append, occPos_cons, occReg_append, occReg_cons,
          List.count_cons, List.count_nil, beq_false_of_ne hxc, beq_false_of_ne hxu,
          Bool.false_eq_true] at hxocc ⊢; omega
      · simp only [h0, ↓reduceIte, occPos_append, occPos_cons, occReg_append, occReg_cons,
          List.count_append, List.count_cons, List.count_nil, beq_false_of_ne hxc,
          Bool.false_eq_true] at hxocc ⊢; omega
    · have hrPre' : demoteBy S' rPreA = rPre := by
        unfold demoteBy
        rw [renamePos_eq_of_eq_on (g := demoteFn S) (fun r hr bd hbd x hx => hS'_eq_on r (by rw [ha_full]; simp [hr]) bd hbd x hx)]; exact hrPre
      have hrSuf' : demoteBy S' rSufA = rSuf := by
        unfold demoteBy
        rw [renamePos_eq_of_eq_on (g := demoteFn S) (fun r hr bd hbd x hx => hS'_eq_on r (by rw [ha_full]; simp [hr]) bd hbd x hx)]; exact hrSuf
      have ho1' : renameRegion (demoteFn S') o1A = o1 := by
        have h1 : renameRegion (demoteFn S') o1A = renameRegion (demoteFn S) o1A :=
          List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => by
            rcases List.mem_append.mp (bipartition_mem_left hbipA hbd) with h1 | h2
            · exact hS'_eq_on (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) (by rw [ha_full]; simp) bd (by simp [h1]) x hx
            · exact hS'_eq_on (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) (by rw [ha_full]; simp) bd (by simp [h2]) x hx
        rw [h1]; exact ho1
      have ho2' : renameRegion (demoteFn S') o2A = o2 := by
        have h1 : renameRegion (demoteFn S') o2A = renameRegion (demoteFn S) o2A :=
          List.map_congr_left fun bd hbd => List.map_congr_left fun x hx => by
            rcases List.mem_append.mp (bipartition_mem_right hbipA hbd) with h1 | h2
            · exact hS'_eq_on (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) (by rw [ha_full]; simp) bd (by simp [h1]) x hx
            · exact hS'_eq_on (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) (by rw [ha_full]; simp) bd (by simp [h2]) x hx
        rw [h1]; exact ho2
      have hpPre' : pPreA.map (demoteFn S') = pPre := by
        rw [List.map_congr_left fun x hx => hS'_eq_on (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) (by rw [ha_full]; simp) (pPreA ++ [uA] ++ pSufA) (by simp) x (by simp [hx])]; exact hpPre
      have hpSuf' : pSufA.map (demoteFn S') = pSuf := by
        rw [List.map_congr_left fun x hx => hS'_eq_on (bPreA ++ (pPreA ++ [uA] ++ pSufA) :: bSufA) (by rw [ha_full]; simp) (pPreA ++ [uA] ++ pSufA) (by simp) x (by simp [hx])]; exact hpSuf
      let regB := bPre ++ (pPre ++ [uA] ++ pSuf) :: bSuf
      have hregB : regB ∈ rPre ++ regB :: rSuf := by simp
      have hσ_rPre : renamePos σ.toFun rPre = rPre := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_all r (by simp [hr]) bd hbd x hx), renamePos_id]
      have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_all r (by simp [hr]) bd hbd x hx), renamePos_id]
      have hσ_o1 : renameRegion σ.toFun o1 = o1 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
        · exact hσ_all regB hregB bd (by simp [regB, h1]) x hx
        · exact hσ_all regB hregB bd (by simp [regB, h2]) x hx
      have hσ_o2 : renameRegion σ.toFun o2 = o2 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
        · exact hσ_all regB hregB bd (by simp [regB, h1]) x hx
        · exact hσ_all regB hregB bd (by simp [regB, h2]) x hx
      have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [uA] ++ pSuf) (by simp [regB]) x (by simp [hx])
      have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [uA] ++ pSuf) (by simp [regB]) x (by simp [hx])
      by_cases h0 : uA = 0
      · simp only [h0, ↓reduceIte]
        rw [show demoteBy S' (rPreA ++ ([u1, c1] :: o1A) :: ([u1, c1] :: o2A) :: rSufA) =
            rPre ++ ([u1, c1] :: o1) :: ([u1, c1] :: o2) :: rSuf by
          simp only [demoteBy, renamePos_append, renamePos_cons, renameRegion, List.map_cons, List.map_nil,
            renameBoundary, hfu1, hfc1]
          rw [show renamePos (demoteFn S') rPreA = rPre from hrPre',
            show renamePos (demoteFn S') rSufA = rSuf from hrSuf',
            show o1A.map (renameBoundary (demoteFn S')) = o1 from ho1',
            show o2A.map (renameBoundary (demoteFn S')) = o2 from ho2']]
        rw [renamePos_append, renamePos_cons, renamePos_cons, hσ_rPre, hσ_rSuf]
        simp only [renameRegion, List.map_cons, List.map_nil, renameBoundary, hσu, hσc]
        rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1,
          show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
      · simp only [h0, ↓reduceIte]
        rw [show demoteBy S' (rPreA ++ ((pSufA ++ pPreA ++ [c1]) :: o1A) :: ([c1] :: o2A) :: rSufA) =
            rPre ++ ((pSuf ++ pPre ++ [c1]) :: o1) :: ([c1] :: o2) :: rSuf by
          simp only [demoteBy, renamePos_append, renamePos_cons, renameRegion, List.map_cons, List.map_nil,
            renameBoundary, List.map_append, hpSuf', hpPre', hfc1]
          rw [show renamePos (demoteFn S') rPreA = rPre from hrPre',
            show renamePos (demoteFn S') rSufA = rSuf from hrSuf',
            show o1A.map (renameBoundary (demoteFn S')) = o1 from ho1',
            show o2A.map (renameBoundary (demoteFn S')) = o2 from ho2']]
        rw [renamePos_append, renamePos_cons, renamePos_cons, hσ_rPre, hσ_rSuf]
        simp only [renameRegion, List.map_cons, List.map_nil, renameBoundary, List.map_append, hσ_pSuf, hσ_pPre, hσc]
        rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1,
          show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    obtain ⟨rPreA, regA, rSufA, ha_eq, hrPre, hreg, hrSuf⟩ := map_split_at hb_def
    obtain ⟨bPreA, bpA, bSufA, hreg_eq, hbPre, hbp, hbSuf⟩ := map_split_at hreg
    obtain ⟨pPreA, uA, restB, hbp1, hpPre, huA, hrestB⟩ := map_split_at (by simpa [List.append_assoc] using hbp)
    obtain ⟨pMidA, vA, pSufA, hbp2, hpMid, hvA, hpSuf⟩ := map_split_at (by simpa [List.append_assoc] using hrestB)
    subst hreg_eq hbp1 hbp2
    have ha_full : a = rPreA ++ (bPreA ++ (pPreA ++ [uA] ++ pMidA ++ [vA] ++ pSufA) :: bSufA) :: rSufA := by
      rw [ha_eq]; simp [List.append_assoc]
    have hbip_map : Bipartition ((bPreA ++ bSufA).map (renameBoundary (demoteFn S))) o1 o2 := by
      simpa [List.map_append, hbPre, hbSuf] using hbip
    obtain ⟨o1A, o2A, hbipA, ho1, ho2⟩ := Bipartition_lift_map hbip_map
    have hu0A : uA ≠ 0 := fun h => hu0 (by rw [← huA, h, demoteFn_lt3 hS3 (by omega)])
    have hv0A : vA ≠ 0 := fun h => hv0 (by rw [← hvA, h, demoteFn_lt3 hS3 (by omega)])
    have hneqA : ¬ (uA ≥ 3 ∧ uA = vA) := by
      rintro ⟨hu3, rfl⟩
      by_cases hmem : uA ∈ S
      · have hocc := (hS uA hmem).2
        rw [ha_full] at hocc
        simp only [occPos_append, occPos_cons, occReg_append, occReg_cons,
          List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hocc
        omega
      · have hfu : demoteFn S uA = uA := by
          unfold demoteFn; cases hc' : S.contains uA with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hmem
        exact hneq ⟨by rw [← huA, hfu]; exact hu3, by rw [← huA, ← hvA]⟩
    have hstepA : RawStep a _ := ha_full ▸ RawStep.sameSplit rPreA rSufA bPreA bSufA o1A o2A
      pPreA pMidA pSufA uA vA c1 u1 v1 hu0A hv0A hneqA hbipA
      (ha_full ▸ hc1_a) (ha_full ▸ hu1_a) (ha_full ▸ hv1_a) hc1_ne_u1 hc1_ne_v1 hu1_ne_v1
    obtain ⟨hS'prop, hdem_eq⟩ := demote_sameSplit_eq rPreA rSufA bPreA bSufA o1A o2A pPreA pMidA pSufA
      uA vA c1 u1 v1 S (ha_full ▸ hS) hbipA (ha_full ▸ hc1_a) (ha_full ▸ hu1_a) (ha_full ▸ hv1_a)
    obtain ⟨σ, hσc, hσu, hσv, hσfix⟩ := exists_vertPerm_three c1 u1 v1 c uNew vNew
      hc1_b.1 hu1_b.1 hv1_b.1 hc.1 huNew.1 hvNew.1 hc1_ne_u1 hc1_ne_v1 hu1_ne_v1 hcu hcv huv
      (pairedVerts (demoteBy S a)) hc1_b.2 hu1_b.2 hv1_b.2 (hb_def ▸ hc).2 (hb_def ▸ huNew).2 (hb_def ▸ hvNew).2
    have hσ_all := renamePos_fix_of_pairedVerts (hb_def ▸ hσfix)
    refine ⟨_, σ, S.filter (fun x => x != c1 && x != u1 && x != v1), hstepA, hS'prop, ?_⟩
    change renamePos σ.toFun (demoteBy _ (removeDead ((splitKeep uA u1).2 ++ (splitKeep vA v1).2)
      (rPreA ++ (((splitKeep vA v1).1 ++ pSufA ++ pPreA ++ (splitKeep uA u1).1 ++ [c1]) :: o1A) ::
        (((splitKeep uA u1).1 ++ pMidA ++ (splitKeep vA v1).1 ++ [c1]) :: o2A) :: rSufA))) = _
    rw [hdem_eq]
    have hhrPre : demoteBy S rPreA = rPre := hrPre
    have hhrSuf : demoteBy S rSufA = rSuf := hrSuf
    have hho1 : renameRegion (demoteFn S) o1A = o1 := ho1
    have hho2 : renameRegion (demoteFn S) o2A = o2 := ho2
    rw [hhrPre, hhrSuf, hho1, hho2, hpPre, hpMid, hpSuf, huA, hvA, renamePos_removeDead]
    let regB := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
    have hregB : regB ∈ rPre ++ regB :: rSuf := by simp
    have hσ_u : σ.toFun u = u := hσ_all regB hregB (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regB]) u (by simp)
    have hσ_v : σ.toFun v = v := hσ_all regB hregB (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regB]) v (by simp)
    have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regB]) x (by simp [hx])
    have hσ_pMid : pMid.map σ.toFun = pMid := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regB]) x (by simp [hx])
    have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx => hσ_all regB hregB (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) (by simp [regB]) x (by simp [hx])
    have hskU := splitKeep_rename σ u u1
    have hskV := splitKeep_rename σ v v1
    rw [hσ_u, hσu] at hskU; rw [hσ_v, hσv] at hskV
    have hσ_rPre : renamePos σ.toFun rPre = rPre := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_all r (by simp [hr]) bd hbd x hx), renamePos_id]
    have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
      rw [renamePos_eq_of_eq_on (g := id) (fun r hr bd hbd x hx => hσ_all r (by simp [hr]) bd hbd x hx), renamePos_id]
    have hσ_o1 : renameRegion σ.toFun o1 = o1 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
      rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
      · exact hσ_all regB hregB bd (by simp [regB, h1]) x hx
      · exact hσ_all regB hregB bd (by simp [regB, h2]) x hx
    have hσ_o2 : renameRegion σ.toFun o2 = o2 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
      rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
      · exact hσ_all regB hregB bd (by simp [regB, h1]) x hx
      · exact hσ_all regB hregB bd (by simp [regB, h2]) x hx
    have hu1 : (splitKeep u u1).1.map σ.toFun = (splitKeep u uNew).1 := by simpa using (congrArg Prod.fst hskU).symm
    have hu2 : (splitKeep u u1).2.map σ.toFun = (splitKeep u uNew).2 := by simpa using (congrArg Prod.snd hskU).symm
    have hv1 : (splitKeep v v1).1.map σ.toFun = (splitKeep v vNew).1 := by simpa using (congrArg Prod.fst hskV).symm
    have hv2 : (splitKeep v v1).2.map σ.toFun = (splitKeep v vNew).2 := by simpa using (congrArg Prod.snd hskV).symm
    change removeDead (((splitKeep u u1).2 ++ (splitKeep v v1).2).map σ.toFun) _ =
      removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2) _
    rw [List.map_append, hu2, hv2]
    congr 1
    rw [renamePos_append, renamePos_cons, renamePos_cons, hσ_rPre, hσ_rSuf]
    simp only [renameRegion, List.map_cons, renameBoundary, List.map_append, List.map_nil,
      hσ_pSuf, hσ_pPre, hσ_pMid, hu1, hv1, hσc]
    rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1,
      show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
    rfl

private theorem demoteBy_bisim (p : Pos) (S : List Nat)
    (hS : ∀ v ∈ S, v ≥ 3 ∧ occPos p v ≤ 1) : PosBisim p (demoteBy S p) := by
  let R : Pos → Pos → Prop := fun a b =>
    ∃ (π : VertPerm) (T : List Nat),
      (∀ v ∈ T, v ≥ 3 ∧ occPos a v ≤ 1) ∧ renamePos π.toFun (demoteBy T a) = b
  refine ⟨R, ⟨?_, ?_⟩, vpId, S, hS, by simp [vpId, renamePos_id]⟩
  · rintro a b a' ⟨π, T, hT, rfl⟩ hstep
    obtain ⟨b1', T', hb1', hT', hdem⟩ := RawStep_demote_fwd hT hstep
    refine ⟨renamePos π.toFun b1', RawStep_rename π hb1', π, T', hT', ?_⟩
    rw [hdem]
  · rintro a b b' ⟨π, T, hT, rfl⟩ hstep
    have hstep0 : RawStep (demoteBy T a) (renamePos π.invFun b') := by
      have h1 := RawStep_rename (vpSymm π) hstep
      simpa [vpSymm, renamePos_inv] using h1
    obtain ⟨a', σ, T', ha', hT', hren⟩ := RawStep_demote_bwd hT hstep0
    refine ⟨a', ha', vpComp π σ, T', hT', ?_⟩
    calc renamePos (vpComp π σ).toFun (demoteBy T' a')
        = renamePos π.toFun (renamePos σ.toFun (demoteBy T' a')) := renamePos_comp π.toFun σ.toFun _
      _ = renamePos π.toFun (renamePos π.invFun b') := congrArg (renamePos π.toFun) hren
      _ = b' := by
          rw [← renamePos_comp]
          have hid : (fun x => π.toFun (π.invFun x)) = id := funext π.right_inv
          rw [hid, renamePos_id]

theorem demoteSingletons_bisim (p : Pos) : PosBisim p (demoteSingletons p) := by
  let S := (pairedVerts p).filter (fun v => countOcc p v == 1)
  have hS : ∀ v ∈ S, v ≥ 3 ∧ occPos p v ≤ 1 := by
    intro v hv
    have ⟨hpv, hcnt⟩ := List.mem_filter.mp hv
    obtain ⟨_, _, _, _, _, hv3⟩ := mem_pairedVerts_iff.mp hpv
    have h1 : countOcc p v = 1 := beq_iff_eq.mp hcnt
    rw [countOcc_eq_occPos] at h1
    exact ⟨hv3, by omega⟩
  have heq : demoteSingletons p = demoteBy S p := by
    unfold demoteSingletons demoteBy renamePos renameRegion renameBoundary
    apply List.map_congr_left; intro r hr
    apply List.map_congr_left; intro b hb
    apply List.map_congr_left; intro v hv
    unfold demoteFn vLONE
    by_cases hv3 : v ≥ 3
    · by_cases hc1 : countOcc p v = 1
      · have hmem : v ∈ S := List.mem_filter.mpr
          ⟨mem_pairedVerts_iff.mpr ⟨r, hr, b, hb, hv, hv3⟩, beq_iff_eq.mpr hc1⟩
        have hcont : S.contains v = true := List.contains_iff_mem.mpr hmem
        simp only [decide_eq_true hv3, beq_iff_eq.mpr hc1, Bool.and_self, ↓reduceIte, hcont]
      · have hnot : v ∉ S := fun hm => hc1 (beq_iff_eq.mp (List.mem_filter.mp hm).2)
        have hcfalse : S.contains v = false := by
          cases hc' : S.contains v with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hnot
        simp only [decide_eq_true hv3, beq_false_of_ne hc1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcfalse]
    · have hnot : v ∉ S := fun hm => hv3 (hS v hm).1
      have hcfalse : S.contains v = false := by
        cases hc' : S.contains v with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc') hnot
      simp only [decide_eq_false hv3, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcfalse]
  rw [heq]
  exact demoteBy_bisim p S hS

/-! ### 4. Structural Equivalence, `relabelPos_bisim`, and `normalizePos_bisim` -/

/-! #### 4.1 Cyclic Rotations (`BoundRot`) & Region Structural Equivalence (`RegionEquiv`) -/

private def BoundRot (b1 b2 : Boundary) : Prop :=
  ∃ x y, b1 = x ++ y ∧ b2 = y ++ x

private theorem BoundRot.refl (b : Boundary) : BoundRot b b :=
  ⟨[], b, rfl, by simp⟩

private theorem BoundRot.symm {b1 b2 : Boundary} (h : BoundRot b1 b2) : BoundRot b2 b1 := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  exact ⟨y, x, rfl, rfl⟩

private theorem BoundRot.step {x : Vertex} {xs : Boundary} :
    BoundRot (x :: xs) (xs ++ [x]) :=
  ⟨[x], xs, rfl, rfl⟩

private theorem list_append_eq_append_cases {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) :
    (∃ t, a = c ++ t ∧ d = t ++ b) ∨ (∃ t, c = a ++ t ∧ b = t ++ d) := by
  induction a generalizing c with
  | nil => exact Or.inr ⟨c, rfl, by simpa using h⟩
  | cons x xs ih =>
    cases c with
    | nil => exact Or.inl ⟨x :: xs, rfl, by simpa using h.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      rcases ih htail with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact Or.inl ⟨t, rfl, rfl⟩
      · exact Or.inr ⟨t, rfl, rfl⟩

private theorem BoundRot.trans {b1 b2 b3 : Boundary} (h1 : BoundRot b1 b2) (h2 : BoundRot b2 b3) :
    BoundRot b1 b3 := by
  obtain ⟨x1, y1, rfl, h12⟩ := h1
  obtain ⟨x2, y2, h21, rfl⟩ := h2
  have heq : y1 ++ x1 = x2 ++ y2 := h12.symm.trans h21
  rcases list_append_eq_append_cases heq with ⟨t, hy1, hy2⟩ | ⟨t, hx2, hx1⟩
  · exact ⟨x1 ++ x2, t, by rw [hy1]; simp [List.append_assoc], by rw [hy2]; simp [List.append_assoc]⟩
  · exact ⟨t, y2 ++ y1, by rw [hx1]; simp [List.append_assoc], by rw [hx2]; simp [List.append_assoc]⟩

private theorem BoundRot.mem_iff {b1 b2 : Boundary} (h : BoundRot b1 b2) {v : Vertex} :
    v ∈ b1 ↔ v ∈ b2 := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  simp [List.mem_append, Or.comm]

private theorem BoundRot.reverse {b1 b2 : Boundary} (h : BoundRot b1 b2) :
    BoundRot b1.reverse b2.reverse := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  exact ⟨y.reverse, x.reverse, by simp [List.reverse_append], by simp [List.reverse_append]⟩

private theorem BoundRot.removeDead (dead : List Nat) {b1 b2 : Boundary} (h : BoundRot b1 b2) :
    BoundRot (removeDeadBoundary dead b1) (removeDeadBoundary dead b2) := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  exact ⟨removeDeadBoundary dead x, removeDeadBoundary dead y,
    by simp [removeDeadBoundary, List.filter_append],
    by simp [removeDeadBoundary, List.filter_append]⟩

private theorem BoundRot.eq_nil_iff {b1 b2 : Boundary} (h : BoundRot b1 b2) :
    b1 = [] ↔ b2 = [] := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  simp [List.append_eq_nil_iff, And.comm]

private theorem BoundRot.length_eq {b1 b2 : Boundary} (h : BoundRot b1 b2) :
    b1.length = b2.length := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  simp [Nat.add_comm]

private theorem BoundRot.split1 {pPre pSuf b' : Boundary} {u : Vertex}
    (h : BoundRot (pPre ++ [u] ++ pSuf) b') :
    ∃ pPre' pSuf', b' = pPre' ++ [u] ++ pSuf' ∧ pSuf' ++ pPre' = pSuf ++ pPre := by
  obtain ⟨x, y, heq, rfl⟩ := h
  have heq' : x ++ y = pPre ++ ([u] ++ pSuf) := by rw [← heq]; simp [List.append_assoc]
  rcases list_append_eq_append_cases heq' with ⟨t, hx, hd⟩ | ⟨t, hpPre, hy⟩
  · cases t with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hx hd
      exact ⟨[], pSuf ++ pPre, by rw [← hd, hx]; simp, by simp⟩
    | cons z zs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hd
      obtain ⟨rfl, hsuf⟩ := hd
      exact ⟨y ++ pPre, zs, by rw [hx]; simp [List.append_assoc], by rw [hsuf]; simp [List.append_assoc]⟩
  · exact ⟨t, pSuf ++ x, by rw [hy]; simp [List.append_assoc], by rw [hpPre]; simp [List.append_assoc]⟩

private theorem BoundRot.split2 {pPre pMid pSuf b' : Boundary} {u v : Vertex}
    (h : BoundRot (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) b') :
    (∃ pPre' pSuf', b' = pPre' ++ [u] ++ pMid ++ [v] ++ pSuf' ∧ pSuf' ++ pPre' = pSuf ++ pPre) ∨
    (∃ pPre' pSuf', b' = pPre' ++ [v] ++ (pSuf ++ pPre) ++ [u] ++ pSuf' ∧ pSuf' ++ pPre' = pMid) := by
  have h1 : BoundRot (pPre ++ [u] ++ (pMid ++ [v] ++ pSuf)) b' := by
    simpa [List.append_assoc] using h
  obtain ⟨pPre1, pSuf1, hb', hrot1⟩ := BoundRot.split1 h1
  -- pSuf1 ++ pPre1 = (pMid ++ [v] ++ pSuf) ++ pPre = pMid ++ [v] ++ (pSuf ++ pPre)
  have heq : pSuf1 ++ pPre1 = pMid ++ ([v] ++ (pSuf ++ pPre)) := by
    rw [hrot1]; simp [List.append_assoc]
  rcases list_append_eq_append_cases heq with ⟨t, rfl, hd⟩ | ⟨t, rfl, hb⟩
  · -- pSuf1 = pMid ++ t, [v] ++ (pSuf ++ pPre) = t ++ pPre1
    cases t with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hd hb' ⊢
      -- pPre1 = [v] ++ (pSuf ++ pPre), pSuf1 = pMid
      right
      exact ⟨[], pMid, by rw [hb', ← hd]; simp [List.append_assoc], by simp⟩
    | cons z zs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hd
      obtain ⟨rfl, hsuf⟩ := hd
      -- pSuf1 = pMid ++ [v] ++ zs, zs ++ pPre1 = pSuf ++ pPre
      left
      exact ⟨pPre1, zs, by rw [hb']; simp [List.append_assoc], hsuf.symm⟩
  · -- pMid = pSuf1 ++ t, pPre1 = t ++ ([v] ++ (pSuf ++ pPre))
    right
    exact ⟨t, pSuf1, by rw [hb', hb]; simp [List.append_assoc], by simp⟩

private inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : ListRel R [] []
  | cons {a b : α} {as bs : List α} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.refl {α : Type} {R : α → α → Prop} (hr : ∀ x, R x x) :
    ∀ l : List α, ListRel R l l
  | [] => ListRel.nil
  | x :: xs => ListRel.cons (hr x) (ListRel.refl hr xs)

private theorem ListRel.append {α : Type} {R : α → α → Prop} {l1 l2 r1 r2 : List α}
    (h1 : ListRel R l1 l2) (h2 : ListRel R r1 r2) : ListRel R (l1 ++ r1) (l2 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact ListRel.cons hab ih

private theorem ListRel.take {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h : ListRel R l1 l2) (n : Nat) : ListRel R (l1.take n) (l2.take n) := by
  induction h generalizing n with
  | nil => simp [ListRel.nil]
  | cons hab _ ih =>
    cases n with
    | zero => exact ListRel.nil
    | succ k => exact ListRel.cons hab (ih k)

private theorem ListRel.drop {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h : ListRel R l1 l2) (n : Nat) : ListRel R (l1.drop n) (l2.drop n) := by
  induction h generalizing n with
  | nil => simp [ListRel.nil]
  | cons hab htail ih =>
    cases n with
    | zero => exact ListRel.cons hab htail
    | succ k => exact ih k

private theorem ListRel.map_right {α : Type} {R : α → α → Prop} {f : α → α} (hf : ∀ x, R x (f x)) :
    ∀ l : List α, ListRel R l (l.map f)
  | [] => ListRel.nil
  | x :: xs => ListRel.cons (hf x) (ListRel.map_right hf xs)

private def RegionSameOrient (r1 r2 : Region) : Prop :=
  ∃ r', r1.Perm r' ∧ ListRel BoundRot r' r2

private theorem RegionSameOrient.refl (r : Region) : RegionSameOrient r r :=
  ⟨r, List.Perm.refl r, ListRel.refl BoundRot.refl r⟩

private theorem ListRel.symm {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a)
    {l1 l2 : List α} (h : ListRel R l1 l2) : ListRel R l2 l1 := by
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (hs _ _ hab) ih

private theorem ListRel.trans {α : Type} {R : α → α → Prop} (ht : ∀ a b c, R a b → R b c → R a c)
    {l1 l2 l3 : List α} (h1 : ListRel R l1 l2) (h2 : ListRel R l2 l3) :
    ListRel R l1 l3 := by
  induction h1 generalizing l3 with
  | nil => cases h2; exact ListRel.nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' => exact ListRel.cons (ht _ _ _ hab hbc) (ih h2')

private theorem ListRel_perm_left {α : Type} {R : α → α → Prop} {l1 l2 l3 : List α}
    (hp : l1.Perm l2) (hf : ListRel R l2 l3) :
    ∃ l2', ListRel R l1 l2' ∧ l2'.Perm l3 := by
  induction hp generalizing l3 with
  | nil => cases hf; exact ⟨[], ListRel.nil, List.Perm.nil⟩
  | cons x _ ih =>
    cases hf with
    | cons hxy hf' =>
      obtain ⟨l2', hf1, hp1⟩ := ih hf'
      exact ⟨_ :: l2', ListRel.cons hxy hf1, List.Perm.cons _ hp1⟩
  | swap x y l =>
    cases hf with
    | cons h1 hf1 =>
      cases hf1 with
      | cons h2 hf2 =>
        exact ⟨_ :: _ :: _, ListRel.cons h2 (ListRel.cons h1 hf2), List.Perm.swap _ _ _⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨m, hfm, hpm⟩ := ih2 hf
    obtain ⟨k, hfk, hpk⟩ := ih1 hfm
    exact ⟨k, hfk, hpk.trans hpm⟩

private theorem RegionSameOrient.symm {r1 r2 : Region} (h : RegionSameOrient r1 r2) :
    RegionSameOrient r2 r1 := by
  obtain ⟨r', hp, hf⟩ := h
  obtain ⟨r'', hf', hp'⟩ := ListRel_perm_left hp hf
  exact ⟨r'', hp'.symm, ListRel.symm (fun _ _ => BoundRot.symm) hf'⟩

private theorem RegionSameOrient.trans {r1 r2 r3 : Region}
    (h1 : RegionSameOrient r1 r2) (h2 : RegionSameOrient r2 r3) :
    RegionSameOrient r1 r3 := by
  obtain ⟨m1, hp1, hf1⟩ := h1
  obtain ⟨m2, hp2, hf2⟩ := h2
  obtain ⟨k, hfk, hpk⟩ := ListRel_perm_left hp2.symm (ListRel.symm (fun _ _ => BoundRot.symm) hf1)
  have hfk' : ListRel BoundRot k m2 := ListRel.symm (fun _ _ => BoundRot.symm) hfk
  exact ⟨k, hp1.trans hpk.symm, ListRel.trans (R := BoundRot) (fun _ _ _ => BoundRot.trans) hfk' hf2⟩

private theorem RegionSameOrient.of_perm {r1 r2 : Region} (h : r1.Perm r2) :
    RegionSameOrient r1 r2 :=
  ⟨r2, h, ListRel.refl BoundRot.refl r2⟩

private theorem RegionSameOrient.cons {b1 b2 : Boundary} {r1 r2 : Region}
    (hb : BoundRot b1 b2) (hr : RegionSameOrient r1 r2) :
    RegionSameOrient (b1 :: r1) (b2 :: r2) := by
  obtain ⟨r', hp, hf⟩ := hr
  exact ⟨b1 :: r', List.Perm.cons b1 hp, ListRel.cons hb hf⟩

private theorem RegionSameOrient.append {r1 r2 s1 s2 : Region}
    (h1 : RegionSameOrient r1 r2) (h2 : RegionSameOrient s1 s2) :
    RegionSameOrient (r1 ++ s1) (r2 ++ s2) := by
  obtain ⟨r', hp1, hf1⟩ := h1
  obtain ⟨s', hp2, hf2⟩ := h2
  exact ⟨r' ++ s', hp1.append hp2, hf1.append hf2⟩

private theorem RegionSameOrient.reverse {r1 r2 : Region} (h : RegionSameOrient r1 r2) :
    RegionSameOrient (r1.map List.reverse) (r2.map List.reverse) := by
  obtain ⟨r', hp, hf⟩ := h
  refine ⟨r'.map List.reverse, hp.map List.reverse, ?_⟩
  clear hp
  induction hf with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons hab.reverse ih

private theorem RegionSameOrient.removeDead (dead : List Nat) {r1 r2 : Region}
    (h : RegionSameOrient r1 r2) :
    RegionSameOrient (removeDeadRegion dead r1) (removeDeadRegion dead r2) := by
  obtain ⟨r', hp, hf⟩ := h
  refine ⟨removeDeadRegion dead r', hp.map (removeDeadBoundary dead), ?_⟩
  clear hp
  induction hf with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (hab.removeDead dead) ih

private theorem RegionSameOrient.pairedVerts_iff {r1 r2 : Region} (h : RegionSameOrient r1 r2) {v : Nat} :
    v ∈ regionPairedVerts r1 ↔ v ∈ regionPairedVerts r2 := by
  obtain ⟨r', hp, hf⟩ := h
  have h1 : v ∈ regionPairedVerts r1 ↔ v ∈ regionPairedVerts r' := by
    simp only [regionPairedVerts, boundaryPairedVerts, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨b, hb, hvb, hv3⟩; exact ⟨b, hp.subset hb, hvb, hv3⟩
    · rintro ⟨b, hb, hvb, hv3⟩; exact ⟨b, hp.symm.subset hb, hvb, hv3⟩
  rw [h1]
  clear hp h1
  have haux : ∀ {l1 l2 : Region}, ListRel BoundRot l1 l2 → (v ∈ regionPairedVerts l1 ↔ v ∈ regionPairedVerts l2) := by
    intro l1 l2 hlr
    induction hlr with
    | nil => rfl
    | cons hab _ ih =>
      have hcons : ∀ (b : Boundary) (bs : Region), v ∈ regionPairedVerts (b :: bs) ↔ (v ∈ b ∧ v ≥ 3) ∨ v ∈ regionPairedVerts bs := by
        intro b bs; simp [regionPairedVerts, boundaryPairedVerts]
      rw [hcons, hcons, hab.mem_iff, ih]
  exact haux hf

private def RegionEquiv (r1 r2 : Region) : Prop :=
  RegionSameOrient r1 r2 ∨ RegionSameOrient (r1.map List.reverse) r2

private theorem map_reverse_reverse (r : Region) : (r.map List.reverse).map List.reverse = r := by
  rw [List.map_map]
  exact list_map_eq_self fun b _ => List.reverse_reverse b

private theorem RegionEquiv.refl (r : Region) : RegionEquiv r r :=
  Or.inl (RegionSameOrient.refl r)

private theorem RegionEquiv.symm {r1 r2 : Region} (h : RegionEquiv r1 r2) : RegionEquiv r2 r1 := by
  rcases h with h1 | h2
  · exact Or.inl h1.symm
  · right
    have := h2.reverse
    rw [map_reverse_reverse] at this
    exact this.symm

private theorem RegionEquiv.trans {r1 r2 r3 : Region} (h1 : RegionEquiv r1 r2) (h2 : RegionEquiv r2 r3) :
    RegionEquiv r1 r3 := by
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · exact Or.inl (ha.trans hb)
  · exact Or.inr (ha.reverse.trans hb)
  · exact Or.inr (ha.trans hb)
  · left
    have := ha.reverse.trans hb
    rw [map_reverse_reverse] at this
    exact this

private theorem removeDeadRegion_reverse (dead : List Nat) (r : Region) :
    removeDeadRegion dead (r.map List.reverse) = (removeDeadRegion dead r).map List.reverse := by
  unfold removeDeadRegion removeDeadBoundary
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro b _
  dsimp only [Function.comp_def]
  exact List.filter_reverse

private theorem RegionEquiv.removeDead (dead : List Nat) {r1 r2 : Region} (h : RegionEquiv r1 r2) :
    RegionEquiv (removeDeadRegion dead r1) (removeDeadRegion dead r2) := by
  rcases h with h1 | h2
  · exact Or.inl (h1.removeDead dead)
  · right
    rw [← removeDeadRegion_reverse]
    exact h2.removeDead dead

private theorem RegionEquiv.pairedVerts_iff {r1 r2 : Region} (h : RegionEquiv r1 r2) {v : Nat} :
    v ∈ regionPairedVerts r1 ↔ v ∈ regionPairedVerts r2 := by
  rcases h with h1 | h2
  · exact h1.pairedVerts_iff
  · rw [← h2.pairedVerts_iff]
    simp only [regionPairedVerts, boundaryPairedVerts, List.mem_flatMap, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨b, hb, hvb, hv3⟩
      exact ⟨b.reverse, ⟨b, hb, rfl⟩, List.mem_reverse.mpr hvb, hv3⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, hvb, hv3⟩
      exact ⟨b, hb, List.mem_reverse.mp hvb, hv3⟩

private def PosStructEquiv (p1 p2 : Pos) : Prop :=
  ∃ p', p1.Perm p' ∧ ListRel RegionEquiv p' p2

private theorem PosStructEquiv.refl (p : Pos) : PosStructEquiv p p :=
  ⟨p, List.Perm.refl p, ListRel.refl RegionEquiv.refl p⟩

private theorem PosStructEquiv.symm {p1 p2 : Pos} (h : PosStructEquiv p1 p2) : PosStructEquiv p2 p1 := by
  obtain ⟨p', hp, hf⟩ := h
  obtain ⟨p'', hf', hp'⟩ := ListRel_perm_left hp hf
  exact ⟨p'', hp'.symm, ListRel.symm (R := RegionEquiv) (fun _ _ => RegionEquiv.symm) hf'⟩

private theorem PosStructEquiv.removeDead (dead : List Nat) {p1 p2 : Pos} (h : PosStructEquiv p1 p2) :
    PosStructEquiv (PlanarSemantics.removeDead dead p1) (PlanarSemantics.removeDead dead p2) := by
  obtain ⟨p', hp, hf⟩ := h
  refine ⟨PlanarSemantics.removeDead dead p', hp.map (removeDeadRegion dead), ?_⟩
  clear hp
  induction hf with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (hab.removeDead dead) ih

private theorem PosStructEquiv.freshIn_iff {p1 p2 : Pos} (h : PosStructEquiv p1 p2) {w : Nat} :
    FreshIn w p1 ↔ FreshIn w p2 := by
  obtain ⟨p', hp, hf⟩ := h
  suffices ∀ v, v ∈ pairedVerts p1 ↔ v ∈ pairedVerts p2 by
    unfold FreshIn; rw [this w]
  intro v
  have h1 : v ∈ pairedVerts p1 ↔ v ∈ pairedVerts p' := by
    simp only [pairedVerts, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, hv⟩; exact ⟨r, hp.subset hr, hv⟩
    · rintro ⟨r, hr, hv⟩; exact ⟨r, hp.symm.subset hr, hv⟩
  rw [h1]
  have haux : ∀ {l1 l2 : Pos}, ListRel RegionEquiv l1 l2 → (v ∈ pairedVerts l1 ↔ v ∈ pairedVerts l2) := by
    intro l1 l2 hlr
    induction hlr with
    | nil => rfl
    | cons hab _ ih =>
      have hcons : ∀ (r : Region) (rs : Pos), v ∈ pairedVerts (r :: rs) ↔ v ∈ regionPairedVerts r ∨ v ∈ pairedVerts rs := by
        intro r rs; simp [pairedVerts]
      rw [hcons, hcons, hab.pairedVerts_iff, ih]
  exact haux hf

private theorem ListRel_split_at {α : Type} {R : α → α → Prop} {l1 l2 pre1 suf1 : List α} {x : α}
    (hf : ListRel R l1 l2) (heq : l1 = pre1 ++ x :: suf1) :
    ∃ pre2 y suf2, l2 = pre2 ++ y :: suf2 ∧ R x y ∧
      ListRel R (pre1 ++ suf1) (pre2 ++ suf2) := by
  induction hf generalizing pre1 with
  | nil => cases pre1 <;> simp at heq
  | cons hab htail ih =>
    cases pre1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨[], _, _, rfl, hab, htail⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, ht⟩ := heq
      obtain ⟨pre2, y, suf2, rfl, hxy, hrest⟩ := ih ht
      exact ⟨_ :: pre2, y, suf2, rfl, hxy, ListRel.cons hab hrest⟩

private theorem perm_split_elem {α : Type} {l1 l2 pre suf : List α} {x : α}
    (hp : l1.Perm l2) (heq : l1 = pre ++ x :: suf) :
    ∃ pre' suf', l2 = pre' ++ x :: suf' ∧ (pre ++ suf).Perm (pre' ++ suf') := by
  have hmem : x ∈ l2 := hp.subset (by rw [heq]; simp)
  obtain ⟨pre', suf', hl2⟩ := List.append_of_mem hmem
  refine ⟨pre', suf', hl2, ?_⟩
  have h1 : (x :: (pre ++ suf)).Perm l1 := by rw [heq]; exact List.perm_middle.symm
  have h2 : l2.Perm (x :: (pre' ++ suf')) := by rw [hl2]; exact List.perm_middle
  exact (List.perm_cons x).mp ((h1.trans hp).trans h2)

private theorem PosStructEquiv.split_at {p1 p2 rPre rSuf : Pos} {r1 : Region}
    (h : PosStructEquiv p1 p2) (heq : p1 = rPre ++ r1 :: rSuf) :
    ∃ rPre2 r2 rSuf2, p2 = rPre2 ++ r2 :: rSuf2 ∧ RegionEquiv r1 r2 ∧
      PosStructEquiv (rPre ++ rSuf) (rPre2 ++ rSuf2) := by
  obtain ⟨p', hp, hf⟩ := h
  obtain ⟨pre', suf', hp', hrestP⟩ := perm_split_elem hp heq
  obtain ⟨rPre2, r2, rSuf2, hp2, hreq, hrestF⟩ := ListRel_split_at hf hp'
  exact ⟨rPre2, r2, rSuf2, hp2, hreq, ⟨pre' ++ suf', hrestP, hrestF⟩⟩

private theorem PosStructEquiv.insert1 {rPre1 rSuf1 rPre2 rSuf2 : Pos} {r1 r2 : Region}
    (hrest : PosStructEquiv (rPre1 ++ rSuf1) (rPre2 ++ rSuf2)) (hr : RegionEquiv r1 r2) :
    PosStructEquiv (rPre1 ++ r1 :: rSuf1) (rPre2 ++ r2 :: rSuf2) := by
  obtain ⟨p', hp, hf⟩ := hrest
  have hsplit : p' = p'.take rPre2.length ++ p'.drop rPre2.length := (List.take_append_drop _ _).symm
  have hf1 : ListRel RegionEquiv (p'.take rPre2.length) rPre2 := by
    have h := ListRel.take hf rPre2.length
    have : (rPre2 ++ rSuf2).take rPre2.length = rPre2 := by simp
    rwa [this] at h
  have hf2 : ListRel RegionEquiv (p'.drop rPre2.length) rSuf2 := by
    have h := ListRel.drop hf rPre2.length
    have : (rPre2 ++ rSuf2).drop rPre2.length = rSuf2 := by simp
    rwa [this] at h
  refine ⟨p'.take rPre2.length ++ r1 :: p'.drop rPre2.length, ?_, hf1.append (ListRel.cons hr hf2)⟩
  have h1 : (rPre1 ++ r1 :: rSuf1).Perm (r1 :: (rPre1 ++ rSuf1)) := List.perm_middle
  have h2 : (r1 :: (rPre1 ++ rSuf1)).Perm (r1 :: p') := List.Perm.cons r1 hp
  have h3 : (r1 :: p').Perm (p'.take rPre2.length ++ r1 :: p'.drop rPre2.length) := by
    have hm : (r1 :: (p'.take rPre2.length ++ p'.drop rPre2.length)).Perm
        (p'.take rPre2.length ++ r1 :: p'.drop rPre2.length) := List.perm_middle.symm
    rwa [← hsplit] at hm
  exact (h1.trans h2).trans h3

private theorem PosStructEquiv.insert2 {rPre1 rSuf1 rPre2 rSuf2 : Pos} {a1 b1 a2 b2 : Region}
    (hrest : PosStructEquiv (rPre1 ++ rSuf1) (rPre2 ++ rSuf2))
    (ha : RegionEquiv a1 a2) (hb : RegionEquiv b1 b2) :
    PosStructEquiv (rPre1 ++ a1 :: b1 :: rSuf1) (rPre2 ++ a2 :: b2 :: rSuf2) := by
  have h1 : PosStructEquiv (rPre1 ++ b1 :: rSuf1) (rPre2 ++ b2 :: rSuf2) :=
    PosStructEquiv.insert1 hrest hb
  have h2 := PosStructEquiv.insert1 (rPre1 := rPre1) (rSuf1 := b1 :: rSuf1)
    (rPre2 := rPre2) (rSuf2 := b2 :: rSuf2) h1 ha
  exact h2

private theorem PosStructEquiv.insert2_swap {rPre1 rSuf1 rPre2 rSuf2 : Pos} {a1 b1 a2 b2 : Region}
    (hrest : PosStructEquiv (rPre1 ++ rSuf1) (rPre2 ++ rSuf2))
    (ha : RegionEquiv a1 b2) (hb : RegionEquiv b1 a2) :
    PosStructEquiv (rPre1 ++ a1 :: b1 :: rSuf1) (rPre2 ++ a2 :: b2 :: rSuf2) := by
  have h1 := PosStructEquiv.insert2 hrest hb ha
  obtain ⟨p', hp, hf⟩ := h1
  refine ⟨p', (List.Perm.append_left rPre1 (List.Perm.swap b1 a1 rSuf1)).trans hp, hf⟩

private theorem RegionSameOrient.split1 {r1 r2 bPre bSuf : Region} {bp : Boundary}
    (h : RegionSameOrient r1 r2) (heq : r1 = bPre ++ bp :: bSuf) :
    ∃ bPre2 bp2 bSuf2, r2 = bPre2 ++ bp2 :: bSuf2 ∧ BoundRot bp bp2 ∧
      RegionSameOrient (bPre ++ bSuf) (bPre2 ++ bSuf2) := by
  obtain ⟨r', hp, hf⟩ := h
  obtain ⟨pre', suf', hr', hrestP⟩ := perm_split_elem hp heq
  obtain ⟨bPre2, bp2, bSuf2, hr2, hrot, hrestF⟩ := ListRel_split_at hf hr'
  exact ⟨bPre2, bp2, bSuf2, hr2, hrot, ⟨pre' ++ suf', hrestP, hrestF⟩⟩

private theorem RegionSameOrient.split2 {r1 r2 bPre bMid bSuf : Region} {bp bq : Boundary}
    (h : RegionSameOrient r1 r2) (heq : r1 = bPre ++ bp :: bMid ++ bq :: bSuf) :
    (∃ bPre2 bp2 bMid2 bq2 bSuf2, r2 = bPre2 ++ bp2 :: bMid2 ++ bq2 :: bSuf2 ∧
      BoundRot bp bp2 ∧ BoundRot bq bq2 ∧
      RegionSameOrient (bPre ++ bMid ++ bSuf) (bPre2 ++ bMid2 ++ bSuf2)) ∨
    (∃ bPre2 bq2 bMid2 bp2 bSuf2, r2 = bPre2 ++ bq2 :: bMid2 ++ bp2 :: bSuf2 ∧
      BoundRot bp bp2 ∧ BoundRot bq bq2 ∧
      RegionSameOrient (bPre ++ bMid ++ bSuf) (bPre2 ++ bMid2 ++ bSuf2)) := by
  have heq1 : r1 = bPre ++ bp :: (bMid ++ bq :: bSuf) := by rw [heq]; simp [List.append_assoc]
  obtain ⟨bPre2, bp2, rest2, hr2, hrotP, hrest⟩ := RegionSameOrient.split1 h heq1
  have heq2 : bPre ++ (bMid ++ bq :: bSuf) = (bPre ++ bMid) ++ bq :: bSuf := by simp [List.append_assoc]
  obtain ⟨preQ, bq2, sufQ, hrest2, hrotQ, hrest3⟩ := RegionSameOrient.split1 hrest heq2
  -- bPre2 ++ rest2 = preQ ++ bq2 :: sufQ
  rcases list_append_eq_append_cases hrest2 with ⟨t, hbPre2, hsufQ⟩ | ⟨t, hpreQ, hrest2'⟩
  · -- bPre2 = preQ ++ t, bq2 :: sufQ = t ++ rest2
    cases t with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hbPre2 hsufQ
      -- rest2 = bq2 :: sufQ, bPre2 = preQ
      left
      refine ⟨bPre2, bp2, [], bq2, sufQ, ?_, hrotP, hrotQ, ?_⟩
      · rw [hr2, ← hsufQ]; simp
      · simpa [hbPre2] using hrest3
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hsufQ
      obtain ⟨rfl, hsufQ'⟩ := hsufQ
      -- bPre2 = preQ ++ bq2 :: zs, sufQ = zs ++ rest2
      right
      refine ⟨preQ, bq2, zs, bp2, rest2, ?_, hrotP, hrotQ, ?_⟩
      · rw [hr2, hbPre2]
      · simpa [hsufQ', List.append_assoc] using hrest3
  · -- preQ = bPre2 ++ t, rest2 = t ++ bq2 :: sufQ
    left
    refine ⟨bPre2, bp2, t, bq2, sufQ, ?_, hrotP, hrotQ, ?_⟩
    · rw [hr2, hrest2']; simp [List.append_assoc]
    · simpa [hpreQ, List.append_assoc] using hrest3

private theorem Bipartition_swap {α : Type} {xs l r : List α} (h : Bipartition xs l r) :
    Bipartition xs r l := by
  induction h with
  | nil => exact Bipartition.nil
  | left _ ih => exact Bipartition.right ih
  | right _ ih => exact Bipartition.left ih

private theorem Bipartition_perm {α : Type} {xs ys l r : List α}
    (hp : xs.Perm ys) (hb : Bipartition xs l r) :
    ∃ l' r', Bipartition ys l' r' ∧ l.Perm l' ∧ r.Perm r' := by
  induction hp generalizing l r with
  | nil => cases hb; exact ⟨[], [], Bipartition.nil, List.Perm.nil, List.Perm.nil⟩
  | cons x _ ih =>
    cases hb with
    | left hb' =>
      obtain ⟨l', r', hb2, hl, hr⟩ := ih hb'
      exact ⟨x :: l', r', Bipartition.left hb2, List.Perm.cons x hl, hr⟩
    | right hb' =>
      obtain ⟨l', r', hb2, hl, hr⟩ := ih hb'
      exact ⟨l', x :: r', Bipartition.right hb2, hl, List.Perm.cons x hr⟩
  | swap x y zs =>
    cases hb with
    | left hb1 =>
      cases hb1 with
      | left hb2 => exact ⟨x :: y :: _, _, Bipartition.left (Bipartition.left hb2), List.Perm.swap x y _, List.Perm.refl _⟩
      | right hb2 => exact ⟨y :: _, x :: _, Bipartition.right (Bipartition.left hb2), List.Perm.refl _, List.Perm.refl _⟩
    | right hb1 =>
      cases hb1 with
      | left hb2 => exact ⟨x :: _, y :: _, Bipartition.left (Bipartition.right hb2), List.Perm.refl _, List.Perm.refl _⟩
      | right hb2 => exact ⟨_, x :: y :: _, Bipartition.right (Bipartition.right hb2), List.Perm.refl _, List.Perm.swap x y _⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨l1, r1, hb1, hl1, hr1⟩ := ih1 hb
    obtain ⟨l2, r2, hb2, hl2, hr2⟩ := ih2 hb1
    exact ⟨l2, r2, hb2, hl1.trans hl2, hr1.trans hr2⟩

private theorem Bipartition_listRel {α : Type} {R : α → α → Prop} {xs ys l r : List α}
    (hf : ListRel R xs ys) (hb : Bipartition xs l r) :
    ∃ l' r', Bipartition ys l' r' ∧ ListRel R l l' ∧ ListRel R r r' := by
  induction hf generalizing l r with
  | nil => cases hb; exact ⟨[], [], Bipartition.nil, ListRel.nil, ListRel.nil⟩
  | cons hab _ ih =>
    cases hb with
    | left hb' =>
      obtain ⟨l', r', hb2, hl, hr⟩ := ih hb'
      exact ⟨_ :: l', r', Bipartition.left hb2, ListRel.cons hab hl, hr⟩
    | right hb' =>
      obtain ⟨l', r', hb2, hl, hr⟩ := ih hb'
      exact ⟨l', _ :: r', Bipartition.right hb2, hl, ListRel.cons hab hr⟩

private theorem Bipartition_regionSameOrient {xs ys o1 o2 : Region}
    (h : RegionSameOrient xs ys) (hb : Bipartition xs o1 o2) :
    ∃ o1' o2', Bipartition ys o1' o2' ∧ RegionSameOrient o1 o1' ∧ RegionSameOrient o2 o2' := by
  obtain ⟨m, hp, hf⟩ := h
  obtain ⟨l1, r1, hb1, hl1, hr1⟩ := Bipartition_perm hp hb
  obtain ⟨l2, r2, hb2, hl2, hr2⟩ := Bipartition_listRel hf hb1
  exact ⟨l2, r2, hb2, ⟨l1, hl1, hl2⟩, ⟨r1, hr1, hr2⟩⟩

private theorem walkMerge_reverse (u : Vertex) (pre suf : Boundary) (uNew : Vertex) :
    walkMerge u suf.reverse pre.reverse uNew =
      ((walkMerge u pre suf uNew).1.reverse, (walkMerge u pre suf uNew).2) := by
  unfold walkMerge
  by_cases h0 : u = 0
  · simp [h0]
  · by_cases h1 : u = 1
    · simp [h1, List.reverse_append, List.append_assoc]
    · by_cases h2 : u = 2
      · simp [h2, List.reverse_append]
      · simp [h0, h1, h2, List.reverse_append]

private theorem splitKeep_reverse (u uNew : Vertex) :
    (splitKeep u uNew).1.reverse = (splitKeep u uNew).1 := by
  unfold splitKeep
  by_cases h1 : u = 1
  · simp [h1]
  · by_cases h3 : u ≥ 3 <;> simp [h1, h3]

private theorem PosStructEquiv.trans {p1 p2 p3 : Pos}
    (h1 : PosStructEquiv p1 p2) (h2 : PosStructEquiv p2 p3) : PosStructEquiv p1 p3 := by
  obtain ⟨m1, hp1, hf1⟩ := h1
  obtain ⟨m2, hp2, hf2⟩ := h2
  obtain ⟨k, hfk, hpk⟩ := ListRel_perm_left hp2.symm (ListRel.symm (fun _ _ => RegionEquiv.symm) hf1)
  have hfk' : ListRel RegionEquiv k m2 := ListRel.symm (fun _ _ => RegionEquiv.symm) hfk
  exact ⟨k, hp1.trans hpk.symm, ListRel.trans (R := RegionEquiv) (fun _ _ _ => RegionEquiv.trans) hfk' hf2⟩

private theorem BoundRot.append_comm (x y : Boundary) : BoundRot (x ++ y) (y ++ x) :=
  ⟨x, y, rfl, rfl⟩

/-- Simulate a `RawStep` on `p1` when `p2` has the active region in `RegionSameOrient`
    and all other regions in `PosStructEquiv`. -/
private theorem RawStep_sameOrient_merge
    {rPre1 rSuf1 rPre2 rSuf2 : Pos} {bPre bMid bSuf r2 : Region}
    {pPre pSuf qPre qSuf : Boundary} {u v c uNew vNew : Vertex}
    (hu0 : u = 0 → pPre = [] ∧ pSuf = [])
    (hv0 : v = 0 → qPre = [] ∧ qSuf = [])
    (hneq : ¬ (u ≥ 3 ∧ u = v))
    (hc : FreshIn c (rPre2 ++ r2 :: rSuf2))
    (huNew : FreshIn uNew (rPre2 ++ r2 :: rSuf2))
    (hvNew : FreshIn vNew (rPre2 ++ r2 :: rSuf2))
    (hcu : c ≠ uNew) (hcv : c ≠ vNew) (huv : uNew ≠ vNew)
    (hso : RegionSameOrient (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) r2)
    (hrest : PosStructEquiv (rPre1 ++ rSuf1) (rPre2 ++ rSuf2)) :
    ∃ p2', RawStep (rPre2 ++ r2 :: rSuf2) p2' ∧
      PosStructEquiv
        (let (walkP, deadP) := walkMerge u pPre pSuf uNew
         let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
         removeDead (deadP ++ deadQ) (rPre1 ++ (bPre ++ bMid ++ bSuf ++ [walkP ++ [c] ++ walkQ ++ [c]]) :: rSuf1))
        p2' := by
  rcases RegionSameOrient.split2 hso rfl with
      ⟨bPre2, bp2, bMid2, bq2, bSuf2, hr2, hrotP, hrotQ, hrestB⟩ |
      ⟨bPre2, bq2, bMid2, bp2, bSuf2, hr2, hrotP, hrotQ, hrestB⟩
  · obtain ⟨pPre2, pSuf2, hbp2, hp_eq⟩ := BoundRot.split1 hrotP
    obtain ⟨qPre2, qSuf2, hbq2, hq_eq⟩ := BoundRot.split1 hrotQ
    subst hbp2 hbq2
    have hu0' : u = 0 → pPre2 = [] ∧ pSuf2 = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 h; subst h1 h2
      have := List.append_eq_nil_iff.mp hp_eq; exact ⟨this.2, this.1⟩
    have hv0' : v = 0 → qPre2 = [] ∧ qSuf2 = [] := by
      intro h; obtain ⟨h1, h2⟩ := hv0 h; subst h1 h2
      have := List.append_eq_nil_iff.mp hq_eq; exact ⟨this.2, this.1⟩
    have hstep2 := hr2 ▸ RawStep.merge rPre2 rSuf2 bPre2 bMid2 bSuf2 pPre2 pSuf2 qPre2 qSuf2
      u v c uNew vNew hu0' hv0' hneq (hr2 ▸ hc) (hr2 ▸ huNew) (hr2 ▸ hvNew) hcu hcv huv
    have hwmP : walkMerge u pPre2 pSuf2 uNew = walkMerge u pPre pSuf uNew := by
      unfold walkMerge
      have h1 : pSuf2 ++ pPre2 ++ [uNew] = pSuf ++ pPre ++ [uNew] := by rw [hp_eq]
      by_cases h0 : u = 0
      · simp [h0]
      · by_cases h1' : u = 1
        · simp [h1', h1]
        · simp [h0, h1', hp_eq]
    have hwmQ : walkMerge v qPre2 qSuf2 vNew = walkMerge v qPre qSuf vNew := by
      unfold walkMerge
      have h1 : qSuf2 ++ qPre2 ++ [vNew] = qSuf ++ qPre ++ [vNew] := by rw [hq_eq]
      by_cases h0 : v = 0
      · simp [h0]
      · by_cases h1' : v = 1
        · simp [h1', h1]
        · simp [h0, h1', hq_eq]
    refine ⟨_, hstep2, ?_⟩
    rw [hwmP, hwmQ]
    apply PosStructEquiv.removeDead
    apply PosStructEquiv.insert1 hrest
    exact Or.inl (hrestB.append (RegionSameOrient.refl _))
  · obtain ⟨pPre2, pSuf2, hbp2, hp_eq⟩ := BoundRot.split1 hrotP
    obtain ⟨qPre2, qSuf2, hbq2, hq_eq⟩ := BoundRot.split1 hrotQ
    subst hbp2 hbq2
    have hu0' : u = 0 → pPre2 = [] ∧ pSuf2 = [] := by
      intro h; obtain ⟨h1, h2⟩ := hu0 h; subst h1 h2
      have := List.append_eq_nil_iff.mp hp_eq; exact ⟨this.2, this.1⟩
    have hv0' : v = 0 → qPre2 = [] ∧ qSuf2 = [] := by
      intro h; obtain ⟨h1, h2⟩ := hv0 h; subst h1 h2
      have := List.append_eq_nil_iff.mp hq_eq; exact ⟨this.2, this.1⟩
    have hneq' : ¬ (v ≥ 3 ∧ v = u) := fun ⟨hv3, hvu⟩ => hneq ⟨hvu ▸ hv3, hvu.symm⟩
    have hstep2 := hr2 ▸ RawStep.merge rPre2 rSuf2 bPre2 bMid2 bSuf2 qPre2 qSuf2 pPre2 pSuf2
      v u c vNew uNew hv0' hu0' hneq' (hr2 ▸ hc) (hr2 ▸ hvNew) (hr2 ▸ huNew) hcv hcu huv.symm
    have hwmP : walkMerge u pPre2 pSuf2 uNew = walkMerge u pPre pSuf uNew := by
      unfold walkMerge
      have h1 : pSuf2 ++ pPre2 ++ [uNew] = pSuf ++ pPre ++ [uNew] := by rw [hp_eq]
      by_cases h0 : u = 0
      · simp [h0]
      · by_cases h1' : u = 1
        · simp [h1', h1]
        · simp [h0, h1', hp_eq]
    have hwmQ : walkMerge v qPre2 qSuf2 vNew = walkMerge v qPre qSuf vNew := by
      unfold walkMerge
      have h1 : qSuf2 ++ qPre2 ++ [vNew] = qSuf ++ qPre ++ [vNew] := by rw [hq_eq]
      by_cases h0 : v = 0
      · simp [h0]
      · by_cases h1' : v = 1
        · simp [h1', h1]
        · simp [h0, h1', hq_eq]
    refine ⟨_, hstep2, ?_⟩
    rw [hwmP, hwmQ]
    -- deadQ ++ deadP removes the same vertices as deadP ++ deadQ
    have hdead_eq : ∀ p : Pos,
        removeDead ((walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2) p =
        removeDead ((walkMerge v qPre qSuf vNew).2 ++ (walkMerge u pPre pSuf uNew).2) p := by
      intro p
      unfold removeDead removeDeadRegion removeDeadBoundary
      apply List.map_congr_left; intro r _
      apply List.map_congr_left; intro b _
      apply List.filter_congr; intro x _
      congr 1
      have h1 : ∀ a b : List Nat, (a ++ b).contains x = (b ++ a).contains x := by
        intro a b
        cases hc1 : (a ++ b).contains x with
        | true =>
          have hm := List.mem_append.mp (List.contains_iff_mem.mp hc1)
          exact (List.contains_iff_mem.mpr (List.mem_append.mpr hm.symm)).symm
        | false =>
          cases hc2 : (b ++ a).contains x with
          | false => rfl
          | true =>
            have hm := List.mem_append.mp (List.contains_iff_mem.mp hc2)
            rw [List.contains_iff_mem.mpr (List.mem_append.mpr hm.symm)] at hc1; cases hc1
      exact h1 _ _
    change PosStructEquiv (removeDead ((walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2) _)
      (removeDead ((walkMerge v qPre qSuf vNew).2 ++ (walkMerge u pPre pSuf uNew).2) _)
    rw [hdead_eq]
    apply PosStructEquiv.removeDead
    apply PosStructEquiv.insert1 hrest
    have hrot_m : BoundRot ((walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c])
        ((walkMerge v qPre qSuf vNew).1 ++ [c] ++ (walkMerge u pPre pSuf uNew).1 ++ [c]) := by
      have h := BoundRot.append_comm ((walkMerge u pPre pSuf uNew).1 ++ [c]) ((walkMerge v qPre qSuf vNew).1 ++ [c])
      simpa [List.append_assoc] using h
    exact Or.inl (hrestB.append (RegionSameOrient.cons hrot_m (RegionSameOrient.refl [])))

private theorem RawStep_sameOrient_selfLoop
    {rPre1 rSuf1 rPre2 rSuf2 : Pos} {bPre bSuf o1 o2 r2 : Region}
    {pPre pSuf : Boundary} {u c uNew : Vertex}
    (hu : u = 0 ∨ u = 1) (hu0 : u = 0 → pPre = [] ∧ pSuf = [])
    (hbip : Bipartition (bPre ++ bSuf) o1 o2)
    (hc : FreshIn c (rPre2 ++ r2 :: rSuf2))
    (huNew : FreshIn uNew (rPre2 ++ r2 :: rSuf2))
    (hcu : c ≠ uNew)
    (hso : RegionSameOrient (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) r2)
    (hrest : PosStructEquiv (rPre1 ++ rSuf1) (rPre2 ++ rSuf2)) :
    ∃ p2', RawStep (rPre2 ++ r2 :: rSuf2) p2' ∧
      PosStructEquiv
        (let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
         let b2 := if u = 0 then [uNew, c] else [c]
         rPre1 ++ (b1 :: o1) :: (b2 :: o2) :: rSuf1)
        p2' := by
  obtain ⟨bPre2, bp2, bSuf2, hr2, hrotP, hrestB⟩ := RegionSameOrient.split1 hso rfl
  obtain ⟨pPre2, pSuf2, hbp2, hp_eq⟩ := BoundRot.split1 hrotP
  subst hbp2
  obtain ⟨o1', o2', hbip2, ho1, ho2⟩ := Bipartition_regionSameOrient hrestB hbip
  have hu0' : u = 0 → pPre2 = [] ∧ pSuf2 = [] := by
    intro h; obtain ⟨h1, h2⟩ := hu0 h; subst h1 h2
    have := List.append_eq_nil_iff.mp hp_eq; exact ⟨this.2, this.1⟩
  have hstep2 := hr2 ▸ RawStep.selfLoop rPre2 rSuf2 bPre2 bSuf2 o1' o2' pPre2 pSuf2 u c uNew
    hu hu0' hbip2 (hr2 ▸ hc) (hr2 ▸ huNew) hcu
  refine ⟨_, hstep2, ?_⟩
  rw [hp_eq]
  exact PosStructEquiv.insert2 hrest
    (Or.inl (RegionSameOrient.cons (BoundRot.refl _) ho1))
    (Or.inl (RegionSameOrient.cons (BoundRot.refl _) ho2))

private theorem RawStep_sameOrient_sameSplit
    {rPre1 rSuf1 rPre2 rSuf2 : Pos} {bPre bSuf o1 o2 r2 : Region}
    {pPre pMid pSuf : Boundary} {u v c uNew vNew : Vertex}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hneq : ¬ (u ≥ 3 ∧ u = v))
    (hbip : Bipartition (bPre ++ bSuf) o1 o2)
    (hc : FreshIn c (rPre2 ++ r2 :: rSuf2))
    (huNew : FreshIn uNew (rPre2 ++ r2 :: rSuf2))
    (hvNew : FreshIn vNew (rPre2 ++ r2 :: rSuf2))
    (hcu : c ≠ uNew) (hcv : c ≠ vNew) (huv : uNew ≠ vNew)
    (hso : RegionSameOrient (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) r2)
    (hrest : PosStructEquiv (rPre1 ++ rSuf1) (rPre2 ++ rSuf2)) :
    ∃ p2', RawStep (rPre2 ++ r2 :: rSuf2) p2' ∧
      PosStructEquiv
        (let (uKeep, deadU) := splitKeep u uNew
         let (vKeep, deadV) := splitKeep v vNew
         removeDead (deadU ++ deadV)
           (rPre1 ++ ((vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]) :: o1) ::
             ((uKeep ++ pMid ++ vKeep ++ [c]) :: o2) :: rSuf1))
        p2' := by
  obtain ⟨bPre2, bp2, bSuf2, hr2, hrotP, hrestB⟩ := RegionSameOrient.split1 hso rfl
  rcases BoundRot.split2 hrotP with
      ⟨pPre2, pSuf2, hbp2, hp_eq⟩ | ⟨pPre2, pSuf2, hbp2, hp_eq⟩
  · subst hbp2
    obtain ⟨o1', o2', hbip2, ho1, ho2⟩ := Bipartition_regionSameOrient hrestB hbip
    have hstep2 := hr2 ▸ RawStep.sameSplit rPre2 rSuf2 bPre2 bSuf2 o1' o2' pPre2 pMid pSuf2
      u v c uNew vNew hu0 hv0 hneq hbip2 (hr2 ▸ hc) (hr2 ▸ huNew) (hr2 ▸ hvNew) hcu hcv huv
    refine ⟨_, hstep2, ?_⟩
    have hb1 : (splitKeep v vNew).1 ++ pSuf2 ++ pPre2 ++ (splitKeep u uNew).1 ++ [c] =
        (splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c] := by
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc pSuf2 pPre2, hp_eq, List.append_assoc]
    change PosStructEquiv
      (removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2)
        (rPre1 ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) ::
          (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) :: rSuf1))
      (removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2)
        (rPre2 ++ (((splitKeep v vNew).1 ++ pSuf2 ++ pPre2 ++ (splitKeep u uNew).1 ++ [c]) :: o1') ::
          (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2') :: rSuf2))
    rw [hb1]
    apply PosStructEquiv.removeDead
    exact PosStructEquiv.insert2 hrest
      (Or.inl (RegionSameOrient.cons (BoundRot.refl _) ho1))
      (Or.inl (RegionSameOrient.cons (BoundRot.refl _) ho2))
  · subst hbp2
    obtain ⟨o1', o2', hbip2, ho1, ho2⟩ := Bipartition_regionSameOrient hrestB hbip
    have hneq' : ¬ (v ≥ 3 ∧ v = u) := fun ⟨hv3, hvu⟩ => hneq ⟨hvu ▸ hv3, hvu.symm⟩
    have hstep2 := hr2 ▸ RawStep.sameSplit rPre2 rSuf2 bPre2 bSuf2 o2' o1' pPre2 (pSuf ++ pPre) pSuf2
      v u c vNew uNew hv0 hu0 hneq' (Bipartition_swap hbip2) (hr2 ▸ hc) (hr2 ▸ hvNew) (hr2 ▸ huNew)
      hcv hcu huv.symm
    refine ⟨_, hstep2, ?_⟩
    have hdead_eq : ∀ p : Pos,
        removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2) p =
        removeDead ((splitKeep v vNew).2 ++ (splitKeep u uNew).2) p := by
      intro p
      unfold removeDead removeDeadRegion removeDeadBoundary
      apply List.map_congr_left; intro r _
      apply List.map_congr_left; intro b _
      apply List.filter_congr; intro x _
      congr 1
      cases hc1 : ((splitKeep u uNew).2 ++ (splitKeep v vNew).2).contains x with
      | true =>
        have hm := List.mem_append.mp (List.contains_iff_mem.mp hc1)
        exact (List.contains_iff_mem.mpr (List.mem_append.mpr hm.symm)).symm
      | false =>
        cases hc2 : ((splitKeep v vNew).2 ++ (splitKeep u uNew).2).contains x with
        | false => rfl
        | true =>
          have hm := List.mem_append.mp (List.contains_iff_mem.mp hc2)
          rw [List.contains_iff_mem.mpr (List.mem_append.mpr hm.symm)] at hc1; cases hc1
    have hb1' : (splitKeep u uNew).1 ++ pSuf2 ++ pPre2 ++ (splitKeep v vNew).1 ++ [c] =
        (splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c] := by
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc pSuf2 pPre2, hp_eq]
    have hb2' : (splitKeep v vNew).1 ++ (pSuf ++ pPre) ++ (splitKeep u uNew).1 ++ [c] =
        (splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c] := by
      simp [List.append_assoc]
    change PosStructEquiv
      (removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2)
        (rPre1 ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) ::
          (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) :: rSuf1))
      (removeDead ((splitKeep v vNew).2 ++ (splitKeep u uNew).2)
        (rPre2 ++ (((splitKeep u uNew).1 ++ pSuf2 ++ pPre2 ++ (splitKeep v vNew).1 ++ [c]) :: o2') ::
          (((splitKeep v vNew).1 ++ (pSuf ++ pPre) ++ (splitKeep u uNew).1 ++ [c]) :: o1') :: rSuf2))
    rw [hdead_eq, hb1', hb2']
    apply PosStructEquiv.removeDead
    exact PosStructEquiv.insert2_swap hrest
      (Or.inl (RegionSameOrient.cons (BoundRot.refl _) ho1))
      (Or.inl (RegionSameOrient.cons (BoundRot.refl _) ho2))

private theorem RawStep_structEquiv_sim {p1 p2 p1' : Pos}
    (h : PosStructEquiv p1 p2) (hstep : RawStep p1 p1') :
    ∃ p2', RawStep p2 p2' ∧ PosStructEquiv p1' p2' := by
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    obtain ⟨rPre2, r2, rSuf2, rfl, hreq, hrest⟩ := PosStructEquiv.split_at h rfl
    have hc2 := h.freshIn_iff.mp hc
    have hu2 := h.freshIn_iff.mp huNew
    have hv2 := h.freshIn_iff.mp hvNew
    rcases hreq with hso | hso_rev
    · exact RawStep_sameOrient_merge hu0 hv0 hneq hc2 hu2 hv2 hcu hcv huv hso hrest
    · -- Reversed region: bPre.rev ++ (pSuf.rev ++ [u] ++ pPre.rev) :: bMid.rev ++ (qSuf.rev ++ [v] ++ qPre.rev) :: bSuf.rev
      have hso' : RegionSameOrient
          (bPre.map List.reverse ++ (pSuf.reverse ++ [u] ++ pPre.reverse) ::
            bMid.map List.reverse ++ (qSuf.reverse ++ [v] ++ qPre.reverse) :: bSuf.map List.reverse) r2 := by
        simpa [List.map_append, List.map_cons, List.reverse_append, List.append_assoc] using hso_rev
      have hu0_r : u = 0 → pSuf.reverse = [] ∧ pPre.reverse = [] := by
        intro h0; obtain ⟨h1, h2⟩ := hu0 h0; simp [h1, h2]
      have hv0_r : v = 0 → qSuf.reverse = [] ∧ qPre.reverse = [] := by
        intro h0; obtain ⟨h1, h2⟩ := hv0 h0; simp [h1, h2]
      obtain ⟨p2', hstep2, hse2⟩ := RawStep_sameOrient_merge hu0_r hv0_r hneq hc2 hu2 hv2 hcu hcv huv hso' hrest
      refine ⟨p2', hstep2, PosStructEquiv.trans ?_ hse2⟩
      have hwmP := walkMerge_reverse u pPre pSuf uNew
      have hwmQ := walkMerge_reverse v qPre qSuf vNew
      change PosStructEquiv
        (removeDead ((walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2)
          (rPre ++ (bPre ++ bMid ++ bSuf ++
            [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) :: rSuf))
        (removeDead ((walkMerge u pSuf.reverse pPre.reverse uNew).2 ++ (walkMerge v qSuf.reverse qPre.reverse vNew).2)
          (rPre ++ (bPre.map List.reverse ++ bMid.map List.reverse ++ bSuf.map List.reverse ++
            [(walkMerge u pSuf.reverse pPre.reverse uNew).1 ++ [c] ++ (walkMerge v qSuf.reverse qPre.reverse vNew).1 ++ [c]]) :: rSuf))
      rw [hwmP, hwmQ]
      apply PosStructEquiv.removeDead
      apply PosStructEquiv.insert1 (PosStructEquiv.refl _)
      right
      simp only [List.map_append, List.map_cons, List.map_nil]
      apply RegionSameOrient.append (RegionSameOrient.refl _)
      apply RegionSameOrient.cons _ (RegionSameOrient.refl [])
      have hrot : BoundRot ([c] ++ ((walkMerge v qPre qSuf vNew).1.reverse ++ [c] ++ (walkMerge u pPre pSuf uNew).1.reverse))
          (((walkMerge v qPre qSuf vNew).1.reverse ++ [c] ++ (walkMerge u pPre pSuf uNew).1.reverse) ++ [c]) :=
        BoundRot.append_comm _ _
      have hrot2 : BoundRot ((walkMerge v qPre qSuf vNew).1.reverse ++ [c] ++ (walkMerge u pPre pSuf uNew).1.reverse ++ [c])
          ((walkMerge u pPre pSuf uNew).1.reverse ++ [c] ++ (walkMerge v qPre qSuf vNew).1.reverse ++ [c]) := by
        have h := BoundRot.append_comm ((walkMerge v qPre qSuf vNew).1.reverse ++ [c])
          ((walkMerge u pPre pSuf uNew).1.reverse ++ [c])
        simpa [List.append_assoc] using h
      have hrev_eq : ((walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]).reverse =
          [c] ++ ((walkMerge v qPre qSuf vNew).1.reverse ++ [c] ++ (walkMerge u pPre pSuf uNew).1.reverse) := by
        simp [List.reverse_append, List.append_assoc]
      rw [hrev_eq]
      exact hrot.trans (by simpa [List.append_assoc] using hrot2)
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    obtain ⟨rPre2, r2, rSuf2, rfl, hreq, hrest⟩ := PosStructEquiv.split_at h rfl
    have hc2 := h.freshIn_iff.mp hc
    have hu2 := h.freshIn_iff.mp huNew
    rcases hreq with hso | hso_rev
    · exact RawStep_sameOrient_selfLoop hu hu0 hbip hc2 hu2 hcu hso hrest
    · have hso' : RegionSameOrient
          (bPre.map List.reverse ++ (pSuf.reverse ++ [u] ++ pPre.reverse) :: bSuf.map List.reverse) r2 := by
        simpa [List.map_append, List.map_cons, List.reverse_append, List.append_assoc] using hso_rev
      have hu0_r : u = 0 → pSuf.reverse = [] ∧ pPre.reverse = [] := by
        intro h0; obtain ⟨h1, h2⟩ := hu0 h0; simp [h1, h2]
      have hbip_r : Bipartition (bPre.map List.reverse ++ bSuf.map List.reverse)
          (o1.map List.reverse) (o2.map List.reverse) := by
        simpa [List.map_append] using Bipartition_map List.reverse hbip
      obtain ⟨p2', hstep2, hse2⟩ := RawStep_sameOrient_selfLoop hu hu0_r hbip_r hc2 hu2 hcu hso' hrest
      refine ⟨p2', hstep2, PosStructEquiv.trans ?_ hse2⟩
      apply PosStructEquiv.insert2 (PosStructEquiv.refl _)
      · right
        simp only [List.map_cons]
        apply RegionSameOrient.cons _ (RegionSameOrient.refl _)
        by_cases h0 : u = 0
        · simp only [h0, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
          exact ⟨[c], [uNew], rfl, rfl⟩
        · simp only [h0, ↓reduceIte, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
          have := BoundRot.append_comm [c] (pPre.reverse ++ pSuf.reverse)
          simpa [List.append_assoc] using this
      · right
        simp only [List.map_cons]
        apply RegionSameOrient.cons _ (RegionSameOrient.refl _)
        by_cases h0 : u = 0
        · simp only [h0, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
          exact ⟨[c], [uNew], rfl, rfl⟩
        · simp only [h0, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
          exact BoundRot.refl [c]
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    obtain ⟨rPre2, r2, rSuf2, rfl, hreq, hrest⟩ := PosStructEquiv.split_at h rfl
    have hc2 := h.freshIn_iff.mp hc
    have hu2 := h.freshIn_iff.mp huNew
    have hv2 := h.freshIn_iff.mp hvNew
    rcases hreq with hso | hso_rev
    · exact RawStep_sameOrient_sameSplit hu0 hv0 hneq hbip hc2 hu2 hv2 hcu hcv huv hso hrest
    · have hso' : RegionSameOrient
          (bPre.map List.reverse ++ (pSuf.reverse ++ [v] ++ pMid.reverse ++ [u] ++ pPre.reverse) :: bSuf.map List.reverse) r2 := by
        simpa [List.map_append, List.map_cons, List.reverse_append, List.append_assoc] using hso_rev
      have hneq' : ¬ (v ≥ 3 ∧ v = u) := fun ⟨hv3, hvu⟩ => hneq ⟨hvu ▸ hv3, hvu.symm⟩
      have hbip_r : Bipartition (bPre.map List.reverse ++ bSuf.map List.reverse)
          (o1.map List.reverse) (o2.map List.reverse) := by
        simpa [List.map_append] using Bipartition_map List.reverse hbip
      obtain ⟨p2', hstep2, hse2⟩ := RawStep_sameOrient_sameSplit hv0 hu0 hneq' hbip_r hc2 hv2 hu2 hcv hcu huv.symm hso' hrest
      refine ⟨p2', hstep2, PosStructEquiv.trans ?_ hse2⟩
      have hdead_eq : ∀ p : Pos,
          removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2) p =
          removeDead ((splitKeep v vNew).2 ++ (splitKeep u uNew).2) p := by
        intro p
        unfold removeDead removeDeadRegion removeDeadBoundary
        apply List.map_congr_left; intro r _
        apply List.map_congr_left; intro b _
        apply List.filter_congr; intro x _
        congr 1
        cases hc1 : ((splitKeep u uNew).2 ++ (splitKeep v vNew).2).contains x with
        | true =>
          have hm := List.mem_append.mp (List.contains_iff_mem.mp hc1)
          exact (List.contains_iff_mem.mpr (List.mem_append.mpr hm.symm)).symm
        | false =>
          cases hc2 : ((splitKeep v vNew).2 ++ (splitKeep u uNew).2).contains x with
          | false => rfl
          | true =>
            have hm := List.mem_append.mp (List.contains_iff_mem.mp hc2)
            rw [List.contains_iff_mem.mpr (List.mem_append.mpr hm.symm)] at hc1; cases hc1
      change PosStructEquiv
        (removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2) _)
        (removeDead ((splitKeep v vNew).2 ++ (splitKeep u uNew).2) _)
      rw [hdead_eq]
      apply PosStructEquiv.removeDead
      apply PosStructEquiv.insert2 (PosStructEquiv.refl _)
      · right
        simp only [List.map_cons]
        apply RegionSameOrient.cons _ (RegionSameOrient.refl _)
        have hrev : ((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]).reverse =
            [c] ++ ((splitKeep u uNew).1 ++ pPre.reverse ++ pSuf.reverse ++ (splitKeep v vNew).1) := by
          simp [List.reverse_append, splitKeep_reverse, List.append_assoc]
        change BoundRot ((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]).reverse
          ((splitKeep u uNew).1 ++ pPre.reverse ++ pSuf.reverse ++ (splitKeep v vNew).1 ++ [c])
        rw [hrev]
        have := BoundRot.append_comm [c] ((splitKeep u uNew).1 ++ pPre.reverse ++ pSuf.reverse ++ (splitKeep v vNew).1)
        simpa [List.append_assoc] using this
      · right
        simp only [List.map_cons]
        apply RegionSameOrient.cons _ (RegionSameOrient.refl _)
        have hrev : ((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]).reverse =
            [c] ++ ((splitKeep v vNew).1 ++ pMid.reverse ++ (splitKeep u uNew).1) := by
          simp [List.reverse_append, splitKeep_reverse, List.append_assoc]
        change BoundRot ((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]).reverse
          ((splitKeep v vNew).1 ++ pMid.reverse ++ (splitKeep u uNew).1 ++ [c])
        rw [hrev]
        have := BoundRot.append_comm [c] ((splitKeep v vNew).1 ++ pMid.reverse ++ (splitKeep u uNew).1)
        simpa [List.append_assoc] using this

private theorem posBisim_structEquiv {p1 p2 : Pos} (h : PosStructEquiv p1 p2) :
    PosBisim p1 p2 := by
  refine ⟨PosStructEquiv, ⟨?_, ?_⟩, h⟩
  · intro a b a' hab hs
    exact RawStep_structEquiv_sim hab hs
  · intro a b b' hab hs
    obtain ⟨a', ha', hba'⟩ := RawStep_structEquiv_sim hab.symm hs
    exact ⟨a', ha', hba'.symm⟩

/-! #### 4.2 `sortBy`, `minRot`, `bestMaskedRot`, `preCanonRegion`, `canonOrientRegion` -/

private theorem insertBy_perm {α : Type} (cmp : α → α → Ordering) (x : α) (l : List α) :
    (x :: l).Perm (insertBy cmp x l) := by
  induction l with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    simp only [insertBy]
    cases cmp x y
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (List.Perm.cons y ih)

private theorem sortBy_perm {α : Type} (cmp : α → α → Ordering) (l : List α) :
    l.Perm (sortBy cmp l) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact (List.Perm.cons x ih).trans (insertBy_perm cmp x (sortBy cmp xs))

private theorem minRot_boundRot (b : Boundary) : BoundRot b (minRot b) := by
  unfold minRot
  dsimp only
  split
  · exact BoundRot.refl b
  · suffices ∀ (k : Nat) (cur best : Boundary),
        BoundRot b cur → BoundRot b best → BoundRot b (minRot.go k cur best) from
      this b.length b b (BoundRot.refl b) (BoundRot.refl b)
    intro k
    induction k with
    | zero => intro cur best _ hbest; exact hbest
    | succ k ih =>
      intro cur best hcur hbest
      simp only [minRot.go]
      have hbest' : BoundRot b (match cmpListNat cur best with | .lt => cur | _ => best) := by
        cases cmpListNat cur best <;> assumption
      cases cur with
      | nil => exact hbest'
      | cons x xs => exact ih (xs ++ [x]) _ (hcur.trans BoundRot.step) hbest'

private theorem bestMaskedRot_boundRot (b : Boundary) : BoundRot b (bestMaskedRot b) := by
  unfold bestMaskedRot
  dsimp only
  split
  · exact BoundRot.refl b
  · suffices ∀ (k : Nat) (cur best : Boundary),
        BoundRot b cur → BoundRot b best → BoundRot b (bestMaskedRot.go k cur best) from
      this b.length b b (BoundRot.refl b) (BoundRot.refl b)
    intro k
    induction k with
    | zero => intro cur best _ hbest; exact hbest
    | succ k ih =>
      intro cur best hcur hbest
      simp only [bestMaskedRot.go]
      have hbest' : BoundRot b
          (match cmpListNat (maskBound cur) (maskBound best) with
           | .lt => cur
           | .eq => match cmpListNat cur best with | .lt => cur | _ => best
           | .gt => best) := by
        cases cmpListNat (maskBound cur) (maskBound best)
        · exact hcur
        · cases cmpListNat cur best <;> assumption
        · exact hbest
      cases cur with
      | nil => exact hbest'
      | cons x xs => exact ih (xs ++ [x]) _ (hcur.trans BoundRot.step) hbest'

private theorem regionSameOrient_map_rot {f : Boundary → Boundary} (hf : ∀ b, BoundRot b (f b))
    (r : Region) : RegionSameOrient r (r.map f) :=
  ⟨r, List.Perm.refl r, ListRel.map_right hf r⟩

private theorem preCanonRegion_equiv (r : Region) : RegionEquiv r (preCanonRegion r) := by
  unfold preCanonRegion
  dsimp only
  have h1 : RegionSameOrient r (sortBy cmpMaskedBound (r.map bestMaskedRot)) :=
    (regionSameOrient_map_rot bestMaskedRot_boundRot r).trans
      (RegionSameOrient.of_perm (sortBy_perm _ _))
  have h2 : RegionSameOrient (r.map List.reverse)
      (sortBy cmpMaskedBound (r.map (fun b => bestMaskedRot b.reverse))) := by
    have hm : r.map (fun b => bestMaskedRot b.reverse) = (r.map List.reverse).map bestMaskedRot := by
      rw [List.map_map]; rfl
    rw [hm]
    exact (regionSameOrient_map_rot bestMaskedRot_boundRot (r.map List.reverse)).trans
      (RegionSameOrient.of_perm (sortBy_perm _ _))
  cases cmpRegion ((sortBy cmpMaskedBound (r.map bestMaskedRot)).map maskBound)
      ((sortBy cmpMaskedBound (r.map (fun b => bestMaskedRot b.reverse))).map maskBound)
  · exact Or.inl h1
  · exact Or.inl h1
  · exact Or.inr h2

private theorem canonOrientRegion_equiv (r : Region) : RegionEquiv r (canonOrientRegion r) := by
  unfold canonOrientRegion
  dsimp only
  have h1 : RegionSameOrient r (sortBy cmpListNat (r.map minRot)) :=
    (regionSameOrient_map_rot minRot_boundRot r).trans
      (RegionSameOrient.of_perm (sortBy_perm _ _))
  have h2 : RegionSameOrient (r.map List.reverse)
      (sortBy cmpListNat (r.map (fun b => minRot b.reverse))) := by
    have hm : r.map (fun b => minRot b.reverse) = (r.map List.reverse).map minRot := by
      rw [List.map_map]; rfl
    rw [hm]
    exact (regionSameOrient_map_rot minRot_boundRot (r.map List.reverse)).trans
      (RegionSameOrient.of_perm (sortBy_perm _ _))
  cases cmpRegion (sortBy cmpListNat (r.map minRot))
      (sortBy cmpListNat (r.map (fun b => minRot b.reverse)))
  · exact Or.inl h1
  · exact Or.inl h1
  · exact Or.inr h2

private theorem posBisim_map_sort {f : Region → Region} (hf : ∀ r, RegionEquiv r (f r))
    (cmp : Region → Region → Ordering) (p : Pos) :
    PosBisim p (sortBy cmp (p.map f)) := by
  have hse : PosStructEquiv p (p.map f) :=
    ⟨p, List.Perm.refl p, ListRel.map_right hf p⟩
  exact (posBisim_structEquiv hse).trans (posBisim_perm_regions (sortBy_perm cmp _))

/-! #### 4.3 `relabelPos_bisim` -/

private structure RelabelInv (mp : List (Nat × Nat)) (nxt : Nat) : Prop where
  nxt_ge3 : nxt ≥ 3
  keys_ge3 : ∀ p ∈ mp, p.1 ≥ 3
  vals_range : ∀ p ∈ mp, 3 ≤ p.2 ∧ p.2 < nxt
  keys_nodup : (mp.map Prod.fst).Nodup
  vals_nodup : (mp.map Prod.snd).Nodup

private def mpLookup (mp : List (Nat × Nat)) (v : Nat) : Nat :=
  match mp.find? (fun p => p.1 == v) with
  | some (_, id) => id
  | none => v

private theorem mpLookup_of_mem {mp : List (Nat × Nat)} (hnd : (mp.map Prod.fst).Nodup)
    {k v : Nat} (hm : (k, v) ∈ mp) : mp.find? (fun p => p.1 == k) = some (k, v) := by
  induction mp with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : a.1 ≠ k := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨(k, v), hm', rfl⟩)
      simp [beq_false_of_ne hne, ih hnd.2 hm']

private theorem mpLookup_of_subset {mp1 mp2 : List (Nat × Nat)}
    (hnd2 : (mp2.map Prod.fst).Nodup) (hsub : ∀ p ∈ mp1, p ∈ mp2)
    {k v : Nat} (h1 : mp1.find? (fun p => p.1 == k) = some (k, v)) :
    mp2.find? (fun p => p.1 == k) = some (k, v) :=
  mpLookup_of_mem hnd2 (hsub _ (List.mem_of_find?_eq_some h1))

private theorem relabelPos_goV_spec (mp : List (Nat × Nat)) (nxt : Nat) (b : Boundary)
    (hinv : RelabelInv mp nxt) :
    RelabelInv (relabelGoV mp nxt b).1 (relabelGoV mp nxt b).2.1 ∧
    (∀ p ∈ mp, p ∈ (relabelGoV mp nxt b).1) ∧
    (∀ v ∈ b, v ≥ 3 → ∃ id, (v, id) ∈ (relabelGoV mp nxt b).1) ∧
    (relabelGoV mp nxt b).2.2 = b.map (fun v => if v < 3 then v else mpLookup (relabelGoV mp nxt b).1 v) := by
  induction b generalizing mp nxt with
  | nil =>
    exact ⟨hinv, fun _ h => h, (fun _ h _ => by cases h), rfl⟩
  | cons v vs ih =>
    simp only [relabelGoV, relabelLookup]
    by_cases hv3 : v < 3
    · simp only [hv3, ↓reduceIte]
      obtain ⟨hinv', hsub', hcov', hmap'⟩ := ih mp nxt hinv
      refine ⟨hinv', hsub', fun w hw hw3 => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd hv3 (Nat.not_lt.mpr hw3)
        · exact hcov' w hw' hw3
      · simp only [List.map_cons, hv3, ↓reduceIte, hmap']
    · simp only [hv3, ↓reduceIte]
      have hv_ge3 : v ≥ 3 := Nat.le_of_not_lt hv3
      cases hf : mp.find? (fun p => p.1 == v) with
      | some kv =>
        obtain ⟨k, id⟩ := kv
        have hkv_mem : (k, id) ∈ mp := List.mem_of_find?_eq_some hf
        have hkeq : k = v := by simpa using List.find?_some hf
        subst hkeq
        obtain ⟨hinv', hsub', hcov', hmap'⟩ := ih mp nxt hinv
        refine ⟨hinv', hsub', fun w hw hw3 => ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨id, hsub' _ hkv_mem⟩
          · exact hcov' w hw' hw3
        · simp only [List.map_cons, hv3, ↓reduceIte, hmap']
          congr 1
          unfold mpLookup
          rw [mpLookup_of_mem hinv'.keys_nodup (hsub' _ hkv_mem)]
      | none =>
        have hv_notin : v ∉ mp.map Prod.fst := by
          intro hm
          obtain ⟨⟨k, id⟩, hmem, hkeq⟩ := List.mem_map.mp hm
          dsimp only at hkeq; subst hkeq
          have hsome := mpLookup_of_mem hinv.keys_nodup hmem
          rw [hf] at hsome; cases hsome
        have hnxt_notin : nxt ∉ mp.map Prod.snd := by
          intro hm
          obtain ⟨p, hmem, hpeq⟩ := List.mem_map.mp hm
          have := (hinv.vals_range p hmem).2
          omega
        have hinv1 : RelabelInv ((v, nxt) :: mp) (nxt + 1) := {
          nxt_ge3 := by have := hinv.nxt_ge3; omega
          keys_ge3 := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hv_ge3
            · exact hinv.keys_ge3 p hp'
          vals_range := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hinv.nxt_ge3, Nat.lt_succ_self nxt⟩
            · have := hinv.vals_range p hp'; omega
          keys_nodup := List.nodup_cons.mpr ⟨hv_notin, hinv.keys_nodup⟩
          vals_nodup := List.nodup_cons.mpr ⟨hnxt_notin, hinv.vals_nodup⟩
        }
        obtain ⟨hinv', hsub', hcov', hmap'⟩ := ih ((v, nxt) :: mp) (nxt + 1) hinv1
        refine ⟨hinv', fun p hp => hsub' p (List.mem_cons_of_mem _ hp), fun w hw hw3 => ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨nxt, hsub' _ List.mem_cons_self⟩
          · exact hcov' w hw' hw3
        · simp only [List.map_cons, hv3, ↓reduceIte, hmap']
          congr 1
          unfold mpLookup
          rw [mpLookup_of_mem hinv'.keys_nodup (hsub' _ List.mem_cons_self)]

private theorem relabelPos_goBs_spec (mp : List (Nat × Nat)) (nxt : Nat) (r : Region)
    (hinv : RelabelInv mp nxt) :
    RelabelInv (relabelGoBs mp nxt r).1 (relabelGoBs mp nxt r).2.1 ∧
    (∀ p ∈ mp, p ∈ (relabelGoBs mp nxt r).1) ∧
    (∀ b ∈ r, ∀ v ∈ b, v ≥ 3 → ∃ id, (v, id) ∈ (relabelGoBs mp nxt r).1) ∧
    (relabelGoBs mp nxt r).2.2 = renameRegion (fun v => if v < 3 then v else mpLookup (relabelGoBs mp nxt r).1 v) r := by
  induction r generalizing mp nxt with
  | nil => exact ⟨hinv, fun _ h => h, (fun _ h _ _ _ => by cases h), rfl⟩
  | cons b bs ih =>
    simp only [relabelGoBs]
    obtain ⟨hinv1, hsub1, hcov1, hmap1⟩ := relabelPos_goV_spec mp nxt b hinv
    obtain ⟨hinv2, hsub2, hcov2, hmap2⟩ := ih _ _ hinv1
    refine ⟨hinv2, fun p hp => hsub2 p (hsub1 p hp), fun b' hb' v hv hv3 => ?_, ?_⟩
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · obtain ⟨id, hid⟩ := hcov1 v hv hv3; exact ⟨id, hsub2 _ hid⟩
      · exact hcov2 b' hb'' v hv hv3
    · simp only [renameRegion, List.map_cons, hmap2, hmap1, renameBoundary]
      congr 1
      apply List.map_congr_left; intro v hv
      by_cases hv3 : v < 3
      · simp [hv3]
      · simp only [hv3, ↓reduceIte]
        obtain ⟨id, hid⟩ := hcov1 v hv (Nat.le_of_not_lt hv3)
        unfold mpLookup
        rw [mpLookup_of_mem hinv1.keys_nodup hid, mpLookup_of_mem hinv2.keys_nodup (hsub2 _ hid)]

private theorem relabelPos_goRs_spec (mp : List (Nat × Nat)) (nxt : Nat) (regs : Pos)
    (hinv : RelabelInv mp nxt) :
    ∃ (mp' : List (Nat × Nat)) (nxt' : Nat),
      RelabelInv mp' nxt' ∧
      (∀ p ∈ mp, p ∈ mp') ∧
      (∀ r ∈ regs, ∀ b ∈ r, ∀ v ∈ b, v ≥ 3 → ∃ id, (v, id) ∈ mp') ∧
      relabelGoRs mp nxt regs = renamePos (fun v => if v < 3 then v else mpLookup mp' v) regs := by
  induction regs generalizing mp nxt with
  | nil => exact ⟨mp, nxt, hinv, fun _ h => h, (fun _ h _ _ _ _ _ => by cases h), rfl⟩
  | cons r rs ih =>
    simp only [relabelGoRs]
    obtain ⟨hinv1, hsub1, hcov1, hmap1⟩ := relabelPos_goBs_spec mp nxt r hinv
    obtain ⟨mp', nxt', hinv2, hsub2, hcov2, hmap2⟩ := ih _ _ hinv1
    refine ⟨mp', nxt', hinv2, fun p hp => hsub2 p (hsub1 p hp), fun r' hr' b hb v hv hv3 => ?_, ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · obtain ⟨id, hid⟩ := hcov1 b hb v hv hv3; exact ⟨id, hsub2 _ hid⟩
      · exact hcov2 r' hr'' b hb v hv hv3
    · simp only [renamePos, List.map_cons, hmap2, hmap1]
      congr 1
      unfold renameRegion renameBoundary
      apply List.map_congr_left; intro b hb
      apply List.map_congr_left; intro v hv
      by_cases hv3 : v < 3
      · simp [hv3]
      · simp only [hv3, ↓reduceIte]
        obtain ⟨id, hid⟩ := hcov1 b hb v hv (Nat.le_of_not_lt hv3)
        unfold mpLookup
        rw [mpLookup_of_mem hinv1.keys_nodup hid, mpLookup_of_mem hinv2.keys_nodup (hsub2 _ hid)]

private theorem nodup_filter_length_add {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hlen : l1.length = l2.length) :
    (l1.filter (fun x => !l2.contains x)).length = (l2.filter (fun x => !l1.contains x)).length := by
  have hsplit : ∀ (l : List Nat) (P : Nat → Bool),
      l.length = (l.filter P).length + (l.filter (fun x => !P x)).length := by
    intro l P
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.filter_cons]
      cases P a <;> simp <;> omega
  have h1s := hsplit l1 (fun x => l2.contains x)
  have h2s := hsplit l2 (fun x => l1.contains x)
  have hcommon : (l1.filter (fun x => l2.contains x)).length =
      (l2.filter (fun x => l1.contains x)).length := by
    apply Nat.le_antisymm
    · apply nodup_length_le_of_subset (h1.filter _)
      intro x hx
      have ⟨hxl1, hxl2⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hxl2, List.contains_iff_mem.mpr hxl1⟩
    · apply nodup_length_le_of_subset (h2.filter _)
      intro x hx
      have ⟨hxl2, hxl1⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hxl1, List.contains_iff_mem.mpr hxl2⟩
  omega

/-- Extend any finite injective partial map `mp` on `{v ≥ 3}` to a total `VertPerm`. -/
private theorem exists_vertPerm_of_relabelInv {mp : List (Nat × Nat)} {nxt : Nat}
    (hinv : RelabelInv mp nxt) :
    ∃ π : VertPerm, ∀ v, v ≥ 3 → (∃ id, (v, id) ∈ mp) → π.toFun v = mpLookup mp v := by
  let keys := mp.map Prod.fst
  let vals := mp.map Prod.snd
  let extraKeys := keys.filter (fun x => !vals.contains x)
  let extraVals := vals.filter (fun x => !keys.contains x)
  have hlen_extra : extraVals.length = extraKeys.length :=
    (nodup_filter_length_add hinv.keys_nodup hinv.vals_nodup (by simp)).symm
  let mp' := mp ++ extraVals.zip extraKeys
  have hmp'_keys : mp'.map Prod.fst = keys ++ extraVals := by
    simp [mp', keys, List.map_append, List.map_fst_zip (Nat.le_of_eq hlen_extra)]
  have hmp'_vals : mp'.map Prod.snd = vals ++ extraKeys := by
    simp [mp', vals, List.map_append, List.map_snd_zip (Nat.le_of_eq hlen_extra.symm)]
  have hkeys'_nodup : (mp'.map Prod.fst).Nodup := by
    rw [hmp'_keys, List.nodup_append]
    refine ⟨hinv.keys_nodup, hinv.vals_nodup.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    have hnot := (List.mem_filter.mp hb).2
    rw [List.contains_iff_mem.mpr ha] at hnot; cases hnot
  have hvals'_nodup : (mp'.map Prod.snd).Nodup := by
    rw [hmp'_vals, List.nodup_append]
    refine ⟨hinv.vals_nodup, hinv.keys_nodup.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    have hnot := (List.mem_filter.mp hb).2
    rw [List.contains_iff_mem.mpr ha] at hnot; cases hnot
  have hsame_set : ∀ x, x ∈ mp'.map Prod.fst ↔ x ∈ mp'.map Prod.snd := by
    intro x
    rw [hmp'_keys, hmp'_vals, List.mem_append, List.mem_append, List.mem_filter, List.mem_filter]
    constructor
    · rintro (hk | ⟨hv, _⟩)
      · by_cases hv : x ∈ vals
        · exact Or.inl hv
        · exact Or.inr ⟨hk, by cases hc : vals.contains x with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hv⟩
      · exact Or.inl hv
    · rintro (hv | ⟨hk, _⟩)
      · by_cases hk : x ∈ keys
        · exact Or.inl hk
        · exact Or.inr ⟨hv, by cases hc : keys.contains x with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hk⟩
      · exact Or.inl hk
  have hkeys'_ge3 : ∀ x ∈ mp'.map Prod.fst, x ≥ 3 := by
    intro x hx
    rw [hmp'_keys, List.mem_append] at hx
    rcases hx with hk | hv
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk; exact hinv.keys_ge3 p hp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1; exact (hinv.vals_range p hp).1
  let toF : Nat → Nat := fun x =>
    match mp'.find? (fun p => p.1 == x) with
    | some (_, y) => y
    | none => x
  let invF : Nat → Nat := fun y =>
    match mp'.find? (fun p => p.2 == y) with
    | some (x, _) => x
    | none => y
  have hfind_snd : ∀ {k v : Nat}, (k, v) ∈ mp' → mp'.find? (fun p => p.2 == v) = some (k, v) := by
    suffices ∀ (l : List (Nat × Nat)), (l.map Prod.snd).Nodup →
        ∀ {k v : Nat}, (k, v) ∈ l → l.find? (fun p => p.2 == v) = some (k, v) from
      fun {k v} hm => this mp' hvals'_nodup hm
    intro l hnd k v hm
    induction l with
    | nil => cases hm
    | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · have hne : a.2 ≠ v := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(k, v), hm', rfl⟩)
        simp [beq_false_of_ne hne, ih hnd.2 hm']
  let π : VertPerm := {
    toFun := toF
    invFun := invF
    fix_lt3 := fun x hx => by
      dsimp only [toF]
      cases hf : mp'.find? (fun p => p.1 == x) with
      | none => rfl
      | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpeq : p.1 = x := by simpa using List.find?_some hf
        have hge3 := hkeys'_ge3 x (hpeq ▸ List.mem_map.mpr ⟨p, hmem, rfl⟩)
        omega
    left_inv := fun x => by
      dsimp only [toF, invF]
      cases hf : mp'.find? (fun p => p.1 == x) with
      | some kv =>
        obtain ⟨k, v⟩ := kv
        have hmem := List.mem_of_find?_eq_some hf
        have hkeq : k = x := by simpa using List.find?_some hf
        subst hkeq
        rw [hfind_snd hmem]
      | none =>
        cases hf2 : mp'.find? (fun p => p.2 == x) with
        | none => rfl
        | some kv =>
          have hmem := List.mem_of_find?_eq_some hf2
          have hveq : kv.2 = x := by simpa using List.find?_some hf2
          have hxin : x ∈ mp'.map Prod.fst := (hsame_set x).mpr (hveq ▸ List.mem_map.mpr ⟨kv, hmem, rfl⟩)
          obtain ⟨⟨k, v⟩, hkm, hkeq⟩ := List.mem_map.mp hxin
          dsimp only at hkeq; subst hkeq
          have hsome := mpLookup_of_mem hkeys'_nodup hkm
          rw [hf] at hsome; cases hsome
    right_inv := fun y => by
      dsimp only [toF, invF]
      cases hf : mp'.find? (fun p => p.2 == y) with
      | some kv =>
        obtain ⟨k, v⟩ := kv
        have hmem := List.mem_of_find?_eq_some hf
        have hveq : v = y := by simpa using List.find?_some hf
        subst hveq
        rw [mpLookup_of_mem hkeys'_nodup hmem]
      | none =>
        cases hf2 : mp'.find? (fun p => p.1 == y) with
        | none => rfl
        | some kv =>
          have hmem := List.mem_of_find?_eq_some hf2
          have hkeq : kv.1 = y := by simpa using List.find?_some hf2
          have hyin : y ∈ mp'.map Prod.snd := (hsame_set y).mp (hkeq ▸ List.mem_map.mpr ⟨kv, hmem, rfl⟩)
          obtain ⟨⟨k, v⟩, hkm, hveq⟩ := List.mem_map.mp hyin
          dsimp only at hveq; subst hveq
          have hsome := hfind_snd hkm
          rw [hf] at hsome; cases hsome
  }
  refine ⟨π, fun v _ ⟨id, hid⟩ => ?_⟩
  dsimp only [π, toF, mpLookup]
  rw [mpLookup_of_mem hkeys'_nodup (List.mem_append_left _ hid),
    mpLookup_of_mem hinv.keys_nodup hid]

theorem relabelPos_bisim (p : Pos) : PosBisim p (relabelPos p) := by
  have hinv0 : RelabelInv [] 3 := {
    nxt_ge3 := Nat.le_refl 3
    keys_ge3 := fun _ h => nomatch h
    vals_range := fun _ h => nomatch h
    keys_nodup := List.nodup_nil
    vals_nodup := List.nodup_nil
  }
  obtain ⟨mp', nxt', hinv', _, hcov, hrel⟩ := relabelPos_goRs_spec [] 3 p hinv0
  obtain ⟨π, hπ⟩ := exists_vertPerm_of_relabelInv hinv'
  have heq : relabelPos p = renamePos π.toFun p := by
    unfold relabelPos
    rw [hrel]
    apply renamePos_eq_of_eq_on
    intro r hr b hb v hv
    by_cases hv3 : v < 3
    · simp [hv3, π.fix_lt3 v hv3]
    · simp only [hv3, ↓reduceIte]
      exact (hπ v (Nat.le_of_not_lt hv3) (hcov r hr b hb v hv (Nat.le_of_not_lt hv3))).symm
  rw [heq]
  exact posBisim_rename π p

/-! #### 4.4 Headline Theorem 1: `normalizePos_bisim` -/

/-- **Headline Theorem 1**: Full canonical normalization `normalizePos` preserves strong bisimulation
    unconditionally for every planar Sprouts position `p`. -/
theorem normalizePos_bisim (p : Pos) : PosBisim p (normalizePos p) := by
  unfold normalizePos
  have h1 : PosBisim p (dropDead p) := dropDead_bisim p
  cases hlive : (dropDead p).isEmpty with
  | true =>
    simp only [hlive, ↓reduceIte]
    have hnil : dropDead p = [] := List.isEmpty_iff.mp hlive
    rwa [hnil] at h1
  | false =>
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
    have h2 : PosBisim (dropDead p) (demoteSingletons (dropDead p)) :=
      demoteSingletons_bisim (dropDead p)
    have h3 : PosBisim (demoteSingletons (dropDead p)) (simplifyStarRegs (demoteSingletons (dropDead p))) :=
      simplifyStarRegs_bisim _
    have h4 : PosBisim (simplifyStarRegs (demoteSingletons (dropDead p)))
        (sortBy cmpPreRegion ((simplifyStarRegs (demoteSingletons (dropDead p))).map preCanonRegion)) :=
      posBisim_map_sort preCanonRegion_equiv cmpPreRegion _
    have h5 := relabelPos_bisim (sortBy cmpPreRegion ((simplifyStarRegs (demoteSingletons (dropDead p))).map preCanonRegion))
    have h6 := posBisim_map_sort canonOrientRegion_equiv cmpRegion
      (relabelPos (sortBy cmpPreRegion ((simplifyStarRegs (demoteSingletons (dropDead p))).map preCanonRegion)))
    have h7 := relabelPos_bisim (sortBy cmpRegion
      ((relabelPos (sortBy cmpPreRegion ((simplifyStarRegs (demoteSingletons (dropDead p))).map preCanonRegion))).map canonOrientRegion))
    exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7

/-! ### 5. Single-Move Witness Verifier (`MoveSpec`, `stepWitness`) & Full Move Generator (`execMoves`) -/

/-- Specification of a single planar Sprouts move on a position. -/
inductive MoveSpec where
  | merge (rIdx p q i j : Nat)
  | selfLoop (rIdx p i : Nat) (mask : List Bool)
  | sameSplit (rIdx p i j : Nat) (mask : List Bool)
  deriving Repr, DecidableEq

/-- Partition a list of boundaries according to a boolean mask (`true ↦ left`, `false ↦ right`). -/
def applyMask : List Bool → List Boundary → List Boundary × List Boundary
  | [], xs => ([], xs)
  | _, [] => ([], [])
  | m :: ms, x :: xs =>
    let (l, r) := applyMask ms xs
    if m then (x :: l, r) else (l, x :: r)

private theorem applyMask_bipartition (mask : List Bool) (xs : List Boundary) :
    Bipartition xs (applyMask mask xs).1 (applyMask mask xs).2 := by
  induction mask generalizing xs with
  | nil => simp only [applyMask]; exact bip_all_right xs
  | cons m ms ih =>
    cases xs with
    | nil => exact Bipartition.nil
    | cons x xs' =>
      simp only [applyMask]
      cases m
      · exact Bipartition.right (ih xs')
      · exact Bipartition.left (ih xs')

/-- Verify and execute a single move witness `mv` on `pos`, returning `some (normalizePos nextP)` if legal. -/
def stepWitness (pos : Pos) (mv : MoveSpec) : Option Pos :=
  let c := freshId pos
  let uNew := c + 1
  let vNew := c + 2
  match mv with
  | .merge rIdx p q i j =>
    if hr : rIdx < pos.length then
      let r := pos[rIdx]
      if hpq : p < q ∧ q < r.length then
        let bp := r[p]'(Nat.lt_trans hpq.1 hpq.2)
        let bq := r[q]'hpq.2
        if hij : i < bp.length ∧ j < bq.length then
          let u := bp[i]'hij.1
          let v := bq[j]'hij.2
          if (u == 0 && bp.length != 1) || (v == 0 && bq.length != 1) || (u ≥ 3 && u == v) then
            none
          else
            let (walkP, deadP) := walkMerge u (bp.take i) (bp.drop (i + 1)) uNew
            let (walkQ, deadQ) := walkMerge v (bq.take j) (bq.drop (j + 1)) vNew
            let merged := walkP ++ [c] ++ walkQ ++ [c]
            let otherBs := r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r.drop (q + 1)
            let nextP := removeDead (deadP ++ deadQ)
              (pos.take rIdx ++ (otherBs ++ [merged]) :: pos.drop (rIdx + 1))
            some (normalizePos nextP)
        else none
      else none
    else none
  | .selfLoop rIdx p i mask =>
    if hr : rIdx < pos.length then
      let r := pos[rIdx]
      if hp : p < r.length then
        let bp := r[p]
        if hi : i < bp.length then
          let u := bp[i]
          if !((u == 0 && bp.length == 1) || u == 1) then none
          else
            let otherBs := r.take p ++ r.drop (p + 1)
            let (o1, o2) := applyMask mask otherBs
            let b1 := if u == 0 then [uNew, c] else bp.drop (i + 1) ++ bp.take i ++ [c]
            let b2 := if u == 0 then [uNew, c] else [c]
            let nextP := pos.take rIdx ++ (b1 :: o1) :: (b2 :: o2) :: pos.drop (rIdx + 1)
            some (normalizePos nextP)
        else none
      else none
    else none
  | .sameSplit rIdx p i j mask =>
    if hr : rIdx < pos.length then
      let r := pos[rIdx]
      if hp : p < r.length then
        let bp := r[p]
        if hij : i < j ∧ j < bp.length then
          let u := bp[i]'(Nat.lt_trans hij.1 hij.2)
          let v := bp[j]'hij.2
          if u == 0 || v == 0 || (u ≥ 3 && u == v) then none
          else
            let otherBs := r.take p ++ r.drop (p + 1)
            let (o1, o2) := applyMask mask otherBs
            let (uKeep, deadU) := splitKeep u uNew
            let (vKeep, deadV) := splitKeep v vNew
            let pPre := bp.take i
            let pMid := (bp.drop (i + 1)).take (j - i - 1)
            let pSuf := bp.drop (j + 1)
            let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
            let b2 := uKeep ++ pMid ++ vKeep ++ [c]
            let nextP := removeDead (deadU ++ deadV)
              (pos.take rIdx ++ (b1 :: o1) :: (b2 :: o2) :: pos.drop (rIdx + 1))
            some (normalizePos nextP)
        else none
      else none
    else none

private theorem list_split_one {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (ih (by omega))

private theorem list_split_one_singleton {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l = l.take i ++ [l[i]] ++ l.drop (i + 1) := by
  simp only [List.append_assoc, List.singleton_append]
  exact list_split_one l hi

private theorem list_split_two {α : Type} (l : List α) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    l = l.take i ++ l[i]'(Nat.lt_trans hij hj) :: (l.drop (i + 1)).take (j - i - 1) ++ l[j] :: l.drop (j + 1) := by
  have h1 := list_split_one l (Nat.lt_trans hij hj)
  have hdrop_len : j - i - 1 < (l.drop (i + 1)).length := by simp; omega
  have h2 := list_split_one (l.drop (i + 1)) hdrop_len
  have hget : (l.drop (i + 1))[j - i - 1] = l[j] := by
    simp only [List.getElem_drop]
    congr 1; omega
  have hdrop2 : (l.drop (i + 1)).drop (j - i - 1 + 1) = l.drop (j + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget, hdrop2] at h2
  rw [h2] at h1
  simpa [List.append_assoc] using h1

private theorem list_split_two_singleton {α : Type} (l : List α) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    l = l.take i ++ [l[i]'(Nat.lt_trans hij hj)] ++ (l.drop (i + 1)).take (j - i - 1) ++ [l[j]] ++ l.drop (j + 1) := by
  simp only [List.append_assoc, List.singleton_append]
  simpa only [List.append_assoc] using list_split_two l hij hj

private theorem freshId_ne_1 (p : Pos) : freshId p ≠ freshId p + 1 :=
  Nat.ne_of_lt (Nat.lt_succ_self _)

private theorem freshId_ne_2 (p : Pos) : freshId p ≠ freshId p + 2 :=
  Nat.ne_of_lt (by show freshId p < freshId p + 2; omega)

private theorem freshId_1_ne_2 (p : Pos) : freshId p + 1 ≠ freshId p + 2 :=
  Nat.ne_of_lt (Nat.lt_succ_self _)

private theorem take_drop_eq_nil_of_length_one {α : Type} (l : List α) {i : Nat}
    (hi : i < l.length) (h1 : l.length = 1) : l.take i = [] ∧ l.drop (i + 1) = [] := by
  have hi0 : i = 0 := by omega
  subst hi0
  cases l with
  | nil => simp at h1
  | cons x xs =>
    simp at h1; subst h1; simp

/-- **Headline Theorem 2**: Every move accepted by `stepWitness` corresponds to a genuine
    `RawStep` followed by a strong bisimulation to the normalized successor. -/
theorem stepWitness_sound {p q : Pos} {mv : MoveSpec} (h : stepWitness p mv = some q) :
    ∃ q', RawStep p q' ∧ PosBisim q' q := by
  unfold stepWitness at h
  dsimp only at h
  have hc_f : FreshIn (freshId p) p := by simpa using freshId_add_freshIn p 0
  have hu_f : FreshIn (freshId p + 1) p := freshId_add_freshIn p 1
  have hv_f : FreshIn (freshId p + 2) p := freshId_add_freshIn p 2
  cases mv with
  | merge rIdx pi qi i j =>
    dsimp only at h
    split at h; · next hr =>
      split at h; · next hpq =>
        split at h; · next hij =>
          split at h
          · cases h
          · next hok =>
            simp only [Option.some.injEq] at h
            subst h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
              decide_eq_true_eq, not_or, not_and] at hok
            let r := p[rIdx]
            let bp := r[pi]'(Nat.lt_trans hpq.1 hpq.2)
            let bq := r[qi]'hpq.2
            have hp_eq : p = p.take rIdx ++ (r.take pi ++ (bp.take i ++ [bp[i]'hij.1] ++ bp.drop (i + 1)) ::
                (r.drop (pi + 1)).take (qi - pi - 1) ++ (bq.take j ++ [bq[j]'hij.2] ++ bq.drop (j + 1)) ::
                r.drop (qi + 1)) :: p.drop (rIdx + 1) := by
              have h1 := list_split_one p hr
              have h2 := list_split_two r hpq.1 hpq.2
              have h3 := list_split_one_singleton bp hij.1
              have h4 := list_split_one_singleton bq hij.2
              change p = p.take rIdx ++ r :: p.drop (rIdx + 1) at h1
              rw [← h3, ← h4, ← h2]
              exact h1
            have hu0 : bp[i]'hij.1 = 0 → bp.take i = [] ∧ bp.drop (i + 1) = [] := fun h0 =>
              take_drop_eq_nil_of_length_one bp hij.1 (Classical.byContradiction fun hne => hok.1.1 h0 hne)
            have hv0 : bq[j]'hij.2 = 0 → bq.take j = [] ∧ bq.drop (j + 1) = [] := fun h0 =>
              take_drop_eq_nil_of_length_one bq hij.2 (Classical.byContradiction fun hne => hok.1.2 h0 hne)
            have hneq : ¬ (bp[i]'hij.1 ≥ 3 ∧ bp[i]'hij.1 = bq[j]'hij.2) := fun ⟨h3, heq⟩ => hok.2 h3 heq
            have hstep0 := RawStep.merge (p.take rIdx) (p.drop (rIdx + 1))
              (r.take pi) ((r.drop (pi + 1)).take (qi - pi - 1)) (r.drop (qi + 1))
              (bp.take i) (bp.drop (i + 1)) (bq.take j) (bq.drop (j + 1))
              (bp[i]'hij.1) (bq[j]'hij.2) (freshId p) (freshId p + 1) (freshId p + 2)
              hu0 hv0 hneq
              (Eq.mp (congrArg (FreshIn _) hp_eq) hc_f)
              (Eq.mp (congrArg (FreshIn _) hp_eq) hu_f)
              (Eq.mp (congrArg (FreshIn _) hp_eq) hv_f)
              (freshId_ne_1 p) (freshId_ne_2 p) (freshId_1_ne_2 p)
            have hstep : RawStep p _ := Eq.mp (congrArg (fun x => RawStep x _) hp_eq.symm) hstep0
            exact ⟨_, hstep, normalizePos_bisim _⟩
        · cases h
      · cases h
    · cases h
  | selfLoop rIdx pi i mask =>
    dsimp only at h
    split at h; · next hr =>
      split at h; · next hp =>
        split at h; · next hi =>
          split at h
          · cases h
          · next hok =>
            simp only [Option.some.injEq] at h
            subst h
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, not_and, Classical.not_not] at hok
            let r := p[rIdx]
            let bp := r[pi]
            have hp_eq : p = p.take rIdx ++ (r.take pi ++ (bp.take i ++ [bp[i]] ++ bp.drop (i + 1)) ::
                r.drop (pi + 1)) :: p.drop (rIdx + 1) := by
              have h1 := list_split_one p hr
              have h2 := list_split_one r hp
              have h3 := list_split_one_singleton bp hi
              change p = p.take rIdx ++ r :: p.drop (rIdx + 1) at h1
              rw [← h3, ← h2]
              exact h1
            have hu : bp[i] = 0 ∨ bp[i] = 1 := by
              by_cases h1 : bp[i] = 1
              · exact Or.inr h1
              · left
                exact Classical.byContradiction fun h0 => by
                  have := hok (Or.inl h0)
                  exact h1 this
            have hu0 : bp[i] = 0 → bp.take i = [] ∧ bp.drop (i + 1) = [] := fun h0 => by
              have hlen1 : bp.length = 1 := Classical.byContradiction fun hne => by
                have := hok (Or.inr hne)
                rw [h0] at this; cases this
              exact take_drop_eq_nil_of_length_one bp hi hlen1
            have hbip := applyMask_bipartition mask (r.take pi ++ r.drop (pi + 1))
            have hstep0 := RawStep.selfLoop (p.take rIdx) (p.drop (rIdx + 1))
              (r.take pi) (r.drop (pi + 1))
              (applyMask mask (r.take pi ++ r.drop (pi + 1))).1
              (applyMask mask (r.take pi ++ r.drop (pi + 1))).2
              (bp.take i) (bp.drop (i + 1)) bp[i] (freshId p) (freshId p + 1)
              hu hu0 hbip
              (Eq.mp (congrArg (FreshIn _) hp_eq) hc_f)
              (Eq.mp (congrArg (FreshIn _) hp_eq) hu_f)
              (freshId_ne_1 p)
            have hstep : RawStep p _ := Eq.mp (congrArg (fun x => RawStep x _) hp_eq.symm) hstep0
            refine ⟨_, hstep, ?_⟩
            by_cases h0 : p[rIdx][pi][i] = 0
            · simp only [bp, r, h0, beq_self_eq_true, ↓reduceIte]
              exact normalizePos_bisim _
            · simp only [bp, r, h0, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
              exact normalizePos_bisim _
        · cases h
      · cases h
    · cases h
  | sameSplit rIdx pi i j mask =>
    dsimp only at h
    split at h; · next hr =>
      split at h; · next hp =>
        split at h; · next hij =>
          split at h
          · cases h
          · next hok =>
            simp only [Option.some.injEq] at h
            subst h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
              not_or, not_and] at hok
            let r := p[rIdx]
            let bp := r[pi]
            have hp_eq : p = p.take rIdx ++ (r.take pi ++
                (bp.take i ++ [bp[i]'(Nat.lt_trans hij.1 hij.2)] ++ (bp.drop (i + 1)).take (j - i - 1) ++
                  [bp[j]'hij.2] ++ bp.drop (j + 1)) :: r.drop (pi + 1)) :: p.drop (rIdx + 1) := by
              have h1 := list_split_one p hr
              have h2 := list_split_one r hp
              have h3 := list_split_two_singleton bp hij.1 hij.2
              change p = p.take rIdx ++ r :: p.drop (rIdx + 1) at h1
              rw [← h3, ← h2]
              exact h1
            have hbip := applyMask_bipartition mask (r.take pi ++ r.drop (pi + 1))
            have hneq : ¬ (bp[i]'(Nat.lt_trans hij.1 hij.2) ≥ 3 ∧ bp[i]'(Nat.lt_trans hij.1 hij.2) = bp[j]'hij.2) :=
              fun ⟨h3, heq⟩ => hok.2 h3 heq
            have hstep0 := RawStep.sameSplit (p.take rIdx) (p.drop (rIdx + 1))
              (r.take pi) (r.drop (pi + 1))
              (applyMask mask (r.take pi ++ r.drop (pi + 1))).1
              (applyMask mask (r.take pi ++ r.drop (pi + 1))).2
              (bp.take i) ((bp.drop (i + 1)).take (j - i - 1)) (bp.drop (j + 1))
              (bp[i]'(Nat.lt_trans hij.1 hij.2)) (bp[j]'hij.2) (freshId p) (freshId p + 1) (freshId p + 2)
              hok.1.1 hok.1.2 hneq hbip
              (Eq.mp (congrArg (FreshIn _) hp_eq) hc_f)
              (Eq.mp (congrArg (FreshIn _) hp_eq) hu_f)
              (Eq.mp (congrArg (FreshIn _) hp_eq) hv_f)
              (freshId_ne_1 p) (freshId_ne_2 p) (freshId_1_ne_2 p)
            have hstep : RawStep p _ := Eq.mp (congrArg (fun x => RawStep x _) hp_eq.symm) hstep0
            exact ⟨_, hstep, normalizePos_bisim _⟩
        · cases h
      · cases h
    · cases h

/-! #### 5.1 Multiset Bipartitions & Full Move Generator (`execMoves`) -/

/-- Group consecutive equal elements into `(elem, count)` runs. -/
def groupRuns {α : Type} [BEq α] : List α → List (α × Nat)
  | [] => []
  | x :: xs =>
    match groupRuns xs with
    | (y, k) :: rest => if x == y then (y, k + 1) :: rest else (x, 1) :: (y, k) :: rest
    | [] => [(x, 1)]

/-- Enumerate all distinct bipartitions of `otherBs` by grouping consecutive identical boundaries. -/
def multisetBipartitions (otherBs : List Boundary) : List (List Boundary × List Boundary) :=
  let rec go : List (Boundary × Nat) → List (List Boundary × List Boundary)
    | [] => [([], [])]
    | (b, k) :: rest =>
      let subs := go rest
      (List.range (k + 1)).flatMap fun j =>
        let l := List.replicate j b
        let r := List.replicate (k - j) b
        subs.map fun (o1, o2) => (l ++ o1, r ++ o2)
  go (groupRuns otherBs)

private theorem groupRuns_flatten (xs : List Boundary) :
    (groupRuns xs).flatMap (fun p => List.replicate p.2 p.1) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [groupRuns]
    cases hg : groupRuns xs with
    | nil =>
      rw [hg] at ih
      simp only [List.flatMap_nil] at ih
      subst ih; rfl
    | cons p rest =>
      obtain ⟨y, k⟩ := p
      rw [hg] at ih
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.replicate_succ, List.cons_append]
        simpa [List.flatMap_cons] using congrArg (x :: ·) ih
      · simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.replicate_one, List.singleton_append]
        exact congrArg (x :: ·) ih

private theorem bipartition_replicate_iff {b : Boundary} {k : Nat} {l r : List Boundary} :
    Bipartition (List.replicate k b) l r ↔ ∃ j ≤ k, l = List.replicate j b ∧ r = List.replicate (k - j) b := by
  induction k generalizing l r with
  | zero =>
    simp only [List.replicate_zero]
    constructor
    · intro h; cases h; exact ⟨0, Nat.le_refl 0, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact Bipartition.nil
  | succ k ih =>
    simp only [List.replicate_succ]
    constructor
    · intro h
      cases h with
      | left hsub =>
        obtain ⟨j, hj, rfl, rfl⟩ := ih.mp hsub
        exact ⟨j + 1, by omega, rfl, by simp [Nat.succ_sub_succ]⟩
      | right hsub =>
        obtain ⟨j, hj, rfl, rfl⟩ := ih.mp hsub
        refine ⟨j, by omega, rfl, ?_⟩
        rw [Nat.succ_sub hj]; rfl
    · rintro ⟨j, hj, rfl, rfl⟩
      cases j with
      | zero =>
        simp only [Nat.sub_zero, List.replicate_zero, List.replicate_succ]
        exact Bipartition.right (ih.mpr ⟨0, Nat.zero_le k, rfl, rfl⟩)
      | succ j' =>
        simp only [List.replicate_succ, Nat.succ_sub_succ]
        exact Bipartition.left (ih.mpr ⟨j', by omega, rfl, rfl⟩)

private theorem bipartition_append_iff {α : Type} {xs ys l r : List α} :
    Bipartition (xs ++ ys) l r ↔
      ∃ l1 r1 l2 r2, l = l1 ++ l2 ∧ r = r1 ++ r2 ∧ Bipartition xs l1 r1 ∧ Bipartition ys l2 r2 := by
  induction xs generalizing l r with
  | nil =>
    simp only [List.nil_append]
    constructor
    · intro h; exact ⟨[], [], l, r, rfl, rfl, Bipartition.nil, h⟩
    · rintro ⟨l1, r1, l2, r2, rfl, rfl, h1, h2⟩; cases h1; exact h2
  | cons a as ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | left hsub =>
        obtain ⟨l1, r1, l2, r2, rfl, rfl, h1, h2⟩ := ih.mp hsub
        exact ⟨a :: l1, r1, l2, r2, rfl, rfl, Bipartition.left h1, h2⟩
      | right hsub =>
        obtain ⟨l1, r1, l2, r2, rfl, rfl, h1, h2⟩ := ih.mp hsub
        exact ⟨l1, a :: r1, l2, r2, rfl, rfl, Bipartition.right h1, h2⟩
    · rintro ⟨l1, r1, l2, r2, rfl, rfl, h1, h2⟩
      cases h1 with
      | left h1' => exact Bipartition.left (ih.mpr ⟨_, _, l2, r2, rfl, rfl, h1', h2⟩)
      | right h1' => exact Bipartition.right (ih.mpr ⟨_, _, l2, r2, rfl, rfl, h1', h2⟩)

private theorem mem_multisetBipartitions_iff {otherBs o1 o2 : List Boundary} :
    (o1, o2) ∈ multisetBipartitions otherBs ↔ Bipartition otherBs o1 o2 := by
  unfold multisetBipartitions
  have hgo : ∀ (runs : List (Boundary × Nat)) (o1 o2 : List Boundary),
      (o1, o2) ∈ multisetBipartitions.go runs ↔
        Bipartition (runs.flatMap (fun p => List.replicate p.2 p.1)) o1 o2 := by
    intro runs
    induction runs with
    | nil =>
      intro o1 o2
      simp only [multisetBipartitions.go, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.flatMap_nil]
      exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; exact Bipartition.nil,
        fun h => by cases h; exact ⟨rfl, rfl⟩⟩
    | cons p rest ih =>
      obtain ⟨b, k⟩ := p
      intro o1 o2
      simp only [multisetBipartitions.go, List.mem_flatMap, List.mem_range, List.mem_map,
        Prod.mk.injEq, List.flatMap_cons, bipartition_append_iff, bipartition_replicate_iff]
      constructor
      · rintro ⟨j, hj, ⟨s1, s2⟩, hs, rfl, rfl⟩
        exact ⟨List.replicate j b, List.replicate (k - j) b, s1, s2, rfl, rfl,
          ⟨j, by omega, rfl, rfl⟩, (ih s1 s2).mp hs⟩
      · rintro ⟨l1, r1, l2, r2, rfl, rfl, ⟨j, hj, rfl, rfl⟩, h2⟩
        exact ⟨j, by omega, (l2, r2), (ih l2 r2).mpr h2, rfl, rfl⟩
  rw [hgo, groupRuns_flatten]

/-- Raw (un-deduplicated) list of canonicalized successors of `pos`. -/
def execMovesRaw (pos : Pos) : List Pos :=
  let c := freshId pos
  let uNew := c + 1
  let vNew := c + 2
  (List.range pos.length).flatMap fun rIdx =>
    match pos[rIdx]? with
    | none => []
    | some r =>
      let rPre := pos.take rIdx
      let rSuf := pos.drop (rIdx + 1)
      let mergeMoves : List Pos :=
        (List.range r.length).flatMap fun p =>
          if p > 0 && r[p]? == r[p - 1]? then []
          else match r[p]? with
          | none => []
          | some bp =>
            ((List.range (r.length - (p + 1))).map (· + (p + 1))).flatMap fun q =>
              if q > p + 1 && r[q]? == r[q - 1]? then []
              else match r[q]? with
              | none => []
              | some bq =>
                let otherBs := r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r.drop (q + 1)
                (List.range bp.length).flatMap fun i =>
                  match bp[i]? with
                  | none => []
                  | some u =>
                    if u == 0 && bp.length != 1 then []
                    else
                      let (walkP, deadP) := walkMerge u (bp.take i) (bp.drop (i + 1)) uNew
                      (List.range bq.length).flatMap fun j =>
                        match bq[j]? with
                        | none => []
                        | some v =>
                          if (v == 0 && bq.length != 1) || (u ≥ 3 && u == v) then []
                          else
                            let (walkQ, deadQ) := walkMerge v (bq.take j) (bq.drop (j + 1)) vNew
                            let merged := walkP ++ [c] ++ walkQ ++ [c]
                            let nextP := removeDead (deadP ++ deadQ) (rPre ++ (otherBs ++ [merged]) :: rSuf)
                            [normalizePos nextP]
      let splitMoves : List Pos :=
        (List.range r.length).flatMap fun p =>
          if p > 0 && r[p]? == r[p - 1]? then []
          else match r[p]? with
          | none => []
          | some bp =>
            let otherBs := r.take p ++ r.drop (p + 1)
            let bips := multisetBipartitions otherBs
            let selfLoops : List Pos :=
              (List.range bp.length).flatMap fun i =>
                match bp[i]? with
                | none => []
                | some u =>
                  if !((u == 0 && bp.length == 1) || u == 1) then []
                  else
                    let b1 := if u == 0 then [uNew, c] else bp.drop (i + 1) ++ bp.take i ++ [c]
                    let b2 := if u == 0 then [uNew, c] else [c]
                    bips.map fun (o1, o2) =>
                      normalizePos (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
            let sameSplits : List Pos :=
              (List.range bp.length).flatMap fun i =>
                match bp[i]? with
                | none => []
                | some u =>
                  if u == 0 then []
                  else
                    let (uKeep, deadU) := splitKeep u uNew
                    let pPre := bp.take i
                    ((List.range (bp.length - (i + 1))).map (· + (i + 1))).flatMap fun j =>
                      match bp[j]? with
                      | none => []
                      | some v =>
                        if v == 0 || (u ≥ 3 && u == v) then []
                        else
                          let (vKeep, deadV) := splitKeep v vNew
                          let pMid := (bp.drop (i + 1)).take (j - i - 1)
                          let pSuf := bp.drop (j + 1)
                          let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
                          let b2 := uKeep ++ pMid ++ vKeep ++ [c]
                          bips.map fun (o1, o2) =>
                            normalizePos (removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf))
            selfLoops ++ sameSplits
      mergeMoves ++ splitMoves

/-- Full canonicalized and deduplicated move generator for a planar Sprouts position. -/
def execMoves (pos : Pos) : List Pos :=
  sortDedupPos (execMovesRaw pos)

private theorem mem_dedupSorted_iff {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α} :
    x ∈ dedupSorted l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a as ih =>
    cases as with
    | nil => simp [dedupSorted]
    | cons b bs =>
      simp only [dedupSorted]
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h'; exact Or.inl rfl; exact h'⟩
      · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem mem_sortDedupPos_iff {x : Pos} {ps : List Pos} :
    x ∈ sortDedupPos ps ↔ x ∈ ps := by
  unfold sortDedupPos
  rw [mem_dedupSorted_iff]
  exact (sortBy_perm cmpPos ps).mem_iff.symm

/-- **Headline Theorem 4**: Every position returned by `execMoves p` is strongly bisimilar
    to a genuine `RawStep` successor of `p`. -/
theorem execMoves_sound {p q : Pos} (h : q ∈ execMoves p) :
    ∃ q', RawStep p q' ∧ PosBisim q' q := by
  rw [execMoves, mem_sortDedupPos_iff] at h
  unfold execMovesRaw at h
  dsimp only at h
  have hc_f : FreshIn (freshId p) p := by simpa using freshId_add_freshIn p 0
  have hu_f : FreshIn (freshId p + 1) p := freshId_add_freshIn p 1
  have hv_f : FreshIn (freshId p + 2) p := freshId_add_freshIn p 2
  rw [List.mem_flatMap] at h
  obtain ⟨rIdx, hrIdx, hreg⟩ := h
  rw [List.mem_range] at hrIdx
  rw [List.getElem?_eq_getElem hrIdx] at hreg
  dsimp only at hreg
  let r := p[rIdx]
  rcases List.mem_append.mp hreg with hmerge | hsplit
  · -- Kind I: merge
    rw [List.mem_flatMap] at hmerge
    obtain ⟨pi, hpi, hmerge⟩ := hmerge
    rw [List.mem_range] at hpi
    split at hmerge; · cases hmerge
    rw [List.getElem?_eq_getElem hpi] at hmerge
    dsimp only at hmerge
    rw [List.mem_flatMap] at hmerge
    obtain ⟨qi, hqi_mem, hmerge⟩ := hmerge
    rw [List.mem_map] at hqi_mem
    obtain ⟨dq, hdq, rfl⟩ := hqi_mem
    rw [List.mem_range] at hdq
    have hpq : pi < dq + (pi + 1) := by omega
    have hqi : dq + (pi + 1) < r.length := by change dq < r.length - (pi + 1) at hdq; omega
    split at hmerge; · cases hmerge
    rw [List.getElem?_eq_getElem hqi] at hmerge
    dsimp only at hmerge
    rw [List.mem_flatMap] at hmerge
    obtain ⟨i, hi, hmerge⟩ := hmerge
    rw [List.mem_range] at hi
    rw [List.getElem?_eq_getElem hi] at hmerge
    dsimp only at hmerge
    split at hmerge; · cases hmerge
    next hu_ok =>
      rw [List.mem_flatMap] at hmerge
      obtain ⟨j, hj, hmerge⟩ := hmerge
      rw [List.mem_range] at hj
      rw [List.getElem?_eq_getElem hj] at hmerge
      dsimp only at hmerge
      split at hmerge; · cases hmerge
      next hv_ok =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmerge
        subst hmerge
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and] at hu_ok
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, not_or, not_and] at hv_ok
        let bp := r[pi]
        let bq := r[dq + (pi + 1)]
        have hp_eq : p = p.take rIdx ++ (r.take pi ++ (bp.take i ++ [bp[i]] ++ bp.drop (i + 1)) ::
            (r.drop (pi + 1)).take (dq + (pi + 1) - pi - 1) ++ (bq.take j ++ [bq[j]] ++ bq.drop (j + 1)) ::
            r.drop (dq + (pi + 1) + 1)) :: p.drop (rIdx + 1) := by
          have h1 := list_split_one p hrIdx
          have h2 := list_split_two r hpq hqi
          have h3 := list_split_one_singleton bp hi
          have h4 := list_split_one_singleton bq hj
          change p = p.take rIdx ++ r :: p.drop (rIdx + 1) at h1
          rw [← h3, ← h4, ← h2]
          exact h1
        have hu0 : bp[i] = 0 → bp.take i = [] ∧ bp.drop (i + 1) = [] := fun h0 =>
          take_drop_eq_nil_of_length_one bp hi (Classical.byContradiction fun hne => hu_ok h0 hne)
        have hv0 : bq[j] = 0 → bq.take j = [] ∧ bq.drop (j + 1) = [] := fun h0 =>
          take_drop_eq_nil_of_length_one bq hj (Classical.byContradiction fun hne => hv_ok.1 h0 hne)
        have hneq : ¬ (bp[i] ≥ 3 ∧ bp[i] = bq[j]) := fun ⟨h3, heq⟩ => hv_ok.2 h3 heq
        have hstep0 := RawStep.merge (p.take rIdx) (p.drop (rIdx + 1))
          (r.take pi) ((r.drop (pi + 1)).take (dq + (pi + 1) - pi - 1)) (r.drop (dq + (pi + 1) + 1))
          (bp.take i) (bp.drop (i + 1)) (bq.take j) (bq.drop (j + 1))
          bp[i] bq[j] (freshId p) (freshId p + 1) (freshId p + 2)
          hu0 hv0 hneq
          (Eq.mp (congrArg (FreshIn _) hp_eq) hc_f)
          (Eq.mp (congrArg (FreshIn _) hp_eq) hu_f)
          (Eq.mp (congrArg (FreshIn _) hp_eq) hv_f)
          (freshId_ne_1 p) (freshId_ne_2 p) (freshId_1_ne_2 p)
        have hstep : RawStep p _ := Eq.mp (congrArg (fun x => RawStep x _) hp_eq.symm) hstep0
        exact ⟨_, hstep, normalizePos_bisim _⟩
  · -- Kind II: selfLoop or sameSplit
    rw [List.mem_flatMap] at hsplit
    obtain ⟨pi, hpi, hsplit⟩ := hsplit
    rw [List.mem_range] at hpi
    split at hsplit; · cases hsplit
    rw [List.getElem?_eq_getElem hpi] at hsplit
    dsimp only at hsplit
    let bp := r[pi]
    rcases List.mem_append.mp hsplit with hself | hsame
    · -- Kind IIa: selfLoop
      rw [List.mem_flatMap] at hself
      obtain ⟨i, hi, hself⟩ := hself
      rw [List.mem_range] at hi
      rw [List.getElem?_eq_getElem hi] at hself
      dsimp only at hself
      split at hself; · cases hself
      next hok =>
        rw [List.mem_map] at hself
        obtain ⟨⟨o1, o2⟩, hbip_mem, rfl⟩ := hself
        have hbip : Bipartition (r.take pi ++ r.drop (pi + 1)) o1 o2 :=
          mem_multisetBipartitions_iff.mp hbip_mem
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, not_and, Classical.not_not] at hok
        have hu : bp[i] = 0 ∨ bp[i] = 1 := by
          by_cases h1 : bp[i] = 1
          · exact Or.inr h1
          · left; exact Classical.byContradiction fun h0 => h1 (hok (Or.inl h0))
        have hu0 : bp[i] = 0 → bp.take i = [] ∧ bp.drop (i + 1) = [] := fun h0 => by
          have hlen1 : bp.length = 1 := Classical.byContradiction fun hne => by
            have := hok (Or.inr hne); rw [h0] at this; cases this
          exact take_drop_eq_nil_of_length_one bp hi hlen1
        have hp_eq : p = p.take rIdx ++ (r.take pi ++ (bp.take i ++ [bp[i]] ++ bp.drop (i + 1)) ::
            r.drop (pi + 1)) :: p.drop (rIdx + 1) := by
          have h1 := list_split_one p hrIdx
          have h2 := list_split_one r hpi
          have h3 := list_split_one_singleton bp hi
          change p = p.take rIdx ++ r :: p.drop (rIdx + 1) at h1
          rw [← h3, ← h2]
          exact h1
        have hstep0 := RawStep.selfLoop (p.take rIdx) (p.drop (rIdx + 1))
          (r.take pi) (r.drop (pi + 1)) o1 o2 (bp.take i) (bp.drop (i + 1))
          bp[i] (freshId p) (freshId p + 1) hu hu0 hbip
          (Eq.mp (congrArg (FreshIn _) hp_eq) hc_f)
          (Eq.mp (congrArg (FreshIn _) hp_eq) hu_f)
          (freshId_ne_1 p)
        have hstep : RawStep p _ := Eq.mp (congrArg (fun x => RawStep x _) hp_eq.symm) hstep0
        refine ⟨_, hstep, ?_⟩
        by_cases h0 : p[rIdx][pi][i] = 0
        · simp only [bp, r, h0, beq_self_eq_true, ↓reduceIte]
          exact normalizePos_bisim _
        · simp only [bp, r, h0, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
          exact normalizePos_bisim _
    · -- Kind IIb: sameSplit
      rw [List.mem_flatMap] at hsame
      obtain ⟨i, hi, hsame⟩ := hsame
      rw [List.mem_range] at hi
      rw [List.getElem?_eq_getElem hi] at hsame
      dsimp only at hsame
      split at hsame; · cases hsame
      next hu0_b =>
        have hu0 : bp[i] ≠ 0 := fun h => hu0_b (beq_iff_eq.mpr h)
        rw [List.mem_flatMap] at hsame
        obtain ⟨j, hj_mem, hsame⟩ := hsame
        rw [List.mem_map] at hj_mem
        obtain ⟨dj, hdj, rfl⟩ := hj_mem
        rw [List.mem_range] at hdj
        have hij : i < dj + (i + 1) := by omega
        have hj : dj + (i + 1) < bp.length := by change dj < bp.length - (i + 1) at hdj; omega
        rw [List.getElem?_eq_getElem hj] at hsame
        dsimp only at hsame
        split at hsame; · cases hsame
        next hv_ok =>
          rw [List.mem_map] at hsame
          obtain ⟨⟨o1, o2⟩, hbip_mem, rfl⟩ := hsame
          have hbip : Bipartition (r.take pi ++ r.drop (pi + 1)) o1 o2 :=
            mem_multisetBipartitions_iff.mp hbip_mem
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            not_or, not_and] at hv_ok
          have hneq : ¬ (bp[i] ≥ 3 ∧ bp[i] = bp[dj + (i + 1)]) := fun ⟨h3, heq⟩ => hv_ok.2 h3 heq
          have hp_eq : p = p.take rIdx ++ (r.take pi ++
              (bp.take i ++ [bp[i]] ++ (bp.drop (i + 1)).take (dj + (i + 1) - i - 1) ++
                [bp[dj + (i + 1)]] ++ bp.drop (dj + (i + 1) + 1)) :: r.drop (pi + 1)) :: p.drop (rIdx + 1) := by
            have h1 := list_split_one p hrIdx
            have h2 := list_split_one r hpi
            have h3 := list_split_two_singleton bp hij hj
            change p = p.take rIdx ++ r :: p.drop (rIdx + 1) at h1
            rw [← h3, ← h2]
            exact h1
          have hstep0 := RawStep.sameSplit (p.take rIdx) (p.drop (rIdx + 1))
            (r.take pi) (r.drop (pi + 1)) o1 o2
            (bp.take i) ((bp.drop (i + 1)).take (dj + (i + 1) - i - 1)) (bp.drop (dj + (i + 1) + 1))
            bp[i] bp[dj + (i + 1)] (freshId p) (freshId p + 1) (freshId p + 2)
            hu0 hv_ok.1 hneq hbip
            (Eq.mp (congrArg (FreshIn _) hp_eq) hc_f)
            (Eq.mp (congrArg (FreshIn _) hp_eq) hu_f)
            (Eq.mp (congrArg (FreshIn _) hp_eq) hv_f)
            (freshId_ne_1 p) (freshId_ne_2 p) (freshId_1_ne_2 p)
          have hstep : RawStep p _ := Eq.mp (congrArg (fun x => RawStep x _) hp_eq.symm) hstep0
          exact ⟨_, hstep, normalizePos_bisim _⟩

/-! #### 5.2 Completeness of `execMoves` (`execMoves_complete`) -/

private theorem find_first_adj_eq {α : Type} [BEq α] [LawfulBEq α] (r : List α)
    (lo p : Nat) (hlo : lo ≤ p) (hp : p < r.length) :
    ∃ p0, ∃ (_ : lo ≤ p0) (h2 : p0 ≤ p), r[p0]'(Nat.lt_of_le_of_lt h2 hp) = r[p] ∧
      ¬ (p0 > lo ∧ r[p0]? == r[p0 - 1]?) := by
  induction p with
  | zero =>
    have hlo0 : lo = 0 := by omega
    subst hlo0
    exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, rfl, by omega⟩
  | succ k ih =>
    by_cases hgt : k + 1 > lo
    · by_cases heq : r[k + 1]? == r[k]?
      · have hkeq : r[k]'(by omega) = r[k + 1] := by
          simp only [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem (by omega : k < r.length),
            beq_iff_eq, Option.some.injEq] at heq
          exact heq.symm
        obtain ⟨p0, h1, h2, h3, h4⟩ := ih (by omega) (by omega)
        exact ⟨p0, h1, by omega, h3.trans hkeq, h4⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, rfl, fun ⟨_, h⟩ => heq h⟩
    · exact ⟨k + 1, by omega, Nat.le_refl _, rfl, fun ⟨h, _⟩ => hgt h⟩

private theorem perm_remove_one_eq {α : Type} (r : List α) {p p0 : Nat}
    (hp : p < r.length) (hp0 : p0 < r.length) (heq : r[p0] = r[p]) :
    (r.take p ++ r.drop (p + 1)).Perm (r.take p0 ++ r.drop (p0 + 1)) := by
  have h1 : (r[p] :: (r.take p ++ r.drop (p + 1))).Perm r :=
    Eq.mp (congrArg (List.Perm _) (list_split_one r hp).symm) List.perm_middle.symm
  have h2 : r.Perm (r[p0] :: (r.take p0 ++ r.drop (p0 + 1))) :=
    Eq.mp (congrArg (fun x => List.Perm x _) (list_split_one r hp0).symm) List.perm_middle
  have h3 := h1.trans h2
  rw [heq] at h3
  exact (List.perm_cons r[p]).mp h3

private theorem perm_remove_two_eq {α : Type} (r : List α) {p q p0 q0 : Nat}
    (hpq : p < q) (hq : q < r.length) (hpq0 : p0 < q0) (hq0 : q0 < r.length)
    (heqp : r[p0]'(Nat.lt_trans hpq0 hq0) = r[p]'(Nat.lt_trans hpq hq))
    (heqq : r[q0] = r[q]) :
    (r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r.drop (q + 1)).Perm
      (r.take p0 ++ (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r.drop (q0 + 1)) := by
  have h1 : (r[p]'(Nat.lt_trans hpq hq) :: r[q] ::
      (r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r.drop (q + 1))).Perm r := by
    have hs : r.take p ++ r[p]'(Nat.lt_trans hpq hq) :: ((r.drop (p + 1)).take (q - p - 1) ++ r[q] :: r.drop (q + 1)) = r := by
      have := list_split_two r hpq hq
      simpa only [List.append_assoc] using this.symm
    have ha : (r[q] :: (r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r.drop (q + 1))).Perm
        (r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r[q] :: r.drop (q + 1)) :=
      List.perm_middle.symm
    have hb : (r[p]'(Nat.lt_trans hpq hq) ::
        (r.take p ++ (r.drop (p + 1)).take (q - p - 1) ++ r[q] :: r.drop (q + 1))).Perm
        (r.take p ++ r[p]'(Nat.lt_trans hpq hq) :: ((r.drop (p + 1)).take (q - p - 1) ++ r[q] :: r.drop (q + 1))) := by
      have hm := List.perm_middle (l₁ := r.take p) (l₂ := (r.drop (p + 1)).take (q - p - 1) ++ r[q] :: r.drop (q + 1))
        (a := r[p]'(Nat.lt_trans hpq hq))
      simpa [List.append_assoc] using hm.symm
    exact Eq.mp (congrArg (List.Perm _) hs) ((List.Perm.cons _ ha).trans hb)
  have h2 : r.Perm (r[p0]'(Nat.lt_trans hpq0 hq0) :: r[q0] ::
      (r.take p0 ++ (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r.drop (q0 + 1))) := by
    have hs : r.take p0 ++ r[p0]'(Nat.lt_trans hpq0 hq0) :: ((r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r[q0] :: r.drop (q0 + 1)) = r := by
      have := list_split_two r hpq0 hq0
      simpa only [List.append_assoc] using this.symm
    have ha : (r.take p0 ++ (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r[q0] :: r.drop (q0 + 1)).Perm
        (r[q0] :: (r.take p0 ++ (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r.drop (q0 + 1))) :=
      List.perm_middle
    have hb : (r.take p0 ++ r[p0]'(Nat.lt_trans hpq0 hq0) :: ((r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r[q0] :: r.drop (q0 + 1))).Perm
        (r[p0]'(Nat.lt_trans hpq0 hq0) :: (r.take p0 ++ (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r[q0] :: r.drop (q0 + 1))) := by
      have hm := List.perm_middle (l₁ := r.take p0) (l₂ := (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r[q0] :: r.drop (q0 + 1))
        (a := r[p0]'(Nat.lt_trans hpq0 hq0))
      simp [List.append_assoc] at hm ⊢
    exact Eq.mp (congrArg (fun x => List.Perm x _) hs) (hb.trans (List.Perm.cons _ ha))
  have h3 := h1.trans h2
  rw [heqp, heqq] at h3
  exact (List.perm_cons _).mp ((List.perm_cons _).mp h3)

/-- **Headline Theorem 3**: Every legal `RawStep p q` is represented up to strong bisimulation
    in `execMoves p`. -/
theorem execMoves_complete {p q : Pos} (h : RawStep p q) :
    ∃ q' ∈ execMoves p, PosBisim q q' := by
  have hc_f : FreshIn (freshId p) p := by simpa using freshId_add_freshIn p 0
  have hu_f : FreshIn (freshId p + 1) p := freshId_add_freshIn p 1
  have hv_f : FreshIn (freshId p + 2) p := freshId_add_freshIn p 2
  cases h with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    let bp := pPre ++ [u] ++ pSuf
    let bq := qPre ++ [v] ++ qSuf
    let r := bPre ++ bp :: bMid ++ bq :: bSuf
    let pos := rPre ++ r :: rSuf
    let rIdx := rPre.length
    let pi := bPre.length
    let qi := bPre.length + 1 + bMid.length
    let i := pPre.length
    let j := qPre.length
    have hrIdx : rIdx < pos.length := by simp [pos, rIdx]
    have hpos_r : pos[rIdx] = r := by simp [pos, rIdx]
    have hpi : pi < r.length := by simp [r, pi]
    have hqi : qi < r.length := by simp [r, qi]; omega
    have hpq : pi < qi := by simp [pi, qi]; omega
    have hr_bp : r[pi] = bp := by simp [r, pi]
    have hr_bq : r[qi] = bq := by
      have : r = (bPre ++ bp :: bMid) ++ bq :: bSuf := by simp [r, List.append_assoc]
      have hlen : (bPre ++ bp :: bMid).length = qi := by simp [qi]; omega
      simp [this, ← hlen]
    obtain ⟨p0, _, hp0_le, hp0_eq, hp0_nskip⟩ := find_first_adj_eq r 0 pi (Nat.zero_le _) hpi
    have hp0_lt_qi : p0 + 1 ≤ qi := by omega
    obtain ⟨q0, hq0_ge, hq0_le, hq0_eq, hq0_nskip⟩ := find_first_adj_eq r (p0 + 1) qi hp0_lt_qi hqi
    have hp0_lt : p0 < r.length := Nat.lt_of_le_of_lt hp0_le hpi
    have hq0_lt : q0 < r.length := Nat.lt_of_le_of_lt hq0_le hqi
    have hp0_bp : r[p0] = bp := hp0_eq.trans hr_bp
    have hq0_bq : r[q0] = bq := hq0_eq.trans hr_bq
    have hi : i < bp.length := by simp [bp, i]
    have hj : j < bq.length := by simp [bq, j]
    have hbp_u : bp[i] = u := by simp [bp, i]
    have hbq_v : bq[j] = v := by simp [bq, j]
    have hbp_take : bp.take i = pPre := by simp [bp, i]
    have hbp_drop : bp.drop (i + 1) = pSuf := by simp [bp, i]
    have hbq_take : bq.take j = qPre := by simp [bq, j]
    have hbq_drop : bq.drop (j + 1) = qSuf := by simp [bq, j]
    let c1 := freshId pos
    let u1 := c1 + 1
    let v1 := c1 + 2
    let otherBs' := r.take p0 ++ (r.drop (p0 + 1)).take (q0 - p0 - 1) ++ r.drop (q0 + 1)
    let nextP1 := removeDead ((walkMerge u pPre pSuf u1).2 ++ (walkMerge v qPre qSuf v1).2)
      (rPre ++ (otherBs' ++ [(walkMerge u pPre pSuf u1).1 ++ [c1] ++ (walkMerge v qPre qSuf v1).1 ++ [c1]]) :: rSuf)
    refine ⟨normalizePos nextP1, ?_, ?_⟩
    · rw [execMoves, mem_sortDedupPos_iff]
      unfold execMovesRaw
      dsimp only
      rw [List.mem_flatMap]
      refine ⟨rIdx, List.mem_range.mpr hrIdx, ?_⟩
      rw [List.getElem?_eq_getElem hrIdx, hpos_r]
      dsimp only
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨p0, List.mem_range.mpr hp0_lt, ?_⟩
      have hp0_cond : (p0 > 0 && r[p0]? == r[p0 - 1]?) = false := by
        cases hc0 : (p0 > 0 && r[p0]? == r[p0 - 1]?) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
          exact absurd hc0 hp0_nskip
      rw [hp0_cond]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hp0_lt, hp0_bp]
      rw [List.mem_flatMap]
      refine ⟨q0, List.mem_map.mpr ⟨q0 - (p0 + 1), List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      have hq0_cond : (q0 > p0 + 1 && r[q0]? == r[q0 - 1]?) = false := by
        cases hc0 : (q0 > p0 + 1 && r[q0]? == r[q0 - 1]?) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
          exact absurd hc0 hq0_nskip
      rw [hq0_cond]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hq0_lt, hq0_bq]
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [List.getElem?_eq_getElem hi, hbp_u]
      have hu_cond : (u == 0 && bp.length != 1) = false := by
        by_cases h0 : u = 0
        · obtain ⟨h1, h2⟩ := hu0 h0
          simp [h0, bp, h1, h2]
        · simp [beq_false_of_ne h0]
      simp only [hu_cond, Bool.false_eq_true, ↓reduceIte, hbp_take, hbp_drop]
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [List.getElem?_eq_getElem hj, hbq_v]
      have hv_cond : ((v == 0 && bq.length != 1) || (u ≥ 3 && u == v)) = false := by
        have h1 : (v == 0 && bq.length != 1) = false := by
          by_cases h0 : v = 0
          · obtain ⟨ha, hb⟩ := hv0 h0; simp [h0, bq, ha, hb]
          · simp [beq_false_of_ne h0]
        have h2 : (u ≥ 3 && u == v) = false := by
          cases hc2 : (u ≥ 3 && u == v) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
            exact absurd hc2 hneq
        simp [h1, h2]
      simp only [hv_cond, Bool.false_eq_true, ↓reduceIte, hbq_take, hbq_drop]
      have htakeR : pos.take rIdx = rPre := by simp [pos, rIdx]
      have hdropR : pos.drop (rIdx + 1) = rSuf := by simp [pos, rIdx]
      rw [htakeR, hdropR]
      exact List.mem_cons_self
    · -- PosBisim q (normalizePos nextP1): rename (c,uNew,vNew) ↦ (c1,u1,v1), permute otherBs, then normalizePos_bisim
      obtain ⟨σ, hσc, hσu, hσv, hσfix⟩ := exists_vertPerm_three c uNew vNew c1 u1 v1
        hc.1 huNew.1 hvNew.1 hc_f.1 hu_f.1 hv_f.1 hcu hcv huv (by omega) (by omega) (by omega)
        (pairedVerts pos) hc.2 huNew.2 hvNew.2 hc_f.2 hu_f.2 hv_f.2
      have hσ_all := renamePos_fix_of_pairedVerts hσfix
      have hσ_rPre : renamePos σ.toFun rPre = rPre := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r' hr' bd hbd x hx => hσ_all r' (by simp [pos, hr']) bd hbd x hx), renamePos_id]
      have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r' hr' bd hbd x hx => hσ_all r' (by simp [pos, hr']) bd hbd x hx), renamePos_id]
      have hσ_u : σ.toFun u = u := hσ_all r (by simp [pos]) bp (by simp [r]) u (by simp [bp])
      have hσ_v : σ.toFun v = v := hσ_all r (by simp [pos]) bq (by simp [r]) v (by simp [bq])
      have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_qPre : qPre.map σ.toFun = qPre := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bq (by simp [r]) x (by simp [bq, hx])
      have hσ_qSuf : qSuf.map σ.toFun = qSuf := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bq (by simp [r]) x (by simp [bq, hx])
      have hσ_bPre : renameRegion σ.toFun bPre = bPre := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bd (by simp [r, hbd]) x hx
      have hσ_bMid : renameRegion σ.toFun bMid = bMid := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bd (by simp [r, hbd]) x hx
      have hσ_bSuf : renameRegion σ.toFun bSuf = bSuf := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bd (by simp [r, hbd]) x hx
      have hwmP := walkMerge_rename σ u pPre pSuf uNew
      have hwmQ := walkMerge_rename σ v qPre qSuf vNew
      rw [hσ_u, hσ_pPre, hσ_pSuf, hσu] at hwmP
      rw [hσ_v, hσ_qPre, hσ_qSuf, hσv] at hwmQ
      have hp1 : (walkMerge u pPre pSuf uNew).1.map σ.toFun = (walkMerge u pPre pSuf u1).1 := by simpa using (congrArg Prod.fst hwmP).symm
      have hp2 : (walkMerge u pPre pSuf uNew).2.map σ.toFun = (walkMerge u pPre pSuf u1).2 := by simpa using (congrArg Prod.snd hwmP).symm
      have hq1 : (walkMerge v qPre qSuf vNew).1.map σ.toFun = (walkMerge v qPre qSuf v1).1 := by simpa using (congrArg Prod.fst hwmQ).symm
      have hq2 : (walkMerge v qPre qSuf vNew).2.map σ.toFun = (walkMerge v qPre qSuf v1).2 := by simpa using (congrArg Prod.snd hwmQ).symm
      let q1 := removeDead ((walkMerge u pPre pSuf u1).2 ++ (walkMerge v qPre qSuf v1).2)
        (rPre ++ (bPre ++ bMid ++ bSuf ++ [(walkMerge u pPre pSuf u1).1 ++ [c1] ++ (walkMerge v qPre qSuf v1).1 ++ [c1]]) :: rSuf)
      have hren_eq : renamePos σ.toFun
          (let (walkP, deadP) := walkMerge u pPre pSuf uNew
           let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
           removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [walkP ++ [c] ++ walkQ ++ [c]]) :: rSuf)) = q1 := by
        change renamePos σ.toFun (removeDead ((walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2)
          (rPre ++ (bPre ++ bMid ++ bSuf ++ [(walkMerge u pPre pSuf uNew).1 ++ [c] ++ (walkMerge v qPre qSuf vNew).1 ++ [c]]) :: rSuf)) = q1
        rw [renamePos_removeDead, List.map_append, hp2, hq2]
        congr 1
        rw [renamePos_append, renamePos_cons, hσ_rPre, hσ_rSuf]
        congr 1; congr 1
        simp only [renameRegion, List.map_append, List.map_cons, List.map_nil]
        rw [show bPre.map (renameBoundary σ.toFun) = bPre from hσ_bPre,
          show bMid.map (renameBoundary σ.toFun) = bMid from hσ_bMid,
          show bSuf.map (renameBoundary σ.toFun) = bSuf from hσ_bSuf]
        congr 1; congr 1
        simp only [renameBoundary, List.map_append, List.map_cons, List.map_nil, hp1, hq1, hσc]
      have hbis1 : PosBisim _ q1 := hren_eq ▸ posBisim_rename σ _
      have hperm_other : (bPre ++ bMid ++ bSuf).Perm otherBs' := by
        have h1 := perm_remove_two_eq r hpq hqi (by omega) hq0_lt hp0_eq hq0_eq
        have htake : r.take pi = bPre := by simp [r, pi]
        have hmid : (r.drop (pi + 1)).take (qi - pi - 1) = bMid := by
          have : r.drop (pi + 1) = bMid ++ bq :: bSuf := by simp [r, pi]
          rw [this]; have : qi - pi - 1 = bMid.length := by simp [pi, qi]; omega
          rw [this]; simp
        have hsuf : r.drop (qi + 1) = bSuf := by
          have : r = (bPre ++ bp :: bMid) ++ bq :: bSuf := by simp [r, List.append_assoc]
          have hlen : (bPre ++ bp :: bMid).length = qi := by simp [qi]; omega
          rw [this, ← hlen, List.drop_append]
          simp
        rw [htake, hmid, hsuf] at h1
        exact h1
      have hbis2 : PosBisim q1 nextP1 := by
        apply posBisim_structEquiv
        apply PosStructEquiv.removeDead
        apply PosStructEquiv.insert1 (PosStructEquiv.refl _)
        exact Or.inl (RegionSameOrient.of_perm (hperm_other.append_right _))
      exact (hbis1.trans hbis2).trans (normalizePos_bisim nextP1)
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    let bp := pPre ++ [u] ++ pSuf
    let r := bPre ++ bp :: bSuf
    let pos := rPre ++ r :: rSuf
    let rIdx := rPre.length
    let pi := bPre.length
    let i := pPre.length
    have hrIdx : rIdx < pos.length := by simp [pos, rIdx]
    have hpos_r : pos[rIdx] = r := by simp [pos, rIdx]
    have hpi : pi < r.length := by simp [r, pi]
    have hr_bp : r[pi] = bp := by simp [r, pi]
    obtain ⟨p0, _, hp0_le, hp0_eq, hp0_nskip⟩ := find_first_adj_eq r 0 pi (Nat.zero_le _) hpi
    have hp0_lt : p0 < r.length := Nat.lt_of_le_of_lt hp0_le hpi
    have hp0_bp : r[p0] = bp := hp0_eq.trans hr_bp
    have hi : i < bp.length := by simp [bp, i]
    have hbp_u : bp[i] = u := by simp [bp, i]
    have hbp_take : bp.take i = pPre := by simp [bp, i]
    have hbp_drop : bp.drop (i + 1) = pSuf := by simp [bp, i]
    have hperm_other : (bPre ++ bSuf).Perm (r.take p0 ++ r.drop (p0 + 1)) := by
      have h1 := perm_remove_one_eq r hpi hp0_lt hp0_eq
      have htake : r.take pi = bPre := by simp [r, pi]
      have hdrop : r.drop (pi + 1) = bSuf := by simp [r, pi]
      rwa [htake, hdrop] at h1
    obtain ⟨o1', o2', hbip', ho1, ho2⟩ := Bipartition_perm hperm_other hbip
    let c1 := freshId pos
    let u1 := c1 + 1
    let b1' := if u = 0 then [u1, c1] else pSuf ++ pPre ++ [c1]
    let b2' := if u = 0 then [u1, c1] else [c1]
    let nextP1 := rPre ++ (b1' :: o1') :: (b2' :: o2') :: rSuf
    refine ⟨normalizePos nextP1, ?_, ?_⟩
    · rw [execMoves, mem_sortDedupPos_iff]
      unfold execMovesRaw
      dsimp only
      rw [List.mem_flatMap]
      refine ⟨rIdx, List.mem_range.mpr hrIdx, ?_⟩
      rw [List.getElem?_eq_getElem hrIdx, hpos_r]
      dsimp only
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨p0, List.mem_range.mpr hp0_lt, ?_⟩
      have hp0_cond : (p0 > 0 && r[p0]? == r[p0 - 1]?) = false := by
        cases hc0 : (p0 > 0 && r[p0]? == r[p0 - 1]?) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
          exact absurd hc0 hp0_nskip
      rw [hp0_cond]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hp0_lt, hp0_bp]
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [List.getElem?_eq_getElem hi, hbp_u]
      have hu_cond : (!((u == 0 && bp.length == 1) || u == 1)) = false := by
        rcases hu with rfl | rfl
        · obtain ⟨h1, h2⟩ := hu0 rfl; simp [bp, h1, h2]
        · simp
      simp only [hu_cond, Bool.false_eq_true, ↓reduceIte, hbp_take, hbp_drop]
      rw [List.mem_map]
      refine ⟨(o1', o2'), mem_multisetBipartitions_iff.mpr hbip', ?_⟩
      have htakeR : pos.take rIdx = rPre := by simp [pos, rIdx]
      have hdropR : pos.drop (rIdx + 1) = rSuf := by simp [pos, rIdx]
      rw [htakeR, hdropR]
      by_cases h0 : u = 0
      · simp [h0, nextP1, b1', b2', c1, u1, pos, r, bp]
      · simp [h0, beq_false_of_ne h0, nextP1, b1', b2', c1, pos, r, bp]
    · obtain ⟨σ, hσc, hσu, hσfix⟩ := exists_vertPerm_two c uNew c1 u1
        hc.1 huNew.1 hc_f.1 hu_f.1 hcu (by omega)
        (pairedVerts pos) hc.2 huNew.2 hc_f.2 hu_f.2
      have hσ_all := renamePos_fix_of_pairedVerts hσfix
      have hσ_rPre : renamePos σ.toFun rPre = rPre := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r' hr' bd hbd x hx => hσ_all r' (by simp [pos, hr']) bd hbd x hx), renamePos_id]
      have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r' hr' bd hbd x hx => hσ_all r' (by simp [pos, hr']) bd hbd x hx), renamePos_id]
      have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_o1 : renameRegion σ.toFun o1 = o1 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h1]) x hx
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h2]) x hx
      have hσ_o2 : renameRegion σ.toFun o2 = o2 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h1]) x hx
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h2]) x hx
      let q1 := rPre ++ (b1' :: o1) :: (b2' :: o2) :: rSuf
      have hren_eq : renamePos σ.toFun
          (let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
           let b2 := if u = 0 then [uNew, c] else [c]
           rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf) = q1 := by
        rw [renamePos_append, renamePos_cons, renamePos_cons, hσ_rPre, hσ_rSuf]
        simp only [q1, b1', b2']
        by_cases h0 : u = 0
        · simp only [h0, ↓reduceIte, renameRegion, List.map_cons, List.map_nil, renameBoundary, hσu, hσc]
          rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1,
            show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
        · simp only [h0, ↓reduceIte, renameRegion, List.map_cons, List.map_nil, renameBoundary,
            List.map_append, hσ_pSuf, hσ_pPre, hσc]
          rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1,
            show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
      have hbis1 : PosBisim _ q1 := hren_eq ▸ posBisim_rename σ _
      have hbis2 : PosBisim q1 nextP1 := by
        apply posBisim_structEquiv
        exact PosStructEquiv.insert2 (PosStructEquiv.refl _)
          (Or.inl (RegionSameOrient.cons (BoundRot.refl _) (RegionSameOrient.of_perm ho1)))
          (Or.inl (RegionSameOrient.cons (BoundRot.refl _) (RegionSameOrient.of_perm ho2)))
      exact (hbis1.trans hbis2).trans (normalizePos_bisim nextP1)
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    let bp := pPre ++ [u] ++ pMid ++ [v] ++ pSuf
    let r := bPre ++ bp :: bSuf
    let pos := rPre ++ r :: rSuf
    let rIdx := rPre.length
    let pi := bPre.length
    let i := pPre.length
    let j := pPre.length + 1 + pMid.length
    have hrIdx : rIdx < pos.length := by simp [pos, rIdx]
    have hpos_r : pos[rIdx] = r := by simp [pos, rIdx]
    have hpi : pi < r.length := by simp [r, pi]
    have hr_bp : r[pi] = bp := by simp [r, pi]
    obtain ⟨p0, _, hp0_le, hp0_eq, hp0_nskip⟩ := find_first_adj_eq r 0 pi (Nat.zero_le _) hpi
    have hp0_lt : p0 < r.length := Nat.lt_of_le_of_lt hp0_le hpi
    have hp0_bp : r[p0] = bp := hp0_eq.trans hr_bp
    have hi : i < bp.length := by simp [bp, i]
    have hj : j < bp.length := by simp [bp, j]; omega
    have hbp_u : bp[i] = u := by simp [bp, i]
    have hbp_v : bp[j] = v := by
      have : bp = (pPre ++ u :: pMid) ++ v :: pSuf := by simp [bp, List.append_assoc]
      have hlen : (pPre ++ u :: pMid).length = j := by simp [j]; omega
      simp [this, ← hlen]
    have hbp_take : bp.take i = pPre := by simp [bp, i]
    have hbp_mid : (bp.drop (i + 1)).take (j - i - 1) = pMid := by
      have : bp.drop (i + 1) = pMid ++ v :: pSuf := by simp [bp, i]
      rw [this]; have : j - i - 1 = pMid.length := by simp [i, j]; omega
      rw [this]; simp
    have hbp_drop : bp.drop (j + 1) = pSuf := by
      have : bp = (pPre ++ u :: pMid) ++ v :: pSuf := by simp [bp, List.append_assoc]
      have hlen : (pPre ++ u :: pMid).length = j := by simp [j]; omega
      rw [this, ← hlen, List.drop_append]
      simp
    have hperm_other : (bPre ++ bSuf).Perm (r.take p0 ++ r.drop (p0 + 1)) := by
      have h1 := perm_remove_one_eq r hpi hp0_lt hp0_eq
      have htake : r.take pi = bPre := by simp [r, pi]
      have hdrop : r.drop (pi + 1) = bSuf := by simp [r, pi]
      rwa [htake, hdrop] at h1
    obtain ⟨o1', o2', hbip', ho1, ho2⟩ := Bipartition_perm hperm_other hbip
    let c1 := freshId pos
    let u1 := c1 + 1
    let v1 := c1 + 2
    let b1' := (splitKeep v v1).1 ++ pSuf ++ pPre ++ (splitKeep u u1).1 ++ [c1]
    let b2' := (splitKeep u u1).1 ++ pMid ++ (splitKeep v v1).1 ++ [c1]
    let nextP1 := removeDead ((splitKeep u u1).2 ++ (splitKeep v v1).2)
      (rPre ++ (b1' :: o1') :: (b2' :: o2') :: rSuf)
    refine ⟨normalizePos nextP1, ?_, ?_⟩
    · rw [execMoves, mem_sortDedupPos_iff]
      unfold execMovesRaw
      dsimp only
      rw [List.mem_flatMap]
      refine ⟨rIdx, List.mem_range.mpr hrIdx, ?_⟩
      rw [List.getElem?_eq_getElem hrIdx, hpos_r]
      dsimp only
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨p0, List.mem_range.mpr hp0_lt, ?_⟩
      have hp0_cond : (p0 > 0 && r[p0]? == r[p0 - 1]?) = false := by
        cases hc0 : (p0 > 0 && r[p0]? == r[p0 - 1]?) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0
          exact absurd hc0 hp0_nskip
      rw [hp0_cond]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hp0_lt, hp0_bp]
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [List.getElem?_eq_getElem hi, hbp_u]
      simp only [beq_false_of_ne hu0, Bool.false_eq_true, ↓reduceIte, hbp_take]
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_map.mpr ⟨j - (i + 1), List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      rw [List.getElem?_eq_getElem hj, hbp_v]
      have hv_cond : (v == 0 || (u ≥ 3 && u == v)) = false := by
        have h2 : (u ≥ 3 && u == v) = false := by
          cases hc2 : (u ≥ 3 && u == v) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
            exact absurd hc2 hneq
        simp [beq_false_of_ne hv0, h2]
      simp only [hv_cond, Bool.false_eq_true, ↓reduceIte, hbp_mid, hbp_drop]
      rw [List.mem_map]
      refine ⟨(o1', o2'), mem_multisetBipartitions_iff.mpr hbip', ?_⟩
      have htakeR : pos.take rIdx = rPre := by simp [pos, rIdx]
      have hdropR : pos.drop (rIdx + 1) = rSuf := by simp [pos, rIdx]
      rw [htakeR, hdropR]
    · obtain ⟨σ, hσc, hσu, hσv, hσfix⟩ := exists_vertPerm_three c uNew vNew c1 u1 v1
        hc.1 huNew.1 hvNew.1 hc_f.1 hu_f.1 hv_f.1 hcu hcv huv (by omega) (by omega) (by omega)
        (pairedVerts pos) hc.2 huNew.2 hvNew.2 hc_f.2 hu_f.2 hv_f.2
      have hσ_all := renamePos_fix_of_pairedVerts hσfix
      have hσ_rPre : renamePos σ.toFun rPre = rPre := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r' hr' bd hbd x hx => hσ_all r' (by simp [pos, hr']) bd hbd x hx), renamePos_id]
      have hσ_rSuf : renamePos σ.toFun rSuf = rSuf := by
        rw [renamePos_eq_of_eq_on (g := id) (fun r' hr' bd hbd x hx => hσ_all r' (by simp [pos, hr']) bd hbd x hx), renamePos_id]
      have hσ_u : σ.toFun u = u := hσ_all r (by simp [pos]) bp (by simp [r]) u (by simp [bp])
      have hσ_v : σ.toFun v = v := hσ_all r (by simp [pos]) bp (by simp [r]) v (by simp [bp])
      have hσ_pPre : pPre.map σ.toFun = pPre := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_pMid : pMid.map σ.toFun = pMid := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_pSuf : pSuf.map σ.toFun = pSuf := list_map_eq_self fun x hx => hσ_all r (by simp [pos]) bp (by simp [r]) x (by simp [bp, hx])
      have hσ_o1 : renameRegion σ.toFun o1 = o1 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_left hbip hbd) with h1 | h2
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h1]) x hx
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h2]) x hx
      have hσ_o2 : renameRegion σ.toFun o2 = o2 := list_map_eq_self fun bd hbd => list_map_eq_self fun x hx => by
        rcases List.mem_append.mp (bipartition_mem_right hbip hbd) with h1 | h2
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h1]) x hx
        · exact hσ_all r (by simp [pos]) bd (by simp [r, h2]) x hx
      have hskU := splitKeep_rename σ u uNew
      have hskV := splitKeep_rename σ v vNew
      rw [hσ_u, hσu] at hskU; rw [hσ_v, hσv] at hskV
      have hu1' : (splitKeep u uNew).1.map σ.toFun = (splitKeep u u1).1 := by simpa using (congrArg Prod.fst hskU).symm
      have hu2' : (splitKeep u uNew).2.map σ.toFun = (splitKeep u u1).2 := by simpa using (congrArg Prod.snd hskU).symm
      have hv1' : (splitKeep v vNew).1.map σ.toFun = (splitKeep v v1).1 := by simpa using (congrArg Prod.fst hskV).symm
      have hv2' : (splitKeep v vNew).2.map σ.toFun = (splitKeep v v1).2 := by simpa using (congrArg Prod.snd hskV).symm
      let q1 := removeDead ((splitKeep u u1).2 ++ (splitKeep v v1).2)
        (rPre ++ (b1' :: o1) :: (b2' :: o2) :: rSuf)
      have hren_eq : renamePos σ.toFun
          (let (uKeep, deadU) := splitKeep u uNew
           let (vKeep, deadV) := splitKeep v vNew
           removeDead (deadU ++ deadV)
             (rPre ++ ((vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]) :: o1) ::
               ((uKeep ++ pMid ++ vKeep ++ [c]) :: o2) :: rSuf)) = q1 := by
        change renamePos σ.toFun (removeDead ((splitKeep u uNew).2 ++ (splitKeep v vNew).2)
          (rPre ++ (((splitKeep v vNew).1 ++ pSuf ++ pPre ++ (splitKeep u uNew).1 ++ [c]) :: o1) ::
            (((splitKeep u uNew).1 ++ pMid ++ (splitKeep v vNew).1 ++ [c]) :: o2) :: rSuf)) = q1
        rw [renamePos_removeDead, List.map_append, hu2', hv2']
        congr 1
        rw [renamePos_append, renamePos_cons, renamePos_cons, hσ_rPre, hσ_rSuf]
        simp only [renameRegion, List.map_cons, List.map_nil, renameBoundary, List.map_append,
          hσ_pSuf, hσ_pPre, hσ_pMid, hu1', hv1', hσc]
        rw [show o1.map (renameBoundary σ.toFun) = o1 from hσ_o1,
          show o2.map (renameBoundary σ.toFun) = o2 from hσ_o2]
      have hbis1 : PosBisim _ q1 := hren_eq ▸ posBisim_rename σ _
      have hbis2 : PosBisim q1 nextP1 := by
        apply posBisim_structEquiv
        apply PosStructEquiv.removeDead
        exact PosStructEquiv.insert2 (PosStructEquiv.refl _)
          (Or.inl (RegionSameOrient.cons (BoundRot.refl _) (RegionSameOrient.of_perm ho1)))
          (Or.inl (RegionSameOrient.cons (BoundRot.refl _) (RegionSameOrient.of_perm ho2)))
      exact (hbis1.trans hbis2).trans (normalizePos_bisim nextP1)

/-! ## Section 6: Land Splitting, Pair Cancellation, and Misère Reduction -/

/-! #### 6.1 Connected-Component Land Splitting (`splitLands`) -/

/-- Does region `r` share any paired 1-life vertex (`v ≥ 3`) with position `c`? -/
def posSharesPaired (c : Pos) (r : Region) : Bool :=
  (pairedVerts c).any (fun v => (regionPairedVerts r).contains v)

/-- Iteratively grow a connected component of regions sharing paired vertices. -/
def growComp : Nat → Pos → Pos → Pos × Pos
  | 0, comp, rem => (comp, rem)
  | fuel + 1, comp, rem =>
    let hit := rem.filter (posSharesPaired comp)
    let rest := rem.filter (fun r => !posSharesPaired comp r)
    if hit.isEmpty then (comp, rest)
    else growComp fuel (comp ++ hit) rest

/-- Partition `pos` into connected components of regions sharing paired vertices. -/
def rawSplitLandsAux : Nat → Pos → List Pos
  | 0, _ => []
  | _, [] => []
  | fuel + 1, r :: rs =>
    let (comp, rem) := growComp rs.length [r] rs
    comp :: rawSplitLandsAux fuel rem

def rawSplitLands (pos : Pos) : List Pos :=
  rawSplitLandsAux pos.length pos

/-- Split `pos` into canonicalized independent lands, sorted canonically. -/
def splitLands (pos : Pos) : List Pos :=
  sortBy cmpPos ((rawSplitLands pos).map normalizePos)

/-- Cancel adjacent equal lands in a sorted list of lands. -/
def cancelPairs : List Pos → List Pos
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then cancelPairs rest
    else x :: cancelPairs (y :: rest)

/-- Canonical reduced multiset of independent lands after pair cancellation. -/
def reducedLands (pos : Pos) : List Pos :=
  cancelPairs (splitLands pos)

/-- XOR of all elements of `gs` except index `j`. -/
def xorExcept (gs : List Nat) (j : Nat) : Nat :=
  (gs.set j 0).foldl (· ^^^ ·) 0

private theorem pairedVerts_append_eq (a b : Pos) :
    pairedVerts (a ++ b) = pairedVerts a ++ pairedVerts b := by
  simp [pairedVerts, List.flatMap_append]

private theorem pairedVerts_perm_mem {p q : Pos} (h : p.Perm q) {v : Vertex} :
    v ∈ pairedVerts p ↔ v ∈ pairedVerts q := by
  simp only [pairedVerts, List.mem_flatMap]
  exact ⟨fun ⟨r, hr, hv⟩ => ⟨r, h.subset hr, hv⟩, fun ⟨r, hr, hv⟩ => ⟨r, h.symm.subset hr, hv⟩⟩

private theorem disjointPaired_of_perm_right {a b c : Pos} (h : DisjointPaired a b) (hp : b.Perm c) :
    DisjointPaired a c :=
  fun v hv hvc => h v hv ((pairedVerts_perm_mem hp).mpr hvc)

private theorem disjointPaired_append_left' {a b c : Pos}
    (h1 : DisjointPaired a c) (h2 : DisjointPaired b c) : DisjointPaired (a ++ b) c := by
  intro v hv hvc
  rw [pairedVerts_append_eq, List.mem_append] at hv
  rcases hv with ha | hb
  · exact h1 v ha hvc
  · exact h2 v hb hvc

private theorem disjointPaired_flatten_right {a : Pos} {cs : List Pos}
    (h : ∀ c ∈ cs, DisjointPaired a c) : DisjointPaired a cs.flatten := by
  induction cs with
  | nil =>
    intro v _ hv
    simp [pairedVerts] at hv
  | cons c rest ih =>
    intro v hva hvf
    rw [List.flatten_cons, pairedVerts_append_eq, List.mem_append] at hvf
    rcases hvf with hvc | hvr
    · exact h c (List.mem_cons_self) v hva hvc
    · exact ih (fun x hx => h x (List.mem_cons_of_mem c hx)) v hva hvr

private theorem disjointPaired_of_posSharesPaired_false (comp : Pos) (rest : Pos)
    (h : ∀ r ∈ rest, posSharesPaired comp r = false) :
    DisjointPaired comp rest := by
  intro v hvc hvr
  simp only [pairedVerts, List.mem_flatMap] at hvr
  obtain ⟨r, hr, hv⟩ := hvr
  have hfalse := h r hr
  unfold posSharesPaired at hfalse
  have htrue : (pairedVerts comp).any (fun w => (regionPairedVerts r).contains w) = true :=
    List.any_eq_true.mpr ⟨v, hvc, List.contains_iff_mem.mpr hv⟩
  rw [htrue] at hfalse
  cases hfalse

private theorem growComp_perm (fuel : Nat) (comp rem : Pos) :
    (comp ++ rem).Perm ((growComp fuel comp rem).1 ++ (growComp fuel comp rem).2) := by
  induction fuel generalizing comp rem with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    simp only [growComp]
    have hsplit : rem.Perm (rem.filter (posSharesPaired comp) ++ rem.filter (fun r => !posSharesPaired comp r)) :=
      perm_filter_append_not (posSharesPaired comp) rem
    split
    · next hemp =>
      have hnil : rem.filter (posSharesPaired comp) = [] := List.isEmpty_iff.mp hemp
      rw [hnil, List.nil_append] at hsplit
      exact hsplit.append_left comp
    · have h1 : (comp ++ rem).Perm ((comp ++ rem.filter (posSharesPaired comp)) ++
          rem.filter (fun r => !posSharesPaired comp r)) := by
        simpa [List.append_assoc] using hsplit.append_left comp
      exact h1.trans (ih (comp ++ rem.filter (posSharesPaired comp)) (rem.filter (fun r => !posSharesPaired comp r)))

private theorem growComp_snd_length_le (fuel : Nat) (comp rem : Pos) :
    (growComp fuel comp rem).2.length ≤ rem.length := by
  induction fuel generalizing comp rem with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [growComp]
    have hle : (rem.filter (fun r => !posSharesPaired comp r)).length ≤ rem.length :=
      List.length_filter_le _ _
    split
    · exact hle
    · exact Nat.le_trans (ih _ _) hle

private theorem growComp_disjoint (fuel : Nat) (comp rem : Pos) (hfuel : rem.length ≤ fuel) :
    DisjointPaired (growComp fuel comp rem).1 (growComp fuel comp rem).2 := by
  induction fuel generalizing comp rem with
  | zero =>
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    subst hnil
    intro v _ hv
    simp [growComp, pairedVerts] at hv
  | succ fuel ih =>
    simp only [growComp]
    split
    · apply disjointPaired_of_posSharesPaired_false
      intro r hr
      have hpred := (List.mem_filter.mp hr).2
      simpa [Bool.not_eq_true'] using hpred
    · next hne =>
      have hhit_pos : (rem.filter (posSharesPaired comp)).length > 0 := by
        cases hf : rem.filter (posSharesPaired comp) with
        | nil => simp [hf] at hne
        | cons _ _ => simp
      have hsplit := perm_filter_append_not (posSharesPaired comp) rem
      have hlen_eq : rem.length = (rem.filter (posSharesPaired comp)).length +
          (rem.filter (fun r => !posSharesPaired comp r)).length := by
        rw [hsplit.length_eq, List.length_append]
      exact ih (comp ++ rem.filter (posSharesPaired comp))
        (rem.filter (fun r => !posSharesPaired comp r)) (by omega)

private theorem rawSplitLandsAux_perm (fuel : Nat) (pos : Pos) (hfuel : pos.length ≤ fuel) :
    pos.Perm (rawSplitLandsAux fuel pos).flatten := by
  induction fuel generalizing pos with
  | zero =>
    have hnil : pos = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    subst hnil; exact List.Perm.refl _
  | succ fuel ih =>
    cases pos with
    | nil => exact List.Perm.refl _
    | cons r rs =>
      simp only [rawSplitLandsAux, List.flatten_cons]
      have hperm1 : (r :: rs).Perm ((growComp rs.length [r] rs).1 ++ (growComp rs.length [r] rs).2) :=
        growComp_perm rs.length [r] rs
      have hrem_le : (growComp rs.length [r] rs).2.length ≤ fuel := by
        have h1 := growComp_snd_length_le rs.length [r] rs
        simp only [List.length_cons] at hfuel
        omega
      have hperm2 := ih (growComp rs.length [r] rs).2 hrem_le
      exact hperm1.trans (hperm2.append_left _)

private theorem rawSplitLandsAux_pairwise_disjoint (fuel : Nat) (pos : Pos) (hfuel : pos.length ≤ fuel) :
    List.Pairwise DisjointPaired (rawSplitLandsAux fuel pos) := by
  induction fuel generalizing pos with
  | zero => simp [rawSplitLandsAux]
  | succ fuel ih =>
    cases pos with
    | nil => simp [rawSplitLandsAux]
    | cons r rs =>
      simp only [rawSplitLandsAux]
      have hrem_le : (growComp rs.length [r] rs).2.length ≤ fuel := by
        have h1 := growComp_snd_length_le rs.length [r] rs
        simp only [List.length_cons] at hfuel
        omega
      refine List.Pairwise.cons ?_ (ih _ hrem_le)
      intro c hc
      have hdisj := growComp_disjoint rs.length [r] rs (Nat.le_refl _)
      have hperm := rawSplitLandsAux_perm fuel (growComp rs.length [r] rs).2 hrem_le
      have hdisj_flat := disjointPaired_of_perm_right hdisj hperm
      intro v hvc1 hvc
      apply hdisj_flat v hvc1
      simp only [pairedVerts, List.mem_flatMap] at hvc ⊢
      obtain ⟨reg, hreg, hv⟩ := hvc
      exact ⟨reg, List.mem_flatten.mpr ⟨c, hc, hreg⟩, hv⟩

private theorem perm_flatten {α : Type} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons]
    have : (y ++ (x ++ l.flatten)).Perm (x ++ (y ++ l.flatten)) := by
      have h1 : ((y ++ x) ++ l.flatten).Perm ((x ++ y) ++ l.flatten) :=
        List.perm_append_comm.append_right _
      simpa [List.append_assoc] using h1
    exact this
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem pairwise_perm_of_symm {α : Type} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (hpw : List.Pairwise R l₁) : List.Pairwise R l₂ := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons x hsub ih =>
    cases hpw with
    | cons hx hpw' =>
      exact List.Pairwise.cons (fun y hy => hx y (hsub.symm.subset hy)) (ih hpw')
  | swap x y l =>
    cases hpw with
    | cons hy hpw1 =>
      cases hpw1 with
      | cons hx hpw2 =>
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hpw2)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzl
          · exact hsym _ _ (hy x List.mem_cons_self)
          · exact hx z hzl
        · intro z hz
          exact hy z (List.mem_cons_of_mem x hz)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hpw)

private theorem perm_map_exists {α β : Type} {f : α → β} {l : List α} {m : List β}
    (h : (l.map f).Perm m) : ∃ l', l.Perm l' ∧ l'.map f = m := by
  induction m generalizing l with
  | nil =>
    have hnil : l.map f = [] := h.symm.nil_eq.symm
    have hl : l = [] := List.map_eq_nil_iff.mp hnil
    subst hl
    exact ⟨[], List.Perm.refl _, rfl⟩
  | cons b ms ih =>
    have hmem : b ∈ l.map f := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
    have hperm_l : (l1 ++ a :: l2).Perm (a :: (l1 ++ l2)) := List.perm_middle
    have hmap_perm : ((l1 ++ l2).map f).Perm ms := by
      have h1 : (f a :: (l1 ++ l2).map f).Perm (f a :: ms) :=
        ((hperm_l.map f).symm).trans h
      exact (List.perm_cons (f a)).mp h1
    obtain ⟨l', hl', hmap'⟩ := ih hmap_perm
    exact ⟨a :: l', hperm_l.trans (List.Perm.cons a hl'), by simp [hmap']⟩

/-! #### 6.2 Nimber Soundness & Refutation over Reduced Lands -/

private theorem foldl_xor_init (acc : Nat) (l : List Nat) :
    l.foldl (· ^^^ ·) acc = acc ^^^ l.foldl (· ^^^ ·) 0 := by
  induction l generalizing acc with
  | nil => simp [Nat.xor_zero]
  | cons a as ih =>
    simp only [List.foldl_cons, Nat.zero_xor]
    rw [ih (acc ^^^ a), ih a, Nat.xor_assoc]

private theorem hasNimber_nil : HasNimber [] 0 := by
  rw [hasNimber_iff]
  exact ⟨fun k hk => by omega, fun q hstep =>
    absurd hstep (no_rawStep_of_all_regLives_le_one (p := []) (fun _ hr => by cases hr) q)⟩

private theorem hasNimber_flatten_of_cancelPairs (cs : List Pos) (gs : List Nat)
    (hpw : List.Pairwise DisjointPaired cs)
    (hlen : (cancelPairs (cs.map normalizePos)).length = gs.length)
    (hlands : ∀ i (hi : i < (cancelPairs (cs.map normalizePos)).length),
      HasNimber ((cancelPairs (cs.map normalizePos))[i]) (gs[i]'(hlen ▸ hi))) :
    HasNimber cs.flatten (gs.foldl (· ^^^ ·) 0) := by
  suffices ∀ n (cs : List Pos) (gs : List Nat), cs.length ≤ n →
      List.Pairwise DisjointPaired cs →
      (hlen : (cancelPairs (cs.map normalizePos)).length = gs.length) →
      (∀ i (hi : i < (cancelPairs (cs.map normalizePos)).length),
        HasNimber ((cancelPairs (cs.map normalizePos))[i]) (gs[i]'(hlen ▸ hi))) →
      HasNimber cs.flatten (gs.foldl (· ^^^ ·) 0) from
    this cs.length cs gs (Nat.le_refl _) hpw hlen hlands
  intro n
  induction n with
  | zero =>
    intro cs gs hle _ hlen _
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hnil
    simp only [List.map_nil, cancelPairs, List.length_nil] at hlen
    have hgs : gs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hgs
    exact hasNimber_nil
  | succ n ih =>
    intro cs gs hle hpw hlen hlands
    cases cs with
    | nil =>
      simp only [List.map_nil, cancelPairs, List.length_nil] at hlen
      have hgs : gs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hgs
      exact hasNimber_nil
    | cons c1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [List.map_cons, List.map_nil, cancelPairs, List.length_cons, List.length_nil] at hlen hlands
        cases gs with
        | nil => simp at hlen
        | cons g gs' =>
          simp only [List.length_cons] at hlen
          have hgs' : gs' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hgs'
          have h0 : HasNimber (normalizePos c1) g := hlands 0 (by omega)
          have hc1 : HasNimber c1 g := (normalizePos_bisim c1).preserves_hasNimber.mpr h0
          simpa [List.foldl_cons, Nat.zero_xor] using hc1
      | cons c2 rest =>
        simp only [List.map_cons, cancelPairs] at hlen hlands
        cases hpw with
        | cons hc1_pw hpw1 =>
          cases hpw1 with
          | cons hc2_pw hpw_rest =>
            by_cases hEq : normalizePos c1 = normalizePos c2
            · simp only [hEq, beq_self_eq_true, ↓reduceIte] at hlen hlands
              have hrest : HasNimber rest.flatten (gs.foldl (· ^^^ ·) 0) :=
                ih rest gs (by simp only [List.length_cons] at hle; omega) hpw_rest hlen hlands
              have hbis12 : PosBisim c1 c2 :=
                (normalizePos_bisim c1).trans (hEq ▸ (normalizePos_bisim c2).symm)
              have hd12 : DisjointPaired c1 c2 := hc1_pw c2 List.mem_cons_self
              have hc12 : HasNimber (c1 ++ c2) 0 := hasNimber_self_cancel hd12 hbis12
              have hd12_rest : DisjointPaired (c1 ++ c2) rest.flatten :=
                disjointPaired_append_left'
                  (disjointPaired_flatten_right fun x hx => hc1_pw x (List.mem_cons_of_mem c2 hx))
                  (disjointPaired_flatten_right hc2_pw)
              have hsum := hasNimber_append_disjoint hd12_rest hc12 hrest
              simpa [List.flatten_cons, List.append_assoc, Nat.zero_xor] using hsum
            · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hlen hlands
              cases gs with
              | nil => simp at hlen
              | cons g gs' =>
                simp only [List.length_cons] at hlen
                have hlen' : (cancelPairs ((c2 :: rest).map normalizePos)).length = gs'.length := by
                  simpa using Nat.succ.inj hlen
                have h0 : HasNimber (normalizePos c1) g := by
                  simpa using hlands 0 (by simp)
                have hc1 : HasNimber c1 g := (normalizePos_bisim c1).preserves_hasNimber.mpr h0
                have hlands' : ∀ i (hi : i < (cancelPairs ((c2 :: rest).map normalizePos)).length),
                    HasNimber ((cancelPairs ((c2 :: rest).map normalizePos))[i]) (gs'[i]'(hlen' ▸ hi)) := by
                  intro i hi
                  have hi' : i + 1 < (normalizePos c1 :: cancelPairs (normalizePos c2 :: rest.map normalizePos)).length := by
                    simpa using Nat.succ_lt_succ hi
                  simpa using hlands (i + 1) hi'
                have hrest : HasNimber (c2 :: rest).flatten (gs'.foldl (· ^^^ ·) 0) :=
                  ih (c2 :: rest) gs' (by simp only [List.length_cons] at hle ⊢; omega)
                    (List.Pairwise.cons hc2_pw hpw_rest) hlen' hlands'
                have hd1_rest : DisjointPaired c1 (c2 :: rest).flatten :=
                  disjointPaired_flatten_right hc1_pw
                have hsum := hasNimber_append_disjoint hd1_rest hc1 hrest
                have hxor : (g :: gs').foldl (· ^^^ ·) 0 = g ^^^ gs'.foldl (· ^^^ ·) 0 := by
                  simp only [List.foldl_cons, Nat.zero_xor]
                  exact foldl_xor_init g gs'
                rw [hxor]
                simpa [List.flatten_cons] using hsum

/-- **Headline Theorem 5**: If every land in `reducedLands p` has nimber `gs[i]`,
    then `p` has nimber equal to the XOR of `gs`. -/
theorem hasNimber_of_reducedLands (p : Pos) (gs : List Nat)
    (hlen : (reducedLands p).length = gs.length)
    (hlands : ∀ i (hi : i < (reducedLands p).length),
      HasNimber ((reducedLands p)[i]) (gs[i]'(hlen ▸ hi))) :
    HasNimber p (gs.foldl (· ^^^ ·) 0) := by
  unfold reducedLands splitLands at hlen hlands
  obtain ⟨cs, hperm_cs, hmap_cs⟩ :=
    perm_map_exists (sortBy_perm cmpPos ((rawSplitLands p).map normalizePos))
  have hpw_cs : List.Pairwise DisjointPaired cs :=
    pairwise_perm_of_symm (fun _ _ h => h.symm) hperm_cs
      (rawSplitLandsAux_pairwise_disjoint p.length p (Nat.le_refl _))
  have hperm_flat : p.Perm cs.flatten :=
    (rawSplitLandsAux_perm p.length p (Nat.le_refl _)).trans (perm_flatten hperm_cs)
  have hcs : HasNimber cs.flatten (gs.foldl (· ^^^ ·) 0) :=
    hasNimber_flatten_of_cancelPairs cs gs hpw_cs (by rwa [hmap_cs])
      (fun i hi => by
        have hi' : i < (cancelPairs (sortBy cmpPos ((rawSplitLands p).map normalizePos))).length := by
          rwa [← hmap_cs]
        simpa [hmap_cs] using hlands i hi')
  exact (posBisim_perm_regions hperm_flat).preserves_hasNimber.mpr hcs

private theorem foldl_xor_set (gs : List Nat) (j : Nat) (hj : j < gs.length) (x : Nat) :
    (gs.set j x).foldl (· ^^^ ·) 0 = x ^^^ xorExcept gs j := by
  unfold xorExcept
  induction gs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons, Nat.zero_xor]
      rw [foldl_xor_init x as]
    | succ k =>
      simp only [List.length_cons] at hj
      simp only [List.set_cons_succ, List.foldl_cons, Nat.zero_xor]
      rw [foldl_xor_init a (as.set k x), foldl_xor_init a (as.set k 0), ih k (by omega)]
      rw [← Nat.xor_assoc, Nat.xor_comm a x, Nat.xor_assoc]

/-- **Headline Theorem 6**: Refuting `HasNimber p g` via the nimbers of all lands except `j`
    and a refutation of `g ^^^ xorExcept gs j` on land `j`. -/
theorem not_hasNimber_of_reducedLands (p : Pos) (g : Nat) (j : Nat) (gs : List Nat)
    (hlen : (reducedLands p).length = gs.length)
    (hj : j < (reducedLands p).length)
    (hothers : ∀ i (hi : i < (reducedLands p).length), i ≠ j →
      HasNimber ((reducedLands p)[i]) (gs[i]'(hlen ▸ hi)))
    (hneq : ¬ HasNimber ((reducedLands p)[j]) (g ^^^ xorExcept gs j)) :
    ¬ HasNimber p g := by
  intro hp
  obtain ⟨gj, hgj⟩ := hasNimber_exists ((reducedLands p)[j])
  have hlen' : (reducedLands p).length = (gs.set j gj).length := by
    simp [hlen]
  have hlands' : ∀ i (hi : i < (reducedLands p).length),
      HasNimber ((reducedLands p)[i]) ((gs.set j gj)[i]'(hlen' ▸ hi)) := by
    intro i hi
    by_cases hij : i = j
    · subst hij
      simp only [List.getElem_set_self]
      exact hgj
    · simp only [List.getElem_set_ne (Ne.symm hij)]
      exact hothers i hi hij
  have hp_set : HasNimber p ((gs.set j gj).foldl (· ^^^ ·) 0) :=
    hasNimber_of_reducedLands p (gs.set j gj) hlen' hlands'
  have hg_eq : g = gj ^^^ xorExcept gs j := by
    have h1 := hasNimber_unique hp hp_set
    rwa [foldl_xor_set gs j (hlen ▸ hj) gj] at h1
  have hgj_eq : gj = g ^^^ xorExcept gs j := by
    rw [hg_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hgj_eq] at hgj
  exact hneq hgj

/-! #### 6.3 Misère Star-Pair Reduction (`misereReduce`) -/

/-- Reduce a position for Misère play by normalizing and cancelling pairs of `[[2, 2]]` star regions. -/
def misereReduce (pos : Pos) : Pos :=
  let p := normalizePos pos
  let stars := p.filter (fun r => r == [[2, 2]])
  let rest := p.filter (fun r => r != [[2, 2]])
  normalizePos (if stars.length % 2 == 1 then [[2, 2]] :: rest else rest)

private theorem disjointPaired_canonStar (x : Pos) : DisjointPaired [[[2, 2]]] x := by
  intro v hv
  simp [pairedVerts, regionPairedVerts, boundaryPairedVerts] at hv

private theorem misereWin_replicate_star (k : Nat) (rest : Pos) :
    MisereWin (List.replicate k [[2, 2]] ++ rest) ↔
      MisereWin (if k % 2 == 1 then [[2, 2]] :: rest else rest) := by
  suffices ∀ n k, k ≤ n →
      (MisereWin (List.replicate k [[2, 2]] ++ rest) ↔
        MisereWin (if k % 2 == 1 then [[2, 2]] :: rest else rest)) from
    this k k (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; simp
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k1 =>
      cases k1 with
      | zero => simp
      | succ k2 =>
        have hstep : MisereWin ([[[2, 2]]] ++ [[[2, 2]]] ++ (List.replicate k2 [[2, 2]] ++ rest)) ↔
            MisereWin (List.replicate k2 [[2, 2]] ++ rest) :=
          misereWin_star_pair isStarLand_canonStar isStarLand_canonStar
            (disjointPaired_canonStar _) (disjointPaired_canonStar _) (disjointPaired_canonStar _)
        have hmod : (k2 + 2) % 2 = k2 % 2 := by omega
        have heq_list : List.replicate (k2 + 2) [[2, 2]] ++ rest =
            [[[2, 2]]] ++ [[[2, 2]]] ++ (List.replicate k2 [[2, 2]] ++ rest) := rfl
        rw [heq_list, hstep, ih k2 (by omega), hmod]

private theorem list_eq_replicate_of_all_eq {α : Type} {l : List α} {a : α}
    (h : ∀ x ∈ l, x = a) : l = List.replicate l.length a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = a := h x List.mem_cons_self
    subst hx
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (x :: ·) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Headline Theorem 7**: `misereReduce` preserves Misère winning status unconditionally. -/
theorem misereWin_misereReduce (p : Pos) : MisereWin (misereReduce p) ↔ MisereWin p := by
  unfold misereReduce
  dsimp only
  let q := normalizePos p
  let stars := q.filter (fun r => r == [[2, 2]])
  let rest := q.filter (fun r => r != [[2, 2]])
  have hstars_eq : stars = List.replicate stars.length [[2, 2]] :=
    list_eq_replicate_of_all_eq fun r hr => beq_iff_eq.mp (List.mem_filter.mp hr).2
  have hperm : q.Perm (stars ++ rest) := by
    have h1 := perm_filter_append_not (fun r => r == [[2, 2]]) q
    have h2 : q.filter (fun r => !(r == [[2, 2]])) = rest := rfl
    rwa [h2] at h1
  have h1 : MisereWin (normalizePos (if stars.length % 2 == 1 then [[2, 2]] :: rest else rest)) ↔
      MisereWin (if stars.length % 2 == 1 then [[2, 2]] :: rest else rest) :=
    (normalizePos_bisim _).preserves_misereWin.symm
  have h2 : MisereWin (if stars.length % 2 == 1 then [[2, 2]] :: rest else rest) ↔
      MisereWin (stars ++ rest) := by
    have h := (misereWin_replicate_star stars.length rest).symm
    rwa [← hstars_eq] at h
  have h3 : MisereWin (stars ++ rest) ↔ MisereWin q :=
    (posBisim_perm_regions hperm).preserves_misereWin.symm
  have h4 : MisereWin q ↔ MisereWin p :=
    (normalizePos_bisim p).preserves_misereWin.symm
  exact h1.trans (h2.trans (h3.trans h4))

end Sprouts.CanonicalSoundness
