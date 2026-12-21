/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Universal Surface FTOZOM & Exact Move–Survivor Spectrum (Theorem 2)

Formalizes **Theorem 2**:
1. **Universal Surface FTOZOM:** For any terminal `(k₁, …, kₙ; 1)`-Sprouts game on any
   compact connected surface `S`, the move count `m`, survivor count `s = L₀ - m`, and
   untouched isolated 1-spot survivor count `s₀ ≤ n₁` satisfy
   `2s - s₀ ≤ m + 1` and `3m + n₁ + 1 ≥ 2L₀` (so `m ≥ ⌊(2L₀ + 1)/3⌋` whenever all `k_i ≥ 2`).
   Specializing to standard Sprouts (`k_i = 3`) yields `2n ≤ m ≤ 3n - 1`.
2. **Exact Move–Survivor Spectrum:** Formalizes the combinatorial `(k₁, …, kₙ; d)`-Sprouts
   transition system (valid on `S²` and hence embedded in a disk on every compact surface `S`)
   and proves by strong induction (Master-Face Finish + Reductions 1, 2a, 2b, 3 + Base cases)
   that for all `k_i ≥ 2`, every integer `m ∈ [⌊(2L₀ + 1)/3⌋, L₀ - 1]` is achieved with
   `s = L₀ - m` survivors and all initial spots dead.
-/

namespace Sprouts.UniversalFTOZOM

/-! ### Part 1: Universal Surface FTOZOM (`2s - s₀ ≤ m + 1`) -/

/-- Cardinality of a boolean predicate on `Fin N`. -/
def finCount {N : Nat} (p : Fin N → Bool) : Nat :=
  (List.finRange N).countP p

/-- Sum of a `Nat`-valued function over `Fin N`. -/
def finSum {N : Nat} (f : Fin N → Nat) : Nat :=
  ((List.finRange N).map f).sum

theorem mem_finRange : ∀ {N : Nat} (i : Fin N), i ∈ List.finRange N
  | 0, i => Fin.elim0 i
  | N + 1, ⟨0, _⟩ => by simp [List.finRange_succ]
  | N + 1, ⟨k + 1, hk⟩ => by
    simp only [List.finRange_succ, List.mem_cons, List.mem_map]
    exact Or.inr ⟨⟨k, by omega⟩, mem_finRange ⟨k, by omega⟩, rfl⟩

theorem nodup_finRange : ∀ (N : Nat), (List.finRange N).Nodup
  | 0 => List.nodup_nil
  | N + 1 => by
    simp only [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_map]
      rintro ⟨a, _, ha⟩
      have := congrArg Fin.val ha
      simp at this
    · exact List.Pairwise.map Fin.succ
        (fun _ _ hne heq => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val heq))))
        (nodup_finRange N)

theorem countP_le_countP_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have ih' := ih (fun y hy => h y (List.Mem.tail _ hy))
    cases hp : p x
    · simp; omega
    · have hq := h x (List.Mem.head _) hp
      simp [hq]; omega

theorem countP_add_neg {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem countP_partition {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) = l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

/-- Pigeonhole / injection lemma on `List`: if `f : α → β` maps `p`-elements of `l1`
injectively into `q`-elements of `l2` (assuming `l1` has no duplicates and every image is in `l2`),
then `l1.countP p ≤ l2.countP q`. -/
theorem countP_le_of_inj {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (p : α → Bool) (q : β → Bool) (f : α → β)
    (hnodup : l1.Nodup)
    (hmem : ∀ x ∈ l1, p x = true → f x ∈ l2 ∧ q (f x) = true)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, p x = true → p y = true → f x = f y → x = y) :
    l1.countP p ≤ l2.countP q := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hnodup
    simp only [List.countP_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih l2 hnd.2
        (fun y hy hpy => hmem y (List.Mem.tail _ hy) hpy)
        (fun y hy z hz hpy hpz heq => hinj y (List.Mem.tail _ hy) z (List.Mem.tail _ hz) hpy hpz heq)
    · simp only [↓reduceIte]
      have ⟨hfxMem, hqfx⟩ := hmem x (List.Mem.head _) hpx
      -- Erase one occurrence of f x from l2
      have herase : ∀ (L : List β) (b : β), b ∈ L → q b = true →
          L.countP q = (L.erase b).countP q + 1 := by
        intro L b hb hqb
        induction L with
        | nil => cases hb
        | cons z zs ihz =>
          simp only [List.erase_cons, List.countP_cons]
          by_cases hzb : (z == b) = true
          · have heq : z = b := beq_iff_eq.mp hzb
            subst heq
            simp [hqb]
          · have hzbF : (z == b) = false := by cases h : (z == b) <;> simp_all
            simp only [hzbF, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
            have hne : b ≠ z := fun h => by subst h; simp at hzbF
            have hbzs : b ∈ zs := by
              cases hb with
              | head => exact absurd rfl hne
              | tail _ h => exact h
            have := ihz hbzs
            cases q z <;> simp <;> omega
      rw [herase l2 (f x) hfxMem hqfx]
      have hsub := ih (l2.erase (f x)) hnd.2
        (fun y hy hpy => by
          have ⟨hfyMem, hqfy⟩ := hmem y (List.Mem.tail _ hy) hpy
          have hne : f y ≠ f x := fun heq => by
            have hyx := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hpy hpx heq
            exact hnd.1 (hyx ▸ hy)
          exact ⟨(List.mem_erase_of_ne hne).mpr hfyMem, hqfy⟩)
        (fun y hy z hz hpy hpz heq => hinj y (List.Mem.tail _ hy) z (List.Mem.tail _ hz) hpy hpz heq)
      omega

/-- Disjoint face-incidence sum bound: if no face `f : Fin F` is incident to two distinct
`p`-vertices, then `∑_{v : p v} incCount v ≤ F`. -/
theorem sum_incCount_le_faces {V F : Nat} (p : Fin V → Bool) (inc : Fin V → Fin F → Bool)
    (hdisj : ∀ v1 v2 f, p v1 = true → p v2 = true →
      inc v1 f = true → inc v2 f = true → v1 = v2) :
    finSum (fun v => if p v then finCount (fun f => inc v f) else 0) ≤ F := by
  -- Prove over arbitrary lists of vertices (nodup) and faces
  suffices ∀ (vs : List (Fin V)) (fs : List (Fin F)), vs.Nodup →
      (vs.map (fun v => if p v then fs.countP (fun f => inc v f) else 0)).sum ≤ fs.length by
    have h := this (List.finRange V) (List.finRange F) (nodup_finRange V)
    simpa [finSum, finCount, List.length_finRange] using h
  intro vs fs hnd
  induction fs with
  | nil =>
    have h0 : ∀ L : List (Fin V), (L.map (fun v => if p v then 0 else 0)).sum = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
        cases p x <;> rfl
    have h1 := h0 vs
    simp only [List.countP_nil, List.length_nil]
    omega
  | cons f fs ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsplit : ∀ L : List (Fin V),
        (L.map (fun v => if p v then fs.countP (fun f' => inc v f') + (if inc v f then 1 else 0) else 0)).sum =
        (L.map (fun v => if p v then fs.countP (fun f' => inc v f') else 0)).sum +
        L.countP (fun v => p v && inc v f) := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ihL =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ihL]
        cases p x <;> cases inc x f <;> simp <;> omega
    rw [hsplit vs]
    -- At most 1 vertex in vs satisfies `p v && inc v f` by hdisj
    have hle1 : ∀ L : List (Fin V), L.Nodup → L.countP (fun v => p v && inc v f) ≤ 1 := by
      intro L hLnd
      induction L with
      | nil => simp
      | cons x xs ihL =>
        have hnd' := List.nodup_cons.mp hLnd
        simp only [List.countP_cons]
        cases hpx : p x <;> cases hix : inc x f
        · simp; exact ihL hnd'.2
        · simp; exact ihL hnd'.2
        · simp; exact ihL hnd'.2
        · simp only [Bool.and_self, ↓reduceIte]
          have h0 : xs.countP (fun v => p v && inc v f) = 0 := by
            rw [List.countP_eq_zero]
            intro y hy hpy
            simp only [Bool.and_eq_true] at hpy
            have heq := hdisj y x f hpy.1 hpx hpy.2 hix
            exact hnd'.1 (heq ▸ hy)
          omega
    have := hle1 vs hnd
    omega

/-- Abstract combinatorial trace of ANY terminal `(k₁, …, kₙ; 1)`-Sprouts game on ANY
compact connected surface `S`.
Captures the 4 geometric invariants of the final embedded graph `G ⊂ S`:
1. Life conservation: `s + m = L₀`;
2. Face count: `F = 1 + |M_sep|`;
3. Terminality: no final face is incident to two distinct survivors, and every survivor
   is incident to at least one face;
4. Arc incidence & Face-monotonicity: each move `t`'s arc has final faces `leftFace t`,
   `rightFace t` incident to `end1 t`, `end2 t`, and the new vertex `n + t`; if
   `leftFace t = rightFace t`, then move `t` did not separate faces (`isSep t = false`). -/
structure TerminalSproutsTrace where
  initCaps : List Nat
  m : Nat
  numFaces : Nat
  isSep : Fin m → Bool
  end1 : Fin m → Fin (initCaps.length + m)
  end2 : Fin m → Fin (initCaps.length + m)
  leftFace : Fin m → Fin numFaces
  rightFace : Fin m → Fin numFaces
  survivor : Fin (initCaps.length + m) → Bool
  deg : Fin (initCaps.length + m) → Nat
  incFace : Fin (initCaps.length + m) → Fin numFaces → Bool
  -- Life conservation: s + m = L₀
  life_conservation : finCount survivor + m = initCaps.sum
  -- Face count: F = 1 + |M_sep|
  face_count : numFaces = 1 + finCount isSep
  -- Untouched degree-0 survivors must be initial 1-spots
  deg0_init_one : ∀ v : Fin (initCaps.length + m),
    survivor v = true → deg v = 0 →
    ∃ h : v.val < initCaps.length, initCaps[v.val]'h = 1
  -- Every positive-degree initial vertex is an endpoint of some move
  init_pos_deg_move : ∀ v : Fin (initCaps.length + m),
    v.val < initCaps.length → deg v ≥ 1 →
    ∃ t : Fin m, end1 t = v ∨ end2 t = v
  -- Every survivor is incident to at least one face
  survivor_has_face : ∀ v : Fin (initCaps.length + m),
    survivor v = true → ∃ f : Fin numFaces, incFace v f = true
  -- Terminality: distinct survivors cannot share a face
  terminality : ∀ v1 v2 f,
    survivor v1 = true → survivor v2 = true →
    incFace v1 f = true → incFace v2 f = true → v1 = v2
  -- Arc incidence: end1 t, end2 t, and new vertex (n + t) lie on both leftFace t and rightFace t
  arc_inc_left_end1 : ∀ t : Fin m, incFace (end1 t) (leftFace t) = true
  arc_inc_right_end1 : ∀ t : Fin m, incFace (end1 t) (rightFace t) = true
  arc_inc_left_end2 : ∀ t : Fin m, incFace (end2 t) (leftFace t) = true
  arc_inc_right_end2 : ∀ t : Fin m, incFace (end2 t) (rightFace t) = true
  arc_inc_left_new : ∀ t : Fin m,
    incFace ⟨initCaps.length + t.val, by omega⟩ (leftFace t) = true
  arc_inc_right_new : ∀ t : Fin m,
    incFace ⟨initCaps.length + t.val, by omega⟩ (rightFace t) = true
  -- Face-monotonicity: if both sides of move t's arc lie in the same final face, t ∈ M₀
  face_monotonicity : ∀ t : Fin m, leftFace t = rightFace t → isSep t = false

namespace TerminalSproutsTrace

/-- Number of faces incident to vertex `v`. -/
def incCount (T : TerminalSproutsTrace) (v : Fin (T.initCaps.length + T.m)) : Nat :=
  finCount (fun f => T.incFace v f)

/-- Total survivor count `s`. -/
def s (T : TerminalSproutsTrace) : Nat := finCount T.survivor

/-- Untouched degree-0 survivor count `s₀`. -/
def s0 (T : TerminalSproutsTrace) : Nat :=
  finCount (fun v => T.survivor v && (T.deg v == 0))

/-- Initial 1-spot count `n₁ = |{i : k_i = 1}|`. -/
def n1 (T : TerminalSproutsTrace) : Nat := T.initCaps.count 1

/-- `s₀ ≤ n₁`: every untouched degree-0 survivor is a distinct initial 1-spot. -/
theorem s0_le_n1 (T : TerminalSproutsTrace) : T.s0 ≤ T.n1 := by
  -- Map each Fin (n + m) with survivor v && deg v == 0 into Fin n with initCaps[i] == 1
  have hcount : T.initCaps.count 1 =
      (List.finRange T.initCaps.length).countP (fun i => T.initCaps[i.val] == 1) := by
    suffices ∀ (L : List Nat), L.count 1 = (List.finRange L.length).countP (fun i => L[i.val] == 1) from
      this T.initCaps
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons, List.length_cons, List.finRange_succ, List.countP_cons]
      have hmap : ((List.finRange xs.length).map Fin.succ).countP
          (fun i => (x :: xs)[i.val] == 1) =
          (List.finRange xs.length).countP (fun i => xs[i.val] == 1) := by
        clear ih
        induction (List.finRange xs.length) with
        | nil => simp
        | cons a as iha => simp [List.countP_cons, iha]
      rw [hmap, ← ih]
      simp only [Fin.val_zero, List.getElem_cons_zero]
  rw [n1, hcount, s0, finCount]
  by_cases hn : T.initCaps.length = 0
  · have h0 : (List.finRange (T.initCaps.length + T.m)).countP
        (fun v => T.survivor v && (T.deg v == 0)) = 0 := by
      rw [List.countP_eq_zero]
      intro v _ hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      obtain ⟨hlt, _⟩ := T.deg0_init_one v hv.1 hv.2
      omega
    omega
  · have hpos : T.initCaps.length > 0 := by omega
    let f : Fin (T.initCaps.length + T.m) → Fin T.initCaps.length :=
      fun v => if h : v.val < T.initCaps.length then ⟨v.val, h⟩ else ⟨0, hpos⟩
    exact countP_le_of_inj
      (List.finRange (T.initCaps.length + T.m))
      (List.finRange T.initCaps.length)
      (fun v => T.survivor v && (T.deg v == 0))
      (fun i => T.initCaps[i.val] == 1)
      f
      (nodup_finRange _)
      (fun v _ hv => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hlt, hcap⟩ := T.deg0_init_one v hv.1 hv.2
        refine ⟨mem_finRange _, ?_⟩
        simp [f, hlt, hcap])
      (fun v1 _ v2 _ hv1 hv2 hfeq => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hv1 hv2
        obtain ⟨hlt1, _⟩ := T.deg0_init_one v1 hv1.1 hv1.2
        obtain ⟨hlt2, _⟩ := T.deg0_init_one v2 hv2.1 hv2.2
        simp only [f, hlt1, hlt2, ↓reduceDIte, Fin.mk.injEq] at hfeq
        exact Fin.ext hfeq)

private theorem countP_ge_one_of_mem {α : Type} {l : List α} {p : α → Bool} {a : α}
    (hmem : a ∈ l) (hp : p a = true) : l.countP p ≥ 1 := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.countP_cons]
    cases hmem with
    | head => simp [hp]
    | tail _ h => have := ih h; cases p y <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Helper: if `v` has `incCount v = 1` and is incident to both `f1` and `f2`, then `f1 = f2`. -/
private theorem eq_of_incCount_eq_one (T : TerminalSproutsTrace)
    {v : Fin (T.initCaps.length + T.m)} {f1 f2 : Fin T.numFaces}
    (h1 : T.incCount v = 1) (hf1 : T.incFace v f1 = true) (hf2 : T.incFace v f2 = true) :
    f1 = f2 := by
  exact Classical.byContradiction fun hne => by
    have hge2 : ∀ (L : List (Fin T.numFaces)), L.Nodup → f1 ∈ L → f2 ∈ L →
        L.countP (fun f => T.incFace v f) ≥ 2 := by
      intro L hnd h1m h2m
      induction L with
      | nil => cases h1m
      | cons x xs ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.countP_cons]
        cases h1m with
        | head =>
          have h2xs : f2 ∈ xs := by
            cases h2m with
            | head => exact absurd rfl hne
            | tail _ h => exact h
          have hge1 : xs.countP (fun f => T.incFace v f) ≥ 1 := countP_ge_one_of_mem h2xs hf2
          rw [if_pos hf1]
          change xs.countP (fun f => T.incFace v f) + 1 ≥ 2
          omega
        | tail _ h1xs =>
          cases h2m with
          | head =>
            have hge1 : xs.countP (fun f => T.incFace v f) ≥ 1 := countP_ge_one_of_mem h1xs hf1
            rw [if_pos hf2]
            change xs.countP (fun f => T.incFace v f) + 1 ≥ 2
            omega
          | tail _ h2xs =>
            have := ih hnd'.2 h1xs h2xs
            cases T.incFace v x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    have := hge2 (List.finRange T.numFaces) (nodup_finRange _)
      (mem_finRange f1) (mem_finRange f2)
    simp only [incCount, finCount] at h1
    omega

/-- **Theorem 2(1) (Universal Surface FTOZOM Inequality):**
On every compact connected surface `S`, every terminal `(k₁, …, kₙ; 1)`-Sprouts game satisfies:
1. `2 * s - s₀ ≤ m + 1` (written without `Nat` subtraction as `2 * s ≤ m + 1 + s₀`),
2. `3 * m + n₁ + 1 ≥ 2 * L₀`,
3. Whenever `n₁ = 0` (all `k_i ≥ 2`), `m ≥ (2 * L₀ + 1) / 3`. -/
theorem universal_surface_ftozom (T : TerminalSproutsTrace) :
    2 * T.s ≤ T.m + 1 + T.s0 ∧
    3 * T.m + T.n1 + 1 ≥ 2 * T.initCaps.sum ∧
    (T.n1 = 0 → T.m ≥ (2 * T.initCaps.sum + 1) / 3) := by
  let N := T.initCaps.length + T.m
  let pS0 : Fin N → Bool := fun v => T.survivor v && (T.deg v == 0)
  let pSpos : Fin N → Bool := fun v => T.survivor v && !(T.deg v == 0)
  let pS1 : Fin N → Bool := fun v => pSpos v && (T.incCount v == 1)
  let pS2 : Fin N → Bool := fun v => pSpos v && !(T.incCount v == 1)
  -- Partition of survivors: s = |S_0| + |S_1| + |S_ge2|
  have hpart1 : finCount pS0 + finCount pSpos = T.s :=
    countP_partition (List.finRange N) T.survivor (fun v => T.deg v == 0)
  have hpart2 : finCount pS1 + finCount pS2 = finCount pSpos :=
    countP_partition (List.finRange N) pSpos (fun v => T.incCount v == 1)
  -- Face-incidence bound: 2 * |S_ge2| + |S_1| + |S_0| ≤ F = 1 + |M_sep|
  have hsumLe := sum_incCount_le_faces T.survivor T.incFace T.terminality
  have hlb : 2 * finCount pS2 + finCount pS1 + finCount pS0 ≤
      finSum (fun v => if T.survivor v then T.incCount v else 0) := by
    suffices ∀ L : List (Fin N),
        2 * L.countP pS2 + L.countP pS1 + L.countP pS0 ≤
        (L.map (fun v => if T.survivor v then T.incCount v else 0)).sum by
      exact this (List.finRange N)
    intro L
    induction L with
    | nil => simp
    | cons v vs ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      cases hsv : T.survivor v
      · simp [pS0, pSpos, pS1, pS2, hsv]; omega
      · -- Survivor v has incCount v ≥ 1
        obtain ⟨f0, hf0⟩ := T.survivor_has_face v hsv
        have hincGe1 : T.incCount v ≥ 1 :=
          countP_ge_one_of_mem (mem_finRange f0) hf0
        cases hdeg : (T.deg v == 0)
        · cases hinc : (T.incCount v == 1)
          · have hne1 : T.incCount v ≠ 1 := fun h => by simp [h] at hinc
            have hp0 : pS0 v = false := by simp [pS0, hsv, hdeg]
            have hp1 : pS1 v = false := by simp [pS1, pSpos, hsv, hdeg, hinc]
            have hp2 : pS2 v = true := by simp [pS2, pSpos, hsv, hdeg, hinc]
            rw [if_pos hp2, if_neg (by simp [hp1]), if_neg (by simp [hp0])]
            simp only [↓reduceIte]
            omega
          · have hp0 : pS0 v = false := by simp [pS0, hsv, hdeg]
            have hp1 : pS1 v = true := by simp [pS1, pSpos, hsv, hdeg, hinc]
            have hp2 : pS2 v = false := by simp [pS2, pSpos, hsv, hdeg, hinc]
            rw [if_neg (by simp [hp2]), if_pos hp1, if_neg (by simp [hp0])]
            simp only [↓reduceIte]
            omega
        · have hp0 : pS0 v = true := by simp [pS0, hsv, hdeg]
          have hp1 : pS1 v = false := by simp [pS1, pSpos, hsv, hdeg]
          have hp2 : pS2 v = false := by simp [pS2, pSpos, hsv, hdeg]
          rw [if_neg (by simp [hp2]), if_neg (by simp [hp1]), if_pos hp0]
          simp only [↓reduceIte]
          omega
  -- Injection φ : S_1 ↪ M_0
  have hS1_le_M0 : finCount pS1 ≤ finCount (fun t => !T.isSep t) := by
    by_cases hm0 : T.m = 0
    · -- If m = 0, no vertex has deg ≥ 1, so pS1 is empty
      have h0 : finCount pS1 = 0 := by
        simp only [finCount, List.countP_eq_zero]
        intro v _ hv
        simp only [pS1, pSpos, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
        have hlt : v.val < T.initCaps.length := by omega
        obtain ⟨t, _⟩ := T.init_pos_deg_move v hlt (by omega)
        exact absurd t.isLt (by omega)
      omega
    · have hmPos : T.m > 0 := by omega
      -- For every v with pS1 v = true, there exists a move t ∈ M₀ with v ∈ {newV t, end1 t, end2 t}
      have hexists : ∀ v : Fin N, pS1 v = true →
          ∃ t : Fin T.m, T.isSep t = false ∧
            (T.end1 t = v ∨ T.end2 t = v ∨ v.val = T.initCaps.length + t.val) := by
        intro v hv
        simp only [pS1, pSpos, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, beq_iff_eq] at hv
        rcases hv with ⟨⟨hsv, hdeg⟩, hinc1⟩
        by_cases hlt : v.val < T.initCaps.length
        · obtain ⟨t, ht⟩ := T.init_pos_deg_move v hlt (by omega)
          have hlr : T.leftFace t = T.rightFace t := by
            rcases ht with h1 | h2
            · exact T.eq_of_incCount_eq_one hinc1
                (h1 ▸ T.arc_inc_left_end1 t) (h1 ▸ T.arc_inc_right_end1 t)
            · exact T.eq_of_incCount_eq_one hinc1
                (h2 ▸ T.arc_inc_left_end2 t) (h2 ▸ T.arc_inc_right_end2 t)
          refine ⟨t, T.face_monotonicity t hlr, ?_⟩
          rcases ht with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · let t : Fin T.m := ⟨v.val - T.initCaps.length, by omega⟩
          have hveq : (⟨T.initCaps.length + t.val, by omega⟩ : Fin N) = v := by
            apply Fin.ext; simp [t]; omega
          have hlr : T.leftFace t = T.rightFace t :=
            T.eq_of_incCount_eq_one hinc1
              (hveq ▸ T.arc_inc_left_new t) (hveq ▸ T.arc_inc_right_new t)
          exact ⟨t, T.face_monotonicity t hlr, Or.inr (Or.inr (by simp [t]; omega))⟩
      -- Choose φ(v) via Classical.choose
      let φ : Fin N → Fin T.m := fun v =>
        if h : pS1 v = true then Classical.choose (hexists v h) else ⟨0, hmPos⟩
      exact countP_le_of_inj
        (List.finRange N) (List.finRange T.m)
        pS1 (fun t => !T.isSep t) φ
        (nodup_finRange N)
        (fun v _ hv => by
          have hspec := Classical.choose_spec (hexists v hv)
          refine ⟨mem_finRange _, ?_⟩
          simp [φ, hv, hspec.1])
        (fun v1 _ v2 _ hv1 hv2 hfeq => by
          have hspec1 := Classical.choose_spec (hexists v1 hv1)
          have hspec2 := Classical.choose_spec (hexists v2 hv2)
          simp only [φ, hv1, hv2, ↓reduceDIte] at hfeq
          let t := Classical.choose (hexists v1 hv1)
          have ht2 : T.end1 t = v2 ∨ T.end2 t = v2 ∨ v2.val = T.initCaps.length + t.val := by
            have : t = Classical.choose (hexists v2 hv2) := hfeq
            rw [this]; exact hspec2.2
          have hinc1 : T.incFace v1 (T.leftFace t) = true := by
            rcases hspec1.2 with h | h | h
            · exact h ▸ T.arc_inc_left_end1 t
            · exact h ▸ T.arc_inc_left_end2 t
            · have heq : (⟨T.initCaps.length + t.val, by omega⟩ : Fin N) = v1 := Fin.ext h.symm
              exact heq ▸ T.arc_inc_left_new t
          have hinc2 : T.incFace v2 (T.leftFace t) = true := by
            rcases ht2 with h | h | h
            · exact h ▸ T.arc_inc_left_end1 t
            · exact h ▸ T.arc_inc_left_end2 t
            · have heq : (⟨T.initCaps.length + t.val, by omega⟩ : Fin N) = v2 := Fin.ext h.symm
              exact heq ▸ T.arc_inc_left_new t
          simp only [pS1, pSpos, Bool.and_eq_true] at hv1 hv2
          exact T.terminality v1 v2 (T.leftFace t) hv1.1.1 hv2.1.1 hinc1 hinc2)
  have hmPart : finCount T.isSep + finCount (fun t => !T.isSep t) = T.m := by
    have := countP_add_neg (List.finRange T.m) T.isSep
    simpa [finCount, List.length_finRange] using this
  have hface := T.face_count
  have hlife := T.life_conservation
  have hs0le := T.s0_le_n1
  have hftozom : 2 * T.s ≤ T.m + 1 + T.s0 := by
    have hsumLe' : finSum (fun v => if T.survivor v then T.incCount v else 0) ≤ T.numFaces := hsumLe
    have hs0eq : T.s0 = finCount pS0 := rfl
    omega
  refine ⟨hftozom, ?_, ?_⟩
  · change 2 * finCount T.survivor ≤ T.m + 1 + T.s0 at hftozom
    omega
  · intro hn1
    change 2 * finCount T.survivor ≤ T.m + 1 + T.s0 at hftozom
    omega

/-- **Corollary (Standard Sprouts `k_i = 3` on EVERY compact surface `S`):**
Every terminal game of standard Sprouts `(3, …, 3; 1)` with `n ≥ 1` spots satisfies
`2n ≤ m ≤ 3n - 1` (assuming at least 1 survivor remains, which always holds for `n ≥ 1`). -/
theorem standard_sprouts_bounds (T : TerminalSproutsTrace)
    (h3 : ∀ k ∈ T.initCaps, k = 3) (hsPos : T.s ≥ 1) :
    2 * T.initCaps.length ≤ T.m ∧ T.m ≤ 3 * T.initCaps.length - 1 := by
  have hsum : T.initCaps.sum = 3 * T.initCaps.length := by
    suffices ∀ L : List Nat, (∀ k ∈ L, k = 3) → L.sum = 3 * L.length from this T.initCaps h3
    intro L hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      have hx := hL x (List.Mem.head _)
      subst hx
      have ih' := ih (fun y hy => hL y (List.Mem.tail _ hy))
      simp; omega
  have hn1 : T.n1 = 0 := by
    simp only [n1]
    exact List.count_eq_zero.mpr (fun hmem => by have := h3 1 hmem; omega)
  have ⟨_, hlo, _⟩ := T.universal_surface_ftozom
  have hlife := T.life_conservation
  change finCount T.survivor ≥ 1 at hsPos
  omega

end TerminalSproutsTrace

/-! ### Part 2: Explicit Combinatorial `(k₁, …, kₙ; d)`-Sprouts Game & Exact Spectrum -/

/-- State of `(k₁, …, kₙ; d)`-Sprouts:
- `lives`: remaining lives of each vertex `0, …, lives.length - 1`;
- `regions`: list of regions (faces), each given by the list of vertex IDs on its boundary. -/
structure SproutsState where
  lives : List Nat
  regions : List (List Nat)
  deriving Repr, DecidableEq

/-- Initial state of `(k₁, …, kₙ; d)`-Sprouts: `n` spots in a single master face. -/
def initSprouts (ks : List Nat) : SproutsState :=
  { lives := ks, regions := [List.range ks.length] }

/-- Total remaining lives across all vertices. -/
def totalLives (st : SproutsState) : Nat := st.lives.sum

/-- A region `R` is dead (no legal move inside `R`) iff every vertex in `R` has `≤ 1` life
and at most one distinct vertex in `R` has `≥ 1` life. -/
def regionDead (lives : List Nat) (R : List Nat) : Prop :=
  (∀ u ∈ R, lives.getD u 0 ≤ 1) ∧
  (∀ u ∈ R, ∀ v ∈ R, lives.getD u 0 ≥ 1 → lives.getD v 0 ≥ 1 → u = v)

/-- A Sprouts state is terminal iff every region is dead. -/
def isSproutsTerminal (st : SproutsState) : Prop :=
  ∀ R ∈ st.regions, regionDead st.lives R

/-- Decrement vertex `u`'s lives by `k` in `lives`. -/
def decLife (lives : List Nat) (u k : Nat) : List Nat :=
  lives.set u (lives.getD u 0 - k)

/-- One legal move in planar/disk `(k₁, …, kₙ; d)`-Sprouts (valid on `S²` and embedded
inside an open disk `D ⊂ S` on every compact surface `S`):
1. `joinNonSep`: connect two distinct live vertices `u ≠ v` in region `R`, keeping one region `w :: R`;
2. `loopMove`: draw a self-loop at live vertex `u` (`lives[u] ≥ 2`) in region `R`,
   splitting `R` into `w :: u :: ins` and `w :: u :: outs` where `R` is partitioned into `u`, `ins`, `outs`. -/
inductive SproutsStep (d : Nat) : SproutsState → SproutsState → Prop where
  | joinNonSep {st st' : SproutsState} {R : List Nat} {restR : List (List Nat)} {u v : Nat} :
      st.regions.Perm (R :: restR) →
      u ∈ R → v ∈ R → u ≠ v →
      u < st.lives.length → v < st.lives.length →
      st.lives.getD u 0 ≥ 1 → st.lives.getD v 0 ≥ 1 →
      st'.lives = (decLife (decLife st.lives u 1) v 1) ++ [d] →
      st'.regions.Perm ((st.lives.length :: R) :: restR) →
      SproutsStep d st st'
  | loopMove {st st' : SproutsState} {R ins outs : List Nat} {restR : List (List Nat)} {u : Nat} :
      st.regions.Perm (R :: restR) →
      u ∈ R →
      u < st.lives.length →
      st.lives.getD u 0 ≥ 2 →
      (∀ x ∈ R, x = u ∨ x ∈ ins ∨ x ∈ outs) →
      (∀ x ∈ ins, x ∈ R) →
      (∀ x ∈ outs, x ∈ R) →
      st'.lives = (decLife st.lives u 2) ++ [d] →
      st'.regions.Perm ((st.lives.length :: u :: ins) :: (st.lives.length :: u :: outs) :: restR) →
      SproutsStep d st st'

/-- A sequence of `m` legal `(k₁, …, kₙ; d)`-Sprouts moves. -/
inductive SproutsPlay (d : Nat) : Nat → SproutsState → SproutsState → Prop where
  | nil {st : SproutsState} : SproutsPlay d 0 st st
  | cons {m : Nat} {st1 st2 st3 : SproutsState} :
      SproutsStep d st1 st2 →
      SproutsPlay d m st2 st3 →
      SproutsPlay d (m + 1) st1 st3

theorem SproutsPlay.trans {d m1 m2 : Nat} {s1 s2 s3 : SproutsState}
    (h1 : SproutsPlay d m1 s1 s2) (h2 : SproutsPlay d m2 s2 s3) :
    SproutsPlay d (m1 + m2) s1 s3 := by
  induction h1 with
  | nil => simpa using h2
  | cons hs _ ih =>
    have := SproutsPlay.cons hs (ih h2)
    rwa [Nat.add_right_comm]

/-- `m` is achieved by a terminal planar/disk play of `(ks; d)`-Sprouts (hence on every compact surface `S`). -/
def inSproutsSpec (d : Nat) (ks : List Nat) (m : Nat) : Prop :=
  ∃ st, SproutsPlay d m (initSprouts ks) st ∧ isSproutsTerminal st

/-! ### Basic `List.set` / `List.getD` / `decLife` lemmas -/

theorem getD_eq_getElem {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

theorem getD_eq_zero_of_ge {l : List Nat} {i : Nat} (hi : i ≥ l.length) :
    l.getD i 0 = 0 := by
  have hnot : ¬ (i < l.length) := by omega
  simp [List.getD, hnot]

theorem decLife_length (l : List Nat) (u k : Nat) : (decLife l u k).length = l.length := by
  simp [decLife]

theorem decLife_getD_self {l : List Nat} {u k : Nat} (hu : u < l.length) :
    (decLife l u k).getD u 0 = l.getD u 0 - k := by
  simp [decLife, List.getD, hu]

theorem decLife_getD_ne {l : List Nat} {u v k : Nat} (hne : v ≠ u) :
    (decLife l u k).getD v 0 = l.getD v 0 := by
  by_cases hv : v < l.length
  · simp [decLife, List.getD, hv, List.getElem_set_ne hne.symm]
  · have hlen := decLife_length l u k
    rw [getD_eq_zero_of_ge (by omega), getD_eq_zero_of_ge (by omega)]

theorem getD_append_left {l1 l2 : List Nat} {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  have hi' : i < (l1 ++ l2).length := by simp; omega
  rw [getD_eq_getElem hi', getD_eq_getElem hi]
  exact List.getElem_append_left hi

theorem getD_append_last (l : List Nat) (d : Nat) :
    (l ++ [d]).getD l.length 0 = d := by
  simp [List.getD]

private theorem list_sum_append_nat_u (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem list_sum_set {l : List Nat} {u v : Nat} (hu : u < l.length) :
    (l.set u v).sum + l.getD u 0 = l.sum + v := by
  induction l generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    cases u with
    | zero => simp [List.getD]; omega
    | succ u' =>
      simp only [List.set_cons_succ, List.sum_cons, List.getD, List.getElem?_cons_succ]
      have hu' : u' < xs.length := by simp at hu; omega
      have := ih hu'
      simp only [List.getD] at this
      omega

theorem decLife_sum {l : List Nat} {u k : Nat} (hu : u < l.length) (hge : l.getD u 0 ≥ k) :
    (decLife l u k).sum + k = l.sum := by
  have h := list_sum_set (l := l) (u := u) (v := l.getD u 0 - k) hu
  simp only [decLife] at h ⊢
  omega

theorem sproutsStep_lives_sum {d : Nat} {s1 s2 : SproutsState} (h : SproutsStep d s1 s2) :
    (totalLives s2 : Int) = (totalLives s1 : Int) + (d : Int) - 2 := by
  match h with
  | @SproutsStep.joinNonSep _ _ _ _ _ u v _ _ _ hne hu hv hlu hlv hlives _ =>
    have h1 := decLife_sum hu hlu
    have hv' : v < (decLife s1.lives u 1).length := by rw [decLife_length]; exact hv
    have hlv' : (decLife s1.lives u 1).getD v 0 ≥ 1 := by rw [decLife_getD_ne hne.symm]; exact hlv
    have h2 := decLife_sum hv' hlv'
    simp only [totalLives, hlives, list_sum_append_nat_u, List.sum_cons, List.sum_nil]
    omega
  | @SproutsStep.loopMove _ _ _ _ _ _ _ _ _ _ hu hlu _ _ _ hlives _ =>
    have h1 := decLife_sum hu hlu
    simp only [totalLives, hlives, list_sum_append_nat_u, List.sum_cons, List.sum_nil]
    omega

theorem sproutsPlay_lives_sum {d m : Nat} {s1 s2 : SproutsState} (h : SproutsPlay d m s1 s2) :
    (totalLives s2 : Int) = (totalLives s1 : Int) + (m : Int) * ((d : Int) - 2) := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    rename_i m' _ _ _ _
    have hst := sproutsStep_lives_sum hs
    have hmul : ((m' + 1 : Nat) : Int) * ((d : Int) - 2) =
        (m' : Int) * ((d : Int) - 2) + ((d : Int) - 2) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sproutsStep_lives_length {d : Nat} {s1 s2 : SproutsState} (h : SproutsStep d s1 s2) :
    s2.lives.length = s1.lives.length + 1 := by
  cases h with
  | joinNonSep _ _ _ _ _ _ _ _ hlives _ => simp [hlives, decLife_length]
  | loopMove _ _ _ _ _ _ _ hlives _ => simp [hlives, decLife_length]

/-! ### Local Region Play & Lifting Lemma -/

/-- A play restricted to a single active region `M` (carrying `extra` side regions untouched),
ending in a state where all regions generated from `M` are dead AND every vertex originally
in `M` has `0` remaining lives, while vertices outside `M` keep their original lives! -/
def ActiveFinish (lives : List Nat) (M : List Nat) (m : Nat) : Prop :=
  ∃ stEnd,
    SproutsPlay 1 m { lives := lives, regions := [M] } stEnd ∧
    isSproutsTerminal stEnd ∧
    (∀ x ∈ M, stEnd.lives.getD x 0 = 0) ∧
    (∀ x < lives.length, x ∉ M → stEnd.lives.getD x 0 = lives.getD x 0) ∧
    lives.length ≤ stEnd.lives.length

/-- Lift any single-region `SproutsStep` by appending untouched regions `extra`. -/
theorem sproutsStep_append_regions {d : Nat} {s1 s2 : SproutsState} {extra : List (List Nat)}
    (h : SproutsStep d s1 s2) :
    SproutsStep d { lives := s1.lives, regions := s1.regions ++ extra }
                  { lives := s2.lives, regions := s2.regions ++ extra } := by
  cases h with
  | joinNonSep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact SproutsStep.joinNonSep (h1.append_right extra) h2 h3 h4 h5 h6 h7 h8 h9 (h10.append_right extra)
  | loopMove h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact SproutsStep.loopMove (h1.append_right extra) h2 h3 h4 h5 h6 h7 h8 (h9.append_right extra)

theorem sproutsPlay_append_regions {d m : Nat} {s1 s2 : SproutsState} {extra : List (List Nat)}
    (h : SproutsPlay d m s1 s2) :
    SproutsPlay d m { lives := s1.lives, regions := s1.regions ++ extra }
                    { lives := s2.lives, regions := s2.regions ++ extra } := by
  induction h with
  | nil => exact SproutsPlay.nil
  | cons hs _ ih => exact SproutsPlay.cons (sproutsStep_append_regions hs) ih

/-- Helper: sum of `lives.getD x 0` over a region `M` (with `M.Nodup`). -/
def regionLives (lives : List Nat) (M : List Nat) : Nat :=
  (M.map (fun x => lives.getD x 0)).sum

theorem regionLives_decLife_mem {lives M : List Nat} {u k : Nat}
    (hnd : M.Nodup) (huM : u ∈ M) (hu : u < lives.length) (hge : lives.getD u 0 ≥ k) :
    regionLives (decLife lives u k) M + k = regionLives lives M := by
  induction M with
  | nil => cases huM
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [regionLives, List.map_cons, List.sum_cons]
    cases huM with
    | head =>
      have hrest : (xs.map (fun y => (decLife lives u k).getD y 0)).sum =
          (xs.map (fun y => lives.getD y 0)).sum := by
        congr 1
        apply List.map_congr_left
        intro y hy
        have hne : y ≠ u := fun heq => hnd'.1 (heq ▸ hy)
        exact decLife_getD_ne hne
      rw [decLife_getD_self hu, hrest]
      omega
    | tail _ huxs =>
      have hne : x ≠ u := fun heq => hnd'.1 (heq ▸ huxs)
      rw [decLife_getD_ne hne]
      have := ih hnd'.2 huxs
      simp only [regionLives] at this
      omega

theorem regionLives_append {lives M : List Nat} {d : Nat}
    (hvalid : ∀ x ∈ M, x < lives.length) :
    regionLives (lives ++ [d]) M = regionLives lives M := by
  simp only [regionLives]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact getD_append_left (hvalid x hx)

/-- Helper: if `regionLives lives M ≥ 1`, there exists a live vertex `u ∈ M`. -/
theorem exists_live_in_region {lives M : List Nat} (h : regionLives lives M ≥ 1) :
    ∃ u ∈ M, lives.getD u 0 ≥ 1 := by
  induction M with
  | nil => simp [regionLives] at h
  | cons x xs ih =>
    simp only [regionLives, List.map_cons, List.sum_cons] at h
    by_cases hx : lives.getD x 0 ≥ 1
    · exact ⟨x, List.Mem.head _, hx⟩
    · obtain ⟨u, hu, hlu⟩ := ih (by simp only [regionLives]; omega)
      exact ⟨u, List.Mem.tail _ hu, hlu⟩

/-- Helper: if `regionLives lives M ≥ 2` and `M.Nodup`, then either some `u ∈ M` has `≥ 2` lives,
or there exist two distinct `u ≠ v` in `M` each with `≥ 1` life. -/
theorem exists_move_in_region {lives M : List Nat} (hnd : M.Nodup) (h : regionLives lives M ≥ 2) :
    (∃ u ∈ M, lives.getD u 0 ≥ 2) ∨
    (∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ lives.getD u 0 ≥ 1 ∧ lives.getD v 0 ≥ 1) := by
  induction M with
  | nil => simp [regionLives] at h
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [regionLives, List.map_cons, List.sum_cons] at h
    by_cases hx2 : lives.getD x 0 ≥ 2
    · exact Or.inl ⟨x, List.Mem.head _, hx2⟩
    · by_cases hx1 : lives.getD x 0 ≥ 1
      · obtain ⟨v, hv, hlv⟩ := exists_live_in_region (lives := lives) (M := xs) (by simp only [regionLives]; omega)
        have hne : x ≠ v := fun heq => hnd'.1 (heq ▸ hv)
        exact Or.inr ⟨x, List.Mem.head _, v, List.Mem.tail _ hv, hne, hx1, hlv⟩
      · rcases ih hnd'.2 (by simp only [regionLives]; omega) with ⟨u, hu, hlu⟩ | ⟨u, hu, v, hv, hne, hlu, hlv⟩
        · exact Or.inl ⟨u, List.Mem.tail _ hu, hlu⟩
        · exact Or.inr ⟨u, List.Mem.tail _ hu, v, List.Mem.tail _ hv, hne, hlu, hlv⟩

/-! ### Master-Face Finish: `m = L - 1` moves killing all vertices in `M` -/

/-- A side region `R` is pending relative to active region `M1` iff every vertex of `R`
outside `M1` has `≤ 1` life and at most one distinct vertex of `R` outside `M1` is live
(so once all vertices of `M1` reach `0` lives, `R` becomes dead!). -/
def PendingRegion (lives : List Nat) (M1 R : List Nat) : Prop :=
  (∀ x ∈ R, x ∉ M1 → lives.getD x 0 ≤ 1) ∧
  (∀ x ∈ R, ∀ y ∈ R, x ∉ M1 → y ∉ M1 → lives.getD x 0 ≥ 1 → lives.getD y 0 ≥ 1 → x = y) ∧
  (∀ x ∈ R, x < lives.length)

/-- **Reduction Lifting Lemma:** If `k` moves from `{ lives, [M] }` reach `{ lives1, M1 :: sideRegions }`
where every `R ∈ sideRegions` is `PendingRegion lives1 M1 R`, every vertex of `M` is either
dead in `lives1` or in `M1`, and vertices outside `M` are untouched, then any `ActiveFinish lives1 M1 mRem`
lifts to `ActiveFinish lives M (k + mRem)`. -/
theorem activeFinish_of_reduction {lives lives1 M M1 : List Nat} {sideRegions : List (List Nat)}
    {k mRem : Nat}
    (hpre : SproutsPlay 1 k { lives := lives, regions := [M] }
                            { lives := lives1, regions := M1 :: sideRegions })
    (hlen : lives.length ≤ lives1.length)
    (hMvalid : ∀ x ∈ M, x < lives.length)
    (hMsub : ∀ x ∈ M, x ∈ M1 ∨ lives1.getD x 0 = 0)
    (hpres : ∀ x < lives.length, x ∉ M → x ∉ M1 ∧ lives1.getD x 0 = lives.getD x 0)
    (hpend : ∀ R ∈ sideRegions, PendingRegion lives1 M1 R)
    (hfin : ActiveFinish lives1 M1 mRem) :
    ActiveFinish lives M (k + mRem) := by
  obtain ⟨stEnd, hplay, hterm, hdead, hpresEnd, hlenEnd⟩ := hfin
  have hlift := sproutsPlay_append_regions (extra := sideRegions) hplay
  refine ⟨{ lives := stEnd.lives, regions := stEnd.regions ++ sideRegions },
    hpre.trans hlift, ?_, ?_, ?_, by dsimp only; omega⟩
  · intro R hR
    dsimp only at hR ⊢
    rw [List.mem_append] at hR
    rcases hR with hR | hR
    · exact hterm R hR
    · obtain ⟨h1, h2, h3⟩ := hpend R hR
      refine ⟨?_, ?_⟩
      · intro x hx
        by_cases hxM1 : x ∈ M1
        · have := hdead x hxM1; omega
        · rw [hpresEnd x (h3 x hx) hxM1]; exact h1 x hx hxM1
      · intro x hx y hy hgx hgy
        have hxNot : x ∉ M1 := fun h => by have := hdead x h; omega
        have hyNot : y ∉ M1 := fun h => by have := hdead y h; omega
        rw [hpresEnd x (h3 x hx) hxNot] at hgx
        rw [hpresEnd y (h3 y hy) hyNot] at hgy
        exact h2 x hx y hy hxNot hyNot hgx hgy
  · intro x hx
    dsimp only
    rcases hMsub x hx with hxM1 | hx0
    · exact hdead x hxM1
    · by_cases hxM1 : x ∈ M1
      · exact hdead x hxM1
      · have hxlt : x < lives1.length := Nat.lt_of_lt_of_le (hMvalid x hx) hlen
        rw [hpresEnd x hxlt hxM1, hx0]
  · intro x hx hxM
    dsimp only
    have ⟨hxNotM1, hxEq⟩ := hpres x hx hxM
    rw [hpresEnd x (by omega) hxNotM1, hxEq]

/-- From any single region `M` (`M.Nodup`, all vertices `< lives.length`, `regionLives lives M ≥ 2`),
we can finish in exactly `regionLives lives M - 1` moves, leaving every vertex originally in `M`
with `0` lives and every vertex outside `M` unchanged! -/
theorem master_face_finish_aux :
    ∀ (N : Nat) (lives M : List Nat),
      M.Nodup →
      (∀ x ∈ M, x < lives.length) →
      regionLives lives M ≤ N →
      regionLives lives M ≥ 2 →
      ActiveFinish lives M (regionLives lives M - 1) := by
  intro N
  induction N with
  | zero => intro _ _ _ _ hle hge; omega
  | succ N ih =>
    intro lives M hnd hvalid hsumLe hge
    -- Check if there are two distinct live vertices in M
    by_cases htwo : ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ lives.getD u 0 ≥ 1 ∧ lives.getD v 0 ≥ 1
    · obtain ⟨u, huM, v, hvM, hne, hlu, hlv⟩ := htwo
      let w := lives.length
      have hw : w = lives.length := rfl
      let lives' := (decLife (decLife lives u 1) v 1) ++ [1]
      have hu : u < lives.length := hvalid u huM
      have hv : v < lives.length := hvalid v hvM
      have hstep : SproutsStep 1 { lives := lives, regions := [M] }
                                 { lives := lives', regions := [w :: M] } :=
        SproutsStep.joinNonSep (List.Perm.refl _) huM hvM hne hu hv hlu hlv rfl (List.Perm.refl _)
      have hlen' : lives'.length = lives.length + 1 := by simp [lives', decLife_length]
      have hwNotM : w ∉ M := fun h => by have := hvalid w h; omega
      have hnd' : (w :: M).Nodup := List.nodup_cons.mpr ⟨hwNotM, hnd⟩
      have hvalid' : ∀ x ∈ (w :: M), x < lives'.length := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := hvalid x hx; omega
      have hsumDec1 := regionLives_decLife_mem hnd huM hu hlu
      have hlv' : (decLife lives u 1).getD v 0 ≥ 1 := by rw [decLife_getD_ne hne.symm]; exact hlv
      have hv' : v < (decLife lives u 1).length := by rw [decLife_length]; exact hv
      have hsumDec2 := regionLives_decLife_mem hnd hvM hv' hlv'
      have hsumM' : regionLives lives' M = regionLives lives M - 2 := by
        have hvalid2 : ∀ x ∈ M, x < (decLife (decLife lives u 1) v 1).length := by
          intro x hx; rw [decLife_length, decLife_length]; exact hvalid x hx
        have := regionLives_append (d := 1) hvalid2
        simp only [lives']
        omega
      have hlw : lives'.getD w 0 = 1 := by
        have hlen2 : (decLife (decLife lives u 1) v 1).length = w := by simp [w, decLife_length]
        simp [lives', ← hlen2]
      have hsum' : regionLives lives' (w :: M) = regionLives lives M - 1 := by
        simp only [regionLives, List.map_cons, List.sum_cons, hlw]
        change 1 + regionLives lives' M = regionLives lives M - 1
        omega
      have hpres : ∀ x < lives.length, x ∉ M → lives'.getD x 0 = lives.getD x 0 := by
        intro x hx hxM
        have hxlen : x < (decLife (decLife lives u 1) v 1).length := by
          rw [decLife_length, decLife_length]; exact hx
        have hxu : x ≠ u := fun h => hxM (h ▸ huM)
        have hxv : x ≠ v := fun h => hxM (h ▸ hvM)
        simp only [lives']
        rw [getD_append_left hxlen, decLife_getD_ne hxv, decLife_getD_ne hxu]
      by_cases hL2 : regionLives lives M = 2
      · have hM0 : ∀ x ∈ M, lives'.getD x 0 = 0 := by
          intro x hx
          have hle : ∀ (L0 : List Nat), x ∈ L0 → lives'.getD x 0 ≤ regionLives lives' L0 := by
            intro L0 hL0
            induction L0 with
            | nil => cases hL0
            | cons y ys ihy =>
              simp only [regionLives, List.map_cons, List.sum_cons]
              cases hL0 with
              | head => omega
              | tail _ h => have := ihy h; simp only [regionLives] at this; omega
          have := hle M hx
          omega
        have hm1 : regionLives lives M - 1 = 1 := by omega
        rw [hm1]
        refine ⟨{ lives := lives', regions := [w :: M] },
          SproutsPlay.cons hstep SproutsPlay.nil, ?_, hM0, hpres, by dsimp only; omega⟩
        intro R hR; dsimp only at hR ⊢
        simp only [List.mem_singleton] at hR; subst hR
        refine ⟨?_, ?_⟩
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := hM0 x hx; omega
        · intro x hx y hy hgx hgy
          simp only [List.mem_cons] at hx hy
          rcases hx with rfl | hx
          · rcases hy with rfl | hy
            · rfl
            · have := hM0 y hy; omega
          · have := hM0 x hx; omega
      · have hfin := ih lives' (w :: M) hnd' hvalid' (by omega) (by omega)
        have hm : 1 + (regionLives lives' (w :: M) - 1) = regionLives lives M - 1 := by omega
        rw [← hm]
        exact activeFinish_of_reduction
          (SproutsPlay.cons hstep SproutsPlay.nil)
          (by omega) hvalid
          (fun x hx => Or.inl (List.Mem.tail _ hx))
          (fun x hx hxM => ⟨by simp [show x ≠ w by omega, hxM], hpres x hx hxM⟩)
          (fun _ h => by cases h)
          hfin
    · -- Unique live vertex u ∈ M with lives[u] = regionLives lives M ≥ 2
      have hex1 : ∃ u ∈ M, lives.getD u 0 ≥ 2 := by
        rcases exists_move_in_region hnd hge with h | h
        · exact h
        · exact absurd h htwo
      obtain ⟨u, huM, hlu2⟩ := hex1
      have hother0 : ∀ x ∈ M, x ≠ u → lives.getD x 0 = 0 := by
        intro x hx hne
        exact Classical.byContradiction fun hnz =>
          htwo ⟨u, huM, x, hx, hne.symm, by omega, by omega⟩
      have hluEq : lives.getD u 0 = regionLives lives M := by
        have hsumEq : ∀ L0 : List Nat, L0.Nodup → u ∈ L0 →
            (∀ x ∈ L0, x ≠ u → lives.getD x 0 = 0) → regionLives lives L0 = lives.getD u 0 := by
          intro L0 hLnd hu0 h0
          induction L0 with
          | nil => cases hu0
          | cons y ys ihy =>
            have hLnd' := List.nodup_cons.mp hLnd
            simp only [regionLives, List.map_cons, List.sum_cons]
            cases hu0 with
            | head =>
              have hys0 : (ys.map (fun x => lives.getD x 0)).sum = 0 := by
                have hzero : ∀ L1 : List Nat, (∀ a ∈ L1, lives.getD a 0 = 0) →
                    (L1.map (fun x => lives.getD x 0)).sum = 0 := by
                  intro L1 hL1
                  induction L1 with
                  | nil => rfl
                  | cons z zs ihz =>
                    simp only [List.map_cons, List.sum_cons, hL1 z (List.Mem.head _), Nat.zero_add]
                    exact ihz (fun b hb => hL1 b (List.Mem.tail _ hb))
                apply hzero ys
                intro a ha
                exact h0 a (List.Mem.tail _ ha) (fun h => hLnd'.1 (h ▸ ha))
              omega
            | tail _ huys =>
              have hne : y ≠ u := fun h => hLnd'.1 (h ▸ huys)
              have hy0 := h0 y (List.Mem.head _) hne
              have := ihy hLnd'.2 huys (fun a ha hane => h0 a (List.Mem.tail _ ha) hane)
              simp only [regionLives] at this
              omega
        exact (hsumEq M hnd huM hother0).symm
      let w := lives.length
      have hw : w = lives.length := rfl
      let lives' := (decLife lives u 2) ++ [1]
      have hu : u < lives.length := hvalid u huM
      have hstep : SproutsStep 1 { lives := lives, regions := [M] }
                                 { lives := lives', regions := [[w, u], w :: u :: M.erase u] } :=
        SproutsStep.loopMove (List.Perm.refl _) huM hu hlu2
          (fun x hx => by
            by_cases hxu : x = u
            · exact Or.inl hxu
            · exact Or.inr (Or.inr ((List.mem_erase_of_ne hxu).mpr hx)))
          (fun _ h => by cases h)
          (fun x hx => List.mem_of_mem_erase hx) rfl (List.Perm.refl _)
      have hwNotM : w ∉ M := fun h => by have := hvalid w h; omega
      have hlen' : lives'.length = lives.length + 1 := by simp [lives', decLife_length]
      have hlw : lives'.getD w 0 = 1 := by
        have hlen1 : (decLife lives u 2).length = w := by simp [w, decLife_length]
        simp [lives', ← hlen1]
      have hlu' : lives'.getD u 0 = regionLives lives M - 2 := by
        have hu1 : u < (decLife lives u 2).length := by rw [decLife_length]; exact hu
        simp only [lives']
        rw [getD_append_left hu1, decLife_getD_self hu]
        omega
      have hpres : ∀ x < lives.length, x ≠ u → lives'.getD x 0 = lives.getD x 0 := by
        intro x hx hne
        have hx1 : x < (decLife lives u 2).length := by rw [decLife_length]; exact hx
        simp only [lives']
        rw [getD_append_left hx1, decLife_getD_ne hne]
      by_cases hL2 : regionLives lives M = 2
      · have hM0 : ∀ x ∈ M, lives'.getD x 0 = 0 := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu; omega
          · rw [hpres x (hvalid x hx) hxu]; exact hother0 x hx hxu
        have hm1 : regionLives lives M - 1 = 1 := by omega
        rw [hm1]
        refine ⟨{ lives := lives', regions := [[w, u], w :: u :: M.erase u] },
          SproutsPlay.cons hstep SproutsPlay.nil, ?_, hM0,
          fun x hx hxM => hpres x hx (fun h => hxM (h ▸ huM)), by dsimp only; omega⟩
        intro R hR; dsimp only at hR ⊢
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hR
        rcases hR with rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl <;> omega
          · intro x hx y hy hgx hgy
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
        · refine ⟨?_, ?_⟩
          · intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hx
            · omega
            · omega
            · have := hM0 x (List.mem_of_mem_erase hx); omega
          · intro x hx y hy hgx hgy
            simp only [List.mem_cons] at hx hy
            rcases hx with rfl | rfl | hx
            · rcases hy with rfl | rfl | hy
              · rfl
              · omega
              · have := hM0 y (List.mem_of_mem_erase hy); omega
            · omega
            · have := hM0 x (List.mem_of_mem_erase hx); omega
      · -- regionLives lives M ≥ 3: joinNonSep u and w in (w :: u :: M.erase u)
        let w2 := lives'.length
        have hw2 : w2 = lives'.length := rfl
        let lives'' := (decLife (decLife lives' u 1) w 1) ++ [1]
        have huw : u ≠ w := by omega
        have hstep2 : SproutsStep 1
            { lives := lives', regions := [[w, u], w :: u :: M.erase u] }
            { lives := lives'', regions := [(w2 :: w :: u :: M.erase u), [w, u]] } :=
          SproutsStep.joinNonSep
            (List.Perm.swap (w :: u :: M.erase u) [w, u] [])
            (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) huw
            (by dsimp only; omega) (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega) rfl (List.Perm.refl _)
        have hlw'' : lives''.getD w 0 = 0 := by
          have hw1 : w < (decLife (decLife lives' u 1) w 1).length := by
            rw [decLife_length, decLife_length]; omega
          simp only [lives'']
          rw [getD_append_left hw1, decLife_getD_self (by rw [decLife_length]; omega),
            decLife_getD_ne huw.symm, hlw]
        have hlu'' : lives''.getD u 0 = regionLives lives M - 3 := by
          have hu1 : u < (decLife (decLife lives' u 1) w 1).length := by
            rw [decLife_length, decLife_length]; omega
          simp only [lives'']
          rw [getD_append_left hu1, decLife_getD_ne huw, decLife_getD_self (by omega), hlu']
          omega
        have hlw2 : lives''.getD w2 0 = 1 := by
          have hlen2 : (decLife (decLife lives' u 1) w 1).length = w2 := by
            simp [w2, decLife_length]
          simp [lives'', ← hlen2]
        have hpres'' : ∀ x < lives.length, x ≠ u → lives''.getD x 0 = lives.getD x 0 := by
          intro x hx hne
          have hxw : x ≠ w := by omega
          have hx1 : x < (decLife (decLife lives' u 1) w 1).length := by
            rw [decLife_length, decLife_length]; omega
          simp only [lives'']
          rw [getD_append_left hx1, decLife_getD_ne hxw, decLife_getD_ne hne, hpres x hx hne]
        have hlen'' : lives''.length = lives.length + 2 := by simp [lives'', decLife_length]; omega
        by_cases hL3 : regionLives lives M = 3
        · have hM0 : ∀ x ∈ M, lives''.getD x 0 = 0 := by
            intro x hx
            by_cases hxu : x = u
            · subst hxu; omega
            · rw [hpres'' x (hvalid x hx) hxu]; exact hother0 x hx hxu
          have hm2 : regionLives lives M - 1 = 2 := by omega
          rw [hm2]
          refine ⟨{ lives := lives'', regions := [(w2 :: w :: u :: M.erase u), [w, u]] },
            SproutsPlay.cons hstep (SproutsPlay.cons hstep2 SproutsPlay.nil), ?_, hM0,
            fun x hx hxM => hpres'' x hx (fun h => hxM (h ▸ huM)), by dsimp only; omega⟩
          intro R hR; dsimp only at hR ⊢
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hR
          rcases hR with rfl | rfl
          · refine ⟨?_, ?_⟩
            · intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | rfl | rfl | hx
              · omega
              · omega
              · omega
              · have := hM0 x (List.mem_of_mem_erase hx); omega
            · intro x hx y hy hgx hgy
              simp only [List.mem_cons] at hx hy
              rcases hx with rfl | rfl | rfl | hx
              · rcases hy with rfl | rfl | rfl | hy
                · rfl
                · omega
                · omega
                · have := hM0 y (List.mem_of_mem_erase hy); omega
              · omega
              · omega
              · have := hM0 x (List.mem_of_mem_erase hx); omega
          · refine ⟨?_, ?_⟩
            · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
              rcases hx with rfl | rfl <;> omega
            · intro x hx y hy hgx hgy
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
        · -- regionLives lives M ≥ 4: apply IH to M'' = w2 :: w :: u :: M.erase u!
          let M'' := w2 :: w :: u :: M.erase u
          have huNotErase : u ∉ M.erase u := List.Nodup.not_mem_erase hnd
          have hndErase : (M.erase u).Nodup := hnd.erase u
          have hnd'' : M''.Nodup := by
            simp only [M'', List.nodup_cons]
            refine ⟨?_, ?_, huNotErase, hndErase⟩
            · intro h; simp only [List.mem_cons] at h
              rcases h with h | h | h
              · omega
              · omega
              · have := hvalid w2 (List.mem_of_mem_erase h); omega
            · intro h; simp only [List.mem_cons] at h
              rcases h with h | h
              · omega
              · exact hwNotM (List.mem_of_mem_erase h)
          have hvalid'' : ∀ x ∈ M'', x < lives''.length := by
            intro x hx; simp only [M'', List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hx
            · omega
            · omega
            · omega
            · have := hvalid x (List.mem_of_mem_erase hx); omega
          have herase0 : regionLives lives'' (M.erase u) = 0 := by
            have hzero : ∀ L0 : List Nat, (∀ x ∈ L0, lives''.getD x 0 = 0) → regionLives lives'' L0 = 0 := by
              intro L0 h0
              induction L0 with
              | nil => rfl
              | cons y ys ihy =>
                simp only [regionLives, List.map_cons, List.sum_cons, h0 y (List.Mem.head _), Nat.zero_add]
                exact ihy (fun z hz => h0 z (List.Mem.tail _ hz))
            apply hzero
            intro x hx
            have hxM := List.mem_of_mem_erase hx
            have hne : x ≠ u := fun h => huNotErase (h ▸ hx)
            rw [hpres'' x (hvalid x hxM) hne]
            exact hother0 x hxM hne
          have hsum'' : regionLives lives'' M'' = regionLives lives M - 2 := by
            have h1 : regionLives lives'' M'' =
                lives''.getD w2 0 + (lives''.getD w 0 + (lives''.getD u 0 + regionLives lives'' (M.erase u))) := by
              simp only [M'', regionLives, List.map_cons, List.sum_cons]
            omega
          have hfin := ih lives'' M'' hnd'' hvalid'' (by omega) (by omega)
          have hm : 2 + (regionLives lives'' M'' - 1) = regionLives lives M - 1 := by omega
          rw [← hm]
          exact activeFinish_of_reduction
            (SproutsPlay.cons hstep (SproutsPlay.cons hstep2 SproutsPlay.nil))
            (by omega) hvalid
            (fun x hx => Or.inl (by
              simp only [List.mem_cons]
              by_cases hxu : x = u
              · exact Or.inr (Or.inr (Or.inl hxu))
              · exact Or.inr (Or.inr (Or.inr ((List.mem_erase_of_ne hxu).mpr hx)))))
            (fun x hx hxM => ⟨by
              simp only [List.mem_cons]
              intro h; rcases h with rfl | rfl | rfl | h
              · omega
              · omega
              · exact hxM huM
              · exact hxM (List.mem_of_mem_erase h),
              hpres'' x hx (fun h => hxM (h ▸ huM))⟩)
            (fun R hR => by
              simp only [List.mem_singleton] at hR; subst hR
              refine ⟨?_, ?_, ?_⟩
              · intro x hx hxM''; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                rcases hx with rfl | rfl
                · exfalso; exact hxM'' (List.Mem.tail _ (List.Mem.head _))
                · exfalso; exact hxM'' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              · intro x hx _ _ hxM'' _ _ _
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                rcases hx with rfl | rfl
                · exfalso; exact hxM'' (List.Mem.tail _ (List.Mem.head _))
                · exfalso; exact hxM'' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                rcases hx with rfl | rfl <;> omega)
            hfin

theorem master_face_finish {lives M : List Nat}
    (hnd : M.Nodup) (hvalid : ∀ x ∈ M, x < lives.length) (hge : regionLives lives M ≥ 2) :
    ActiveFinish lives M (regionLives lives M - 1) :=
  master_face_finish_aux (regionLives lives M) lives M hnd hvalid (Nat.le_refl _) hge

/-! ### Exact Spectrum Completeness for `(k₁, …, kₙ; 1)`-Sprouts (all `k_i ≥ 2`) -/

/-- Helper: if `regionLives lives M = L` and every vertex in `M` has `0` or `≥ 2` lives,
we can list the live vertices of `M` (those with `lives.getD x 0 ≥ 2`). -/
private def liveVerts (lives M : List Nat) : List Nat :=
  M.filter (fun x => decide (lives.getD x 0 ≥ 1))

private theorem liveVerts_mem {lives M : List Nat} {x : Nat} :
    x ∈ liveVerts lives M ↔ x ∈ M ∧ lives.getD x 0 ≥ 1 := by
  simp [liveVerts]

private theorem liveVerts_nodup {lives M : List Nat} (hnd : M.Nodup) :
    (liveVerts lives M).Nodup :=
  hnd.filter _

private theorem regionLives_eq_liveVerts {lives M : List Nat} :
    regionLives lives M = regionLives lives (liveVerts lives M) := by
  induction M with
  | nil => simp [regionLives, liveVerts]
  | cons x xs ih =>
    by_cases hx : lives.getD x 0 ≥ 1
    · have hf : liveVerts lives (x :: xs) = x :: liveVerts lives xs := by
        simp only [liveVerts, List.filter_cons, decide_eq_true hx, ↓reduceIte]
      rw [hf]
      simp only [regionLives, List.map_cons, List.sum_cons]
      simp only [regionLives] at ih
      omega
    · have hx0 : lives.getD x 0 = 0 := by omega
      have hf : liveVerts lives (x :: xs) = liveVerts lives xs := by
        simp only [liveVerts, List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      rw [hf]
      simp only [regionLives, List.map_cons, List.sum_cons, hx0, Nat.zero_add]
      exact ih

private theorem perm_sum_nat_aux {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: 2-move loop-and-pocket gadget on vertex `u ∈ M` with `lives[u] ≥ 3`
(used in Reduction 1 and Reduction 2b):
- Move 1: `loopMove` on `u` with `ins = []`, `outs = M.erase u` (`w1`).
- Move 2: `joinNonSep` `u` and `w1` inside `[w1, u]` (`w2`, pending survivor on `u`!).
Cost: 2 moves; `lives[u]` drops by 3; active region becomes `w1 :: u :: M.erase u` (with `w1` dead!);
side region is `[w2, w1, u]` (pending on `u`, since `w2` has 1 life and `w1` is dead!). -/
private theorem pocket_gadget {lives M : List Nat} {u : Nat}
    (hnd : M.Nodup) (hvalid : ∀ x ∈ M, x < lives.length)
    (huM : u ∈ M) (hlu3 : lives.getD u 0 ≥ 3) :
    ∃ (lives2 M2 : List Nat) (Rside : List Nat),
      SproutsPlay 1 2 { lives := lives, regions := [M] } { lives := lives2, regions := [M2, Rside] } ∧
      lives2.length = lives.length + 2 ∧
      M2.Nodup ∧
      (∀ x ∈ M2, x < lives2.length) ∧
      lives2.getD u 0 = lives.getD u 0 - 3 ∧
      (∀ x < lives.length, x ≠ u → lives2.getD x 0 = lives.getD x 0) ∧
      regionLives lives2 M2 + 3 = regionLives lives M ∧
      (∀ x ∈ M, x ∈ M2) ∧
      (∀ x ∈ M2, x ∈ M ∨ lives2.getD x 0 = 0) ∧
      (∀ x < lives.length, x ∉ M → x ∉ M2) ∧
      PendingRegion lives2 M2 Rside := by
  let w1 := lives.length
  have hw1 : w1 = lives.length := rfl
  let lives1 := (decLife lives u 2) ++ [1]
  have hu : u < lives.length := hvalid u huM
  have hw1NotM : w1 ∉ M := fun h => by have := hvalid w1 h; omega
  have hstep1 : SproutsStep 1 { lives := lives, regions := [M] }
                              { lives := lives1, regions := [[w1, u], w1 :: u :: M.erase u] } :=
    SproutsStep.loopMove (List.Perm.refl _) huM hu (by dsimp only; omega)
      (fun x hx => by
        by_cases hxu : x = u
        · exact Or.inl hxu
        · exact Or.inr (Or.inr ((List.mem_erase_of_ne hxu).mpr hx)))
      (fun _ h => by cases h) (fun x hx => List.mem_of_mem_erase hx) rfl (List.Perm.refl _)
  have hlen1 : lives1.length = lives.length + 1 := by simp [lives1, decLife_length]
  have hlw1 : lives1.getD w1 0 = 1 := by
    have hl : (decLife lives u 2).length = w1 := by simp [w1, decLife_length]
    simp [lives1, ← hl]
  have hlu1 : lives1.getD u 0 = lives.getD u 0 - 2 := by
    have hu1 : u < (decLife lives u 2).length := by rw [decLife_length]; exact hu
    simp only [lives1]; rw [getD_append_left hu1, decLife_getD_self hu]
  have hpres1 : ∀ x < lives.length, x ≠ u → lives1.getD x 0 = lives.getD x 0 := by
    intro x hx hne
    have hx1 : x < (decLife lives u 2).length := by rw [decLife_length]; exact hx
    simp only [lives1]; rw [getD_append_left hx1, decLife_getD_ne hne]
  let w2 := lives1.length
  have hw2 : w2 = lives1.length := rfl
  let lives2 := (decLife (decLife lives1 u 1) w1 1) ++ [1]
  have huw1 : u ≠ w1 := by omega
  have hstep2 : SproutsStep 1
      { lives := lives1, regions := [[w1, u], w1 :: u :: M.erase u] }
      { lives := lives2, regions := [w1 :: u :: M.erase u, [w2, w1, u]] } :=
    SproutsStep.joinNonSep
      (List.Perm.refl _) (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) huw1
      (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) rfl
      (List.Perm.swap [w2, w1, u] (w1 :: u :: M.erase u) [])
  have hlen2 : lives2.length = lives.length + 2 := by simp [lives2, decLife_length]; omega
  have hlu2 : lives2.getD u 0 = lives.getD u 0 - 3 := by
    have hu2 : u < (decLife (decLife lives1 u 1) w1 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hu2, decLife_getD_ne huw1, decLife_getD_self (by omega), hlu1]
    omega
  have hlw1_2 : lives2.getD w1 0 = 0 := by
    have hw2 : w1 < (decLife (decLife lives1 u 1) w1 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hw2, decLife_getD_self (by rw [decLife_length]; omega),
      decLife_getD_ne huw1.symm, hlw1]
  have hlw2 : lives2.getD w2 0 = 1 := by
    have hl : (decLife (decLife lives1 u 1) w1 1).length = w2 := by simp [w2, decLife_length]
    simp [lives2, ← hl]
  have hpres2 : ∀ x < lives.length, x ≠ u → lives2.getD x 0 = lives.getD x 0 := by
    intro x hx hne
    have hxw1 : x ≠ w1 := by omega
    have hx2 : x < (decLife (decLife lives1 u 1) w1 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hx2, decLife_getD_ne hxw1, decLife_getD_ne hne, hpres1 x hx hne]
  let M2 := w1 :: u :: M.erase u
  have huNotE : u ∉ M.erase u := List.Nodup.not_mem_erase hnd
  have hndM2 : M2.Nodup := by
    simp only [M2, List.nodup_cons]
    refine ⟨?_, huNotE, hnd.erase u⟩
    intro h; simp only [List.mem_cons] at h
    rcases h with h | h
    · omega
    · exact hw1NotM (List.mem_of_mem_erase h)
  have hvalidM2 : ∀ x ∈ M2, x < lives2.length := by
    intro x hx; simp only [M2, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := hvalid x (List.mem_of_mem_erase hx); omega
  have hMsub : ∀ x ∈ M, x ∈ M2 := by
    intro x hx; simp only [M2, List.mem_cons]
    by_cases hxu : x = u
    · exact Or.inr (Or.inl hxu)
    · exact Or.inr (Or.inr ((List.mem_erase_of_ne hxu).mpr hx))
  have hM2sum : regionLives lives2 M2 + 3 = regionLives lives M := by
    have hperm : M.Perm (u :: M.erase u) := List.perm_cons_erase huM
    have hsumPerm : regionLives lives M = regionLives lives (u :: M.erase u) := by
      simp only [regionLives]
      exact Sprouts.UniversalFTOZOM.perm_sum_nat_aux (hperm.map _)
    have heraseEq : regionLives lives2 (M.erase u) = regionLives lives (M.erase u) := by
      simp only [regionLives]
      congr 1
      apply List.map_congr_left
      intro x hx
      have hne : x ≠ u := fun h => huNotE (h ▸ hx)
      exact hpres2 x (hvalid x (List.mem_of_mem_erase hx)) hne
    rw [hsumPerm]
    simp only [M2, regionLives, List.map_cons, List.sum_cons, hlw1_2, hlu2]
    simp only [regionLives] at heraseEq
    omega
  refine ⟨lives2, M2, [w2, w1, u],
    SproutsPlay.cons hstep1 (SproutsPlay.cons hstep2 SproutsPlay.nil),
    hlen2, hndM2, hvalidM2, hlu2, hpres2, hM2sum, hMsub, ?_, ?_, ?_⟩
  · intro x hx; simp only [M2, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inr hlw1_2
    · exact Or.inl huM
    · exact Or.inl (List.mem_of_mem_erase hx)
  · intro x hx hxM hxM2
    simp only [M2, List.mem_cons] at hxM2
    rcases hxM2 with rfl | rfl | hxM2
    · omega
    · exact hxM huM
    · exact hxM (List.mem_of_mem_erase hxM2)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx hxM2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · omega
      · exfalso; exact hxM2 (List.Mem.head _)
      · exfalso; exact hxM2 (List.Mem.tail _ (List.Mem.head _))
    · intro x hx y hy hxM2 hyM2 _ _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      rcases hx with rfl | rfl | rfl
      · rcases hy with rfl | rfl | rfl
        · rfl
        · exfalso; exact hyM2 (List.Mem.head _)
        · exfalso; exact hyM2 (List.Mem.tail _ (List.Mem.head _))
      · exfalso; exact hxM2 (List.Mem.head _)
      · exfalso; exact hxM2 (List.Mem.tail _ (List.Mem.head _))
    · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega

/-- Helper: `regionLives` on `M` when erasing two distinct vertices `u1 ≠ u2`. -/
private theorem regionLives_erase2 {lives M : List Nat} {u1 u2 : Nat}
    (_hnd : M.Nodup) (hu1 : u1 ∈ M) (hu2 : u2 ∈ M) (hne : u1 ≠ u2) :
    regionLives lives M =
      lives.getD u1 0 + lives.getD u2 0 + regionLives lives ((M.erase u1).erase u2) := by
  have hp1 : M.Perm (u1 :: M.erase u1) := List.perm_cons_erase hu1
  have hu2' : u2 ∈ M.erase u1 := (List.mem_erase_of_ne hne.symm).mpr hu2
  have hp2 : (M.erase u1).Perm (u2 :: (M.erase u1).erase u2) := List.perm_cons_erase hu2'
  have hp : M.Perm (u1 :: u2 :: (M.erase u1).erase u2) := hp1.trans (hp2.cons u1)
  have hsum := perm_sum_nat_aux (hp.map (fun x => lives.getD x 0))
  simp only [regionLives, List.map_cons, List.sum_cons] at hsum ⊢
  omega

/-- Helper: `regionLives` on `M` when erasing three pairwise distinct vertices `u1, u2, u3`. -/
private theorem regionLives_erase3 {lives M : List Nat} {u1 u2 u3 : Nat}
    (_hnd : M.Nodup) (hu1 : u1 ∈ M) (hu2 : u2 ∈ M) (hu3 : u3 ∈ M)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) :
    regionLives lives M =
      lives.getD u1 0 + lives.getD u2 0 + lives.getD u3 0 +
      regionLives lives (((M.erase u1).erase u2).erase u3) := by
  have hp1 : M.Perm (u1 :: M.erase u1) := List.perm_cons_erase hu1
  have hu2' : u2 ∈ M.erase u1 := (List.mem_erase_of_ne h12.symm).mpr hu2
  have hp2 : (M.erase u1).Perm (u2 :: (M.erase u1).erase u2) := List.perm_cons_erase hu2'
  have hu3' : u3 ∈ (M.erase u1).erase u2 :=
    (List.mem_erase_of_ne h23.symm).mpr ((List.mem_erase_of_ne h13.symm).mpr hu3)
  have hp3 : ((M.erase u1).erase u2).Perm (u3 :: ((M.erase u1).erase u2).erase u3) :=
    List.perm_cons_erase hu3'
  have hp : M.Perm (u1 :: u2 :: u3 :: ((M.erase u1).erase u2).erase u3) :=
    hp1.trans ((hp2.trans (hp3.cons u2)).cons u1)
  have hsum := perm_sum_nat_aux (hp.map (fun x => lives.getD x 0))
  simp only [regionLives, List.map_cons, List.sum_cons] at hsum ⊢
  omega

/-- Helper: 2-move second half of Reduction 2b on a region `M` containing `u1` (1 life)
and `u2 ≠ u1` (`≥ 2` lives):
- Move 1: `loopMove` on `u2` with `ins = [u1]`, `outs = (M.erase u2).erase u1` (`w3`).
- Move 2: `joinNonSep` `u1` and `w3` inside `[w3, u2, u1]` (`w4`).
Kills `u1` and `w3`, drops `u2` by 2, leaves `M3 = w3 :: u2 :: (M.erase u2).erase u1`
and `Rside = [w4, w3, u2, u1]` (pending on `u2`!). -/
private theorem red2b_second_half {lives M : List Nat} {u1 u2 : Nat}
    (hnd : M.Nodup) (hvalid : ∀ x ∈ M, x < lives.length)
    (hu1M : u1 ∈ M) (hu2M : u2 ∈ M) (hne : u1 ≠ u2)
    (hlu1 : lives.getD u1 0 = 1) (hlu2 : lives.getD u2 0 ≥ 2) :
    ∃ (lives2 M2 Rside : List Nat),
      SproutsPlay 1 2 { lives := lives, regions := [M] } { lives := lives2, regions := [M2, Rside] } ∧
      lives2.length = lives.length + 2 ∧
      M2.Nodup ∧
      (∀ x ∈ M2, x < lives2.length) ∧
      lives2.getD u1 0 = 0 ∧
      lives2.getD u2 0 = lives.getD u2 0 - 2 ∧
      (∀ x < lives.length, x ≠ u1 → x ≠ u2 → lives2.getD x 0 = lives.getD x 0) ∧
      regionLives lives2 M2 + 3 = regionLives lives M ∧
      (∀ x ∈ M, x ∈ M2 ∨ lives2.getD x 0 = 0) ∧
      (∀ x ∈ M2, x ∈ M ∨ lives2.getD x 0 = 0) ∧
      (∀ x < lives.length, x ∉ M → x ∉ M2) ∧
      PendingRegion lives2 M2 Rside := by
  let w3 := lives.length
  have hw3 : w3 = lives.length := rfl
  let lives1 := (decLife lives u2 2) ++ [1]
  have hu1 : u1 < lives.length := hvalid u1 hu1M
  have hu2 : u2 < lives.length := hvalid u2 hu2M
  have hw3NotM : w3 ∉ M := fun h => by have := hvalid w3 h; omega
  let outs := (M.erase u2).erase u1
  have hstep1 : SproutsStep 1 { lives := lives, regions := [M] }
      { lives := lives1, regions := [[w3, u2, u1], w3 :: u2 :: outs] } :=
    SproutsStep.loopMove (List.Perm.refl _) hu2M hu2 hlu2
      (fun x hx => by
        by_cases hx2 : x = u2
        · exact Or.inl hx2
        · by_cases hx1 : x = u1
          · exact Or.inr (Or.inl (by simp [hx1]))
          · exact Or.inr (Or.inr ((List.mem_erase_of_ne hx1).mpr ((List.mem_erase_of_ne hx2).mpr hx))))
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hu1M)
      (fun x hx => List.mem_of_mem_erase (List.mem_of_mem_erase hx))
      rfl (List.Perm.refl _)
  have hlen1 : lives1.length = lives.length + 1 := by simp [lives1, decLife_length]
  have hlw3 : lives1.getD w3 0 = 1 := by
    have hl : (decLife lives u2 2).length = w3 := by simp [w3, decLife_length]
    simp [lives1, ← hl]
  have hlu2_1 : lives1.getD u2 0 = lives.getD u2 0 - 2 := by
    have hlt : u2 < (decLife lives u2 2).length := by rw [decLife_length]; exact hu2
    simp only [lives1]; rw [getD_append_left hlt, decLife_getD_self hu2]
  have hpres1 : ∀ x < lives.length, x ≠ u2 → lives1.getD x 0 = lives.getD x 0 := by
    intro x hx hx2
    have hlt : x < (decLife lives u2 2).length := by rw [decLife_length]; exact hx
    simp only [lives1]; rw [getD_append_left hlt, decLife_getD_ne hx2]
  have hlu1_1 : lives1.getD u1 0 = 1 := by rw [hpres1 u1 hu1 hne, hlu1]
  let w4 := lives1.length
  have hw4 : w4 = lives1.length := rfl
  let lives2 := (decLife (decLife lives1 u1 1) w3 1) ++ [1]
  have hu1w3 : u1 ≠ w3 := by omega
  have hstep2 : SproutsStep 1
      { lives := lives1, regions := [[w3, u2, u1], w3 :: u2 :: outs] }
      { lives := lives2, regions := [w3 :: u2 :: outs, [w4, w3, u2, u1]] } :=
    SproutsStep.joinNonSep
      (List.Perm.refl _)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) hu1w3
      (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) rfl
      (List.Perm.swap [w4, w3, u2, u1] (w3 :: u2 :: outs) [])
  have hlen2 : lives2.length = lives.length + 2 := by simp [lives2, decLife_length]; omega
  have hlu1_2 : lives2.getD u1 0 = 0 := by
    have hlt : u1 < (decLife (decLife lives1 u1 1) w3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_ne hu1w3, decLife_getD_self (by omega), hlu1_1]
  have hlw3_2 : lives2.getD w3 0 = 0 := by
    have hlt : w3 < (decLife (decLife lives1 u1 1) w3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_self (by rw [decLife_length]; omega),
      decLife_getD_ne hu1w3.symm, hlw3]
  have hlw4 : lives2.getD w4 0 = 1 := by
    have hl : (decLife (decLife lives1 u1 1) w3 1).length = w4 := by simp [w4, decLife_length]
    simp [lives2, ← hl]
  have hlu2_2 : lives2.getD u2 0 = lives.getD u2 0 - 2 := by
    have hlt : u2 < (decLife (decLife lives1 u1 1) w3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_ne (by omega), decLife_getD_ne hne.symm, hlu2_1]
  have hpres2 : ∀ x < lives.length, x ≠ u1 → x ≠ u2 → lives2.getD x 0 = lives.getD x 0 := by
    intro x hx hx1 hx2
    have hlt : x < (decLife (decLife lives1 u1 1) w3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_ne (by omega), decLife_getD_ne hx1, hpres1 x hx hx2]
  let M2 := w3 :: u2 :: outs
  have hu2NotE : u2 ∉ M.erase u2 := List.Nodup.not_mem_erase hnd
  have hu2NotOuts : u2 ∉ outs := fun h => hu2NotE (List.mem_of_mem_erase h)
  have hndOuts : outs.Nodup := (hnd.erase u2).erase u1
  have hndM2 : M2.Nodup := by
    simp only [M2, List.nodup_cons]
    refine ⟨?_, hu2NotOuts, hndOuts⟩
    intro h; simp only [List.mem_cons] at h
    rcases h with h | h
    · omega
    · exact hw3NotM (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have hvalidM2 : ∀ x ∈ M2, x < lives2.length := by
    intro x hx; simp only [M2, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := hvalid x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)); omega
  have hM2sum : regionLives lives2 M2 + 3 = regionLives lives M := by
    have h2 : regionLives lives M = lives.getD u2 0 + lives.getD u1 0 + regionLives lives outs :=
      regionLives_erase2 (lives := lives) hnd hu2M hu1M hne.symm
    have houtsEq : regionLives lives2 outs = regionLives lives outs := by
      simp only [regionLives]
      congr 1
      apply List.map_congr_left
      intro x hx
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
      have hx2 : x ≠ u2 := fun h => hu2NotOuts (h ▸ hx)
      have hx1 : x ≠ u1 := fun h => (List.Nodup.not_mem_erase (hnd.erase u2)) (h ▸ hx)
      exact hpres2 x (hvalid x hxM) hx1 hx2
    have hM2eq : regionLives lives2 M2 =
        lives2.getD w3 0 + (lives2.getD u2 0 + regionLives lives2 outs) := by
      simp only [M2, regionLives, List.map_cons, List.sum_cons]
    omega
  refine ⟨lives2, M2, [w4, w3, u2, u1],
    SproutsPlay.cons hstep1 (SproutsPlay.cons hstep2 SproutsPlay.nil),
    hlen2, hndM2, hvalidM2, hlu1_2, hlu2_2, hpres2, hM2sum, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx1 : x = u1
    · subst hx1; exact Or.inr hlu1_2
    · by_cases hx2 : x = u2
      · subst hx2; exact Or.inl (List.Mem.tail _ (List.Mem.head _))
      · exact Or.inl (List.Mem.tail _ (List.Mem.tail _
          ((List.mem_erase_of_ne hx1).mpr ((List.mem_erase_of_ne hx2).mpr hx))))
  · intro x hx; simp only [M2, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inr hlw3_2
    · exact Or.inl hu2M
    · exact Or.inl (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
  · intro x hx hxM hxM2
    simp only [M2, List.mem_cons] at hxM2
    rcases hxM2 with rfl | rfl | hxM2
    · omega
    · exact hxM hu2M
    · exact hxM (List.mem_of_mem_erase (List.mem_of_mem_erase hxM2))
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx hxM2; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      · exfalso; exact hxM2 (List.Mem.head _)
      · exfalso; exact hxM2 (List.Mem.tail _ (List.Mem.head _))
      · omega
    · intro x hx y hy hxM2 hyM2 hgx hgy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl
      · rcases hy with rfl | rfl | rfl | rfl
        · rfl
        · exfalso; exact hyM2 (List.Mem.head _)
        · exfalso; exact hyM2 (List.Mem.tail _ (List.Mem.head _))
        · omega
      · exfalso; exact hxM2 (List.Mem.head _)
      · exfalso; exact hxM2 (List.Mem.tail _ (List.Mem.head _))
      · omega
    · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega

/-- Helper: Reduction 3 `+2`-survivor 4-move gadget when `u1, u2, u3` are three distinct vertices
in `M`, each with `2` lives.
Kills `u1, u2, u3` in 4 moves, leaving `M4 = w2 :: u2 :: (((M.erase u1).erase u2).erase u3)`
(so `regionLives` drops by 6!) and 3 dead side regions! -/
private theorem red3_four_move_gadget {lives M : List Nat} {u1 u2 u3 : Nat}
    (hnd : M.Nodup) (hvalid : ∀ x ∈ M, x < lives.length)
    (hu1M : u1 ∈ M) (hu2M : u2 ∈ M) (hu3M : u3 ∈ M)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hlu1 : lives.getD u1 0 = 2) (hlu2 : lives.getD u2 0 = 2) (hlu3 : lives.getD u3 0 = 2) :
    ∃ (lives4 M4 : List Nat) (sides : List (List Nat)),
      SproutsPlay 1 4 { lives := lives, regions := [M] } { lives := lives4, regions := M4 :: sides } ∧
      lives4.length = lives.length + 4 ∧
      M4.Nodup ∧
      (∀ x ∈ M4, x < lives4.length) ∧
      lives4.getD u1 0 = 0 ∧ lives4.getD u2 0 = 0 ∧ lives4.getD u3 0 = 0 ∧
      (∀ x < lives.length, x ≠ u1 → x ≠ u2 → x ≠ u3 → lives4.getD x 0 = lives.getD x 0) ∧
      regionLives lives4 M4 + 6 = regionLives lives M ∧
      (∀ x ∈ M, x ∈ M4 ∨ lives4.getD x 0 = 0) ∧
      (∀ x ∈ M4, x ∈ M ∨ lives4.getD x 0 = 0) ∧
      (∀ x < lives.length, x ∉ M → x ∉ M4) ∧
      (∀ R ∈ sides, PendingRegion lives4 M4 R) := by
  let rest := ((M.erase u1).erase u2).erase u3
  have hu1 : u1 < lives.length := hvalid u1 hu1M
  have hu2 : u2 < lives.length := hvalid u2 hu2M
  have hu3 : u3 < lives.length := hvalid u3 hu3M
  -- Move 1: loopMove u1 with ins = [u3], outs = u2 :: rest
  let w1 := lives.length
  have hw1 : w1 = lives.length := rfl
  let lives1 := (decLife lives u1 2) ++ [1]
  have hstep1 : SproutsStep 1 { lives := lives, regions := [M] }
      { lives := lives1, regions := [[w1, u1, u3], w1 :: u1 :: u2 :: rest] } :=
    SproutsStep.loopMove (List.Perm.refl _) hu1M hu1 (by dsimp only; omega)
      (fun x hx => by
        by_cases hx1 : x = u1
        · exact Or.inl hx1
        · by_cases hx3 : x = u3
          · exact Or.inr (Or.inl (by simp [hx3]))
          · by_cases hx2 : x = u2
            · exact Or.inr (Or.inr (by simp [hx2]))
            · exact Or.inr (Or.inr (List.Mem.tail _
                ((List.mem_erase_of_ne hx3).mpr ((List.mem_erase_of_ne hx2).mpr
                  ((List.mem_erase_of_ne hx1).mpr hx))))))
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hu3M)
      (fun x hx => by
        cases hx with
        | head => exact hu2M
        | tail _ h => exact List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
      rfl (List.Perm.refl _)
  have hlen1 : lives1.length = lives.length + 1 := by simp [lives1, decLife_length]
  have hlu1_1 : lives1.getD u1 0 = 0 := by
    have hlt : u1 < (decLife lives u1 2).length := by rw [decLife_length]; exact hu1
    simp only [lives1]; rw [getD_append_left hlt, decLife_getD_self hu1, hlu1]
  have hlw1_1 : lives1.getD w1 0 = 1 := by
    have hl : (decLife lives u1 2).length = w1 := by simp [w1, decLife_length]
    simp [lives1, ← hl]
  have hpres1 : ∀ x < lives.length, x ≠ u1 → lives1.getD x 0 = lives.getD x 0 := by
    intro x hx hx1
    have hlt : x < (decLife lives u1 2).length := by rw [decLife_length]; exact hx
    simp only [lives1]; rw [getD_append_left hlt, decLife_getD_ne hx1]
  -- Move 2: loopMove u2 in (w1 :: u1 :: u2 :: rest) with ins = rest, outs = [w1, u1]
  let w2 := lives1.length
  have hw2 : w2 = lives1.length := rfl
  let lives2 := (decLife lives1 u2 2) ++ [1]
  have hstep2 : SproutsStep 1
      { lives := lives1, regions := [[w1, u1, u3], w1 :: u1 :: u2 :: rest] }
      { lives := lives2, regions := [w2 :: u2 :: rest, [w2, u2, w1, u1], [w1, u1, u3]] } :=
    SproutsStep.loopMove (List.Perm.swap (w1 :: u1 :: u2 :: rest) [w1, u1, u3] [])
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (by dsimp only; omega)
      (by dsimp only; rw [hpres1 u2 hu2 h12.symm, hlu2]; omega)
      (fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hx))
      (fun x hx => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hx)))
      (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _))
      rfl (List.Perm.refl _)
  have hlen2 : lives2.length = lives.length + 2 := by simp [lives2, decLife_length]; omega
  have hlu2_2 : lives2.getD u2 0 = 0 := by
    have hlt : u2 < (decLife lives1 u2 2).length := by rw [decLife_length]; omega
    simp only [lives2]; rw [getD_append_left hlt, decLife_getD_self (by omega),
      hpres1 u2 hu2 h12.symm, hlu2]
  have hlw2_2 : lives2.getD w2 0 = 1 := by
    have hl : (decLife lives1 u2 2).length = w2 := by simp [w2, decLife_length]
    simp [lives2, ← hl]
  have hpres2 : ∀ x < lives1.length, x ≠ u2 → lives2.getD x 0 = lives1.getD x 0 := by
    intro x hx hx2
    have hlt : x < (decLife lives1 u2 2).length := by rw [decLife_length]; omega
    simp only [lives2]; rw [getD_append_left hlt, decLife_getD_ne hx2]
  -- Move 3: joinNonSep w1 and w2 in [w2, u2, w1, u1]
  let w3 := lives2.length
  have hw3 : w3 = lives2.length := rfl
  let lives3 := (decLife (decLife lives2 w1 1) w2 1) ++ [1]
  have hw1w2 : w1 ≠ w2 := by omega
  have hstep3 : SproutsStep 1
      { lives := lives2, regions := [w2 :: u2 :: rest, [w2, u2, w1, u1], [w1, u1, u3]] }
      { lives := lives3, regions := [[w3, w2, u2, w1, u1], w2 :: u2 :: rest, [w1, u1, u3]] } :=
    SproutsStep.joinNonSep
      (List.Perm.swap [w2, u2, w1, u1] (w2 :: u2 :: rest) [[w1, u1, u3]])
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) hw1w2
      (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; rw [hpres2 w1 (by omega) (by omega), hlw1_1]; omega)
      (by dsimp only; omega)
      rfl (List.Perm.refl _)
  have hlen3 : lives3.length = lives.length + 3 := by simp [lives3, decLife_length]; omega
  have hlw1_3 : lives3.getD w1 0 = 0 := by
    have hlt : w1 < (decLife (decLife lives2 w1 1) w2 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives3]
    rw [getD_append_left hlt, decLife_getD_ne hw1w2, decLife_getD_self (by omega),
      hpres2 w1 (by omega) (by omega), hlw1_1]
  have hlw2_3 : lives3.getD w2 0 = 0 := by
    have hlt : w2 < (decLife (decLife lives2 w1 1) w2 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives3]
    rw [getD_append_left hlt, decLife_getD_self (by rw [decLife_length]; omega),
      decLife_getD_ne hw1w2.symm, hlw2_2]
  have hlw3_3 : lives3.getD w3 0 = 1 := by
    have hl : (decLife (decLife lives2 w1 1) w2 1).length = w3 := by simp [w3, decLife_length]
    simp [lives3, ← hl]
  have hpres3 : ∀ x < lives2.length, x ≠ w1 → x ≠ w2 → lives3.getD x 0 = lives2.getD x 0 := by
    intro x hx hxw1 hxw2
    have hlt : x < (decLife (decLife lives2 w1 1) w2 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives3]
    rw [getD_append_left hlt, decLife_getD_ne hxw2, decLife_getD_ne hxw1]
  -- Move 4: loopMove u3 in [w1, u1, u3] with ins = [], outs = [w1, u1]
  let w4 := lives3.length
  have hw4 : w4 = lives3.length := rfl
  let lives4 := (decLife lives3 u3 2) ++ [1]
  have hlu3_3 : lives3.getD u3 0 = 2 := by
    rw [hpres3 u3 (by omega) (by omega) (by omega), hpres2 u3 (by omega) h23.symm,
      hpres1 u3 hu3 h13.symm, hlu3]
  have hperm3 : ([([w3, w2, u2, w1, u1] : List Nat), w2 :: u2 :: rest, [w1, u1, u3]]).Perm
      ([w1, u1, u3] :: [w3, w2, u2, w1, u1] :: [w2 :: u2 :: rest]) :=
    (List.Perm.cons _ (List.Perm.swap [w1, u1, u3] (w2 :: u2 :: rest) [])).trans
      (List.Perm.swap [w1, u1, u3] [w3, w2, u2, w1, u1] [w2 :: u2 :: rest])
  have hperm4 : ([(w2 :: u2 :: rest), [w4, u3], [w4, u3, w1, u1], [w3, w2, u2, w1, u1]]).Perm
      ([w4, u3] :: [w4, u3, w1, u1] :: [w3, w2, u2, w1, u1] :: [w2 :: u2 :: rest]) := by
    have h1 := List.perm_middle (l₁ := [[w4, u3], [w4, u3, w1, u1], [w3, w2, u2, w1, u1]])
      (l₂ := []) (a := w2 :: u2 :: rest)
    simpa using h1.symm
  have hstep4 : SproutsStep 1
      { lives := lives3, regions := [[w3, w2, u2, w1, u1], w2 :: u2 :: rest, [w1, u1, u3]] }
      { lives := lives4, regions := [w2 :: u2 :: rest, [w4, u3], [w4, u3, w1, u1], [w3, w2, u2, w1, u1]] } :=
    SproutsStep.loopMove hperm3
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (by dsimp only; omega)
      (by dsimp only; omega)
      (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inl rfl)
      (fun _ h => by cases h)
      (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _))
      rfl hperm4
  have hlen4 : lives4.length = lives.length + 4 := by simp [lives4, decLife_length]; omega
  have hpres4 : ∀ x < lives3.length, x ≠ u3 → lives4.getD x 0 = lives3.getD x 0 := by
    intro x hx hx3
    have hlt : x < (decLife lives3 u3 2).length := by rw [decLife_length]; omega
    simp only [lives4]; rw [getD_append_left hlt, decLife_getD_ne hx3]
  have hlu1_4 : lives4.getD u1 0 = 0 := by
    rw [hpres4 u1 (by omega) h13, hpres3 u1 (by omega) (by omega) (by omega),
      hpres2 u1 (by omega) h12, hlu1_1]
  have hlu2_4 : lives4.getD u2 0 = 0 := by
    rw [hpres4 u2 (by omega) h23, hpres3 u2 (by omega) (by omega) (by omega), hlu2_2]
  have hlu3_4 : lives4.getD u3 0 = 0 := by
    have hlt : u3 < (decLife lives3 u3 2).length := by rw [decLife_length]; omega
    simp only [lives4]; rw [getD_append_left hlt, decLife_getD_self (by omega), hlu3_3]
  have hlw1_4 : lives4.getD w1 0 = 0 := by rw [hpres4 w1 (by omega) (by omega), hlw1_3]
  have hlw2_4 : lives4.getD w2 0 = 0 := by rw [hpres4 w2 (by omega) (by omega), hlw2_3]
  have hlw3_4 : lives4.getD w3 0 = 1 := by rw [hpres4 w3 (by omega) (by omega), hlw3_3]
  have hlw4_4 : lives4.getD w4 0 = 1 := by
    have hl : (decLife lives3 u3 2).length = w4 := by simp [w4, decLife_length]
    simp [lives4, ← hl]
  have hpresAll : ∀ x < lives.length, x ≠ u1 → x ≠ u2 → x ≠ u3 →
      lives4.getD x 0 = lives.getD x 0 := by
    intro x hx hx1 hx2 hx3
    rw [hpres4 x (by omega) hx3, hpres3 x (by omega) (by omega) (by omega),
      hpres2 x (by omega) hx2, hpres1 x hx hx1]
  let M4 := w2 :: u2 :: rest
  have hu2NotRest : u2 ∉ rest := fun h =>
    (List.Nodup.not_mem_erase (hnd.erase u1)) (List.mem_of_mem_erase h)
  have hndM4 : M4.Nodup := by
    simp only [M4, List.nodup_cons]
    refine ⟨?_, hu2NotRest, ((hnd.erase u1).erase u2).erase u3⟩
    intro h; simp only [List.mem_cons] at h
    rcases h with h | h
    · omega
    · have := hvalid w2 (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
      omega
  have hvalidM4 : ∀ x ∈ M4, x < lives4.length := by
    intro x hx; simp only [M4, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := hvalid x (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hx)))
      omega
  have hM4sum : regionLives lives4 M4 + 6 = regionLives lives M := by
    have h3 : regionLives lives M =
        lives.getD u1 0 + lives.getD u2 0 + lives.getD u3 0 + regionLives lives rest :=
      regionLives_erase3 (lives := lives) hnd hu1M hu2M hu3M h12 h13 h23
    have hrestEq : regionLives lives4 rest = regionLives lives rest := by
      simp only [regionLives]
      congr 1
      apply List.map_congr_left
      intro x hx
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
      have hx1 : x ≠ u1 := fun h =>
        (List.Nodup.not_mem_erase hnd) (List.mem_of_mem_erase (List.mem_of_mem_erase (h ▸ hx)))
      have hx2 : x ≠ u2 := fun h => hu2NotRest (h ▸ hx)
      have hx3 : x ≠ u3 := fun h => (List.Nodup.not_mem_erase ((hnd.erase u1).erase u2)) (h ▸ hx)
      exact hpresAll x (hvalid x hxM) hx1 hx2 hx3
    have hM4eq : regionLives lives4 M4 =
        lives4.getD w2 0 + (lives4.getD u2 0 + regionLives lives4 rest) := by
      simp only [M4, regionLives, List.map_cons, List.sum_cons]
    omega
  refine ⟨lives4, M4, [[w4, u3], [w4, u3, w1, u1], [w3, w2, u2, w1, u1]],
    SproutsPlay.cons hstep1 (SproutsPlay.cons hstep2
      (SproutsPlay.cons hstep3 (SproutsPlay.cons hstep4 SproutsPlay.nil))),
    hlen4, hndM4, hvalidM4, hlu1_4, hlu2_4, hlu3_4, hpresAll, hM4sum, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx1 : x = u1
    · subst hx1; exact Or.inr hlu1_4
    · by_cases hx2 : x = u2
      · subst hx2; exact Or.inr hlu2_4
      · by_cases hx3 : x = u3
        · subst hx3; exact Or.inr hlu3_4
        · exact Or.inl (List.Mem.tail _ (List.Mem.tail _
            ((List.mem_erase_of_ne hx3).mpr ((List.mem_erase_of_ne hx2).mpr
              ((List.mem_erase_of_ne hx1).mpr hx)))))
  · intro x hx; simp only [M4, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inr hlw2_4
    · exact Or.inl hu2M
    · exact Or.inl (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hx)))
  · intro x hx hxM hxM4
    simp only [M4, List.mem_cons] at hxM4
    rcases hxM4 with rfl | rfl | hxM4
    · omega
    · exact hxM hu2M
    · exact hxM (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hxM4)))
  · intro R hR
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx _; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      · intro x hx y hy _ _ hgx hgy
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
      · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> omega
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx _; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      · intro x hx y hy _ _ hgx hgy
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> omega
      · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx _; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro x hx y hy _ _ hgx hgy
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Helper: Reduction 3 `+1`-survivor 3-move gadget when `u1, u2, u3` are three distinct vertices
in `M`, each with `2` lives (and `M` has total lives `≥ 6`):
- Move 1: `loopMove` `u1` enclosing `[u2]`, outside `u3 :: rest` (`w1`, `u1: 0, w1: 1`).
- Move 2: `joinNonSep` `w1` and `u3` outside (`w2`, `w1: 0, u3: 1, w2: 1`).
- Move 3: `loopMove` `u2` inside `[w1, u1, u2]` (`w3`, `u2: 0, w3: 1`, both inside regions dead!).
Leaves active region `M3 = w2 :: w1 :: u1 :: u3 :: rest` with `regionLives` dropped by 4 (`≥ 2`),
then `master_face_finish` finishes in `L - 5` moves for `3 + (L - 5) = L - 2` total moves! -/
private theorem red3_plus1_finish {lives M : List Nat} {u1 u2 u3 : Nat}
    (hnd : M.Nodup) (hvalid : ∀ x ∈ M, x < lives.length)
    (hu1M : u1 ∈ M) (hu2M : u2 ∈ M) (hu3M : u3 ∈ M)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hlu1 : lives.getD u1 0 = 2) (hlu2 : lives.getD u2 0 = 2) (hlu3 : lives.getD u3 0 = 2) :
    ActiveFinish lives M (regionLives lives M - 2) := by
  let rest := ((M.erase u1).erase u2).erase u3
  have hu1 : u1 < lives.length := hvalid u1 hu1M
  have hu2 : u2 < lives.length := hvalid u2 hu2M
  have hu3 : u3 < lives.length := hvalid u3 hu3M
  let w1 := lives.length
  have hw1 : w1 = lives.length := rfl
  let lives1 := (decLife lives u1 2) ++ [1]
  have hstep1 : SproutsStep 1 { lives := lives, regions := [M] }
      { lives := lives1, regions := [[w1, u1, u2], w1 :: u1 :: u3 :: rest] } :=
    SproutsStep.loopMove (List.Perm.refl _) hu1M hu1 (by dsimp only; omega)
      (fun x hx => by
        by_cases hx1 : x = u1
        · exact Or.inl hx1
        · by_cases hx2 : x = u2
          · exact Or.inr (Or.inl (by simp [hx2]))
          · by_cases hx3 : x = u3
            · exact Or.inr (Or.inr (by simp [hx3]))
            · exact Or.inr (Or.inr (List.Mem.tail _
                ((List.mem_erase_of_ne hx3).mpr ((List.mem_erase_of_ne hx2).mpr
                  ((List.mem_erase_of_ne hx1).mpr hx))))))
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hu2M)
      (fun x hx => by
        cases hx with
        | head => exact hu3M
        | tail _ h => exact List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
      rfl (List.Perm.refl _)
  have hlen1 : lives1.length = lives.length + 1 := by simp [lives1, decLife_length]
  have hlu1_1 : lives1.getD u1 0 = 0 := by
    have hlt : u1 < (decLife lives u1 2).length := by rw [decLife_length]; exact hu1
    simp only [lives1]; rw [getD_append_left hlt, decLife_getD_self hu1, hlu1]
  have hlw1_1 : lives1.getD w1 0 = 1 := by
    have hl : (decLife lives u1 2).length = w1 := by simp [w1, decLife_length]
    simp [lives1, ← hl]
  have hpres1 : ∀ x < lives.length, x ≠ u1 → lives1.getD x 0 = lives.getD x 0 := by
    intro x hx hx1
    have hlt : x < (decLife lives u1 2).length := by rw [decLife_length]; exact hx
    simp only [lives1]; rw [getD_append_left hlt, decLife_getD_ne hx1]
  -- Move 2: joinNonSep w1 and u3 in (w1 :: u1 :: u3 :: rest)
  let w2 := lives1.length
  have hw2 : w2 = lives1.length := rfl
  let lives2 := (decLife (decLife lives1 w1 1) u3 1) ++ [1]
  have hw1u3 : w1 ≠ u3 := by omega
  have hstep2 : SproutsStep 1
      { lives := lives1, regions := [[w1, u1, u2], w1 :: u1 :: u3 :: rest] }
      { lives := lives2, regions := [w2 :: w1 :: u1 :: u3 :: rest, [w1, u1, u2]] } :=
    SproutsStep.joinNonSep
      (List.Perm.swap (w1 :: u1 :: u3 :: rest) [w1, u1, u2] [])
      (List.Mem.head _) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) hw1u3
      (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; rw [hpres1 u3 hu3 h13.symm, hlu3]; omega)
      rfl (List.Perm.refl _)
  have hlen2 : lives2.length = lives.length + 2 := by simp [lives2, decLife_length]; omega
  have hlw1_2 : lives2.getD w1 0 = 0 := by
    have hlt : w1 < (decLife (decLife lives1 w1 1) u3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_ne hw1u3, decLife_getD_self (by omega), hlw1_1]
  have hlu3_2 : lives2.getD u3 0 = 1 := by
    have hlt : u3 < (decLife (decLife lives1 w1 1) u3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_self (by rw [decLife_length]; omega),
      decLife_getD_ne hw1u3.symm, hpres1 u3 hu3 h13.symm, hlu3]
  have hlw2_2 : lives2.getD w2 0 = 1 := by
    have hl : (decLife (decLife lives1 w1 1) u3 1).length = w2 := by simp [w2, decLife_length]
    simp [lives2, ← hl]
  have hpres2 : ∀ x < lives1.length, x ≠ w1 → x ≠ u3 → lives2.getD x 0 = lives1.getD x 0 := by
    intro x hx hxw1 hxu3
    have hlt : x < (decLife (decLife lives1 w1 1) u3 1).length := by
      rw [decLife_length, decLife_length]; omega
    simp only [lives2]
    rw [getD_append_left hlt, decLife_getD_ne hxu3, decLife_getD_ne hxw1]
  -- Move 3: loopMove u2 in [w1, u1, u2] with ins = [], outs = [w1, u1]
  let w3 := lives2.length
  have hw3 : w3 = lives2.length := rfl
  let lives3 := (decLife lives2 u2 2) ++ [1]
  have hlu2_2 : lives2.getD u2 0 = 2 := by
    rw [hpres2 u2 (by omega) (by omega) h23, hpres1 u2 hu2 h12.symm, hlu2]
  have hperm3 : ([w2 :: w1 :: u1 :: u3 :: rest, [w3, u2], [w3, u2, w1, u1]]).Perm
      ([w3, u2] :: [w3, u2, w1, u1] :: [w2 :: w1 :: u1 :: u3 :: rest]) := by
    have h1 := List.perm_middle (l₁ := [[w3, u2], [w3, u2, w1, u1]]) (l₂ := [])
      (a := w2 :: w1 :: u1 :: u3 :: rest)
    simpa using h1.symm
  have hstep3 : SproutsStep 1
      { lives := lives2, regions := [w2 :: w1 :: u1 :: u3 :: rest, [w1, u1, u2]] }
      { lives := lives3, regions := [w2 :: w1 :: u1 :: u3 :: rest, [w3, u2], [w3, u2, w1, u1]] } :=
    SproutsStep.loopMove
      (List.Perm.swap [w1, u1, u2] (w2 :: w1 :: u1 :: u3 :: rest) [])
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (by dsimp only; omega)
      (by dsimp only; omega)
      (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inl rfl)
      (fun _ h => by cases h)
      (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _))
      rfl hperm3
  have hlen3 : lives3.length = lives.length + 3 := by simp [lives3, decLife_length]; omega
  have hpres3 : ∀ x < lives2.length, x ≠ u2 → lives3.getD x 0 = lives2.getD x 0 := by
    intro x hx hx2
    have hlt : x < (decLife lives2 u2 2).length := by rw [decLife_length]; omega
    simp only [lives3]; rw [getD_append_left hlt, decLife_getD_ne hx2]
  have hlu1_3 : lives3.getD u1 0 = 0 := by
    rw [hpres3 u1 (by omega) h12, hpres2 u1 (by omega) (by omega) h13, hlu1_1]
  have hlu2_3 : lives3.getD u2 0 = 0 := by
    have hlt : u2 < (decLife lives2 u2 2).length := by rw [decLife_length]; omega
    simp only [lives3]; rw [getD_append_left hlt, decLife_getD_self (by omega), hlu2_2]
  have hlu3_3 : lives3.getD u3 0 = 1 := by rw [hpres3 u3 (by omega) h23.symm, hlu3_2]
  have hlw1_3 : lives3.getD w1 0 = 0 := by rw [hpres3 w1 (by omega) (by omega), hlw1_2]
  have hlw2_3 : lives3.getD w2 0 = 1 := by rw [hpres3 w2 (by omega) (by omega), hlw2_2]
  have hlw3_3 : lives3.getD w3 0 = 1 := by
    have hl : (decLife lives2 u2 2).length = w3 := by simp [w3, decLife_length]
    simp [lives3, ← hl]
  have hpresAll : ∀ x < lives.length, x ≠ u1 → x ≠ u2 → x ≠ u3 →
      lives3.getD x 0 = lives.getD x 0 := by
    intro x hx hx1 hx2 hx3
    rw [hpres3 x (by omega) hx2, hpres2 x (by omega) (by omega) hx3, hpres1 x hx hx1]
  let M3 := w2 :: w1 :: u1 :: u3 :: rest
  have hu1NotRest : u1 ∉ rest := fun h =>
    (List.Nodup.not_mem_erase hnd) (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have hu3NotRest : u3 ∉ rest := List.Nodup.not_mem_erase ((hnd.erase u1).erase u2)
  have hndM3 : M3.Nodup := by
    simp only [M3, List.nodup_cons]
    refine ⟨?_, ?_, ?_, hu3NotRest, ((hnd.erase u1).erase u2).erase u3⟩
    · intro h; simp only [List.mem_cons] at h
      rcases h with h | h | h | h
      · omega
      · omega
      · omega
      · have := hvalid w2 (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
        omega
    · intro h; simp only [List.mem_cons] at h
      rcases h with h | h | h
      · omega
      · omega
      · have := hvalid w1 (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
        omega
    · intro h; simp only [List.mem_cons] at h
      rcases h with h | h
      · exact h13 h
      · exact hu1NotRest h
  have hvalidM3 : ∀ x ∈ M3, x < lives3.length := by
    intro x hx; simp only [M3, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · omega
    · omega
    · omega
    · omega
    · have := hvalid x (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hx)))
      omega
  have hM3sum : regionLives lives3 M3 + 4 = regionLives lives M := by
    have h3 : regionLives lives M =
        lives.getD u1 0 + lives.getD u2 0 + lives.getD u3 0 + regionLives lives rest :=
      regionLives_erase3 (lives := lives) hnd hu1M hu2M hu3M h12 h13 h23
    have hrestEq : regionLives lives3 rest = regionLives lives rest := by
      simp only [regionLives]
      congr 1
      apply List.map_congr_left
      intro x hx
      have hxM := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
      have hx1 : x ≠ u1 := fun h => hu1NotRest (h ▸ hx)
      have hx2 : x ≠ u2 := fun h =>
        (List.Nodup.not_mem_erase (hnd.erase u1)) (List.mem_of_mem_erase (h ▸ hx))
      have hx3 : x ≠ u3 := fun h => hu3NotRest (h ▸ hx)
      exact hpresAll x (hvalid x hxM) hx1 hx2 hx3
    have hM3eq : regionLives lives3 M3 =
        lives3.getD w2 0 + (lives3.getD w1 0 + (lives3.getD u1 0 + (lives3.getD u3 0 + regionLives lives3 rest))) := by
      simp only [M3, regionLives, List.map_cons, List.sum_cons]
    omega
  have hM3ge2 : regionLives lives3 M3 ≥ 2 := by
    simp only [M3, regionLives, List.map_cons, List.sum_cons, hlw2_3, hlw1_3, hlu1_3, hlu3_3]
    omega
  have hfin := master_face_finish hndM3 hvalidM3 hM3ge2
  have hm : 3 + (regionLives lives3 M3 - 1) = regionLives lives M - 2 := by omega
  rw [← hm]
  exact activeFinish_of_reduction
    (SproutsPlay.cons hstep1 (SproutsPlay.cons hstep2 (SproutsPlay.cons hstep3 SproutsPlay.nil)))
    (by omega) hvalid
    (fun x hx => by
      by_cases hx1 : x = u1
      · subst hx1; exact Or.inr hlu1_3
      · by_cases hx2 : x = u2
        · subst hx2; exact Or.inr hlu2_3
        · by_cases hx3 : x = u3
          · subst hx3; exact Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          · exact Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              ((List.mem_erase_of_ne hx3).mpr ((List.mem_erase_of_ne hx2).mpr
                ((List.mem_erase_of_ne hx1).mpr hx))))))))
    (fun x hx hxM => ⟨by
      simp only [List.mem_cons]
      intro h; rcases h with rfl | rfl | rfl | rfl | h
      · omega
      · omega
      · exact hxM hu1M
      · exact hxM hu3M
      · exact hxM (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h))),
      hpresAll x hx (fun h => hxM (h ▸ hu1M)) (fun h => hxM (h ▸ hu2M)) (fun h => hxM (h ▸ hu3M))⟩)
    (fun R hR => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx _; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · intro x hx y hy _ _ hgx hgy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
        · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl <;> omega
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx _; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> omega
        · intro x hx y hy _ _ hgx hgy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> omega
        · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> omega)
    hfin

/-- **Strong Inductive Spectrum Completeness for `(k₁, …, kₙ; 1)`-Sprouts:**
For any `M` (`M.Nodup`, valid vertex IDs, every live vertex has `≥ 2` lives, `L = regionLives lives M ≥ 2`),
every integer `m ∈ [⌊(2L + 1)/3⌋, L - 1]` is achieved by `ActiveFinish lives M m`. -/
theorem sprouts1_activeFinish_complete :
    ∀ (N : Nat) (lives M : List Nat) (m : Nat),
      M.Nodup →
      (∀ x ∈ M, x < lives.length) →
      (∀ x ∈ M, lives.getD x 0 = 0 ∨ lives.getD x 0 ≥ 2) →
      regionLives lives M ≤ N →
      regionLives lives M ≥ 2 →
      (2 * regionLives lives M + 1) / 3 ≤ m →
      m ≤ regionLives lives M - 1 →
      ActiveFinish lives M m := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ hle hge _ _; omega
  | succ N ih =>
    intro lives M m hnd hvalid hge2 hsumLe hL2 hmLo hmHi
    -- If m = L - 1, finish directly via master_face_finish
    by_cases hmax : m = regionLives lives M - 1
    · subst hmax
      exact master_face_finish hnd hvalid hL2
    have hmLt : m < regionLives lives M - 1 := by omega
    -- Reduction 1: ∃ u ∈ M with lives[u] ≥ 5
    by_cases h5 : ∃ u ∈ M, lives.getD u 0 ≥ 5
    · obtain ⟨u, huM, hlu5⟩ := h5
      obtain ⟨lives2, M2, Rside, hpre, hlen2, hnd2, hvalid2, hlu2, hpres2, hsum2,
        hMsub, hM2in, hnotM2, hpend⟩ := pocket_gadget hnd hvalid huM (by omega)
      have hge2' : ∀ x ∈ M2, lives2.getD x 0 = 0 ∨ lives2.getD x 0 ≥ 2 := by
        intro x hx
        rcases hM2in x hx with hxM | hx0
        · by_cases hxu : x = u
          · subst hxu; exact Or.inr (by omega)
          · rw [hpres2 x (hvalid x hxM) hxu]; exact hge2 x hxM
        · exact Or.inl hx0
      have hfin := ih lives2 M2 (m - 2) hnd2 hvalid2 hge2'
        (by omega) (by omega) (by omega) (by omega)
      have hm2 : 2 + (m - 2) = m := by omega
      rw [← hm2]
      exact activeFinish_of_reduction hpre (by omega) hvalid
        (fun x hx => Or.inl (hMsub x hx))
        (fun x hx hxM => ⟨hnotM2 x hx hxM, hpres2 x hx (fun h => hxM (h ▸ huM))⟩)
        (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend)
        hfin
    -- Reduction 2a: ∃ u ∈ M with lives[u] = 3
    by_cases h3 : ∃ u ∈ M, lives.getD u 0 = 3
    · obtain ⟨u, huM, hlu3⟩ := h3
      have hLge5 : regionLives lives M ≥ 5 := by
        -- Since m < L - 1 and (2L+1)/3 ≤ m, L ≥ 5 (for L = 2,3,4 we have (2L+1)/3 = L - 1)
        omega
      obtain ⟨lives2, M2, Rside, hpre, hlen2, hnd2, hvalid2, hlu2, hpres2, hsum2,
        hMsub, hM2in, hnotM2, hpend⟩ := pocket_gadget hnd hvalid huM (by omega)
      have hge2' : ∀ x ∈ M2, lives2.getD x 0 = 0 ∨ lives2.getD x 0 ≥ 2 := by
        intro x hx
        rcases hM2in x hx with hxM | hx0
        · by_cases hxu : x = u
          · subst hxu; exact Or.inl (by omega)
          · rw [hpres2 x (hvalid x hxM) hxu]; exact hge2 x hxM
        · exact Or.inl hx0
      have hfin := ih lives2 M2 (m - 2) hnd2 hvalid2 hge2'
        (by omega) (by omega) (by omega) (by omega)
      have hm2 : 2 + (m - 2) = m := by omega
      rw [← hm2]
      exact activeFinish_of_reduction hpre (by omega) hvalid
        (fun x hx => Or.inl (hMsub x hx))
        (fun x hx hxM => ⟨hnotM2 x hx hxM, hpres2 x hx (fun h => hxM (h ▸ huM))⟩)
        (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend)
        hfin
    -- Reduction 2b: ∃ u1 ∈ M with lives[u1] = 4
    by_cases h4 : ∃ u1 ∈ M, lives.getD u1 0 = 4
    · obtain ⟨u1, hu1M, hlu1⟩ := h4
      have hLge6 : regionLives lives M ≥ 6 := by
        have hp : M.Perm (u1 :: M.erase u1) := List.perm_cons_erase hu1M
        have hs : regionLives lives M = lives.getD u1 0 + regionLives lives (M.erase u1) := by
          have := perm_sum_nat_aux (hp.map (fun x => lives.getD x 0))
          simpa [regionLives] using this
        have hrem : regionLives lives (M.erase u1) ≥ 1 := by omega
        obtain ⟨v, hvE, hlv⟩ := exists_live_in_region hrem
        have hvM := List.mem_of_mem_erase hvE
        have hlv2 : lives.getD v 0 ≥ 2 := by rcases hge2 v hvM with h0 | h2 <;> omega
        have hle : ∀ L0 : List Nat, v ∈ L0 → lives.getD v 0 ≤ regionLives lives L0 := by
          intro L0 hL0
          induction L0 with
          | nil => cases hL0
          | cons y ys ihy =>
            simp only [regionLives, List.map_cons, List.sum_cons]
            cases hL0 with
            | head => omega
            | tail _ h => have := ihy h; simp only [regionLives] at this; omega
        have := hle (M.erase u1) hvE
        omega
      -- First apply pocket_gadget on u1 (2 moves, u1 drops from 4 to 1)
      obtain ⟨lives2, M2, Rside1, hpre1, hlen2, hnd2, hvalid2, hlu1_2, hpres2, hsum2,
        hMsub1, hM2in1, hnotM2, hpend1⟩ := pocket_gadget hnd hvalid hu1M (by omega)
      by_cases hmMinus2 : m = regionLives lives M - 2
      · -- +1 survivor variant: finish M2 via master_face_finish!
        have hfin := master_face_finish hnd2 hvalid2 (by omega)
        have hmEq : 2 + (regionLives lives2 M2 - 1) = m := by omega
        rw [← hmEq]
        exact activeFinish_of_reduction hpre1 (by omega) hvalid
          (fun x hx => Or.inl (hMsub1 x hx))
          (fun x hx hxM => ⟨hnotM2 x hx hxM, hpres2 x hx (fun h => hxM (h ▸ hu1M))⟩)
          (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend1)
          hfin
      · -- +2 survivor variant (m ≤ L - 3): find another live vertex u2 ∈ M with u2 ≠ u1
        have hex2 : ∃ u2 ∈ M, u2 ≠ u1 ∧ lives.getD u2 0 ≥ 2 := by
          have herasePos : regionLives lives (M.erase u1) ≥ 1 := by
            have hp : M.Perm (u1 :: M.erase u1) := List.perm_cons_erase hu1M
            have hs : regionLives lives M = lives.getD u1 0 + regionLives lives (M.erase u1) := by
              have := perm_sum_nat_aux (hp.map (fun x => lives.getD x 0))
              simpa [regionLives] using this
            omega
          obtain ⟨u2, hu2E, hlu2⟩ := exists_live_in_region herasePos
          have hu2M := List.mem_of_mem_erase hu2E
          have hne : u2 ≠ u1 := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hu2E)
          rcases hge2 u2 hu2M with h0 | h2
          · omega
          · exact ⟨u2, hu2M, hne, h2⟩
        obtain ⟨u2, hu2M, hne, hlu2⟩ := hex2
        have hlu2_2 : lives2.getD u2 0 = lives.getD u2 0 := hpres2 u2 (hvalid u2 hu2M) hne
        obtain ⟨lives4, M4, Rside2, hpre2, hlen4, hnd4, hvalid4, hlu1_4, hlu2_4, hpres4, hsum4,
          hMsub2, hM4in2, hnotM4, hpend2⟩ :=
          red2b_second_half hnd2 hvalid2 (hMsub1 u1 hu1M) (hMsub1 u2 hu2M) hne.symm
            (by omega) (by omega)
        by_cases hM4zero : regionLives lives4 M4 = 0
        · have hm4 : m = 4 := by omega
          subst hm4
          have hM4all0 : ∀ x ∈ M4, lives4.getD x 0 = 0 := by
            intro x hx
            have hle : ∀ L0 : List Nat, x ∈ L0 → lives4.getD x 0 ≤ regionLives lives4 L0 := by
              intro L0 hL0
              induction L0 with
              | nil => cases hL0
              | cons y ys ihy =>
                simp only [regionLives, List.map_cons, List.sum_cons]
                cases hL0 with
                | head => omega
                | tail _ h => have := ihy h; simp only [regionLives] at this; omega
            have := hle M4 hx; omega
          have h0fin : ActiveFinish lives4 M4 0 := by
            refine ⟨{ lives := lives4, regions := [M4] }, SproutsPlay.nil, ?_, hM4all0,
              fun _ _ _ => rfl, Nat.le_refl _⟩
            intro R hR; simp only [List.mem_singleton] at hR; subst hR
            exact ⟨fun x hx => by have := hM4all0 x hx; omega,
              fun x hx _ _ hgx _ => by have := hM4all0 x hx; omega⟩
          have hfin2 : ActiveFinish lives2 M2 2 :=
            activeFinish_of_reduction hpre2 (by omega) hvalid2 hMsub2
              (fun x hx hxM2 => ⟨hnotM4 x hx hxM2,
                hpres4 x hx (fun h => hxM2 (h ▸ hMsub1 u1 hu1M)) (fun h => hxM2 (h ▸ hMsub1 u2 hu2M))⟩)
              (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend2)
              h0fin
          exact activeFinish_of_reduction hpre1 (by omega) hvalid
            (fun x hx => Or.inl (hMsub1 x hx))
            (fun x hx hxM => ⟨hnotM2 x hx hxM, hpres2 x hx (fun h => hxM (h ▸ hu1M))⟩)
            (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend1)
            hfin2
        · -- regionLives lives4 M4 ≥ 2 (every live vertex in M4 has ≥ 2 lives!)
          have hge2' : ∀ x ∈ M4, lives4.getD x 0 = 0 ∨ lives4.getD x 0 ≥ 2 := by
            intro x hx
            rcases hM4in2 x hx with hxM2 | hx0
            · rcases hM2in1 x hxM2 with hxM | hx0'
              · by_cases hx1 : x = u1
                · rw [hx1]; exact Or.inl hlu1_4
                · by_cases hx2 : x = u2
                  · rw [hx2]
                    have hu2lt5 : ¬ (lives.getD u2 0 ≥ 5) := fun h => h5 ⟨u2, hu2M, h⟩
                    have hu2ne3 : lives.getD u2 0 ≠ 3 := fun h => h3 ⟨u2, hu2M, h⟩
                    omega
                  · rw [hpres4 x (hvalid2 x hxM2) hx1 hx2, hpres2 x (hvalid x hxM) hx1]
                    exact hge2 x hxM
              · by_cases hx1 : x = u1
                · rw [hx1]; exact Or.inl hlu1_4
                · by_cases hx2 : x = u2
                  · rw [hx2] at hx0' ⊢; omega
                  · rw [hpres4 x (hvalid2 x hxM2) hx1 hx2]; exact Or.inl hx0'
            · exact Or.inl hx0
          have hM4ge2 : regionLives lives4 M4 ≥ 2 := by
            obtain ⟨v, hvM4, hlv⟩ := exists_live_in_region (by omega : regionLives lives4 M4 ≥ 1)
            rcases hge2' v hvM4 with h0 | h2
            · omega
            · have hle : ∀ L0 : List Nat, v ∈ L0 → lives4.getD v 0 ≤ regionLives lives4 L0 := by
                intro L0 hL0
                induction L0 with
                | nil => cases hL0
                | cons y ys ihy =>
                  simp only [regionLives, List.map_cons, List.sum_cons]
                  cases hL0 with
                  | head => omega
                  | tail _ h => have := ihy h; simp only [regionLives] at this; omega
              have := hle M4 hvM4; omega
          have hfin4 := ih lives4 M4 (m - 4) hnd4 hvalid4 hge2'
            (by omega) hM4ge2 (by omega) (by omega)
          have hfin2 : ActiveFinish lives2 M2 (2 + (m - 4)) :=
            activeFinish_of_reduction hpre2 (by omega) hvalid2 hMsub2
              (fun x hx hxM2 => ⟨hnotM4 x hx hxM2,
                hpres4 x hx (fun h => hxM2 (h ▸ hMsub1 u1 hu1M)) (fun h => hxM2 (h ▸ hMsub1 u2 hu2M))⟩)
              (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend2)
              hfin4
          have hmEq : 2 + (2 + (m - 4)) = m := by omega
          rw [← hmEq]
          exact activeFinish_of_reduction hpre1 (by omega) hvalid
            (fun x hx => Or.inl (hMsub1 x hx))
            (fun x hx hxM => ⟨hnotM2 x hx hxM, hpres2 x hx (fun h => hxM (h ▸ hu1M))⟩)
            (fun R hR => by simp only [List.mem_singleton] at hR; subst hR; exact hpend1)
            hfin2
    -- Reduction 3 & Base Case [2, 2, 2]: all live vertices in M have exactly 2 lives!
    · have hall2 : ∀ x ∈ liveVerts lives M, lives.getD x 0 = 2 := by
        intro x hx
        have ⟨hxM, hx1⟩ := liveVerts_mem.mp hx
        have hxlt5 : ¬ (lives.getD x 0 ≥ 5) := fun h => h5 ⟨x, hxM, h⟩
        have hxne3 : lives.getD x 0 ≠ 3 := fun h => h3 ⟨x, hxM, h⟩
        have hxne4 : lives.getD x 0 ≠ 4 := fun h => h4 ⟨x, hxM, h⟩
        rcases hge2 x hxM with h0 | h2
        · omega
        · omega
      have hL2len : regionLives lives M = 2 * (liveVerts lives M).length := by
        rw [regionLives_eq_liveVerts]
        have haux : ∀ L0 : List Nat, (∀ x ∈ L0, lives.getD x 0 = 2) → regionLives lives L0 = 2 * L0.length := by
          intro L0 hL0
          induction L0 with
          | nil => simp [regionLives]
          | cons y ys ihy =>
            simp only [regionLives, List.map_cons, List.sum_cons, List.length_cons,
              hL0 y (List.Mem.head _)]
            have := ihy (fun z hz => hL0 z (List.Mem.tail _ hz))
            simp only [regionLives] at this
            omega
        exact haux (liveVerts lives M) hall2
      -- Since m < L - 1 and (2L+1)/3 ≤ m and L = 2 * len, we MUST have len ≥ 3 (L ≥ 6)!
      have hlenGe3 : (liveVerts lives M).length ≥ 3 := by omega
      -- Extract 3 distinct live vertices u1, u2, u3 from liveVerts lives M
      have hndLive : (liveVerts lives M).Nodup := liveVerts_nodup hnd
      cases hlv : liveVerts lives M with
      | nil => simp [hlv] at hlenGe3
      | cons u1 rest1 =>
        cases rest1 with
        | nil => simp [hlv] at hlenGe3
        | cons u2 rest2 =>
          cases rest2 with
          | nil => simp [hlv] at hlenGe3
          | cons u3 rest3 =>
            rw [hlv] at hndLive hall2
            have hnd1 := List.nodup_cons.mp hndLive
            have hnd2 := List.nodup_cons.mp hnd1.2
            have h12 : u1 ≠ u2 := fun h => hnd1.1 (h ▸ List.Mem.head _)
            have h13 : u1 ≠ u3 := fun h => hnd1.1 (h ▸ List.Mem.tail _ (List.Mem.head _))
            have h23 : u2 ≠ u3 := fun h => hnd2.1 (h ▸ List.Mem.head _)
            have hu1M : u1 ∈ M := (liveVerts_mem.mp (by rw [hlv]; exact List.Mem.head _)).1
            have hu2M : u2 ∈ M := (liveVerts_mem.mp (by rw [hlv]; exact List.Mem.tail _ (List.Mem.head _))).1
            have hu3M : u3 ∈ M := (liveVerts_mem.mp (by rw [hlv]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).1
            have hlu1 : lives.getD u1 0 = 2 := hall2 u1 (List.Mem.head _)
            have hlu2 : lives.getD u2 0 = 2 := hall2 u2 (List.Mem.tail _ (List.Mem.head _))
            have hlu3 : lives.getD u3 0 = 2 := hall2 u3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
            by_cases hmMinus2 : m = regionLives lives M - 2
            · subst hmMinus2
              exact red3_plus1_finish hnd hvalid hu1M hu2M hu3M h12 h13 h23 hlu1 hlu2 hlu3
            · -- m ≤ L - 3 (or L = 6, m = 4): apply red3_four_move_gadget!
              obtain ⟨lives4, M4, sides, hpre4, hlen4, hnd4, hvalid4, hlu1_4, hlu2_4, hlu3_4,
                hpres4, hsum4, hMsub4, hM4in4, hnotM4, hpend4⟩ :=
                red3_four_move_gadget hnd hvalid hu1M hu2M hu3M h12 h13 h23 hlu1 hlu2 hlu3
              by_cases hM4zero : regionLives lives4 M4 = 0
              · have hm4 : m = 4 := by omega
                subst hm4
                have hM4all0 : ∀ x ∈ M4, lives4.getD x 0 = 0 := by
                  intro x hx
                  have hle : ∀ L0 : List Nat, x ∈ L0 → lives4.getD x 0 ≤ regionLives lives4 L0 := by
                    intro L0 hL0
                    induction L0 with
                    | nil => cases hL0
                    | cons y ys ihy =>
                      simp only [regionLives, List.map_cons, List.sum_cons]
                      cases hL0 with | head => omega | tail _ h => have := ihy h; omega
                  have := hle M4 hx; omega
                have h0fin : ActiveFinish lives4 M4 0 := by
                  refine ⟨{ lives := lives4, regions := [M4] }, SproutsPlay.nil, ?_, hM4all0,
                    fun _ _ _ => rfl, Nat.le_refl _⟩
                  intro R hR; simp only [List.mem_singleton] at hR; subst hR
                  exact ⟨fun x hx => by have := hM4all0 x hx; omega,
                    fun x hx _ _ hgx _ => by have := hM4all0 x hx; omega⟩
                exact activeFinish_of_reduction hpre4 (by omega) hvalid hMsub4
                  (fun x hx hxM => ⟨hnotM4 x hx hxM,
                    hpres4 x hx (fun h => hxM (h ▸ hu1M)) (fun h => hxM (h ▸ hu2M))
                      (fun h => hxM (h ▸ hu3M))⟩)
                  hpend4 h0fin
              · -- L ≥ 8, m ≤ L - 3: apply IH to M4 (L - 6 ≥ 2 lives, m - 4 moves)
                have hge2' : ∀ x ∈ M4, lives4.getD x 0 = 0 ∨ lives4.getD x 0 ≥ 2 := by
                  intro x hx
                  rcases hM4in4 x hx with hxM | hx0
                  · by_cases hx1 : x = u1
                    · subst hx1; exact Or.inl hlu1_4
                    · by_cases hx2 : x = u2
                      · subst hx2; exact Or.inl hlu2_4
                      · by_cases hx3 : x = u3
                        · subst hx3; exact Or.inl hlu3_4
                        · rw [hpres4 x (hvalid x hxM) hx1 hx2 hx3]; exact hge2 x hxM
                  · exact Or.inl hx0
                have hM4ge2 : regionLives lives4 M4 ≥ 2 := by
                  obtain ⟨v, hvM4, hlv⟩ := exists_live_in_region (by omega : regionLives lives4 M4 ≥ 1)
                  rcases hge2' v hvM4 with h0 | h2
                  · omega
                  · have hle : ∀ L0 : List Nat, v ∈ L0 → lives4.getD v 0 ≤ regionLives lives4 L0 := by
                      intro L0 hL0
                      induction L0 with
                      | nil => cases hL0
                      | cons y ys ihy =>
                        simp only [regionLives, List.map_cons, List.sum_cons]
                        cases hL0 with
                        | head => omega
                        | tail _ h => have := ihy h; simp only [regionLives] at this; omega
                    have := hle M4 hvM4; omega
                have hfin4 := ih lives4 M4 (m - 4) hnd4 hvalid4 hge2'
                  (by omega) hM4ge2 (by omega) (by omega)
                have hmEq : 4 + (m - 4) = m := by omega
                rw [← hmEq]
                exact activeFinish_of_reduction hpre4 (by omega) hvalid hMsub4
                  (fun x hx hxM => ⟨hnotM4 x hx hxM,
                    hpres4 x hx (fun h => hxM (h ▸ hu1M)) (fun h => hxM (h ▸ hu2M))
                      (fun h => hxM (h ▸ hu3M))⟩)
                  hpend4 hfin4

/-- **Theorem 2(2) (Exact Surface-Invariant Move–Survivor Spectrum for `(k₁, …, kₙ; 1)`-Sprouts):**
For every `ks ≠ []` with all `k_i ≥ 2`, every integer `m ∈ [⌊(2L₀ + 1)/3⌋, L₀ - 1]` is achieved
by a legal planar/disk terminal game (embedding on every compact connected surface `S`), with
exact survivor count `s = L₀ - m` and all initial spots dead. -/
theorem sprouts1_exact_spectrum_achievable {ks : List Nat} {m : Nat}
    (hne : ks ≠ []) (hge2 : ∀ k ∈ ks, k ≥ 2)
    (hmLo : (2 * ks.sum + 1) / 3 ≤ m) (hmHi : m ≤ ks.sum - 1) :
    ∃ st, SproutsPlay 1 m (initSprouts ks) st ∧
          isSproutsTerminal st ∧
          totalLives st = ks.sum - m ∧
          (∀ i < ks.length, st.lives.getD i 0 = 0) := by
  have hL2 : ks.sum ≥ 2 := by
    cases ks with
    | nil => contradiction
    | cons k rest => have := hge2 k (List.Mem.head _); simp; omega
  have hregSum : regionLives ks (List.range ks.length) = ks.sum := by
    suffices ∀ (L : List Nat), regionLives L (List.range L.length) = L.sum from this ks
    intro L
    induction L with
    | nil => simp [regionLives]
    | cons x xs ih =>
      have hmap : ((List.range xs.length).map Nat.succ).map (fun i => (x :: xs).getD i 0) =
          (List.range xs.length).map (fun i => xs.getD i 0) := by
        clear ih
        induction (List.range xs.length) with
        | nil => rfl
        | cons a as iha =>
          simp only [List.map_cons, iha]
          congr 1
      simp only [List.length_cons, List.range_succ_eq_map, regionLives, List.map_cons, List.sum_cons]
      rw [hmap]
      simp only [regionLives] at ih
      rw [ih]
      simp [List.getD]
  have hvalid : ∀ x ∈ List.range ks.length, x < ks.length := fun x hx => List.mem_range.mp hx
  have hge2' : ∀ x ∈ List.range ks.length, ks.getD x 0 = 0 ∨ ks.getD x 0 ≥ 2 := by
    intro x hx
    have hlt := List.mem_range.mp hx
    rw [getD_eq_getElem hlt]
    exact Or.inr (hge2 ks[x] (List.getElem_mem hlt))
  obtain ⟨stEnd, hplay, hterm, hdead, _, _⟩ :=
    sprouts1_activeFinish_complete ks.sum ks (List.range ks.length) m
      List.nodup_range hvalid hge2' (by omega) (by omega) (by omega) (by omega)
  have hsum := sproutsPlay_lives_sum hplay
  simp only [initSprouts, totalLives] at hsum ⊢
  refine ⟨stEnd, hplay, hterm, by omega, fun i hi => hdead i (List.mem_range.mpr hi)⟩

end Sprouts.UniversalFTOZOM


