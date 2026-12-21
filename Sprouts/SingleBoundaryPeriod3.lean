/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Single-Boundary Planar Sprouts $F_k$: Period-3 Reduction (Theorems 2B & 2C) and Refutations

Zero-dependency Lean 4 formalization of:
1. Exact single-boundary planar Sprouts transition semantics (`RawStep` on `Pos := List (List Nat)`),
   termination via `potential`, bisimulation invariance (`Perm`, cyclic rotation/reflection,
   dead-region pruning & lone-vertex demotion, vertex renaming), and the Sprague–Grundy disjunctive
   sum theorem `G (p ++ q) = G p ^^^ G q` for vertex-disjoint positions.
2. **Theorem 2B (Unconditional 2-Leaf Reduction):** Simultaneous strong induction proving that if
   `G (Q1 x y) = 0` for all `1 ≤ j ≤ M` and `x + y = 3 * j - 2`, then:
   - `G (P 1 (3 * m - 1)) = 0` for all `1 ≤ m ≤ M + 2`,
   - `G (P 1 (3 * m + 1)) = 1` for all `0 ≤ m ≤ M + 1`,
   - `G (F (3 * m)) = 0` for all `0 ≤ m ≤ M + 3`,
   - `G (F (3 * m + 2)) = 1` for all `0 ≤ m ≤ M + 2`,
   - `G (F (3 * m + 1)) ≥ 2` for all `1 ≤ m ≤ M + 2`.
3. **Theorem 2C (Separating Path Closure):** Zero-gap proof that `G (R a1 a2 b1 b2) ≠ 0` for all
   `a1 + a2 + b1 + b2 ≡ 2 [MOD 3]` under the induction hypothesis for `P(1, ·)` and `Q1`.
4. **Kernel-Verified Counterexamples (`decide`, zero `ofReduceBool`):**
   - Naive 2-parameter refutation: `P(7, 5)` is an N-position (`¬ ExecHasNimber P(7, 5) 0`).
   - Multi-leaf closure refutations: `m = 6, L = 6` has exact nimber `1` (`≠ 0`), and
     `m = 4, L = 9` (`(0, 1, 3, 5)`) is an N-position (`≠ 0`).
-/

namespace Sprouts.SingleBoundaryPeriod3

/-! ### 1. Exact Single-Boundary Planar Sprouts Semantics -/

/-- A single-boundary face: `0` is a local 1-life vertex, `v ≥ 1` is a shared 1-life vertex. -/
abbrev Region := List Nat
/-- A single-boundary Sprouts position: a list of faces. -/
abbrev Pos := List Region

/-- Nonzero (shared) vertices occurring in a region. -/
def regionVerts (r : Region) : List Nat := r.filter (· != 0)

/-- Nonzero (shared) vertices occurring in a position. -/
def posVerts (p : Pos) : List Nat := p.flatMap regionVerts

/-- `w` is a fresh shared vertex ID for position `p`. -/
def FreshIn (w : Nat) (p : Pos) : Prop := w ≥ 1 ∧ w ∉ posVerts p

/-- Two positions share no nonzero vertex IDs. -/
def DisjointVerts (p q : Pos) : Prop := ∀ v, v ∈ posVerts p → v ∉ posVerts q

/-- Remove nonzero endpoints `u` and `v` from another region. -/
def removeVerts (u v : Nat) (r : Region) : Region :=
  r.filter (fun x => (u == 0 || x != u) && (v == 0 || x != v))

/-- Termination potential: `∑ (|r| - 1)` strictly decreases on every legal move. -/
def potential : Pos → Nat
  | [] => 0
  | r :: rs => (r.length - 1) + potential rs

/-- Exact single-boundary planar Sprouts move relation:
pick a region `pre ++ [u] ++ mid ++ [v] ++ suf` in `p`, connect `u` to `v` with a fresh
shared vertex `w ≥ 1`, remove nonzero `u, v` from all other regions, and split the chosen
region into `w :: mid` and `w :: (suf ++ pre)`. -/
inductive RawStep : Pos → Pos → Prop where
  | move (pPre pSuf : Pos) (pre mid suf : Region) (u v w : Nat)
      (hw : FreshIn w (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)) :
      RawStep
        (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)
        (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v))

/-- Well-formed single-boundary position: no nonzero vertex occurs twice in the same region. -/
def ValidRegion (r : Region) : Prop :=
  (r.filter (· != 0)).Nodup

def ValidPos (p : Pos) : Prop :=
  ∀ r ∈ p, ValidRegion r

/-! ### 2. Potential Decrease & Basic Helper Lemmas -/

private theorem potential_append (p q : Pos) : potential (p ++ q) = potential p + potential q := by
  induction p with
  | nil => simp [potential]
  | cons r rs ih => simp [potential, ih, Nat.add_assoc]

private theorem length_removeVerts_le (u v : Nat) (r : Region) :
    (removeVerts u v r).length ≤ r.length := by
  unfold removeVerts
  exact List.length_filter_le _ _

private theorem potential_map_removeVerts_le (u v : Nat) (p : Pos) :
    potential (p.map (removeVerts u v)) ≤ potential p := by
  induction p with
  | nil => simp [potential]
  | cons r rs ih =>
    simp only [List.map_cons, potential]
    have h := length_removeVerts_le u v r
    omega

theorem RawStep_potential_lt {p q : Pos} (h : RawStep p q) : potential q < potential p := by
  cases h with
  | move pPre pSuf pre mid suf u v w _ =>
    simp only [potential_append, potential, List.length_cons, List.length_append]
    have h1 := potential_map_removeVerts_le u v pPre
    have h2 := potential_map_removeVerts_le u v pSuf
    omega

private theorem mem_posVerts_iff {v : Nat} {p : Pos} :
    v ∈ posVerts p ↔ v ≠ 0 ∧ ∃ r ∈ p, v ∈ r := by
  simp only [posVerts, regionVerts, List.mem_flatMap, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨r, hr, hvr, hv0⟩
    exact ⟨hv0, r, hr, hvr⟩
  · rintro ⟨hv0, r, hr, hvr⟩
    exact ⟨r, hr, hvr, hv0⟩

private def maxVert (p : Pos) : Nat := (posVerts p).foldl Nat.max 0

private def freshVert (p : Pos) : Nat := maxVert p + 1

private theorem le_foldl_max (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl Nat.max acc ∧ ∀ x ∈ l, x ≤ l.foldl Nat.max acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl acc, fun _ h => by simp at h⟩
  | cons a as ih =>
    have ⟨h1, h2⟩ := ih (Nat.max acc a)
    refine ⟨Nat.le_trans (Nat.le_max_left acc a) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right acc x) h1
    · exact h2 x hmem

private theorem freshVert_fresh (p : Pos) : FreshIn (freshVert p) p := by
  refine ⟨by unfold freshVert; omega, ?_⟩
  intro hmem
  have hle := (le_foldl_max (posVerts p) 0).2 (freshVert p) hmem
  unfold freshVert maxVert at hle
  omega

private theorem validRegion_filter (r : Region) (f : Nat → Bool) (h : ValidRegion r) :
    ValidRegion (r.filter f) := by
  unfold ValidRegion at *
  have hcomm : (r.filter f).filter (· != 0) = (r.filter (· != 0)).filter f := by
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext a
    exact Bool.and_comm _ _
  rw [hcomm]
  exact h.filter f

private theorem validRegion_sublist {r1 r2 : Region} (hsub : r1.Sublist r2) (h : ValidRegion r2) :
    ValidRegion r1 := by
  unfold ValidRegion at *
  exact h.sublist (hsub.filter _)

private theorem nodup_append_comm {α : Type} {a b : List α} (h : (a ++ b).Nodup) :
    (b ++ a).Nodup := by
  rw [List.nodup_append] at h ⊢
  exact ⟨h.2.1, h.1, fun x hx y hy hxy => h.2.2 y hy x hx hxy.symm⟩

theorem RawStep_preserves_valid {p q : Pos} (hp : ValidPos p) (h : RawStep p q) : ValidPos q := by
  cases h with
  | move pPre pSuf pre mid suf u v w hw =>
    intro r hr
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨r0, hr0, rfl⟩ | (rfl | rfl)) | ⟨r0, hr0, rfl⟩
    · exact validRegion_filter r0 _ (hp r0 (by simp [hr0]))
    · unfold ValidRegion
      have hne0 : (w != 0) = true := by
        have := hw.1; simp [bne_iff_ne]; omega
      simp only [List.filter_cons, hne0, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        apply hw.2
        rw [mem_posVerts_iff]
        refine ⟨by have := hw.1; omega, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, ?_⟩
        simp only [List.mem_filter] at hmem
        simp [hmem.1]
      · have hr_val : ValidRegion (pre ++ [u] ++ mid ++ [v] ++ suf) := hp _ (by simp)
        have hsub : mid.Sublist (pre ++ [u] ++ mid ++ [v] ++ suf) := by
          have h1 : mid.Sublist (mid ++ [v] ++ suf) := by
            rw [List.append_assoc]; exact List.sublist_append_left _ _
          have h2 : (mid ++ [v] ++ suf).Sublist ((pre ++ [u]) ++ (mid ++ [v] ++ suf)) :=
            List.sublist_append_right _ _
          have heq : (pre ++ [u]) ++ (mid ++ [v] ++ suf) = pre ++ [u] ++ mid ++ [v] ++ suf := by
            simp [List.append_assoc]
          rw [← heq]
          exact h1.trans h2
        exact validRegion_sublist hsub hr_val
    · unfold ValidRegion
      have hne0 : (w != 0) = true := by
        have := hw.1; simp [bne_iff_ne]; omega
      simp only [List.filter_cons, hne0, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        apply hw.2
        rw [mem_posVerts_iff]
        refine ⟨by have := hw.1; omega, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, ?_⟩
        simp only [List.mem_filter, List.mem_append] at hmem
        rcases hmem.1 with h1 | h2
        · simp [h1]
        · simp [h2]
      · have hr_val : ValidRegion (pre ++ [u] ++ mid ++ [v] ++ suf) := hp _ (by simp)
        have hsub : (pre ++ suf).Sublist (pre ++ [u] ++ mid ++ [v] ++ suf) := by
          have heq : pre ++ [u] ++ mid ++ [v] ++ suf = pre ++ ([u] ++ mid ++ [v] ++ suf) := by
            simp [List.append_assoc]
          rw [heq]
          apply List.Sublist.append (List.Sublist.refl pre)
          have h2 : suf.Sublist (([u] ++ mid ++ [v]) ++ suf) := List.sublist_append_right _ _
          simpa [List.append_assoc] using h2
        have hnd : ((pre ++ suf).filter (· != 0)).Nodup := validRegion_sublist hsub hr_val
        rw [List.filter_append] at hnd ⊢
        exact nodup_append_comm hnd
    · exact validRegion_filter r0 _ (hp r0 (by simp [hr0]))

/-! ### 3. Sprague–Grundy Nimber Predicate & Bisimulation Invariance -/

/-- Exact Sprague–Grundy nimber predicate for any game transition relation `Step`. -/
inductive HasNimber (Step : Pos → Pos → Prop) : Pos → Nat → Prop where
  | mk {p : Pos} {v : Nat}
      (f : Pos → Nat) (g : Nat → Pos)
      (avoid_nim : ∀ q, Step p q → HasNimber Step q (f q))
      (avoid_ne : ∀ q, Step p q → f q ≠ v)
      (cover_mem : ∀ j < v, Step p (g j))
      (cover_nim : ∀ j < v, HasNimber Step (g j) j) :
      HasNimber Step p v

theorem HasNimber_unique {Step : Pos → Pos → Prop} {p : Pos} {v1 v2 : Nat}
    (h1 : HasNimber Step p v1) (h2 : HasNimber Step p v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | @mk p v1 f1 g1 _ avoid_ne1 cover_mem1 _ ih1 ih2 =>
    cases h2 with
    | mk f2 g2 avoid_nim2 avoid_ne2 cover_mem2 cover_nim2 =>
      by_cases hlt : v1 < v2
      · have hq := cover_mem2 v1 hlt
        have heq := ih1 (g2 v1) hq (cover_nim2 v1 hlt)
        exact absurd heq (avoid_ne1 (g2 v1) hq)
      · by_cases hgt : v2 < v1
        · have hq := ih2 v2 hgt (avoid_nim2 _ (cover_mem1 v2 hgt))
          exact absurd hq.symm (avoid_ne2 _ (cover_mem1 v2 hgt))
        · omega

/-- Strong bisimulation preserves `HasNimber`. -/
theorem HasNimber_bisim {Step : Pos → Pos → Prop} (R : Pos → Pos → Prop)
    (hforth : ∀ p q p', R p q → Step p p' → ∃ q', Step q q' ∧ R p' q')
    (hback : ∀ p q q', R p q → Step q q' → ∃ p', Step p p' ∧ R p' q') :
    ∀ {p q v}, R p q → HasNimber Step p v → HasNimber Step q v := by
  intro p q v hR hN
  induction hN generalizing q with
  | @mk p v f g _ avoid_ne cover_mem _ ih_avoid ih_cover =>
    classical
    let f' : Pos → Nat := fun q' =>
      if h : Step q q' then f (hback p q q' hR h).choose else 0
    let g' : Nat → Pos := fun j =>
      if h : j < v then (hforth p q (g j) hR (cover_mem j h)).choose else []
    refine HasNimber.mk f' g' ?_ ?_ ?_ ?_
    · intro q' hqq'
      simp only [f', dif_pos hqq']
      have hspec := (hback p q q' hR hqq').choose_spec
      exact ih_avoid _ hspec.1 hspec.2
    · intro q' hqq'
      simp only [f', dif_pos hqq']
      have hspec := (hback p q q' hR hqq').choose_spec
      exact avoid_ne _ hspec.1
    · intro j hj
      simp only [g', dif_pos hj]
      exact (hforth p q (g j) hR (cover_mem j hj)).choose_spec.1
    · intro j hj
      simp only [g', dif_pos hj]
      have hspec := (hforth p q (g j) hR (cover_mem j hj)).choose_spec
      exact ih_cover j hj hspec.2

/-! #### 3.1 Vertex-Renaming Bijection Invariance -/

structure VertPerm where
  toFun : Nat → Nat
  invFun : Nat → Nat
  map_zero : toFun 0 = 0
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

private def VertPerm.symm (π : VertPerm) : VertPerm where
  toFun := π.invFun
  invFun := π.toFun
  map_zero := by
    have h := congrArg π.invFun π.map_zero
    rw [π.left_inv] at h
    exact h.symm
  left_inv := π.right_inv
  right_inv := π.left_inv

private def swapNat (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private def swapPerm (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) : VertPerm where
  toFun := swapNat a b
  invFun := swapNat a b
  map_zero := by
    unfold swapNat
    have h1 : (0 : Nat) ≠ a := ha.symm
    have h2 : (0 : Nat) ≠ b := hb.symm
    simp [h1, h2]
  left_inv := by
    intro x; unfold swapNat
    by_cases h1 : x = a
    · subst h1; simp
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv := by
    intro x; unfold swapNat
    by_cases h1 : x = a
    · subst h1; simp
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]

private def renameRegion (f : Nat → Nat) (r : Region) : Region := r.map f
private def renamePos (f : Nat → Nat) (p : Pos) : Pos := p.map (renameRegion f)

private theorem VertPerm.inj (π : VertPerm) {x y : Nat} (h : π.toFun x = π.toFun y) : x = y := by
  have := congrArg π.invFun h
  simpa [π.left_inv] using this

private theorem VertPerm.eq_zero_iff (π : VertPerm) (x : Nat) : π.toFun x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact π.inj (h.trans π.map_zero.symm)
  · intro h; subst h; exact π.map_zero

private theorem renameRegion_removeVerts (π : VertPerm) (u v : Nat) (r : Region) :
    renameRegion π.toFun (removeVerts u v r) =
      removeVerts (π.toFun u) (π.toFun v) (renameRegion π.toFun r) := by
  unfold renameRegion removeVerts
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    have hcond :
        ((u == 0 || x != u) && (v == 0 || x != v)) =
        ((π.toFun u == 0 || π.toFun x != π.toFun u) &&
         (π.toFun v == 0 || π.toFun x != π.toFun v)) := by
      have hu0 : (π.toFun u == 0) = (u == 0) := by
        cases h1 : (π.toFun u == 0) <;> cases h2 : (u == 0)
        · rfl
        · exfalso; have := (π.eq_zero_iff u).mpr (beq_iff_eq.mp h2); rw [this] at h1; simp at h1
        · exfalso; have := (π.eq_zero_iff u).mp (beq_iff_eq.mp h1); rw [this] at h2; simp at h2
        · rfl
      have hv0 : (π.toFun v == 0) = (v == 0) := by
        cases h1 : (π.toFun v == 0) <;> cases h2 : (v == 0)
        · rfl
        · exfalso; have := (π.eq_zero_iff v).mpr (beq_iff_eq.mp h2); rw [this] at h1; simp at h1
        · exfalso; have := (π.eq_zero_iff v).mp (beq_iff_eq.mp h1); rw [this] at h2; simp at h2
        · rfl
      have hxu : (π.toFun x != π.toFun u) = (x != u) := by
        cases h1 : (π.toFun x != π.toFun u) <;> cases h2 : (x != u)
        · rfl
        · exfalso; have heq : π.toFun x = π.toFun u := by simpa using h1
          have := π.inj heq; subst this; simp at h2
        · exfalso; have heq : x = u := by simpa using h2
          subst heq; simp at h1
        · rfl
      have hxv : (π.toFun x != π.toFun v) = (x != v) := by
        cases h1 : (π.toFun x != π.toFun v) <;> cases h2 : (x != v)
        · rfl
        · exfalso; have heq : π.toFun x = π.toFun v := by simpa using h1
          have := π.inj heq; subst this; simp at h2
        · exfalso; have heq : x = v := by simpa using h2
          subst heq; simp at h1
        · rfl
      rw [hu0, hv0, hxu, hxv]
    rw [← hcond]
    cases ((u == 0 || x != u) && (v == 0 || x != v)) <;> simp [ih]

private theorem FreshIn_rename (π : VertPerm) {w : Nat} {p : Pos} (hw : FreshIn w p) :
    FreshIn (π.toFun w) (renamePos π.toFun p) := by
  refine ⟨?_, ?_⟩
  · have hne : π.toFun w ≠ 0 := by
      intro h0
      have := (π.eq_zero_iff w).mp h0
      have := hw.1; omega
    omega
  · intro hmem
    rw [mem_posVerts_iff] at hmem
    obtain ⟨_, r', hr', hwr'⟩ := hmem
    simp only [renamePos, renameRegion, List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    simp only [List.mem_map] at hwr'
    obtain ⟨x, hxr, hxw⟩ := hwr'
    have hx : x = w := π.inj hxw
    subst hx
    apply hw.2
    rw [mem_posVerts_iff]
    exact ⟨by have := hw.1; omega, r, hr, hxr⟩

private theorem RawStep_rename (π : VertPerm) {p q : Pos} (h : RawStep p q) :
    RawStep (renamePos π.toFun p) (renamePos π.toFun q) := by
  cases h with
  | move pPre pSuf pre mid suf u v w hw =>
    have hw' := FreshIn_rename π hw
    have h1 : renamePos π.toFun (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) =
        renamePos π.toFun pPre ++
          (renameRegion π.toFun pre ++ [π.toFun u] ++ renameRegion π.toFun mid ++
            [π.toFun v] ++ renameRegion π.toFun suf) :: renamePos π.toFun pSuf := by
      simp [renamePos, renameRegion, List.map_append]
    have h2 : renamePos π.toFun
        (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)) =
        (renamePos π.toFun pPre).map (removeVerts (π.toFun u) (π.toFun v)) ++
          [π.toFun w :: renameRegion π.toFun mid,
           π.toFun w :: (renameRegion π.toFun suf ++ renameRegion π.toFun pre)] ++
        (renamePos π.toFun pSuf).map (removeVerts (π.toFun u) (π.toFun v)) := by
      simp only [renamePos, List.map_append, List.map_cons, List.map_nil, List.map_map]
      congr 1
      · congr 1
        · apply List.map_congr_left
          intro r _
          exact renameRegion_removeVerts π u v r
        · simp [renameRegion, List.map_append]
      · apply List.map_congr_left
        intro r _
        exact renameRegion_removeVerts π u v r
    rw [h1, h2]
    rw [h1] at hw'
    exact RawStep.move _ _ _ _ _ _ _ _ hw'

private theorem renamePos_inv (π : VertPerm) (p : Pos) :
    renamePos π.invFun (renamePos π.toFun p) = p := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [renamePos, List.map_cons]
    congr 1
    · induction r with
      | nil => rfl
      | cons x xs ihr =>
        simp only [renameRegion, List.map_cons, π.left_inv]
        exact congrArg (x :: ·) ihr

theorem HasNimber_rename (π : VertPerm) {p : Pos} {v : Nat} :
    HasNimber RawStep p v → HasNimber RawStep (renamePos π.toFun p) v := by
  apply HasNimber_bisim (fun a b => b = renamePos π.toFun a)
  · intro a b a' hR haa'
    subst hR
    exact ⟨renamePos π.toFun a', RawStep_rename π haa', rfl⟩
  · intro a b b' hR hbb'
    subst hR
    have hstep := RawStep_rename π.symm hbb'
    rw [show renamePos π.symm.toFun (renamePos π.toFun a) = a from renamePos_inv π a] at hstep
    refine ⟨renamePos π.invFun b', hstep, ?_⟩
    exact (renamePos_inv π.symm b').symm
  · rfl

/-! #### 3.2 Existence of Unique Sprague–Grundy Function `G : Pos → Nat` -/

private def allSplits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (allSplits xs).map (fun (pre, y, suf) => (x :: pre, y, suf))

private theorem mem_allSplits_iff {α : Type} {l pre suf : List α} {x : α} :
    (pre, x, suf) ∈ allSplits l ↔ l = pre ++ x :: suf := by
  induction l generalizing pre with
  | nil => simp [allSplits]
  | cons a as ih =>
    simp only [allSplits, List.mem_cons, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨pre', y, suf'⟩, hmem, rfl, rfl, rfl⟩)
      · rfl
      · rw [(ih.mp hmem)]; rfl
    · intro h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        left; exact ⟨rfl, h.1.symm, h.2.symm⟩
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at h
        right
        refine ⟨(bs, x, suf), ih.mpr h.2, ?_, rfl, rfl⟩
        simp [h.1]

private def concreteMoves (p : Pos) (w0 : Nat) : List Pos :=
  (allSplits p).flatMap fun (pPre, r, pSuf) =>
    (allSplits r).flatMap fun (pre, u, rest) =>
      (allSplits rest).map fun (mid, v, suf) =>
        pPre.map (removeVerts u v) ++ [w0 :: mid, w0 :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)

private theorem RawStep_mem_concreteMoves {p q : Pos} (h : RawStep p q) :
    ∃ q0 ∈ concreteMoves p (freshVert p), ∃ π : VertPerm, q = renamePos π.toFun q0 := by
  cases h with
  | move pPre pSuf pre mid suf u v w hw =>
    let w1 := freshVert (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)
    have hw1 : FreshIn w1 (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) :=
      freshVert_fresh _
    let q0 := pPre.map (removeVerts u v) ++ [w1 :: mid, w1 :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)
    have hq0_mem : q0 ∈ concreteMoves (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) w1 := by
      unfold concreteMoves
      rw [List.mem_flatMap]
      refine ⟨(pPre, pre ++ [u] ++ mid ++ [v] ++ suf, pSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(pre, u, mid ++ [v] ++ suf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      rw [List.mem_map]
      exact ⟨(mid, v, suf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), rfl⟩
    let π := swapPerm w1 w (by have := hw1.1; omega) (by have := hw.1; omega)
    refine ⟨q0, hq0_mem, π, ?_⟩
    have hnot_in : ∀ x, x ∈ posVerts (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) →
        π.toFun x = x := by
      intro x hx
      have hne1 : x ≠ w1 := fun heq => hw1.2 (heq ▸ hx)
      have hne2 : x ≠ w := fun heq => hw.2 (heq ▸ hx)
      simp [π, swapPerm, swapNat, hne1, hne2]
    have hmap_r : ∀ r, (∀ x ∈ r, x ≠ 0 → x ∈ posVerts (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)) →
        renameRegion π.toFun r = r := by
      intro r hr
      induction r with
      | nil => rfl
      | cons x xs ihr =>
        simp only [renameRegion, List.map_cons]
        congr 1
        · by_cases hx0 : x = 0
          · subst hx0; exact π.map_zero
          · exact hnot_in x (hr x List.mem_cons_self hx0)
        · exact ihr (fun y hy hy0 => hr y (List.mem_cons_of_mem _ hy) hy0)
    have hmap_p : ∀ ps, (∀ r ∈ ps, ∀ x ∈ r, x ≠ 0 → x ∈ posVerts (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)) →
        renamePos π.toFun ps = ps := by
      intro ps hps
      induction ps with
      | nil => rfl
      | cons r rs ihr =>
        simp only [renamePos, List.map_cons]
        congr 1
        · exact hmap_r r (hps r List.mem_cons_self)
        · exact ihr (fun r' hr' => hps r' (List.mem_cons_of_mem _ hr'))
    have hpre_eq : renamePos π.toFun (pPre.map (removeVerts u v)) = pPre.map (removeVerts u v) := by
      apply hmap_p
      intro r hr x hx hx0
      simp only [List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      simp only [removeVerts, List.mem_filter] at hx
      exact mem_posVerts_iff.mpr ⟨hx0, r0, by simp [hr0], hx.1⟩
    have hsuf_eq : renamePos π.toFun (pSuf.map (removeVerts u v)) = pSuf.map (removeVerts u v) := by
      apply hmap_p
      intro r hr x hx hx0
      simp only [List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      simp only [removeVerts, List.mem_filter] at hx
      exact mem_posVerts_iff.mpr ⟨hx0, r0, by simp [hr0], hx.1⟩
    have hmid_eq : renameRegion π.toFun mid = mid := by
      apply hmap_r
      intro x hx hx0
      exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp [hx]⟩
    have hsp_eq : renameRegion π.toFun (suf ++ pre) = suf ++ pre := by
      apply hmap_r
      intro x hx hx0
      simp only [List.mem_append] at hx
      exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by
        rcases hx with h1 | h2
        · simp [h1]
        · simp [h2]⟩
    have hswap_w : π.toFun w1 = w := by simp [π, swapPerm, swapNat]
    simp only [q0, renamePos, List.map_append, List.map_cons, List.map_nil]
    rw [show (pPre.map (removeVerts u v)).map (renameRegion π.toFun) =
          renamePos π.toFun (pPre.map (removeVerts u v)) from rfl, hpre_eq]
    rw [show (pSuf.map (removeVerts u v)).map (renameRegion π.toFun) =
          renamePos π.toFun (pSuf.map (removeVerts u v)) from rfl, hsuf_eq]
    simp only [renameRegion, List.map_cons]
    rw [hswap_w, show mid.map π.toFun = renameRegion π.toFun mid from rfl, hmid_eq,
        show (suf ++ pre).map π.toFun = renameRegion π.toFun (suf ++ pre) from rfl, hsp_eq]

private def mexAux (s : List Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if s.contains k then mexAux s (k + 1) fuel else k

private theorem mexAux_spec (s : List Nat) (k fuel : Nat)
    (hbound : ∀ j < k, j ∈ s) (hfuel : ∃ m, k ≤ m ∧ m < k + fuel ∧ m ∉ s) :
    mexAux s k fuel ∉ s ∧ ∀ j < mexAux s k fuel, j ∈ s := by
  induction fuel generalizing k with
  | zero =>
    obtain ⟨m, h1, h2, _⟩ := hfuel; omega
  | succ f ih =>
    simp only [mexAux]
    cases hc : s.contains k with
    | false =>
      have hnot : k ∉ s := by
        intro hmem
        have : s.contains k = true := List.contains_iff_mem.mpr hmem
        rw [hc] at this; cases this
      exact ⟨hnot, hbound⟩
    | true =>
      have hkmem : k ∈ s := List.contains_iff_mem.mp hc
      apply ih (k + 1)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; exact hkmem
        · exact hbound j (by omega)
      · obtain ⟨m, hm1, hm2, hmn⟩ := hfuel
        have hne : m ≠ k := fun heq => hmn (heq ▸ hkmem)
        exact ⟨m, by omega, by omega, hmn⟩

private theorem exists_not_mem_list (s : List Nat) : ∃ m, m < s.length + 1 ∧ m ∉ s := by
  suffices ∀ n (l : List Nat), l.length < n → ∃ m, m < n ∧ m ∉ l by
    exact this (s.length + 1) s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl
    by_cases hmem : n ∈ l
    · let l' := l.erase n
      have hlen : l'.length < n := by
        have h1 : l'.length = l.length - 1 := List.length_erase_of_mem hmem
        have h2 : l.length ≥ 1 := by
          cases l with
          | nil => simp at hmem
          | cons _ _ => simp
        omega
      obtain ⟨m, hm1, hm2⟩ := ih l' hlen
      refine ⟨m, by omega, ?_⟩
      intro hml
      apply hm2
      have hne : m ≠ n := by omega
      exact (List.mem_erase_of_ne hne).mpr hml
    · exact ⟨n, Nat.lt_succ_self n, hmem⟩

private def listMex (s : List Nat) : Nat := mexAux s 0 (s.length + 1)

private theorem listMex_spec (s : List Nat) :
    listMex s ∉ s ∧ ∀ j < listMex s, j ∈ s := by
  unfold listMex
  apply mexAux_spec s 0 (s.length + 1)
  · intro j hj; omega
  · obtain ⟨m, hm1, hm2⟩ := exists_not_mem_list s
    exact ⟨m, Nat.zero_le m, by omega, hm2⟩

private theorem concreteMoves_step {p q0 : Pos} (hq0 : q0 ∈ concreteMoves p (freshVert p)) :
    RawStep p q0 := by
  unfold concreteMoves at hq0
  rw [List.mem_flatMap] at hq0
  obtain ⟨⟨pPre, r, pSuf⟩, hp_sp, hq0⟩ := hq0
  rw [List.mem_flatMap] at hq0
  obtain ⟨⟨pre, u, rest⟩, hr_sp, hq0⟩ := hq0
  rw [List.mem_map] at hq0
  obtain ⟨⟨mid, v, suf⟩, hrest_sp, rfl⟩ := hq0
  have hp_eq := mem_allSplits_iff.mp hp_sp
  have hr_eq := mem_allSplits_iff.mp hr_sp
  have hrest_eq := mem_allSplits_iff.mp hrest_sp
  have hfull : p = pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf := by
    rw [hp_eq, hr_eq, hrest_eq]; simp [List.append_assoc]
  have hw := freshVert_fresh p
  rw [hfull] at hw ⊢
  exact RawStep.move pPre pSuf pre mid suf u v (freshVert (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)) hw

/-- Every single-boundary Sprouts position has a Sprague–Grundy nimber under `RawStep`. -/
theorem RawStep_HasNimber_exists (p : Pos) : ∃ v, HasNimber RawStep p v := by
  suffices ∀ n p, potential p ≤ n → ∃ v, HasNimber RawStep p v from
    this (potential p) p (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨0, HasNimber.mk (fun _ => 0) (fun _ => []) ?_ ?_ ?_ ?_⟩
    · intro q hq; have := RawStep_potential_lt hq; omega
    · intro q hq; have := RawStep_potential_lt hq; omega
    · intro j hj; omega
    · intro j hj; omega
  | succ n ih =>
    classical
    intro p hp
    have hchild : ∀ q, RawStep p q → ∃ w, HasNimber RawStep q w := fun q hq =>
      ih q (by have := RawStep_potential_lt hq; omega)
    let f : Pos → Nat := fun q => if h : RawStep p q then (hchild q h).choose else 0
    have hf_spec : ∀ q, RawStep p q → HasNimber RawStep q (f q) := by
      intro q hq; simp only [f, dif_pos hq]; exact (hchild q hq).choose_spec
    let ms := concreteMoves p (freshVert p)
    let vals := ms.map f
    let v := listMex vals
    have ⟨hv_not, hv_cov⟩ := listMex_spec vals
    let g : Nat → Pos := fun j =>
      if h : j < v then (List.mem_map.mp (hv_cov j h)).choose else []
    refine ⟨v, HasNimber.mk f g hf_spec ?_ ?_ ?_⟩
    · intro q hq
      obtain ⟨q0, hq0_mem, π, rfl⟩ := RawStep_mem_concreteMoves hq
      have hstep0 : RawStep p q0 := concreteMoves_step hq0_mem
      have hnim0 : HasNimber RawStep q0 (f q0) := hf_spec q0 hstep0
      have hnim_ren : HasNimber RawStep (renamePos π.toFun q0) (f q0) := HasNimber_rename π hnim0
      have heq : f (renamePos π.toFun q0) = f q0 := HasNimber_unique (hf_spec _ hq) hnim_ren
      rw [heq]
      intro hfv
      apply hv_not
      have hmem : f q0 ∈ vals := List.mem_map_of_mem hq0_mem
      rwa [hfv] at hmem
    · intro j hj
      simp only [g, dif_pos hj]
      exact concreteMoves_step (List.mem_map.mp (hv_cov j hj)).choose_spec.1
    · intro j hj
      simp only [g, dif_pos hj]
      have hspec := (List.mem_map.mp (hv_cov j hj)).choose_spec
      have hstep0 := concreteMoves_step hspec.1
      have hnim := hf_spec _ hstep0
      rwa [hspec.2] at hnim

/-- The unique Sprague–Grundy nimber function `G : Pos → Nat` for single-boundary planar Sprouts. -/
noncomputable def G (p : Pos) : Nat := (RawStep_HasNimber_exists p).choose

theorem G_spec (p : Pos) : HasNimber RawStep p (G p) :=
  (RawStep_HasNimber_exists p).choose_spec

theorem G_eq_iff {p : Pos} {v : Nat} : G p = v ↔ HasNimber RawStep p v :=
  ⟨fun h => h ▸ G_spec p, fun h => HasNimber_unique (G_spec p) h⟩

theorem G_ne_of_step {p q : Pos} (h : RawStep p q) : G p ≠ G q := by
  cases hN : G_spec p with
  | mk f g avoid_nim avoid_ne _ _ =>
    have heq : f q = G q := HasNimber_unique (avoid_nim q h) (G_spec q)
    intro hgp
    exact avoid_ne q h (heq.trans hgp.symm)

theorem G_eq_zero_of_all_ne {p : Pos} (h : ∀ q, RawStep p q → G q ≠ 0) : G p = 0 := by
  rw [G_eq_iff]
  refine HasNimber.mk G (fun _ => []) (fun q _ => G_spec q) h ?_ ?_
  · intro j hj; omega
  · intro j hj; omega

theorem G_eq_one_of {p q0 : Pos} (hstep : RawStep p q0) (hq0 : G q0 = 0)
    (hno1 : ∀ q, RawStep p q → G q ≠ 1) : G p = 1 := by
  rw [G_eq_iff]
  refine HasNimber.mk G (fun _ => q0) (fun q _ => G_spec q) hno1 ?_ ?_
  · intro j hj; exact hstep
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact G_eq_iff.mp hq0

theorem G_ge_two_of {p q0 q1 : Pos}
    (hs0 : RawStep p q0) (hg0 : G q0 = 0)
    (hs1 : RawStep p q1) (hg1 : G q1 = 1) : G p ≥ 2 := by
  have h0 : G p ≠ 0 := by rw [← hg0]; exact G_ne_of_step hs0
  have h1 : G p ≠ 1 := by rw [← hg1]; exact G_ne_of_step hs1
  omega

theorem G_rename (π : VertPerm) (p : Pos) : G (renamePos π.toFun p) = G p :=
  G_eq_iff.mpr (HasNimber_rename π (G_spec p))

/-! ### 4. Structural Invariance (`Perm`, Dihedral, Pruning) & Sprague–Grundy Disjunctive Sum -/

/-! #### 4.1 Region Permutation Invariance -/

private theorem perm_split {α : Type} {l1 l2 pre suf : List α} {x : α}
    (hp : l1.Perm l2) (heq : l1 = pre ++ x :: suf) :
    ∃ pre' suf', l2 = pre' ++ x :: suf' ∧ (pre ++ suf).Perm (pre' ++ suf') := by
  have hmem : x ∈ l2 := hp.subset (by rw [heq]; simp)
  obtain ⟨pre', suf', hl2⟩ := List.append_of_mem hmem
  refine ⟨pre', suf', hl2, ?_⟩
  have h1 : (x :: (pre ++ suf)).Perm l1 := by
    rw [heq]
    exact List.perm_middle.symm
  have h2 : l2.Perm (x :: (pre' ++ suf')) := by
    rw [hl2]
    exact List.perm_middle
  exact (List.perm_cons x).mp ((h1.trans hp).trans h2)

private theorem FreshIn_perm {w : Nat} {p q : Pos} (hp : p.Perm q) (hw : FreshIn w p) :
    FreshIn w q := by
  refine ⟨hw.1, ?_⟩
  intro hmem
  apply hw.2
  rw [mem_posVerts_iff] at hmem ⊢
  obtain ⟨hw0, r, hr, hwr⟩ := hmem
  exact ⟨hw0, r, hp.symm.subset hr, hwr⟩

theorem G_perm {p q : Pos} (h : p.Perm q) : G p = G q := by
  symm
  rw [G_eq_iff]
  apply HasNimber_bisim List.Perm ?_ ?_ h (G_spec p)
  · intro a b a' hab haa'
    cases haa' with
    | move pPre pSuf pre mid suf u v w hw =>
      obtain ⟨qPre, qSuf, hb, hrest⟩ := perm_split hab rfl
      have hw' : FreshIn w (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf) := by
        rw [← hb]; exact FreshIn_perm hab hw
      refine ⟨qPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ qSuf.map (removeVerts u v),
        hb ▸ RawStep.move qPre qSuf pre mid suf u v w hw', ?_⟩
      have hmap : (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v)).Perm
          (qPre.map (removeVerts u v) ++ qSuf.map (removeVerts u v)) := by
        rw [← List.map_append, ← List.map_append]
        exact hrest.map _
      have h1 : (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)).Perm
          ([w :: mid, w :: (suf ++ pre)] ++ (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v))) := by
        rw [List.append_assoc]
        exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ (List.Perm.refl _))
      have h2 : ([w :: mid, w :: (suf ++ pre)] ++ (qPre.map (removeVerts u v) ++ qSuf.map (removeVerts u v))).Perm
          (qPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ qSuf.map (removeVerts u v)) := by
        rw [List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _
      exact (h1.trans (List.Perm.append_left _ hmap)).trans h2
  · intro a b b' hab hbb'
    cases hbb' with
    | move qPre qSuf pre mid suf u v w hw =>
      obtain ⟨pPre, pSuf, ha, hrest⟩ := perm_split hab.symm rfl
      have hw' : FreshIn w (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) := by
        rw [← ha]; exact FreshIn_perm hab.symm hw
      refine ⟨pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v),
        ha ▸ RawStep.move pPre pSuf pre mid suf u v w hw', ?_⟩
      have hmap : (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v)).Perm
          (qPre.map (removeVerts u v) ++ qSuf.map (removeVerts u v)) := by
        rw [← List.map_append, ← List.map_append]
        exact hrest.symm.map _
      have h1 : (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)).Perm
          ([w :: mid, w :: (suf ++ pre)] ++ (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v))) := by
        rw [List.append_assoc]
        exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ (List.Perm.refl _))
      have h2 : ([w :: mid, w :: (suf ++ pre)] ++ (qPre.map (removeVerts u v) ++ qSuf.map (removeVerts u v))).Perm
          (qPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ qSuf.map (removeVerts u v)) := by
        rw [List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _
      exact (h1.trans (List.Perm.append_left _ hmap)).trans h2


/-! #### 4.2 Cyclic Rotation & Reflection Invariance -/

/-- Elementwise relation on two lists (zero-dependency `Forall₂`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Dihedral equivalence on a single region (generated by 1-step rotations and reversal). -/
inductive DihedralRegion : Region → Region → Prop where
  | refl (r : Region) : DihedralRegion r r
  | rot1 (x : Nat) (xs : Region) : DihedralRegion (x :: xs) (xs ++ [x])
  | rot1_inv (xs : Region) (x : Nat) : DihedralRegion (xs ++ [x]) (x :: xs)
  | rev (r : Region) : DihedralRegion r r.reverse
  | trans {r1 r2 r3 : Region} : DihedralRegion r1 r2 → DihedralRegion r2 r3 → DihedralRegion r1 r3

private theorem DihedralRegion.symm {r1 r2 : Region} (h : DihedralRegion r1 r2) :
    DihedralRegion r2 r1 := by
  induction h with
  | refl r => exact DihedralRegion.refl r
  | rot1 x xs => exact DihedralRegion.rot1_inv xs x
  | rot1_inv xs x => exact DihedralRegion.rot1 x xs
  | rev r =>
    have hrev := DihedralRegion.rev r.reverse
    simpa [List.reverse_reverse] using hrev
  | trans _ _ ih1 ih2 => exact DihedralRegion.trans ih2 ih1

theorem DihedralRegion.rot (a b : Region) : DihedralRegion (a ++ b) (b ++ a) := by
  induction a generalizing b with
  | nil => simp; exact DihedralRegion.refl b
  | cons x xs ih =>
    have h1 : DihedralRegion (x :: (xs ++ b)) ((xs ++ b) ++ [x]) := DihedralRegion.rot1 x (xs ++ b)
    have h2 : DihedralRegion (xs ++ (b ++ [x])) ((b ++ [x]) ++ xs) := ih (b ++ [x])
    simp only [List.cons_append]
    have h1' : DihedralRegion (x :: (xs ++ b)) (xs ++ (b ++ [x])) := by
      simpa [List.append_assoc] using h1
    have h2' : DihedralRegion (xs ++ (b ++ [x])) (b ++ x :: xs) := by
      simpa [List.append_assoc] using h2
    exact DihedralRegion.trans h1' h2'

private theorem DihedralRegion_mem_iff {r1 r2 : Region} (h : DihedralRegion r1 r2) (x : Nat) :
    x ∈ r1 ↔ x ∈ r2 := by
  induction h with
  | refl _ => exact Iff.rfl
  | rot1 a as => simp [or_comm]
  | rot1_inv as a => simp [or_comm]
  | rev r => simp
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem removeVerts_comm (u v : Nat) (r : Region) :
    removeVerts u v r = removeVerts v u r := by
  unfold removeVerts
  congr 1
  funext x
  exact Bool.and_comm _ _

private theorem DihedralRegion_removeVerts {r1 r2 : Region} (u v : Nat)
    (h : DihedralRegion r1 r2) :
    DihedralRegion (removeVerts u v r1) (removeVerts u v r2) := by
  induction h with
  | refl r => exact DihedralRegion.refl _
  | rot1 a as =>
    unfold removeVerts
    simp only [List.filter_cons, List.filter_append]
    cases ((u == 0 || a != u) && (v == 0 || a != v))
    · simp; exact DihedralRegion.refl _
    · simp; exact DihedralRegion.rot1 a _
  | rot1_inv as a =>
    unfold removeVerts
    simp only [List.filter_cons, List.filter_append]
    cases ((u == 0 || a != u) && (v == 0 || a != v))
    · simp; exact DihedralRegion.refl _
    · simp; exact DihedralRegion.rot1_inv _ a
  | rev r =>
    unfold removeVerts
    rw [List.filter_reverse]
    exact DihedralRegion.rev _
  | trans _ _ ih1 ih2 => exact DihedralRegion.trans ih1 ih2

private theorem DihedralRegion_split_step {r1 r2 : Region} (h : DihedralRegion r1 r2) :
    ∀ pre mid suf u v w, r1 = pre ++ [u] ++ mid ++ [v] ++ suf →
      ∃ pre' mid' suf' u' v',
        r2 = pre' ++ [u'] ++ mid' ++ [v'] ++ suf' ∧
        ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
        ((DihedralRegion (w :: mid) (w :: mid') ∧ DihedralRegion (w :: (suf ++ pre)) (w :: (suf' ++ pre'))) ∨
         (DihedralRegion (w :: mid) (w :: (suf' ++ pre')) ∧ DihedralRegion (w :: (suf ++ pre)) (w :: mid'))) := by
  induction h with
  | refl r =>
    intro pre mid suf u v w hr
    exact ⟨pre, mid, suf, u, v, hr, Or.inl ⟨rfl, rfl⟩,
      Or.inl ⟨DihedralRegion.refl _, DihedralRegion.refl _⟩⟩
  | rot1 x xs =>
    intro pre mid suf u v w hr
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr
      obtain ⟨hx, hxs⟩ := hr
      subst hx; subst hxs
      refine ⟨mid, suf, [], v, x, by simp [List.append_assoc], Or.inr ⟨rfl, rfl⟩,
        Or.inr ⟨by simp; exact DihedralRegion.refl _, by simp; exact DihedralRegion.refl _⟩⟩
    | cons y pre' =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨hx, hxs⟩ := hr
      subst hx; subst hxs
      refine ⟨pre', mid, suf ++ [x], u, v, by simp [List.append_assoc], Or.inl ⟨rfl, rfl⟩,
        Or.inl ⟨DihedralRegion.refl _, by simp [List.append_assoc]; exact DihedralRegion.refl _⟩⟩
  | rot1_inv xs x =>
    intro pre mid suf u v w hr
    cases hsuf : suf.reverse with
    | nil =>
      have hsuf0 : suf = [] := List.reverse_eq_nil_iff.mp hsuf
      subst hsuf0
      have hr' : xs ++ [x] = (pre ++ [u] ++ mid) ++ [v] := by simpa [List.append_assoc] using hr
      have hxs : xs = pre ++ [u] ++ mid := List.append_inj_left' hr' rfl
      have hxv : [x] = [v] := List.append_inj_right' hr' rfl
      have hxv' : x = v := (List.cons.inj hxv).1
      subst hxv'
      refine ⟨[], pre, mid, x, u, by rw [hxs]; simp [List.append_assoc], Or.inr ⟨rfl, rfl⟩,
        Or.inr ⟨by simp; exact DihedralRegion.refl _, by simp; exact DihedralRegion.refl _⟩⟩
    | cons y sufRev =>
      have hsuf1 : suf = sufRev.reverse ++ [y] := by
        have := congrArg List.reverse hsuf
        simpa [List.reverse_reverse, List.reverse_cons] using this
      subst hsuf1
      have hr' : xs ++ [x] = (pre ++ [u] ++ mid ++ [v] ++ sufRev.reverse) ++ [y] := by
        simpa [List.append_assoc] using hr
      have hxs : xs = pre ++ [u] ++ mid ++ [v] ++ sufRev.reverse := List.append_inj_left' hr' rfl
      have hxy : [x] = [y] := List.append_inj_right' hr' rfl
      have hxy' : x = y := (List.cons.inj hxy).1
      subst hxy'
      refine ⟨x :: pre, mid, sufRev.reverse, u, v, by rw [hxs]; simp [List.append_assoc],
        Or.inl ⟨rfl, rfl⟩,
        Or.inl ⟨DihedralRegion.refl _, by simp [List.append_assoc]; exact DihedralRegion.refl _⟩⟩
  | rev r =>
    intro pre mid suf u v w hr
    subst hr
    refine ⟨suf.reverse, mid.reverse, pre.reverse, v, u, by simp [List.append_assoc],
      Or.inr ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · exact DihedralRegion.trans (DihedralRegion.rev (w :: mid))
        (by simpa [List.reverse_cons] using DihedralRegion.rot1_inv mid.reverse w)
    · have hrev : (w :: (suf ++ pre)).reverse = (pre.reverse ++ suf.reverse) ++ [w] := by
        simp [List.reverse_cons, List.reverse_append]
      exact DihedralRegion.trans (DihedralRegion.rev _)
        (hrev ▸ DihedralRegion.rot1_inv (pre.reverse ++ suf.reverse) w)
  | trans _ _ ih1 ih2 =>
    intro pre mid suf u v w hr
    obtain ⟨pre1, mid1, suf1, u1, v1, hr1, huv1, hd1⟩ := ih1 pre mid suf u v w hr
    obtain ⟨pre2, mid2, suf2, u2, v2, hr2, huv2, hd2⟩ := ih2 pre1 mid1 suf1 u1 v1 w hr1
    refine ⟨pre2, mid2, suf2, u2, v2, hr2, ?_, ?_⟩
    · rcases huv1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hd1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hd2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact Or.inl ⟨ha1.trans ha2, hb1.trans hb2⟩
      · exact Or.inr ⟨ha1.trans ha2, hb1.trans hb2⟩
      · exact Or.inr ⟨ha1.trans hb2, hb1.trans ha2⟩
      · exact Or.inl ⟨ha1.trans hb2, hb1.trans ha2⟩

/-- Two positions are equal up to region permutation and dihedral equivalence on each region. -/
def DihedralPermPos (p q : Pos) : Prop :=
  ∃ p', p.Perm p' ∧ ListRel DihedralRegion p' q

private theorem DihedralPermPos.symm {p q : Pos} (h : DihedralPermPos p q) :
    DihedralPermPos q p := by
  obtain ⟨p', hperm, hfa⟩ := h
  have hrev : ListRel DihedralRegion q p' := by
    clear hperm
    induction hfa with
    | nil => exact ListRel.nil
    | cons h1 _ ih => exact ListRel.cons h1.symm ih
  suffices ∀ {a b c : Pos}, ListRel DihedralRegion a b → b.Perm c →
      ∃ a', a.Perm a' ∧ ListRel DihedralRegion a' c from
    this hrev hperm.symm
  intro a b c hfa' hbc
  induction hbc generalizing a with
  | nil =>
    cases hfa'; exact ⟨[], List.Perm.nil, ListRel.nil⟩
  | cons x _ ih =>
    cases hfa' with
    | cons h1 hrest =>
      obtain ⟨a', hpa', hfa''⟩ := ih hrest
      exact ⟨_ :: a', hpa'.cons _, ListRel.cons h1 hfa''⟩
  | swap x y l =>
    cases hfa' with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hrest2 =>
        exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, ListRel.cons h2 (ListRel.cons h1 hrest2)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨a1, hp1, hf1⟩ := ih1 hfa'
    obtain ⟨a2, hp2, hf2⟩ := ih2 hf1
    exact ⟨a2, hp1.trans hp2, hf2⟩

private theorem listRel_split {α β : Type} {R : α → β → Prop} {l1 pre suf : List α} {x : α} {l2 : List β}
    (hfa : ListRel R l1 l2) (heq : l1 = pre ++ x :: suf) :
    ∃ pre' y suf', l2 = pre' ++ y :: suf' ∧
      ListRel R pre pre' ∧ R x y ∧ ListRel R suf suf' := by
  induction pre generalizing l1 l2 with
  | nil =>
    subst heq
    cases hfa with
    | cons hxy hrest => exact ⟨[], _, _, rfl, ListRel.nil, hxy, hrest⟩
  | cons a as ih =>
    subst heq
    cases hfa with
    | cons hab hrest =>
      obtain ⟨pre', y, suf', hl2, hpre, hxy, hsuf⟩ := ih hrest rfl
      exact ⟨_ :: pre', y, suf', by simp [hl2], ListRel.cons hab hpre, hxy, hsuf⟩

private theorem FreshIn_dihedralPerm {w : Nat} {p q : Pos} (h : DihedralPermPos p q)
    (hw : FreshIn w p) : FreshIn w q := by
  obtain ⟨p', hperm, hfa⟩ := h
  have hw' := FreshIn_perm hperm hw
  refine ⟨hw'.1, ?_⟩
  intro hmem
  apply hw'.2
  rw [mem_posVerts_iff] at hmem ⊢
  obtain ⟨hw0, r2, hr2, hwr2⟩ := hmem
  have hex : ∀ {a b : Pos}, ListRel DihedralRegion a b → ∀ r2 ∈ b, ∃ r1 ∈ a, DihedralRegion r1 r2 := by
    intro a b hfa'
    induction hfa' with
    | nil => intro _ h; simp at h
    | cons h1 _ ih =>
      intro r2 hr2
      rcases List.mem_cons.mp hr2 with rfl | hr2'
      · exact ⟨_, List.mem_cons_self, h1⟩
      · obtain ⟨r1, hr1, hd⟩ := ih r2 hr2'
        exact ⟨r1, List.mem_cons_of_mem _ hr1, hd⟩
  obtain ⟨r1, hr1, hd⟩ := hex hfa r2 hr2
  exact ⟨hw0, r1, hr1, (DihedralRegion_mem_iff hd w).mpr hwr2⟩

private theorem listRel_map_removeVerts {u v : Nat} {p q : Pos}
    (h : ListRel DihedralRegion p q) :
    ListRel DihedralRegion (p.map (removeVerts u v)) (q.map (removeVerts u v)) := by
  induction h with
  | nil => exact ListRel.nil
  | cons h1 _ ih => exact ListRel.cons (DihedralRegion_removeVerts u v h1) ih

private theorem listRel_append {α β : Type} {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : ListRel R a1 b1) (h2 : ListRel R a2 b2) :
    ListRel R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact ListRel.cons hr ih

private theorem DihedralPermPos_step {p q p' : Pos} (h : DihedralPermPos p q)
    (hstep : RawStep p p') : ∃ q', RawStep q q' ∧ DihedralPermPos p' q' := by
  obtain ⟨pMid, hperm, hfa⟩ := h
  cases hstep with
  | move pPre pSuf pre mid suf u v w hw =>
    obtain ⟨mPre, mSuf, hmEq, hrestPerm⟩ := perm_split hperm rfl
    obtain ⟨qPre, rq, qSuf, hqEq, hfaPre, hfaR, hfaSuf⟩ := listRel_split hfa hmEq
    obtain ⟨pre', mid', suf', u', v', hrq, huv, hpair⟩ :=
      DihedralRegion_split_step hfaR pre mid suf u v w rfl
    have hwq : FreshIn w q := FreshIn_dihedralPerm ⟨pMid, hperm, hfa⟩ hw
    have hwq' : FreshIn w (qPre ++ (pre' ++ [u'] ++ mid' ++ [v'] ++ suf') :: qSuf) := by
      rw [← hrq, ← hqEq]; exact hwq
    let q' := qPre.map (removeVerts u' v') ++ [w :: mid', w :: (suf' ++ pre')] ++
              qSuf.map (removeVerts u' v')
    refine ⟨q', hqEq ▸ hrq ▸ RawStep.move qPre qSuf pre' mid' suf' u' v' w hwq', ?_⟩
    have hremEq : removeVerts u' v' = removeVerts u v := by
      rcases huv with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · rw [hu', hv']
      · rw [hu', hv']; funext r; exact removeVerts_comm v u r
    have hq'eq : q' = qPre.map (removeVerts u v) ++ [w :: mid', w :: (suf' ++ pre')] ++
        qSuf.map (removeVerts u v) := by
      simp [q', hremEq]
    rw [hq'eq]
    have hmapPerm : (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v)).Perm
        (mPre.map (removeVerts u v) ++ mSuf.map (removeVerts u v)) := by
      rw [← List.map_append, ← List.map_append]
      exact hrestPerm.map _
    rcases hpair with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · refine ⟨mPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ mSuf.map (removeVerts u v),
        ?_, ?_⟩
      · have h1 : (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)).Perm
            ([w :: mid, w :: (suf ++ pre)] ++ (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v))) := by
          rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
        have h2 : ([w :: mid, w :: (suf ++ pre)] ++ (mPre.map (removeVerts u v) ++ mSuf.map (removeVerts u v))).Perm
            (mPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ mSuf.map (removeVerts u v)) := by
          rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
        exact (h1.trans (List.Perm.append_left _ hmapPerm)).trans h2
      · exact listRel_append
          (listRel_append (listRel_map_removeVerts hfaPre)
            (ListRel.cons hd1 (ListRel.cons hd2 ListRel.nil)))
          (listRel_map_removeVerts hfaSuf)
    · refine ⟨mPre.map (removeVerts u v) ++ [w :: (suf ++ pre), w :: mid] ++ mSuf.map (removeVerts u v),
        ?_, ?_⟩
      · have hswap : ([w :: mid, w :: (suf ++ pre)] : Pos).Perm [w :: (suf ++ pre), w :: mid] :=
          List.Perm.swap _ _ []
        have h1 : (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)).Perm
            ([w :: mid, w :: (suf ++ pre)] ++ (pPre.map (removeVerts u v) ++ pSuf.map (removeVerts u v))) := by
          rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
        have h2 : ([w :: (suf ++ pre), w :: mid] ++ (mPre.map (removeVerts u v) ++ mSuf.map (removeVerts u v))).Perm
            (mPre.map (removeVerts u v) ++ [w :: (suf ++ pre), w :: mid] ++ mSuf.map (removeVerts u v)) := by
          rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
        exact (h1.trans (List.Perm.append hswap hmapPerm)).trans h2
      · exact listRel_append
          (listRel_append (listRel_map_removeVerts hfaPre)
            (ListRel.cons hd2 (ListRel.cons hd1 ListRel.nil)))
          (listRel_map_removeVerts hfaSuf)

theorem G_dihedralPerm {p q : Pos} (h : DihedralPermPos p q) : G p = G q := by
  symm
  rw [G_eq_iff]
  apply HasNimber_bisim DihedralPermPos ?_ ?_ h (G_spec p)
  · intro a b a' hab haa'
    exact DihedralPermPos_step hab haa'
  · intro a b b' hab hbb'
    obtain ⟨a', haa', hba'⟩ := DihedralPermPos_step hab.symm hbb'
    exact ⟨a', haa', hba'.symm⟩

theorem G_dihedral_region (pPre pSuf : Pos) {r1 r2 : Region} (h : DihedralRegion r1 r2) :
    G (pPre ++ r1 :: pSuf) = G (pPre ++ r2 :: pSuf) := by
  apply G_dihedralPerm
  refine ⟨pPre ++ r1 :: pSuf, List.Perm.refl _, ?_⟩
  have hrefl : ∀ l : Pos, ListRel DihedralRegion l l := fun l => by
    induction l with
    | nil => exact ListRel.nil
    | cons x xs ih => exact ListRel.cons (DihedralRegion.refl x) ih
  exact listRel_append (hrefl pPre) (ListRel.cons h (hrefl pSuf))

/-! #### 4.3 Dead-Region Pruning & Single-Vertex Demotion (`G_demote_dead`) -/

/-- Replace shared vertex `c` by local vertex `0` in a region. -/
def demoteC (c : Nat) (r : Region) : Region :=
  r.map (fun x => if x == c then 0 else x)

/-- Count how many times `c` occurs across all regions of `p`. -/
def countVertPos (c : Nat) (p : Pos) : Nat :=
  (p.flatMap (fun r => r.filter (· == c))).length

private theorem countVertPos_append (c : Nat) (p q : Pos) :
    countVertPos c (p ++ q) = countVertPos c p + countVertPos c q := by
  unfold countVertPos
  simp [List.flatMap_append, List.length_append]

private theorem countVertPos_map_removeVerts_le (c u v : Nat) (p : Pos) :
    countVertPos c (p.map (removeVerts u v)) ≤ countVertPos c p := by
  unfold countVertPos
  induction p with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append]
    have hr : ((removeVerts u v r).filter (· == c)).length ≤ (r.filter (· == c)).length := by
      unfold removeVerts
      rw [List.filter_filter]
      have hcomm : (fun a => (a == c) && ((u == 0 || a != u) && (v == 0 || a != v))) =
          (fun a => ((u == 0 || a != u) && (v == 0 || a != v)) && (a == c)) := by
        funext a; exact Bool.and_comm _ _
      have hsub : (r.filter (fun a => ((u == 0 || a != u) && (v == 0 || a != v)) && (a == c))) =
          (r.filter (· == c)).filter (fun a => (u == 0 || a != u) && (v == 0 || a != v)) := by
        rw [List.filter_filter]
      rw [hcomm, hsub]
      exact List.length_filter_le _ _
    omega

private theorem countVertPos_zero_not_mem {c : Nat} {p : Pos} (h : countVertPos c p = 0) :
    ∀ r ∈ p, c ∉ r := by
  intro r hr hcr
  unfold countVertPos at h
  have hmem : c ∈ p.flatMap (fun s => s.filter (· == c)) := by
    rw [List.mem_flatMap]
    exact ⟨r, hr, List.mem_filter.mpr ⟨hcr, by simp⟩⟩
  have hpos := List.length_pos_of_mem hmem
  omega

private theorem demoteC_eq_self {c : Nat} {r : Region} (hcr : c ∉ r) :
    demoteC c r = r := by
  unfold demoteC
  have h : r.map (fun x => if (x == c) = true then 0 else x) = r.map id := by
    apply List.map_congr_left
    intro x hxr
    have hne : (x == c) = false := beq_false_of_ne (fun heq => hcr (heq ▸ hxr))
    simp [hne]
  simpa using h

private theorem demoteC_removeVerts (c u v : Nat) (r : Region)
    (hcr : c ∉ r) :
    demoteC c (removeVerts u v r) =
      removeVerts (if u == c then 0 else u) (if v == c then 0 else v) (demoteC c r) := by
  have hdem_r : demoteC c r = r := demoteC_eq_self hcr
  have hdem_rm : demoteC c (removeVerts u v r) = removeVerts u v r :=
    demoteC_eq_self (fun hm => hcr (List.mem_filter.mp hm).1)
  rw [hdem_r, hdem_rm]
  unfold removeVerts
  apply List.filter_congr
  intro x hxr
  have hxne : x ≠ c := fun heq => hcr (heq ▸ hxr)
  have hu : (u == 0 || x != u) = ((if u == c then 0 else u) == 0 || x != (if u == c then 0 else u)) := by
    by_cases huc : u = c
    · subst huc; simp [hxne]
    · simp [huc]
  have hv : (v == 0 || x != v) = ((if v == c then 0 else v) == 0 || x != (if v == c then 0 else v)) := by
    by_cases hvc : v = c
    · subst hvc; simp [hxne]
    · simp [hvc]
  rw [hu, hv]

private theorem demoteC_removeVerts_ne (c u v : Nat) (r : Region)
    (hu : u ≠ c) (hv : v ≠ c) (hc : c ≠ 0) :
    demoteC c (removeVerts u v r) = removeVerts u v (demoteC c r) := by
  unfold demoteC removeVerts
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    have hcond :
        ((u == 0 || x != u) && (v == 0 || x != v)) =
        ((u == 0 || (if x == c then 0 else x) != u) && (v == 0 || (if x == c then 0 else x) != v)) := by
      by_cases hxc : x = c
      · subst hxc
        have hu1 : (x != u) = true := bne_iff_ne.mpr hu.symm
        have hv1 : (x != v) = true := bne_iff_ne.mpr hv.symm
        have hu2 : (u == 0 || 0 != u) = true := by
          by_cases hu0 : u = 0
          · subst hu0; rfl
          · simp [bne_iff_ne, Ne.symm hu0]
        have hv2 : (v == 0 || 0 != v) = true := by
          by_cases hv0 : v = 0
          · subst hv0; rfl
          · simp [bne_iff_ne, Ne.symm hv0]
        simp [hu1, hv1, hu2, hv2]
      · simp [hxc]
    rw [hcond]
    cases ((u == 0 || (if x == c then 0 else x) != u) && (v == 0 || (if x == c then 0 else x) != v))
    · exact ih
    · exact congrArg (_ :: ·) ih

private theorem map_demoteC_removeVerts (c u v : Nat) (ps : Pos)
    (hc : c ≠ 0) (h : (u = c ∨ v = c) → ∀ r ∈ ps, c ∉ r) :
    (ps.map (removeVerts u v)).map (demoteC c) =
      (ps.map (demoteC c)).map (removeVerts (if u == c then 0 else u) (if v == c then 0 else v)) := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons]
    congr 1
    · by_cases huv : u = c ∨ v = c
      · exact demoteC_removeVerts c u v r (h huv r List.mem_cons_self)
      · have hnot : u ≠ c ∧ v ≠ c := not_or.mp huv
        have hu : (u == c) = false := beq_false_of_ne hnot.1
        have hv : (v == c) = false := beq_false_of_ne hnot.2
        simp only [hu, hv, Bool.false_eq_true, ↓reduceIte]
        exact demoteC_removeVerts_ne c u v r hnot.1 hnot.2 hc
    · exact ih (fun huv r' hr' => h huv r' (List.mem_cons_of_mem _ hr'))

/-- Dropping dead regions `dead` (all length `≤ 1`) and demoting a vertex `c ≥ 1` that occurs at
most once in `rest` preserves `G`. -/
theorem G_demote_dead (c : Nat) (hc : c ≥ 1) :
    ∀ (dead rest : Pos),
      (∀ r ∈ dead, r.length ≤ 1) →
      countVertPos c rest ≤ 1 →
      G (dead ++ rest) = G (rest.map (demoteC c)) := by
  suffices ∀ n (dead rest : Pos),
      potential rest ≤ n →
      (∀ r ∈ dead, r.length ≤ 1) →
      countVertPos c rest ≤ 1 →
      G (dead ++ rest) = G (rest.map (demoteC c)) from
    fun dead rest hd hcnt => this (potential rest) dead rest (Nat.le_refl _) hd hcnt
  intro n
  induction n with
  | zero =>
    intro dead rest hpot hdead hcnt
    have hpdead : potential dead = 0 := by
      clear hpot hcnt
      induction dead with
      | nil => rfl
      | cons r rs ih =>
        have hr := hdead r List.mem_cons_self
        have ih' := ih (fun s hs => hdead s (List.mem_cons_of_mem _ hs))
        simp [potential]; omega
    have hpot_map : potential (rest.map (demoteC c)) = potential rest := by
      clear hpot hcnt
      induction rest with
      | nil => rfl
      | cons r rs ih => simp [potential, demoteC, ih]
    have h1 : G (dead ++ rest) = 0 := G_eq_zero_of_all_ne (fun q hq => by
      have := RawStep_potential_lt hq; rw [potential_append] at this; omega)
    have h2 : G (rest.map (demoteC c)) = 0 := G_eq_zero_of_all_ne (fun q hq => by
      have := RawStep_potential_lt hq; omega)
    rw [h1, h2]
  | succ n ih =>
    intro dead rest hpot hdead hcnt
    have hc0 : c ≠ 0 := by omega
    -- Forward simulation: every RawStep from (dead ++ rest) matches a RawStep from (rest.map (demoteC c))
    have hforth : ∀ p', RawStep (dead ++ rest) p' →
        ∃ q', RawStep (rest.map (demoteC c)) q' ∧ G p' = G q' := by
      intro p' hstep
      generalize hdef : dead ++ rest = dr at hstep
      cases hstep with
      | move pPre pSuf pre mid suf u v w hw =>
        -- The chosen region has length ≥ 2, so it must lie in `rest`, not `dead`!
        have hge : dead.length ≤ pPre.length := by
          by_cases h : dead.length ≤ pPre.length
          · exact h
          · exfalso
            have hlt' : pPre.length < dead.length := by omega
            have hget := congrArg (fun l => l[pPre.length]?) hdef
            dsimp only at hget
            rw [List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt',
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            have hlen := hdead dead[pPre.length] (List.getElem_mem hlt')
            rw [hget] at hlen
            simp at hlen; omega
        have hppre : pPre = dead ++ pPre.drop dead.length := by
          have htk := congrArg (List.take dead.length) hdef
          rw [List.take_left, List.take_append_of_le_length hge] at htk
          have := (List.take_append_drop dead.length pPre).symm
          rw [← htk] at this; exact this
        have hrest_eq : rest = pPre.drop dead.length ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf := by
          have hdr := congrArg (List.drop dead.length) hdef
          rw [List.drop_left, List.drop_append_of_le_length hge] at hdr
          exact hdr
        let rPre := pPre.drop dead.length
        let dead' := dead.map (removeVerts u v)
        let w' := freshVert ((dead ++ rest) ++ (rest.map (demoteC c))) + c
        have hw'_ge : w' ≥ 1 := by omega
        have hw'_ne_c : w' ≠ c := by
          have : freshVert ((dead ++ rest) ++ (rest.map (demoteC c))) ≥ 1 := by
            unfold freshVert; omega
          omega
        have hw'_not_in : ∀ p0, (∀ x ∈ posVerts p0, x ≤ maxVert ((dead ++ rest) ++ (rest.map (demoteC c)))) →
            w' ∉ posVerts p0 := by
          intro p0 hp0 hm
          have hle := hp0 w' hm
          unfold w' freshVert at hle; omega
        have hw'_dr : FreshIn w' (dead ++ rest) := by
          refine ⟨hw'_ge, hw'_not_in _ (fun x hx => ?_)⟩
          have := (le_foldl_max (posVerts ((dead ++ rest) ++ rest.map (demoteC c))) 0).2 x
            (by rw [mem_posVerts_iff] at hx ⊢; obtain ⟨h0, s, hs, hxs⟩ := hx; exact ⟨h0, s, List.mem_append_left _ hs, hxs⟩)
          exact this
        have hw'_q : FreshIn w' (rest.map (demoteC c)) := by
          refine ⟨hw'_ge, hw'_not_in _ (fun x hx => ?_)⟩
          have := (le_foldl_max (posVerts ((dead ++ rest) ++ rest.map (demoteC c))) 0).2 x
            (by rw [mem_posVerts_iff] at hx ⊢; obtain ⟨h0, s, hs, hxs⟩ := hx; exact ⟨h0, s, List.mem_append_right _ hs, hxs⟩)
          exact this
        let u' := if u == c then 0 else u
        let v' := if v == c then 0 else v
        let q' := (rPre.map (demoteC c)).map (removeVerts u' v') ++
                  [w' :: demoteC c mid, w' :: (demoteC c suf ++ demoteC c pre)] ++
                  (pSuf.map (demoteC c)).map (removeVerts u' v')
        have hq_step : RawStep (rest.map (demoteC c)) q' := by
          have hmap_rest : rest.map (demoteC c) =
              rPre.map (demoteC c) ++
              (demoteC c pre ++ [u'] ++ demoteC c mid ++ [v'] ++ demoteC c suf) :: pSuf.map (demoteC c) := by
            rw [hrest_eq]
            simp [demoteC, List.map_append, u', v', rPre]
          rw [hmap_rest] at hw'_q ⊢
          exact RawStep.move _ _ _ _ _ u' v' w' hw'_q
        refine ⟨q', hq_step, ?_⟩
        -- Rename w -> w' in p'
        let π := swapPerm w w' (by have := hw.1; omega) (by omega)
        let rest' := rPre.map (removeVerts u v) ++ [w' :: mid, w' :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)
        have hp'_ren : renamePos π.toFun
            (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)) =
            dead' ++ rest' := by
          have hnot_in : ∀ x, x ∈ posVerts (dead ++ rest) → π.toFun x = x := by
            intro x hx
            have hne1 : x ≠ w := fun heq => hw.2 (hdef ▸ heq ▸ hx)
            have hne2 : x ≠ w' := fun heq => hw'_dr.2 (heq ▸ hx)
            simp [π, swapPerm, swapNat, hne1, hne2]
          have hmap_r : ∀ s, (∀ x ∈ s, x ≠ 0 → x ∈ posVerts (dead ++ rest)) →
              renameRegion π.toFun s = s := by
            intro s hs
            induction s with
            | nil => rfl
            | cons x xs ihr =>
              simp only [renameRegion, List.map_cons]
              congr 1
              · by_cases hx0 : x = 0
                · subst hx0; exact π.map_zero
                · exact hnot_in x (hs x List.mem_cons_self hx0)
              · exact ihr (fun y hy hy0 => hs y (List.mem_cons_of_mem _ hy) hy0)
          have hmap_p : ∀ ps, (∀ s ∈ ps, ∀ x ∈ s, x ≠ 0 → x ∈ posVerts (dead ++ rest)) →
              renamePos π.toFun ps = ps := by
            intro ps hps
            induction ps with
            | nil => rfl
            | cons s ss ihr =>
              simp only [renamePos, List.map_cons]
              congr 1
              · exact hmap_r s (hps s List.mem_cons_self)
              · exact ihr (fun s' hs' => hps s' (List.mem_cons_of_mem _ hs'))
          have hpre_eq : renamePos π.toFun (pPre.map (removeVerts u v)) = pPre.map (removeVerts u v) := by
            apply hmap_p; intro s hs x hx hx0
            simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
            exact mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hdef]; simp [hs0], (List.mem_filter.mp hx).1⟩
          have hsuf_eq : renamePos π.toFun (pSuf.map (removeVerts u v)) = pSuf.map (removeVerts u v) := by
            apply hmap_p; intro s hs x hx hx0
            simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
            exact mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hdef]; simp [hs0], (List.mem_filter.mp hx).1⟩
          have hmid_eq : renameRegion π.toFun mid = mid := by
            apply hmap_r; intro x hx hx0
            exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hdef]; simp, by simp [hx]⟩
          have hsp_eq : renameRegion π.toFun (suf ++ pre) = suf ++ pre := by
            apply hmap_r; intro x hx hx0
            simp only [List.mem_append] at hx
            exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hdef]; simp, by
              rcases hx with h1 | h2
              · simp [h1]
              · simp [h2]⟩
          have hswap_w : π.toFun w = w' := by simp [π, swapPerm, swapNat]
          simp only [renamePos, List.map_append, List.map_cons, List.map_nil]
          rw [show (pPre.map (removeVerts u v)).map (renameRegion π.toFun) =
                renamePos π.toFun (pPre.map (removeVerts u v)) from rfl, hpre_eq]
          rw [show (pSuf.map (removeVerts u v)).map (renameRegion π.toFun) =
                renamePos π.toFun (pSuf.map (removeVerts u v)) from rfl, hsuf_eq]
          simp only [renameRegion, List.map_cons]
          rw [hswap_w, show mid.map π.toFun = renameRegion π.toFun mid from rfl, hmid_eq,
              show (suf ++ pre).map π.toFun = renameRegion π.toFun (suf ++ pre) from rfl, hsp_eq]
          rw [hppre, List.map_append]
          simp [dead', rest', rPre, List.append_assoc]
        -- Now show rest'.map (demoteC c) = q' and apply IH!
        have hnot_other : (u = c ∨ v = c) → ∀ s ∈ rPre ++ pSuf, c ∉ s := by
          intro huv
          have hcnt_r : ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length ≥ 1 := by
            apply List.length_pos_of_mem (a := c)
            rw [List.mem_filter]
            rcases huv with rfl | rfl
            · exact ⟨by simp, by simp⟩
            · exact ⟨by simp, by simp⟩
          have hcnt_eq : countVertPos c rest =
              countVertPos c rPre + ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length + countVertPos c pSuf := by
            rw [hrest_eq]; unfold countVertPos; dsimp only [rPre]
            simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
            omega
          have h0 : countVertPos c (rPre ++ pSuf) = 0 := by
            rw [countVertPos_append]; omega
          exact countVertPos_zero_not_mem h0
        have hrest'_map : rest'.map (demoteC c) = q' := by
          simp only [rest', q', List.map_append, List.map_cons, List.map_nil]
          rw [map_demoteC_removeVerts c u v rPre hc0 (fun huv s hs => hnot_other huv s (List.mem_append_left _ hs))]
          rw [map_demoteC_removeVerts c u v pSuf hc0 (fun huv s hs => hnot_other huv s (List.mem_append_right _ hs))]
          simp [demoteC, hw'_ne_c, List.map_append, u', v']
        have hpot' : potential rest' ≤ n := by
          have h1 := potential_map_removeVerts_le u v rPre
          have h2 := potential_map_removeVerts_le u v pSuf
          have h3 : potential rest = potential rPre + ((pre ++ [u] ++ mid ++ [v] ++ suf).length - 1) + potential pSuf := by
            rw [hrest_eq, potential_append]; dsimp only [rPre]; simp only [potential]; omega
          have h4 : potential rest' = potential (rPre.map (removeVerts u v)) +
              (mid.length + (suf.length + pre.length)) + potential (pSuf.map (removeVerts u v)) := by
            simp only [rest', potential_append, potential, List.length_cons, List.length_append]
            omega
          simp only [List.length_append, List.length_cons, List.length_nil] at h3
          omega
        have hdead' : ∀ s ∈ dead', s.length ≤ 1 := by
          intro s hs
          simp only [dead', List.mem_map] at hs
          obtain ⟨s0, hs0, rfl⟩ := hs
          exact Nat.le_trans (length_removeVerts_le u v s0) (hdead s0 hs0)
        have hcnt' : countVertPos c rest' ≤ 1 := by
          have h1 := countVertPos_map_removeVerts_le c u v rPre
          have h2 := countVertPos_map_removeVerts_le c u v pSuf
          have h3 : countVertPos c [w' :: mid, w' :: (suf ++ pre)] ≤
              ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length := by
            unfold countVertPos
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
              beq_false_of_ne hw'_ne_c, List.filter_append, List.length_append]
            cases (u == c) <;> cases (v == c) <;> simp <;> omega
          have h4 : countVertPos c rest =
              countVertPos c rPre + ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length + countVertPos c pSuf := by
            rw [hrest_eq]; unfold countVertPos; dsimp only [rPre]
            simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
            omega
          have h5 : countVertPos c rest' =
              countVertPos c (rPre.map (removeVerts u v)) +
              countVertPos c [w' :: mid, w' :: (suf ++ pre)] +
              countVertPos c (pSuf.map (removeVerts u v)) := by
            unfold rest'
            rw [countVertPos_append, countVertPos_append]
          omega
        have hih := ih dead' rest' hpot' hdead' hcnt'
        rw [hrest'_map] at hih
        rw [← G_rename π, hp'_ren, hih]
    -- Backward simulation: every RawStep from (rest.map (demoteC c)) matches a RawStep from (dead ++ rest)
    have hback : ∀ q', RawStep (rest.map (demoteC c)) q' →
        ∃ p', RawStep (dead ++ rest) p' ∧ G p' = G q' := by
      intro q' hstep
      generalize hdef : rest.map (demoteC c) = rm at hstep
      cases hstep with
      | move qPre qSuf preQ midQ sufQ uQ vQ w hw =>
        -- Lift split of rest.map (demoteC c) back to rest
        have hrest_split : ∃ rPre r rSuf,
            rest = rPre ++ r :: rSuf ∧
            rPre.map (demoteC c) = qPre ∧
            demoteC c r = preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ ∧
            rSuf.map (demoteC c) = qSuf := by
          let k := qPre.length
          have hlen_eq := congrArg List.length hdef
          simp only [List.length_map, List.length_append, List.length_cons] at hlen_eq
          have hk : k < rest.length := by omega
          have hsplit : rest = rest.take k ++ rest[k] :: rest.drop (k + 1) := by
            have h1 := List.take_append_drop k rest
            have h2 : rest.drop k = rest[k] :: rest.drop (k + 1) := by
              have hdrop := List.drop_eq_getElem_cons hk
              exact hdrop
            rw [h2] at h1; exact h1.symm
          refine ⟨rest.take k, rest[k], rest.drop (k + 1), hsplit, ?_, ?_, ?_⟩
          · have htk := congrArg (List.take k) hdef
            rw [List.take_left' (by simp [k]), ← List.map_take] at htk
            exact htk
          · have hget := congrArg (fun l => l[k]?) hdef
            dsimp only at hget
            rw [List.getElem?_map, List.getElem?_eq_getElem hk,
                List.getElem?_append_right (by simp [k]), Nat.sub_self] at hget
            simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hget
            exact hget
          · have hdr := congrArg (List.drop (k + 1)) hdef
            have hrew : qPre ++ (preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ) :: qSuf =
                (qPre ++ [preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ]) ++ qSuf := by simp [List.append_assoc]
            rw [hrew, List.drop_left' (by simp [k]), ← List.map_drop] at hdr
            exact hdr
        obtain ⟨rPre, r, rSuf, hrest_eq, hrPre_eq, hr_eq, hrSuf_eq⟩ := hrest_split
        -- Lift split of demoteC c r back to r
        have hr_split : ∃ pre mid suf u v,
            r = pre ++ [u] ++ mid ++ [v] ++ suf ∧
            demoteC c pre = preQ ∧
            (if u == c then 0 else u) = uQ ∧
            demoteC c mid = midQ ∧
            (if v == c then 0 else v) = vQ ∧
            demoteC c suf = sufQ := by
          have hlen_r := congrArg List.length hr_eq
          simp only [demoteC, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen_r
          let k1 := preQ.length
          let k2 := midQ.length
          have hk1 : k1 < r.length := by omega
          have hk2 : k1 + 1 + k2 < r.length := by omega
          have hs1 : r = r.take k1 ++ r[k1] :: r.drop (k1 + 1) := by
            have h1 := List.take_append_drop k1 r
            rw [List.drop_eq_getElem_cons hk1] at h1; exact h1.symm
          have hk2' : k2 < (r.drop (k1 + 1)).length := by simp; omega
          have hs2 : r.drop (k1 + 1) = (r.drop (k1 + 1)).take k2 ++ (r.drop (k1 + 1))[k2] :: (r.drop (k1 + 1)).drop (k2 + 1) := by
            have h1 := List.take_append_drop k2 (r.drop (k1 + 1))
            rw [List.drop_eq_getElem_cons hk2'] at h1; exact h1.symm
          refine ⟨r.take k1, (r.drop (k1 + 1)).take k2, (r.drop (k1 + 1)).drop (k2 + 1),
            r[k1], (r.drop (k1 + 1))[k2], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · conv => lhs; rw [hs1, hs2]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          · have htk := congrArg (List.take k1) hr_eq
            have hrew : preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ = preQ ++ ([uQ] ++ midQ ++ [vQ] ++ sufQ) := by
              simp [List.append_assoc]
            rw [hrew, List.take_left' (by simp [k1])] at htk
            simpa [demoteC, List.map_take] using htk
          · have hget := congrArg (fun l => l[k1]?) hr_eq
            dsimp only at hget
            have hrew : preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ = preQ ++ uQ :: (midQ ++ [vQ] ++ sufQ) := by
              simp [List.append_assoc]
            rw [hrew, List.getElem?_append_right (by simp [k1]), Nat.sub_self] at hget
            simp only [demoteC, List.getElem?_map, List.getElem?_eq_getElem hk1,
              List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hget
            exact hget
          · have hdr := congrArg (fun l => (l.drop (k1 + 1)).take k2) hr_eq
            dsimp only at hdr
            have hrew : preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ = (preQ ++ [uQ]) ++ (midQ ++ ([vQ] ++ sufQ)) := by
              simp [List.append_assoc]
            rw [hrew, List.drop_left' (by simp [k1]), List.take_left' (by simp [k2])] at hdr
            simpa [demoteC, List.map_drop, List.map_take] using hdr
          · have hget := congrArg (fun l => l[k1 + 1 + k2]?) hr_eq
            dsimp only at hget
            have hrew : preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ = (preQ ++ [uQ] ++ midQ) ++ vQ :: sufQ := by
              simp [List.append_assoc]
            have hlen1 : (preQ ++ [uQ] ++ midQ).length = k1 + 1 + k2 := by simp [k1, k2]; omega
            rw [hrew, List.getElem?_append_right (by omega), hlen1, Nat.sub_self] at hget
            simp only [demoteC, List.getElem?_map, List.getElem?_eq_getElem hk2,
              List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hget
            simpa [List.getElem_drop] using hget
          · have hdr := congrArg (List.drop (k1 + 1 + k2 + 1)) hr_eq
            have hrew : preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ = (preQ ++ [uQ] ++ midQ ++ [vQ]) ++ sufQ := by
              simp [List.append_assoc]
            have hlen1 : (preQ ++ [uQ] ++ midQ ++ [vQ]).length = k1 + 1 + k2 + 1 := by simp [k1, k2]; omega
            rw [hrew, List.drop_left' hlen1] at hdr
            simpa [demoteC, List.map_drop, List.drop_drop, Nat.add_assoc] using hdr
        obtain ⟨pre, mid, suf, u, v, hr_sp, hpreQ, huQ, hmidQ, hvQ, hsufQ⟩ := hr_split
        -- Pick w' fresh in dead ++ rest and rest.map (demoteC c) and ≠ c
        let w' := freshVert ((dead ++ rest) ++ (rest.map (demoteC c))) + c
        have hw'_ge : w' ≥ 1 := by omega
        have hw'_ne_c : w' ≠ c := by
          have : freshVert ((dead ++ rest) ++ (rest.map (demoteC c))) ≥ 1 := by unfold freshVert; omega
          omega
        have hw'_dr : FreshIn w' (dead ++ rest) := by
          refine ⟨hw'_ge, fun hm => ?_⟩
          have hle := (le_foldl_max (posVerts ((dead ++ rest) ++ rest.map (demoteC c))) 0).2 w'
            (by rw [mem_posVerts_iff] at hm ⊢; obtain ⟨h0, s, hs, hws⟩ := hm; exact ⟨h0, s, List.mem_append_left _ hs, hws⟩)
          have hlt : maxVert ((dead ++ rest) ++ rest.map (demoteC c)) < w' := by
            unfold w' freshVert; omega
          unfold maxVert at hlt; omega
        have hw'_q : FreshIn w' (rest.map (demoteC c)) := by
          refine ⟨hw'_ge, fun hm => ?_⟩
          have hle := (le_foldl_max (posVerts ((dead ++ rest) ++ rest.map (demoteC c))) 0).2 w'
            (by rw [mem_posVerts_iff] at hm ⊢; obtain ⟨h0, s, hs, hws⟩ := hm; exact ⟨h0, s, List.mem_append_right _ hs, hws⟩)
          have hlt : maxVert ((dead ++ rest) ++ rest.map (demoteC c)) < w' := by
            unfold w' freshVert; omega
          unfold maxVert at hlt; omega
        let dead' := dead.map (removeVerts u v)
        let rest' := rPre.map (removeVerts u v) ++ [w' :: mid, w' :: (suf ++ pre)] ++ rSuf.map (removeVerts u v)
        have hp_step : RawStep (dead ++ rest) (dead' ++ rest') := by
          have hrew : dead ++ rest = (dead ++ rPre) ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: rSuf := by
            rw [hrest_eq, hr_sp]; simp [List.append_assoc]
          have h1 := RawStep.move (dead ++ rPre) rSuf pre mid suf u v w' (hrew ▸ hw'_dr)
          rw [← hrew] at h1
          simpa [dead', rest', List.map_append, List.append_assoc] using h1
        refine ⟨dead' ++ rest', hp_step, ?_⟩
        -- By IH, G (dead' ++ rest') = G (rest'.map (demoteC c)), and rest'.map (demoteC c) is swap(w,w') of q'!
        have hnot_other : (u = c ∨ v = c) → ∀ s ∈ rPre ++ rSuf, c ∉ s := by
          intro huv
          have hcnt_r : ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length ≥ 1 := by
            apply List.length_pos_of_mem (a := c); rw [List.mem_filter]
            rcases huv with rfl | rfl
            · exact ⟨by simp, by simp⟩
            · exact ⟨by simp, by simp⟩
          have hcnt_eq : countVertPos c rest =
              countVertPos c rPre + ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length + countVertPos c rSuf := by
            rw [hrest_eq, hr_sp]; unfold countVertPos
            simp only [List.flatMap_append, List.flatMap_cons, List.length_append]; omega
          have h0 : countVertPos c (rPre ++ rSuf) = 0 := by rw [countVertPos_append]; omega
          exact countVertPos_zero_not_mem h0
        have hpot' : potential rest' ≤ n := by
          have h1 := potential_map_removeVerts_le u v rPre
          have h2 := potential_map_removeVerts_le u v rSuf
          have h3 : potential rest = potential rPre + ((pre ++ [u] ++ mid ++ [v] ++ suf).length - 1) + potential rSuf := by
            rw [hrest_eq, hr_sp, potential_append]; simp only [potential]; omega
          have h4 : potential rest' = potential (rPre.map (removeVerts u v)) +
              (mid.length + (suf.length + pre.length)) + potential (rSuf.map (removeVerts u v)) := by
            simp only [rest', potential_append, potential, List.length_cons, List.length_append]; omega
          simp only [List.length_append, List.length_cons, List.length_nil] at h3
          omega
        have hdead' : ∀ s ∈ dead', s.length ≤ 1 := by
          intro s hs; simp only [dead', List.mem_map] at hs
          obtain ⟨s0, hs0, rfl⟩ := hs
          exact Nat.le_trans (length_removeVerts_le u v s0) (hdead s0 hs0)
        have hcnt' : countVertPos c rest' ≤ 1 := by
          have h1 := countVertPos_map_removeVerts_le c u v rPre
          have h2 := countVertPos_map_removeVerts_le c u v rSuf
          have h3 : countVertPos c [w' :: mid, w' :: (suf ++ pre)] ≤
              ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length := by
            unfold countVertPos
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
              beq_false_of_ne hw'_ne_c, List.filter_append, List.length_append]
            cases (u == c) <;> cases (v == c) <;> simp <;> omega
          have h4 : countVertPos c rest =
              countVertPos c rPre + ((pre ++ [u] ++ mid ++ [v] ++ suf).filter (· == c)).length + countVertPos c rSuf := by
            rw [hrest_eq, hr_sp]; unfold countVertPos
            simp only [List.flatMap_append, List.flatMap_cons, List.length_append]; omega
          have h5 : countVertPos c rest' =
              countVertPos c (rPre.map (removeVerts u v)) +
              countVertPos c [w' :: mid, w' :: (suf ++ pre)] +
              countVertPos c (rSuf.map (removeVerts u v)) := by
            unfold rest'
            rw [countVertPos_append, countVertPos_append]
          omega
        have hih := ih dead' rest' hpot' hdead' hcnt'
        rw [hih]
        have hrest'_map : rest'.map (demoteC c) =
            qPre.map (removeVerts uQ vQ) ++ [w' :: midQ, w' :: (sufQ ++ preQ)] ++ qSuf.map (removeVerts uQ vQ) := by
          simp only [rest', List.map_append, List.map_cons, List.map_nil]
          rw [map_demoteC_removeVerts c u v rPre hc0 (fun huv s hs => hnot_other huv s (List.mem_append_left _ hs))]
          rw [map_demoteC_removeVerts c u v rSuf hc0 (fun huv s hs => hnot_other huv s (List.mem_append_right _ hs))]
          rw [hrPre_eq, hrSuf_eq, huQ, hvQ]
          have hdm1 : demoteC c (w' :: mid) = w' :: midQ := by
            rw [← hmidQ]; unfold demoteC; simp [hw'_ne_c]
          have hdm2 : demoteC c (w' :: (suf ++ pre)) = w' :: (sufQ ++ preQ) := by
            rw [← hsufQ, ← hpreQ]; unfold demoteC; simp [hw'_ne_c, List.map_append]
          rw [hdm1, hdm2]
        rw [hrest'_map]
        let π := swapPerm w w' (by have := hw.1; omega) (by omega)
        have hren : renamePos π.toFun
            (qPre.map (removeVerts uQ vQ) ++ [w :: midQ, w :: (sufQ ++ preQ)] ++ qSuf.map (removeVerts uQ vQ)) =
            qPre.map (removeVerts uQ vQ) ++ [w' :: midQ, w' :: (sufQ ++ preQ)] ++ qSuf.map (removeVerts uQ vQ) := by
          have hnot_in : ∀ x, x ∈ posVerts (rest.map (demoteC c)) → π.toFun x = x := by
            intro x hx
            have hne1 : x ≠ w := fun heq => hw.2 (hdef ▸ heq ▸ hx)
            have hne2 : x ≠ w' := fun heq => hw'_q.2 (heq ▸ hx)
            simp [π, swapPerm, swapNat, hne1, hne2]
          have hmap_r : ∀ s, (∀ x ∈ s, x ≠ 0 → x ∈ posVerts (rest.map (demoteC c))) →
              renameRegion π.toFun s = s := by
            intro s hs
            induction s with
            | nil => rfl
            | cons x xs ihr =>
              simp only [renameRegion, List.map_cons]
              congr 1
              · by_cases hx0 : x = 0
                · subst hx0; exact π.map_zero
                · exact hnot_in x (hs x List.mem_cons_self hx0)
              · exact ihr (fun y hy hy0 => hs y (List.mem_cons_of_mem _ hy) hy0)
          have hmap_p : ∀ ps, (∀ s ∈ ps, ∀ x ∈ s, x ≠ 0 → x ∈ posVerts (rest.map (demoteC c))) →
              renamePos π.toFun ps = ps := by
            intro ps hps
            induction ps with
            | nil => rfl
            | cons s ss ihr =>
              simp only [renamePos, List.map_cons]
              congr 1
              · exact hmap_r s (hps s List.mem_cons_self)
              · exact ihr (fun s' hs' => hps s' (List.mem_cons_of_mem _ hs'))
          have hpre_eq : renamePos π.toFun (qPre.map (removeVerts uQ vQ)) = qPre.map (removeVerts uQ vQ) := by
            apply hmap_p; intro s hs x hx hx0
            simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
            exact mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hdef]; simp [hs0], (List.mem_filter.mp hx).1⟩
          have hsuf_eq : renamePos π.toFun (qSuf.map (removeVerts uQ vQ)) = qSuf.map (removeVerts uQ vQ) := by
            apply hmap_p; intro s hs x hx hx0
            simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
            exact mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hdef]; simp [hs0], (List.mem_filter.mp hx).1⟩
          have hmid_eq : renameRegion π.toFun midQ = midQ := by
            apply hmap_r; intro x hx hx0
            exact mem_posVerts_iff.mpr ⟨hx0, preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ, by rw [hdef]; simp, by simp [hx]⟩
          have hsp_eq : renameRegion π.toFun (sufQ ++ preQ) = sufQ ++ preQ := by
            apply hmap_r; intro x hx hx0
            simp only [List.mem_append] at hx
            exact mem_posVerts_iff.mpr ⟨hx0, preQ ++ [uQ] ++ midQ ++ [vQ] ++ sufQ, by rw [hdef]; simp, by
              rcases hx with h1 | h2
              · simp [h1]
              · simp [h2]⟩
          have hswap_w : π.toFun w = w' := by simp [π, swapPerm, swapNat]
          simp only [renamePos, List.map_append, List.map_cons, List.map_nil]
          rw [show (qPre.map (removeVerts uQ vQ)).map (renameRegion π.toFun) =
                renamePos π.toFun (qPre.map (removeVerts uQ vQ)) from rfl, hpre_eq]
          rw [show (qSuf.map (removeVerts uQ vQ)).map (renameRegion π.toFun) =
                renamePos π.toFun (qSuf.map (removeVerts uQ vQ)) from rfl, hsuf_eq]
          simp only [renameRegion, List.map_cons]
          rw [hswap_w, show midQ.map π.toFun = renameRegion π.toFun midQ from rfl, hmid_eq,
              show (sufQ ++ preQ).map π.toFun = renameRegion π.toFun (sufQ ++ preQ) from rfl, hsp_eq]
        rw [← hren, G_rename]
    -- Combine forward and backward simulations to conclude G (dead ++ rest) = G (rest.map (demoteC c))
    symm
    rw [G_eq_iff]
    cases hpN : G_spec (dead ++ rest) with
    | mk f g avoid_nim avoid_ne cover_mem cover_nim =>
      classical
      let g' : Nat → Pos := fun j =>
        if hj : j < G (dead ++ rest) then (hforth (g j) (cover_mem j hj)).choose else []
      refine HasNimber.mk G g' (fun q' _ => G_spec q') ?_ ?_ ?_
      · intro q' hqq'
        obtain ⟨p', hpp', hgeq⟩ := hback q' hqq'
        have hfp' : f p' = G p' := HasNimber_unique (avoid_nim p' hpp') (G_spec p')
        intro hq'eq
        exact avoid_ne p' hpp' (hfp'.trans (hgeq.trans hq'eq))
      · intro j hj
        simp only [g', dif_pos hj]
        exact (hforth (g j) (cover_mem j hj)).choose_spec.1
      · intro j hj
        simp only [g', dif_pos hj]
        have hspec := (hforth (g j) (cover_mem j hj)).choose_spec
        have hgj : G (g j) = j := G_eq_iff.mpr (cover_nim j hj)
        exact G_eq_iff.mp (hspec.2.symm.trans hgj)

/-! #### 4.4 Sprague–Grundy Disjunctive Sum Theorem (`G (p ++ q) = G p ^^^ G q`) -/

private theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  have h : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := Nat.shiftRight_xor_distrib
  simpa [Nat.shiftRight_eq_div_pow] using h

private theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h1 : (a ^^^ b) % 2 = (a ^^^ b) &&& 1 := by rw [Nat.and_one_is_mod]
  have h2 : a % 2 = a &&& 1 := by rw [Nat.and_one_is_mod]
  have h3 : b % 2 = b &&& 1 := by rw [Nat.and_one_is_mod]
  rw [h1, h2, h3]
  exact Nat.and_xor_distrib_right

private theorem xor_mod_lt_two (x y : Nat) (hx : x < 2) (hy : y < 2) : x ^^^ y < 2 := by
  match x, y with
  | 0, 0 => decide
  | 0, 1 => decide
  | 1, 0 => decide
  | 1, 1 => decide

private theorem xor_lt_cases : ∀ a b j : Nat, j < a ^^^ b → j ^^^ b < a ∨ j ^^^ a < b := by
  suffices ∀ n a b j, a + b + j ≤ n → j < a ^^^ b → j ^^^ b < a ∨ j ^^^ a < b from
    fun a b j h => this (a + b + j) a b j (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro a b j h hlt
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp at hlt
  | succ n ih =>
    intro a b j hsum hlt
    have ha := Nat.div_add_mod a 2
    have hb := Nat.div_add_mod b 2
    have hj := Nat.div_add_mod j 2
    have hab := Nat.div_add_mod (a ^^^ b) 2
    have hjb := Nat.div_add_mod (j ^^^ b) 2
    have hja := Nat.div_add_mod (j ^^^ a) 2
    rw [xor_div_two, xor_mod_two] at hab hjb hja
    have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
    have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
    have hj2 : j % 2 < 2 := Nat.mod_lt j (by omega)
    by_cases hdiv : j / 2 < (a / 2) ^^^ (b / 2)
    · have hle : a / 2 + b / 2 + j / 2 ≤ n := by omega
      rcases ih (a / 2) (b / 2) (j / 2) hle hdiv with h1 | h2
      · left
        have hjb2 := xor_mod_lt_two (j % 2) (b % 2) hj2 hb2
        omega
      · right
        have hja2 := xor_mod_lt_two (j % 2) (a % 2) hj2 ha2
        omega
    · have hmod_ab := xor_mod_lt_two (a % 2) (b % 2) ha2 hb2
      have hdiv_eq : j / 2 = (a / 2) ^^^ (b / 2) := by omega
      have hmod_lt : j % 2 < (a % 2) ^^^ (b % 2) := by omega
      have hjb_div : (j / 2) ^^^ (b / 2) = a / 2 := by
        rw [hdiv_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hja_div : (j / 2) ^^^ (a / 2) = b / 2 := by
        rw [hdiv_eq, Nat.xor_comm (a / 2) (b / 2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hcases : (a % 2 = 1 ∧ b % 2 = 0 ∧ j % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1 ∧ j % 2 = 0) := by
        generalize ha' : a % 2 = x at ha2 hmod_lt
        generalize hb' : b % 2 = y at hb2 hmod_lt
        generalize hj' : j % 2 = z at hj2 hmod_lt
        match x, y, z with
        | 0, 0, 0 => simp at hmod_lt
        | 0, 0, 1 => simp at hmod_lt
        | 0, 1, 0 => right; exact ⟨rfl, rfl, rfl⟩
        | 0, 1, 1 => simp at hmod_lt
        | 1, 0, 0 => left; exact ⟨rfl, rfl, rfl⟩
        | 1, 0, 1 => simp at hmod_lt
        | 1, 1, 0 => simp at hmod_lt
        | 1, 1, 1 => simp at hmod_lt
      rcases hcases with ⟨ha1, hb0, hj0⟩ | ⟨ha0, hb1, hj0⟩
      · left; rw [hjb_div, hj0, hb0] at hjb; simp at hjb; omega
      · right; rw [hja_div, hj0, ha0] at hja; simp at hja; omega

private theorem xor_cancel_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1

private theorem xor_cancel_left {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact xor_cancel_right h

private theorem removeVerts_of_not_mem (u v : Nat) (r : Region)
    (hu : u ≠ 0 → u ∉ r) (hv : v ≠ 0 → v ∉ r) :
    removeVerts u v r = r := by
  unfold removeVerts
  rw [List.filter_eq_self]
  intro x hxr
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · by_cases hu0 : u = 0
    · left; exact hu0
    · right; intro heq; subst heq; exact hu hu0 hxr
  · by_cases hv0 : v = 0
    · left; exact hv0
    · right; intro heq; subst heq; exact hv hv0 hxr

private theorem map_removeVerts_disjoint {q : Pos} {u v : Nat}
    (hu : u ≠ 0 → u ∉ posVerts q) (hv : v ≠ 0 → v ∉ posVerts q) :
    q.map (removeVerts u v) = q := by
  induction q with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons]
    congr 1
    · apply removeVerts_of_not_mem
      · intro hu0 hur; exact hu hu0 (mem_posVerts_iff.mpr ⟨hu0, r, List.mem_cons_self, hur⟩)
      · intro hv0 hvr; exact hv hv0 (mem_posVerts_iff.mpr ⟨hv0, r, List.mem_cons_self, hvr⟩)
    · apply ih
      · intro hu0 hmem
        apply hu hu0
        rw [mem_posVerts_iff] at hmem ⊢
        obtain ⟨_, r', hr', hur'⟩ := hmem
        exact ⟨hu0, r', List.mem_cons_of_mem _ hr', hur'⟩
      · intro hv0 hmem
        apply hv hv0
        rw [mem_posVerts_iff] at hmem ⊢
        obtain ⟨_, r', hr', hvr'⟩ := hmem
        exact ⟨hv0, r', List.mem_cons_of_mem _ hr', hvr'⟩

private theorem DisjointVerts_symm {p q : Pos} (h : DisjointVerts p q) : DisjointVerts q p :=
  fun v hvq hvp => h v hvp hvq

private theorem RawStep_append_cases {p q r : Pos} (hd : DisjointVerts p q)
    (hstep : RawStep (p ++ q) r) :
    (∃ p', RawStep p p' ∧ DisjointVerts p' q ∧ r = p' ++ q) ∨
    (∃ q', RawStep q q' ∧ DisjointVerts p q' ∧ r = p ++ q') := by
  generalize heq : p ++ q = pq at hstep
  cases hstep with
  | move pPre pSuf pre mid suf u v w hw =>
    by_cases hlen : pPre.length < p.length
    · have hsplit_p : p = pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: (p.drop (pPre.length + 1)) := by
        have htk := congrArg (List.take pPre.length) heq
        have htk' : p.take pPre.length = pPre := by
          rw [List.take_append_of_le_length (by omega), List.take_left] at htk
          exact htk
        have hget := congrArg (fun l => l[pPre.length]?) heq
        dsimp only at hget
        rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        have ha := (List.take_append_drop pPre.length p).symm
        rw [List.drop_eq_getElem_cons hlen, htk', hget] at ha
        exact ha
      have hpsuf : pSuf = p.drop (pPre.length + 1) ++ q := by
        have hdr := congrArg (List.drop (pPre.length + 1)) heq
        rw [List.drop_append_of_le_length (by omega)] at hdr
        have hrew : (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf).drop (pPre.length + 1) = pSuf := by
          have h1 : pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf =
              (pPre ++ [pre ++ [u] ++ mid ++ [v] ++ suf]) ++ pSuf := by simp [List.append_assoc]
          rw [h1, List.drop_left' (by simp)]
        rw [hrew] at hdr
        exact hdr.symm
      have hw_p : FreshIn w p := by
        refine ⟨hw.1, fun hm => hw.2 ?_⟩
        rw [← heq]; rw [mem_posVerts_iff] at hm ⊢
        obtain ⟨h0, s, hs, hws⟩ := hm
        exact ⟨h0, s, List.mem_append_left _ hs, hws⟩
      have hu_q : u ≠ 0 → u ∉ posVerts q := fun hu0 =>
        hd u (mem_posVerts_iff.mpr ⟨hu0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_p]; simp, by simp⟩)
      have hv_q : v ≠ 0 → v ∉ posVerts q := fun hv0 =>
        hd v (mem_posVerts_iff.mpr ⟨hv0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_p]; simp, by simp⟩)
      let p' := pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++
                (p.drop (pPre.length + 1)).map (removeVerts u v)
      left
      refine ⟨p', hsplit_p ▸ RawStep.move pPre (p.drop (pPre.length + 1)) pre mid suf u v w (hsplit_p ▸ hw_p), ?_, ?_⟩
      · intro x hxp' hxq
        rw [mem_posVerts_iff] at hxp'
        obtain ⟨hx0, s, hs, hxs⟩ := hxp'
        simp only [p', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with (⟨s0, hs0, rfl⟩ | (rfl | rfl)) | ⟨s0, hs0, rfl⟩
        · exact hd x (mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hsplit_p]; simp [hs0], (List.mem_filter.mp hxs).1⟩) hxq
        · rcases List.mem_cons.mp hxs with rfl | hxm
          · apply hw.2; rw [← heq]; rw [mem_posVerts_iff] at hxq ⊢
            obtain ⟨_, t, ht, hxt⟩ := hxq; exact ⟨hx0, t, List.mem_append_right _ ht, hxt⟩
          · exact hd x (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_p]; simp, by simp [hxm]⟩) hxq
        · rcases List.mem_cons.mp hxs with rfl | hxm
          · apply hw.2; rw [← heq]; rw [mem_posVerts_iff] at hxq ⊢
            obtain ⟨_, t, ht, hxt⟩ := hxq; exact ⟨hx0, t, List.mem_append_right _ ht, hxt⟩
          · simp only [List.mem_append] at hxm
            exact hd x (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_p]; simp, by
              rcases hxm with h1 | h2
              · simp [h1]
              · simp [h2]⟩) hxq
        · exact hd x (mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hsplit_p]; simp [hs0], (List.mem_filter.mp hxs).1⟩) hxq
      · rw [hpsuf, List.map_append, map_removeVerts_disjoint hu_q hv_q]
        simp [p', List.append_assoc]
    · have hge : p.length ≤ pPre.length := by omega
      have hppre : pPre = p ++ pPre.drop p.length := by
        have htk := congrArg (List.take p.length) heq
        rw [List.take_left, List.take_append_of_le_length hge] at htk
        have := (List.take_append_drop p.length pPre).symm
        rw [← htk] at this
        exact this
      have hsplit_q : q = pPre.drop p.length ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf := by
        have hdr := congrArg (List.drop p.length) heq
        rw [List.drop_left, List.drop_append_of_le_length hge] at hdr
        exact hdr
      have hw_q : FreshIn w q := by
        refine ⟨hw.1, fun hm => hw.2 ?_⟩
        rw [← heq]; rw [mem_posVerts_iff] at hm ⊢
        obtain ⟨h0, s, hs, hws⟩ := hm
        exact ⟨h0, s, List.mem_append_right _ hs, hws⟩
      have hu_p : u ≠ 0 → u ∉ posVerts p := fun hu0 =>
        DisjointVerts_symm hd u (mem_posVerts_iff.mpr ⟨hu0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_q]; simp, by simp⟩)
      have hv_p : v ≠ 0 → v ∉ posVerts p := fun hv0 =>
        DisjointVerts_symm hd v (mem_posVerts_iff.mpr ⟨hv0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_q]; simp, by simp⟩)
      let q' := (pPre.drop p.length).map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++
                pSuf.map (removeVerts u v)
      right
      refine ⟨q', hsplit_q ▸ RawStep.move (pPre.drop p.length) pSuf pre mid suf u v w (hsplit_q ▸ hw_q), ?_, ?_⟩
      · intro x hxp hxq'
        rw [mem_posVerts_iff] at hxq'
        obtain ⟨hx0, s, hs, hxs⟩ := hxq'
        simp only [q', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with (⟨s0, hs0, rfl⟩ | (rfl | rfl)) | ⟨s0, hs0, rfl⟩
        · exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hsplit_q]; simp [hs0], (List.mem_filter.mp hxs).1⟩)
        · rcases List.mem_cons.mp hxs with rfl | hxm
          · apply hw.2; rw [← heq]; rw [mem_posVerts_iff] at hxp ⊢
            obtain ⟨_, t, ht, hxt⟩ := hxp; exact ⟨hx0, t, List.mem_append_left _ ht, hxt⟩
          · exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_q]; simp, by simp [hxm]⟩)
        · rcases List.mem_cons.mp hxs with rfl | hxm
          · apply hw.2; rw [← heq]; rw [mem_posVerts_iff] at hxp ⊢
            obtain ⟨_, t, ht, hxt⟩ := hxp; exact ⟨hx0, t, List.mem_append_left _ ht, hxt⟩
          · simp only [List.mem_append] at hxm
            exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by rw [hsplit_q]; simp, by
              rcases hxm with h1 | h2
              · simp [h1]
              · simp [h2]⟩)
        · exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, s0, by rw [hsplit_q]; simp [hs0], (List.mem_filter.mp hxs).1⟩)
      · rw [hppre, List.map_append, map_removeVerts_disjoint hu_p hv_p]
        simp [q', List.append_assoc]

private theorem RawStep_append_left {p q p' : Pos} (hd : DisjointVerts p q)
    (hstep : RawStep p p') :
    ∃ p'', RawStep (p ++ q) (p'' ++ q) ∧ DisjointVerts p'' q ∧ G p'' = G p' := by
  cases hstep with
  | move pPre pSuf pre mid suf u v w hw =>
    let w' := freshVert (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf ++ q)
    have hw'_all : FreshIn w' (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf ++ q) := freshVert_fresh _
    have hw'_eq : FreshIn w' (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: (pSuf ++ q)) := by
      simpa [List.append_assoc] using hw'_all
    have hu_q : u ≠ 0 → u ∉ posVerts q := fun hu0 =>
      hd u (mem_posVerts_iff.mpr ⟨hu0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp⟩)
    have hv_q : v ≠ 0 → v ∉ posVerts q := fun hv0 =>
      hd v (mem_posVerts_iff.mpr ⟨hv0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp⟩)
    let p'' := pPre.map (removeVerts u v) ++ [w' :: mid, w' :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)
    have hstep_pq : RawStep (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf ++ q) (p'' ++ q) := by
      have h1 := RawStep.move pPre (pSuf ++ q) pre mid suf u v w' hw'_eq
      rw [List.map_append, map_removeVerts_disjoint (q := q) hu_q hv_q] at h1
      simpa [p'', List.append_assoc] using h1
    refine ⟨p'', hstep_pq, ?_, ?_⟩
    · intro x hxp'' hxq
      rw [mem_posVerts_iff] at hxp''
      obtain ⟨hx0, s, hs, hxs⟩ := hxp''
      simp only [p'', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (⟨s0, hs0, rfl⟩ | (rfl | rfl)) | ⟨s0, hs0, rfl⟩
      · exact hd x (mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hxs).1⟩) hxq
      · rcases List.mem_cons.mp hxs with rfl | hxm
        · apply hw'_all.2; rw [mem_posVerts_iff] at hxq ⊢
          obtain ⟨_, t, ht, hxt⟩ := hxq; exact ⟨hx0, t, List.mem_append_right _ ht, hxt⟩
        · exact hd x (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp [hxm]⟩) hxq
      · rcases List.mem_cons.mp hxs with rfl | hxm
        · apply hw'_all.2; rw [mem_posVerts_iff] at hxq ⊢
          obtain ⟨_, t, ht, hxt⟩ := hxq; exact ⟨hx0, t, List.mem_append_right _ ht, hxt⟩
        · simp only [List.mem_append] at hxm
          exact hd x (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by
            rcases hxm with h1 | h2
            · simp [h1]
            · simp [h2]⟩) hxq
      · exact hd x (mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hxs).1⟩) hxq
    · let π := swapPerm w w' (by have := hw.1; omega) (by have := hw'_all.1; omega)
      have hw'_p : FreshIn w' (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) := by
        refine ⟨hw'_all.1, fun hm => hw'_all.2 ?_⟩
        rw [mem_posVerts_iff] at hm ⊢
        obtain ⟨h0, s, hs, hws⟩ := hm
        exact ⟨h0, s, List.mem_append_left _ hs, hws⟩
      have hren : renamePos π.toFun
          (pPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ pSuf.map (removeVerts u v)) = p'' := by
        have hnot_in : ∀ x, x ∈ posVerts (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf) →
            π.toFun x = x := by
          intro x hx
          have hne1 : x ≠ w := fun heq => hw.2 (heq ▸ hx)
          have hne2 : x ≠ w' := fun heq => hw'_p.2 (heq ▸ hx)
          simp [π, swapPerm, swapNat, hne1, hne2]
        have hmap_r : ∀ s, (∀ x ∈ s, x ≠ 0 → x ∈ posVerts (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)) →
            renameRegion π.toFun s = s := by
          intro s hs
          induction s with
          | nil => rfl
          | cons x xs ihr =>
            simp only [renameRegion, List.map_cons]
            congr 1
            · by_cases hx0 : x = 0
              · subst hx0; exact π.map_zero
              · exact hnot_in x (hs x List.mem_cons_self hx0)
            · exact ihr (fun y hy hy0 => hs y (List.mem_cons_of_mem _ hy) hy0)
        have hmap_p : ∀ ps, (∀ s ∈ ps, ∀ x ∈ s, x ≠ 0 → x ∈ posVerts (pPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: pSuf)) →
            renamePos π.toFun ps = ps := by
          intro ps hps
          induction ps with
          | nil => rfl
          | cons s ss ihr =>
            simp only [renamePos, List.map_cons]
            congr 1
            · exact hmap_r s (hps s List.mem_cons_self)
            · exact ihr (fun s' hs' => hps s' (List.mem_cons_of_mem _ hs'))
        have hpre_eq : renamePos π.toFun (pPre.map (removeVerts u v)) = pPre.map (removeVerts u v) := by
          apply hmap_p; intro s hs x hx hx0
          simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
          exact mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hx).1⟩
        have hsuf_eq : renamePos π.toFun (pSuf.map (removeVerts u v)) = pSuf.map (removeVerts u v) := by
          apply hmap_p; intro s hs x hx hx0
          simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
          exact mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hx).1⟩
        have hmid_eq : renameRegion π.toFun mid = mid := by
          apply hmap_r; intro x hx hx0
          exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp [hx]⟩
        have hsp_eq : renameRegion π.toFun (suf ++ pre) = suf ++ pre := by
          apply hmap_r; intro x hx hx0
          simp only [List.mem_append] at hx
          exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by
            rcases hx with h1 | h2
            · simp [h1]
            · simp [h2]⟩
        have hswap_w : π.toFun w = w' := by simp [π, swapPerm, swapNat]
        simp only [p'', renamePos, List.map_append, List.map_cons, List.map_nil]
        rw [show (pPre.map (removeVerts u v)).map (renameRegion π.toFun) =
              renamePos π.toFun (pPre.map (removeVerts u v)) from rfl, hpre_eq]
        rw [show (pSuf.map (removeVerts u v)).map (renameRegion π.toFun) =
              renamePos π.toFun (pSuf.map (removeVerts u v)) from rfl, hsuf_eq]
        simp only [renameRegion, List.map_cons]
        rw [hswap_w, show mid.map π.toFun = renameRegion π.toFun mid from rfl, hmid_eq,
            show (suf ++ pre).map π.toFun = renameRegion π.toFun (suf ++ pre) from rfl, hsp_eq]
      rw [← hren, G_rename]

private theorem RawStep_append_right {p q q' : Pos} (hd : DisjointVerts p q)
    (hstep : RawStep q q') :
    ∃ q'', RawStep (p ++ q) (p ++ q'') ∧ DisjointVerts p q'' ∧ G q'' = G q' := by
  cases hstep with
  | move qPre qSuf pre mid suf u v w hw =>
    let w' := freshVert (p ++ (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf))
    have hw'_all : FreshIn w' (p ++ (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf)) := freshVert_fresh _
    have hw'_eq : FreshIn w' ((p ++ qPre) ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf) := by
      simpa [List.append_assoc] using hw'_all
    have hu_p : u ≠ 0 → u ∉ posVerts p := fun hu0 =>
      DisjointVerts_symm hd u (mem_posVerts_iff.mpr ⟨hu0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp⟩)
    have hv_p : v ≠ 0 → v ∉ posVerts p := fun hv0 =>
      DisjointVerts_symm hd v (mem_posVerts_iff.mpr ⟨hv0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp⟩)
    let q''2 := qPre.map (removeVerts u v) ++ [w' :: mid, w' :: (suf ++ pre)] ++ qSuf.map (removeVerts u v)
    have hstep_pq : RawStep (p ++ (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf)) (p ++ q''2) := by
      have h1 := RawStep.move (p ++ qPre) qSuf pre mid suf u v w' hw'_eq
      rw [List.map_append, map_removeVerts_disjoint (q := p) hu_p hv_p] at h1
      simpa [q''2, List.append_assoc] using h1
    refine ⟨q''2, hstep_pq, ?_, ?_⟩
    · intro x hxp hxq''
      rw [mem_posVerts_iff] at hxq''
      obtain ⟨hx0, s, hs, hxs⟩ := hxq''
      simp only [q''2, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (⟨s0, hs0, rfl⟩ | (rfl | rfl)) | ⟨s0, hs0, rfl⟩
      · exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hxs).1⟩)
      · rcases List.mem_cons.mp hxs with rfl | hxm
        · apply hw'_all.2; rw [mem_posVerts_iff] at hxp ⊢
          obtain ⟨_, t, ht, hxt⟩ := hxp; exact ⟨hx0, t, List.mem_append_left _ ht, hxt⟩
        · exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp [hxm]⟩)
      · rcases List.mem_cons.mp hxs with rfl | hxm
        · apply hw'_all.2; rw [mem_posVerts_iff] at hxp ⊢
          obtain ⟨_, t, ht, hxt⟩ := hxp; exact ⟨hx0, t, List.mem_append_left _ ht, hxt⟩
        · simp only [List.mem_append] at hxm
          exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by
            rcases hxm with h1 | h2
            · simp [h1]
            · simp [h2]⟩)
      · exact hd x hxp (mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hxs).1⟩)
    · let π := swapPerm w w' (by have := hw.1; omega) (by have := hw'_all.1; omega)
      have hw'_q : FreshIn w' (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf) := by
        refine ⟨hw'_all.1, fun hm => hw'_all.2 ?_⟩
        rw [mem_posVerts_iff] at hm ⊢
        obtain ⟨h0, s, hs, hws⟩ := hm
        exact ⟨h0, s, List.mem_append_right _ hs, hws⟩
      have hren : renamePos π.toFun
          (qPre.map (removeVerts u v) ++ [w :: mid, w :: (suf ++ pre)] ++ qSuf.map (removeVerts u v)) = q''2 := by
        have hnot_in : ∀ x, x ∈ posVerts (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf) →
            π.toFun x = x := by
          intro x hx
          have hne1 : x ≠ w := fun heq => hw.2 (heq ▸ hx)
          have hne2 : x ≠ w' := fun heq => hw'_q.2 (heq ▸ hx)
          simp [π, swapPerm, swapNat, hne1, hne2]
        have hmap_r : ∀ s, (∀ x ∈ s, x ≠ 0 → x ∈ posVerts (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf)) →
            renameRegion π.toFun s = s := by
          intro s hs
          induction s with
          | nil => rfl
          | cons x xs ihr =>
            simp only [renameRegion, List.map_cons]
            congr 1
            · by_cases hx0 : x = 0
              · subst hx0; exact π.map_zero
              · exact hnot_in x (hs x List.mem_cons_self hx0)
            · exact ihr (fun y hy hy0 => hs y (List.mem_cons_of_mem _ hy) hy0)
        have hmap_p : ∀ ps, (∀ s ∈ ps, ∀ x ∈ s, x ≠ 0 → x ∈ posVerts (qPre ++ (pre ++ [u] ++ mid ++ [v] ++ suf) :: qSuf)) →
            renamePos π.toFun ps = ps := by
          intro ps hps
          induction ps with
          | nil => rfl
          | cons s ss ihr =>
            simp only [renamePos, List.map_cons]
            congr 1
            · exact hmap_r s (hps s List.mem_cons_self)
            · exact ihr (fun s' hs' => hps s' (List.mem_cons_of_mem _ hs'))
        have hpre_eq : renamePos π.toFun (qPre.map (removeVerts u v)) = qPre.map (removeVerts u v) := by
          apply hmap_p; intro s hs x hx hx0
          simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
          exact mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hx).1⟩
        have hsuf_eq : renamePos π.toFun (qSuf.map (removeVerts u v)) = qSuf.map (removeVerts u v) := by
          apply hmap_p; intro s hs x hx hx0
          simp only [List.mem_map] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
          exact mem_posVerts_iff.mpr ⟨hx0, s0, by simp [hs0], (List.mem_filter.mp hx).1⟩
        have hmid_eq : renameRegion π.toFun mid = mid := by
          apply hmap_r; intro x hx hx0
          exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by simp [hx]⟩
        have hsp_eq : renameRegion π.toFun (suf ++ pre) = suf ++ pre := by
          apply hmap_r; intro x hx hx0
          simp only [List.mem_append] at hx
          exact mem_posVerts_iff.mpr ⟨hx0, pre ++ [u] ++ mid ++ [v] ++ suf, by simp, by
            rcases hx with h1 | h2
            · simp [h1]
            · simp [h2]⟩
        have hswap_w : π.toFun w = w' := by simp [π, swapPerm, swapNat]
        simp only [q''2, renamePos, List.map_append, List.map_cons, List.map_nil]
        rw [show (qPre.map (removeVerts u v)).map (renameRegion π.toFun) =
              renamePos π.toFun (qPre.map (removeVerts u v)) from rfl, hpre_eq]
        rw [show (qSuf.map (removeVerts u v)).map (renameRegion π.toFun) =
              renamePos π.toFun (qSuf.map (removeVerts u v)) from rfl, hsuf_eq]
        simp only [renameRegion, List.map_cons]
        rw [hswap_w, show mid.map π.toFun = renameRegion π.toFun mid from rfl, hmid_eq,
            show (suf ++ pre).map π.toFun = renameRegion π.toFun (suf ++ pre) from rfl, hsp_eq]
      rw [← hren, G_rename]

/-- **Sprague–Grundy Disjunctive Sum Theorem** for vertex-disjoint single-boundary Sprouts positions. -/
theorem G_append_disjoint {p q : Pos} (hd : DisjointVerts p q) :
    G (p ++ q) = G p ^^^ G q := by
  suffices ∀ n p q, potential p + potential q ≤ n → DisjointVerts p q →
      G (p ++ q) = G p ^^^ G q from
    this (potential p + potential q) p q (Nat.le_refl _) hd
  intro n
  induction n with
  | zero =>
    intro p q hpot _
    have hp0 : G p = 0 := G_eq_zero_of_all_ne (fun r hr => by have := RawStep_potential_lt hr; omega)
    have hq0 : G q = 0 := G_eq_zero_of_all_ne (fun r hr => by have := RawStep_potential_lt hr; omega)
    have hpq0 : G (p ++ q) = 0 := G_eq_zero_of_all_ne (fun r hr => by
      have := RawStep_potential_lt hr; rw [potential_append] at this; omega)
    rw [hp0, hq0, hpq0]; rfl
  | succ n ih =>
    intro p q hpot hd
    rw [G_eq_iff]
    classical
    have hcov : ∀ j < G p ^^^ G q, ∃ r, RawStep (p ++ q) r ∧ G r = j := by
      intro j hj
      rcases xor_lt_cases (G p) (G q) j hj with hltp | hltq
      · cases hpN : G_spec p with
        | mk _ gp _ _ cover_mem cover_nim =>
          have hstep := cover_mem (j ^^^ G q) hltp
          have hnim : G (gp (j ^^^ G q)) = j ^^^ G q := G_eq_iff.mpr (cover_nim (j ^^^ G q) hltp)
          obtain ⟨p'', hstep_pq, hd'', hgp''⟩ := RawStep_append_left hd hstep
          have hlt := RawStep_potential_lt hstep_pq
          rw [potential_append, potential_append] at hlt
          have hsum := ih p'' q (by omega) hd''
          refine ⟨p'' ++ q, hstep_pq, ?_⟩
          rw [hsum, hgp'', hnim, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · cases hqN : G_spec q with
        | mk _ gq _ _ cover_mem cover_nim =>
          have hstep := cover_mem (j ^^^ G p) hltq
          have hnim : G (gq (j ^^^ G p)) = j ^^^ G p := G_eq_iff.mpr (cover_nim (j ^^^ G p) hltq)
          obtain ⟨q'', hstep_pq, hd'', hgq''⟩ := RawStep_append_right hd hstep
          have hlt := RawStep_potential_lt hstep_pq
          rw [potential_append, potential_append] at hlt
          have hsum := ih p q'' (by omega) hd''
          refine ⟨p ++ q'', hstep_pq, ?_⟩
          rw [hsum, hgq'', hnim, Nat.xor_comm (G p), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    let g : Nat → Pos := fun j => if hj : j < G p ^^^ G q then (hcov j hj).choose else []
    refine HasNimber.mk G g (fun r _ => G_spec r) ?_ ?_ ?_
    · intro r hr
      rcases RawStep_append_cases hd hr with ⟨p', hpp', hd', rfl⟩ | ⟨q', hqq', hd', rfl⟩
      · have hlt := RawStep_potential_lt hpp'
        have hsum := ih p' q (by omega) hd'
        rw [hsum]
        intro heq
        have hne := G_ne_of_step hpp'
        exact hne (xor_cancel_right heq).symm
      · have hlt := RawStep_potential_lt hqq'
        have hsum := ih p q' (by omega) hd'
        rw [hsum]
        intro heq
        have hne := G_ne_of_step hqq'
        exact hne (xor_cancel_left heq).symm
    · intro j hj
      simp only [g, dif_pos hj]
      exact (hcov j hj).choose_spec.1
    · intro j hj
      simp only [g, dif_pos hj]
      exact G_eq_iff.mp (hcov j hj).choose_spec.2

/-! ### 5. Canonical Families `F, P, Q, Q1, R` & Explicit Move Lemmas -/

/-- `F k`: single face of `k` local 1-life vertices (`[(0^k)]`). -/
def F (k : Nat) : Pos := [List.replicate k 0]

/-- `P a b`: two faces sharing one 1-life vertex `1` (`[(1, 0^a), (1, 0^b)]`). -/
def P (a b : Nat) : Pos := [1 :: List.replicate a 0, 1 :: List.replicate b 0]

/-- `Q x y z`: 3-region path `[(1, 0), (1, 0^x, 2, 0^y), (2, 0^z)]`. -/
def Q (x y z : Nat) : Pos :=
  [[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0, 2 :: List.replicate z 0]

/-- `Q1 x y`: 2-leaf central face of length `L = x + y + 2` (`Q x y 1`). -/
def Q1 (x y : Nat) : Pos := Q x y 1

/-- `R a1 a2 b1 b2`: 4-region separating path
`[(1, 0), (1, 0^{a1}, 3, 0^{a2}), (3, 0^{b1}, 2, 0^{b2}), (2, 0)]`. -/
def R (a1 a2 b1 b2 : Nat) : Pos :=
  [[1, 0],
   1 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0,
   3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0,
   [2, 0]]

private theorem replicate_eq_append_split {n : Nat} {pre mid suf : Region} {u v : Nat}
    (h : List.replicate n 0 = pre ++ [u] ++ mid ++ [v] ++ suf) :
    u = 0 ∧ v = 0 ∧ pre = List.replicate pre.length 0 ∧
    mid = List.replicate mid.length 0 ∧ suf = List.replicate suf.length 0 ∧
    pre.length + mid.length + suf.length + 2 = n := by
  have hall : ∀ x ∈ pre ++ [u] ++ mid ++ [v] ++ suf, x = 0 := by
    intro x hx; rw [← h] at hx; exact List.eq_of_mem_replicate hx
  have hu : u = 0 := hall u (by simp)
  have hv : v = 0 := hall v (by simp)
  have hrep : ∀ l : Region, (∀ x ∈ l, x = 0) → l = List.replicate l.length 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = 0 := hl x List.mem_cons_self
      subst hx
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (0 :: ·) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  have hlen := congrArg List.length h
  simp only [List.length_replicate, List.length_append, List.length_cons, List.length_nil] at hlen
  exact ⟨hu, hv,
    hrep pre (fun x hx => hall x (by simp [hx])),
    hrep mid (fun x hx => hall x (by simp [hx])),
    hrep suf (fun x hx => hall x (by simp [hx])),
    by omega⟩

private theorem replicate_append (a b : Nat) (x : Nat) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem G_dead_nil_or_singleton (r : Region) (hr : r.length ≤ 1) : G [r] = 0 := by
  apply G_eq_zero_of_all_ne
  intro q hq
  have hlt := RawStep_potential_lt hq
  simp [potential] at hlt
  omega

private theorem G_append_dead_left (dead p : Pos) (hd : ∀ r ∈ dead, r.length ≤ 1)
    (hdisj : DisjointVerts dead p) : G (dead ++ p) = G p := by
  rw [G_append_disjoint hdisj]
  have h0 : G dead = 0 := by
    apply G_eq_zero_of_all_ne
    intro q hq
    have hlt := RawStep_potential_lt hq
    have hp0 : potential dead = 0 := by
      clear hq hlt hdisj
      induction dead with
      | nil => rfl
      | cons r rs ih =>
        have hr := hd r List.mem_cons_self
        have ih' := ih (fun s hs => hd s (List.mem_cons_of_mem _ hs))
        simp [potential]; omega
    omega
  rw [h0, Nat.zero_xor]

private theorem F_zero_val : G (F 0) = 0 := G_dead_nil_or_singleton _ (by simp)
private theorem F_one_val : G (F 1) = 0 := G_dead_nil_or_singleton _ (by simp)

private theorem DisjointVerts_F_left (k : Nat) (p : Pos) : DisjointVerts (F k) p := by
  intro v hv
  rw [mem_posVerts_iff] at hv
  obtain ⟨hv0, r, hr, hvr⟩ := hv
  simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact absurd (List.eq_of_mem_replicate hvr) hv0

private theorem removeVerts_replicate_zero (u v k : Nat) :
    removeVerts u v (List.replicate k 0) = List.replicate k 0 := by
  apply removeVerts_of_not_mem
  · intro hu0 hm; exact hu0 (List.eq_of_mem_replicate hm)
  · intro hv0 hm; exact hv0 (List.eq_of_mem_replicate hm)

/-- Every legal move from `F k` leads to `P a b` with `a + b + 2 = k`. -/
theorem F_moves (k : Nat) {q : Pos} (h : RawStep (F k) q) :
    ∃ a b, a + b + 2 = k ∧ G q = G (P a b) := by
  generalize hdef : F k = fk at h
  cases h with
  | move pPre pSuf pre mid suf u v w hw =>
    have hpre_nil : pPre = [] := by
      cases pPre with
      | nil => rfl
      | cons _ _ =>
        have := congrArg List.length hdef
        simp [F] at this
    subst hpre_nil
    simp only [F, List.nil_append, List.cons.injEq] at hdef
    obtain ⟨hr, rfl⟩ := hdef
    obtain ⟨rfl, rfl, hpre, hmid, hsuf, hlen⟩ := replicate_eq_append_split hr
    refine ⟨mid.length, suf.length + pre.length, by omega, ?_⟩
    simp only [List.map_nil, List.nil_append, List.append_nil]
    have hsufpre : suf ++ pre = List.replicate (suf.length + pre.length) 0 := by
      conv => lhs; rw [hsuf, hpre]
      exact replicate_append suf.length pre.length 0
    conv => lhs; rw [hmid, hsufpre]
    let π := swapPerm w 1 (by have := hw.1; omega) (by omega)
    rw [← G_rename π]
    have hren : renamePos π.toFun [w :: List.replicate mid.length 0, w :: List.replicate (suf.length + pre.length) 0] =
        P mid.length (suf.length + pre.length) := by
      have hw0 : π.toFun w = 1 := by simp [π, swapPerm, swapNat]
      simp only [P, renamePos, renameRegion, List.map_cons, List.map_nil, List.map_replicate, hw0, π.map_zero]
    rw [hren]

/-- From `F (a + b + 2)`, there is a legal move to `P a b`. -/
theorem F_step_P (a b : Nat) : ∃ q, RawStep (F (a + b + 2)) q ∧ G q = G (P a b) := by
  have hrep : List.replicate (a + b + 2) 0 = [] ++ [0] ++ List.replicate a 0 ++ [0] ++ List.replicate b 0 := by
    have h1 : a + b + 2 = 1 + (a + (1 + b)) := by omega
    rw [h1, ← replicate_append, ← replicate_append, ← replicate_append]
    simp [List.append_assoc]
  have hw : FreshIn 1 ([] ++ ([] ++ [0] ++ List.replicate a 0 ++ [0] ++ List.replicate b 0) :: []) := by
    refine ⟨by omega, ?_⟩
    intro hm
    rw [← hrep] at hm
    exact DisjointVerts_F_left (a + b + 2) (F (a + b + 2)) 1 hm hm
  refine ⟨P a b, ?_, rfl⟩
  have hst := RawStep.move [] [] [] (List.replicate a 0) (List.replicate b 0) 0 0 1 hw
  rw [← hrep] at hst
  simpa [F, P] using hst

theorem P_symm (a b : Nat) : G (P a b) = G (P b a) :=
  G_perm (List.Perm.swap _ _ [])

theorem P_zero_right (a : Nat) : G (P a 0) = G (F (a + 1)) := by
  have h1 : G (P a 0) = G ([[1]] ++ [1 :: List.replicate a 0]) := G_perm (List.Perm.swap _ _ [])
  rw [h1]
  have h2 := G_demote_dead 1 (by omega) [[1]] [1 :: List.replicate a 0]
    (by intro r hr; simp at hr; subst hr; simp)
    (by
      unfold countVertPos
      have h0 : (List.replicate a 0).filter (· == 1) = [] := by simp
      simp [h0])
  rw [h2]
  have hdem : demoteC 1 (1 :: List.replicate a 0) = List.replicate (a + 1) 0 := by
    unfold demoteC
    simp [List.map_replicate, List.replicate_succ]
  simp [F, hdem]

/-- `killN` in the `a`-face of `P a b` at offset `p < a` yields `F b ⊕ P p (a - 1 - p)`. -/
theorem P_killN (a b p : Nat) (hp : p < a) :
    ∃ q, RawStep (P a b) q ∧ G q = G (F b) ^^^ G (P p (a - 1 - p)) := by
  have hsplit : 1 :: List.replicate a 0 = [] ++ [1] ++ List.replicate p 0 ++ [0] ++ List.replicate (a - 1 - p) 0 := by
    have h1 : a = p + (1 + (a - 1 - p)) := by omega
    conv => lhs; rw [h1]
    rw [← replicate_append, ← replicate_append]
    simp [List.append_assoc]
  have hw : FreshIn 2 ([] ++ ([] ++ [1] ++ List.replicate p 0 ++ [0] ++ List.replicate (a - 1 - p) 0) :: [1 :: List.replicate b 0]) := by
    refine ⟨by omega, ?_⟩
    intro hm
    rw [mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h2r⟩ := hm
    rw [← hsplit] at hr
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases List.mem_cons.mp h2r with h | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
    · rcases List.mem_cons.mp h2r with h | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
  have hst := RawStep.move [] [1 :: List.replicate b 0] [] (List.replicate p 0) (List.replicate (a - 1 - p) 0) 1 0 2 hw
  rw [← hsplit] at hst
  have hrm : removeVerts 1 0 (1 :: List.replicate b 0) = List.replicate b 0 := by
    simp [removeVerts]
  simp only [List.nil_append, List.append_nil, List.map_nil, List.map_cons, hrm] at hst
  refine ⟨[2 :: List.replicate p 0, 2 :: List.replicate (a - 1 - p) 0, List.replicate b 0], hst, ?_⟩
  have hperm : G [2 :: List.replicate p 0, 2 :: List.replicate (a - 1 - p) 0, List.replicate b 0] =
      G (F b ++ [2 :: List.replicate p 0, 2 :: List.replicate (a - 1 - p) 0]) := by
    apply G_perm
    have h1 : ([2 :: List.replicate p 0, 2 :: List.replicate (a - 1 - p) 0] ++ [List.replicate b 0]).Perm
        ([List.replicate b 0] ++ [2 :: List.replicate p 0, 2 :: List.replicate (a - 1 - p) 0]) :=
      List.perm_append_comm
    simpa [F] using h1
  rw [hperm, G_append_disjoint (DisjointVerts_F_left b _)]
  congr 1
  let π := swapPerm 2 1 (by omega) (by omega)
  rw [← G_rename π]
  have hw0 : π.toFun 2 = 1 := by simp [π, swapPerm, swapNat]
  have hren : renamePos π.toFun [2 :: List.replicate p 0, 2 :: List.replicate (a - 1 - p) 0] =
      P p (a - 1 - p) := by
    simp only [P, renamePos, renameRegion, List.map_cons, List.map_nil, List.map_replicate, hw0, π.map_zero]
  rw [hren]

/-- Every legal move from `P 1 k` is a leaf move (`F k`), a `killN` move (`P a b`, `a+b+1=k`),
or a `0`-to-`0` split (`Q x y z`, `x+y+z+2=k`). -/
theorem P1_moves (k : Nat) {q : Pos} (h : RawStep (P 1 k) q) :
    G q = G (F k) ∨
    (∃ a b, a + b + 1 = k ∧ G q = G (P a b)) ∨
    (∃ x y z, x + y + z + 2 = k ∧ G q = G (Q x y z)) := by
  generalize hdef : P 1 k = p1k at h
  cases h with
  | move pPre pSuf pre mid suf u v w hw =>
    cases pPre with
    | nil =>
      -- Move in leaf [1, 0]
      simp only [P, List.nil_append, List.cons.injEq] at hdef
      obtain ⟨hr, rfl⟩ := hdef
      have hlen := congrArg List.length hr
      simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hlen
      have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hmid0 : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsuf0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpre0; subst hmid0; subst hsuf0
      simp only [List.nil_append] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hrm : removeVerts 1 0 (1 :: List.replicate k 0) = List.replicate k 0 := by
        simp [removeVerts]
      simp only [List.map_nil, List.nil_append, List.map_cons, hrm]
      left
      have hdisj : DisjointVerts [[w], [w]] (F k) := DisjointVerts_symm (DisjointVerts_F_left k _)
      exact G_append_dead_left [[w], [w]] (F k) (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp) hdisj
    | cons r0 pPre' =>
      cases pPre' with
      | nil =>
        -- Move in (1 :: 0^k)
        simp only [P, List.cons_append, List.nil_append, List.cons.injEq] at hdef
        obtain ⟨rfl, hr, rfl⟩ := hdef
        cases pre with
        | nil =>
          -- u = 1, v = 0: killN!
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr
          obtain ⟨rfl, hrest⟩ := hr
          have hrep : List.replicate k 0 = [] ++ [0] ++ mid ++ [v] ++ suf ∨
              List.replicate k 0 = mid ++ [v] ++ suf := Or.inr hrest
          have hall : ∀ x ∈ mid ++ [v] ++ suf, x = 0 := fun x hx =>
            List.eq_of_mem_replicate (hrest ▸ hx)
          have hv0 : v = 0 := hall v (by simp)
          subst hv0
          have hrep_l : ∀ l : Region, (∀ x ∈ l, x = 0) → l = List.replicate l.length 0 := by
            intro l hl; induction l with
            | nil => rfl
            | cons x xs ih =>
              have hx := hl x List.mem_cons_self; subst hx
              rw [List.length_cons, List.replicate_succ]
              exact congrArg (0 :: ·) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
          have hmid := hrep_l mid (fun x hx => hall x (by simp [hx]))
          have hsuf := hrep_l suf (fun x hx => hall x (by simp [hx]))
          have hlen := congrArg List.length hrest
          simp only [List.length_replicate, List.length_append, List.length_cons, List.length_nil] at hlen
          right; left
          refine ⟨mid.length, suf.length, by omega, ?_⟩
          have hrm : removeVerts 1 0 (1 :: List.replicate 1 0) = [0] := by decide
          simp only [List.map_cons, List.map_nil, hrm, List.append_nil, List.cons_append, List.nil_append]
          have hdisj : DisjointVerts [[0]] [w :: mid, w :: suf] := DisjointVerts_F_left 1 _
          have h1 : G ([0] :: [w :: mid, w :: suf]) = G [w :: mid, w :: suf] :=
            G_append_dead_left [[0]] _ (by intro r hr; simp at hr; subst hr; simp) hdisj
          rw [h1]
          conv => lhs; rw [hmid, hsuf]
          let π := swapPerm w 1 (by have := hw.1; omega) (by omega)
          rw [← G_rename π]
          have hw0 : π.toFun w = 1 := by simp [π, swapPerm, swapNat]
          have hren : renamePos π.toFun [w :: List.replicate mid.length 0, w :: List.replicate suf.length 0] =
              P mid.length suf.length := by
            simp only [P, renamePos, renameRegion, List.map_cons, List.map_nil, List.map_replicate, hw0, π.map_zero]
          rw [hren]
        | cons x pre' =>
          -- u = 0, v = 0: 0-to-0 split -> Q!
          simp only [List.cons_append, List.cons.injEq] at hr
          obtain ⟨rfl, hrest⟩ := hr
          obtain ⟨rfl, rfl, hpre', hmid, hsuf, hlen⟩ := replicate_eq_append_split hrest
          right; right
          refine ⟨pre'.length, suf.length, mid.length, by omega, ?_⟩
          have hrm : removeVerts 0 0 (1 :: List.replicate 1 0) = [1, 0] := by decide
          simp only [List.map_cons, List.map_nil, hrm, List.append_nil, List.cons_append, List.nil_append]
          have hperm : G [[1, 0], w :: mid, w :: (suf ++ 1 :: pre')] =
              G [[1, 0], w :: (suf ++ 1 :: pre'), w :: mid] :=
            G_perm (List.Perm.cons _ (List.Perm.swap _ _ []))
          rw [hperm]
          conv => lhs; rw [hpre', hmid, hsuf]
          have hrot : DihedralRegion
              (w :: (List.replicate suf.length 0 ++ 1 :: List.replicate pre'.length 0))
              (1 :: List.replicate pre'.length 0 ++ [w] ++ List.replicate suf.length 0) := by
            have h1 : w :: (List.replicate suf.length 0 ++ 1 :: List.replicate pre'.length 0) =
                (w :: List.replicate suf.length 0) ++ (1 :: List.replicate pre'.length 0) := by
              simp [List.cons_append]
            have h2 : 1 :: List.replicate pre'.length 0 ++ [w] ++ List.replicate suf.length 0 =
                (1 :: List.replicate pre'.length 0) ++ (w :: List.replicate suf.length 0) := by
              simp [List.append_assoc]
            rw [h1, h2]
            exact DihedralRegion.rot _ _
          have hgrot := G_dihedral_region [[1, 0]] [w :: List.replicate mid.length 0] hrot
          change G [[1, 0], w :: (List.replicate suf.length 0 ++ 1 :: List.replicate pre'.length 0),
                    w :: List.replicate mid.length 0] =
                 G [[1, 0], 1 :: List.replicate pre'.length 0 ++ [w] ++ List.replicate suf.length 0,
                    w :: List.replicate mid.length 0] at hgrot
          rw [hgrot]
          have hw1 : w ≠ 1 := by
            intro heq; subst heq; apply hw.2
            rw [mem_posVerts_iff]
            exact ⟨by omega, [1, 0], by simp, by simp⟩
          let π := swapPerm w 2 (by have := hw.1; omega) (by omega)
          rw [← G_rename π]
          have hπ1 : π.toFun 1 = 1 := by simp [π, swapPerm, swapNat, hw1.symm]
          have hπw : π.toFun w = 2 := by simp [π, swapPerm, swapNat]
          have hren : renamePos π.toFun
              [[1, 0], 1 :: List.replicate pre'.length 0 ++ [w] ++ List.replicate suf.length 0,
               w :: List.replicate mid.length 0] =
              Q pre'.length suf.length mid.length := by
            simp only [Q, renamePos, renameRegion, List.map_cons, List.map_nil, List.map_append,
              List.map_replicate, hπ1, hπw, π.map_zero]
          rw [hren]
      | cons _ _ =>
        have := congrArg List.length hdef
        simp [P] at this

theorem Q_symm (x y z : Nat) : G (Q x y z) = G (Q y x z) := by
  unfold Q
  have hrev : DihedralRegion
      (1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0)
      (1 :: List.replicate y 0 ++ [2] ++ List.replicate x 0) := by
    have h1 := DihedralRegion.rev (1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0)
    have hrev_eq : (1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0).reverse =
        (List.replicate y 0 ++ [2] ++ List.replicate x 0) ++ [1] := by
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hrev_eq] at h1
    exact h1.trans (DihedralRegion.rot1_inv _ 1)
  exact G_dihedral_region [[1, 0]] [2 :: List.replicate z 0] hrev

theorem Q_zero_z (x y : Nat) : G (Q x y 0) = G (P 1 (x + y + 1)) := by
  have h1 : G (Q x y 0) = G ([[2]] ++ [[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0]) := by
    unfold Q
    apply G_perm
    have hp : ([[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0] ++ [[2]]).Perm
        ([[2]] ++ [[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0]) :=
      List.perm_append_comm
    simpa using hp
  rw [h1]
  have h0f : ∀ n, (List.replicate n 0).filter (· == 2) = [] := by
    intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
  have h2 := G_demote_dead 2 (by omega) [[2]] [[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0]
    (by intro r hr; simp at hr; subst hr; simp)
    (by unfold countVertPos; simp [List.filter_append, h0f])
  rw [h2]
  have h0m : ∀ n, (List.replicate n 0).map (fun a => if (a == 2) = true then 0 else a) = List.replicate n 0 := by
    intro n; simp [List.map_replicate]
  have hdem1 : demoteC 2 [1, 0] = [1, 0] := by decide
  have hdem2 : demoteC 2 (1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0) =
      1 :: List.replicate (x + y + 1) 0 := by
    unfold demoteC
    simp only [List.cons_append, List.map_cons, List.map_append, h0m]
    have h12 : (1 == 2) = false := rfl
    have h22 : (2 == 2) = true := rfl
    simp only [h12, h22, Bool.false_eq_true, ↓reduceIte]
    have hrep : List.replicate x 0 ++ [0] ++ List.replicate y 0 = List.replicate (x + y + 1) 0 := by
      have ha : x + y + 1 = x + (1 + y) := by omega
      rw [ha, ← replicate_append, ← replicate_append]
      simp [List.append_assoc]
    simpa [List.append_assoc] using congrArg (1 :: ·) hrep
  simp only [List.map_cons, List.map_nil, hdem1, hdem2]
  rfl

/-- `killM` in `(2, 0^z)` of `Q x y z` at offset `p < z` yields `P 1 (x + y) ⊕ P p (z - 1 - p)`. -/
theorem Q_killM (x y z p : Nat) (hp : p < z) :
    ∃ q, RawStep (Q x y z) q ∧ G q = G (P 1 (x + y)) ^^^ G (P p (z - 1 - p)) := by
  have hsplit : 2 :: List.replicate z 0 = [] ++ [2] ++ List.replicate p 0 ++ [0] ++ List.replicate (z - 1 - p) 0 := by
    have h1 : z = p + (1 + (z - 1 - p)) := by omega
    conv => lhs; rw [h1]
    rw [← replicate_append, ← replicate_append]; simp [List.append_assoc]
  have hw : FreshIn 3 ([[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0] ++
      ([] ++ [2] ++ List.replicate p 0 ++ [0] ++ List.replicate (z - 1 - p) 0) :: []) := by
    refine ⟨by omega, ?_⟩
    intro hm; rw [← hsplit, mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h3r⟩ := hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · simp at h3r
    · simp only [List.mem_append, List.mem_cons] at h3r
      rcases h3r with ((h | h) | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · rcases List.mem_cons.mp h3r with h | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
  have hst := RawStep.move [[1, 0], 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0] []
    [] (List.replicate p 0) (List.replicate (z - 1 - p) 0) 2 0 3 hw
  rw [← hsplit] at hst
  have hrm1 : removeVerts 2 0 [1, 0] = [1, 0] := by decide
  have hrm2 : removeVerts 2 0 (1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0) =
      1 :: List.replicate (x + y) 0 := by
    have h1 : removeVerts 2 0 (1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0) =
        1 :: (removeVerts 2 0 (List.replicate x 0) ++ removeVerts 2 0 [2] ++ removeVerts 2 0 (List.replicate y 0)) := by
      simp [removeVerts, List.filter_append]
    rw [h1, removeVerts_replicate_zero, removeVerts_replicate_zero]
    have h2 : removeVerts 2 0 [2] = [] := by decide
    rw [h2, List.append_nil, replicate_append]
  simp only [List.map_cons, List.map_nil, List.append_nil, hrm1, hrm2] at hst
  refine ⟨P 1 (x + y) ++ [3 :: List.replicate p 0, 3 :: List.replicate (z - 1 - p) 0], hst, ?_⟩
  have hdisj : DisjointVerts (P 1 (x + y)) [3 :: List.replicate p 0, 3 :: List.replicate (z - 1 - p) 0] := by
    intro v hv1 hv2
    rw [mem_posVerts_iff] at hv1 hv2
    obtain ⟨hv0, r1, hr1, hvr1⟩ := hv1
    obtain ⟨_, r2, hr2, hvr2⟩ := hv2
    have hv_eq1 : v = 1 := by
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr1
      rcases hr1 with rfl | rfl
      · simp at hvr1; rcases hvr1 with rfl | rfl <;> first | rfl | omega
      · rcases List.mem_cons.mp hvr1 with rfl | h
        · rfl
        · exact absurd (List.eq_of_mem_replicate h) hv0
    have hv_eq3 : v = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
      rcases hr2 with rfl | rfl <;>
      · rcases List.mem_cons.mp hvr2 with rfl | h
        · rfl
        · exact absurd (List.eq_of_mem_replicate h) hv0
    omega
  rw [G_append_disjoint hdisj]
  congr 1
  let π := swapPerm 3 1 (by omega) (by omega)
  rw [← G_rename π]
  have hren : renamePos π.toFun [3 :: List.replicate p 0, 3 :: List.replicate (z - 1 - p) 0] =
      P p (z - 1 - p) := by
    simp [P, renamePos, renameRegion, π, swapPerm, swapNat]
  rw [hren]

/-- Connecting `1` to `2` in `Q 0 0 z` leaves `F z`. -/
theorem Q_zero_xy (z : Nat) : ∃ q, RawStep (Q 0 0 z) q ∧ G q = G (F z) := by
  have hw : FreshIn 3 ([[1, 0]] ++ ([] ++ [1] ++ [] ++ [2] ++ []) :: [2 :: List.replicate z 0]) := by
    refine ⟨by omega, ?_⟩
    intro hm; rw [mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h3r⟩ := hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp at h3r
    · simp at h3r
    · rcases List.mem_cons.mp h3r with h | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
  have hst := RawStep.move [[1, 0]] [2 :: List.replicate z 0] [] [] [] 1 2 3 hw
  have hrm1 : removeVerts 1 2 [1, 0] = [0] := by decide
  have hrm2 : removeVerts 1 2 (2 :: List.replicate z 0) = List.replicate z 0 := by
    simp [removeVerts]
  simp only [List.map_cons, List.map_nil, hrm1, hrm2, List.append_nil] at hst
  refine ⟨[[0], [3], [3], List.replicate z 0], hst, ?_⟩
  exact G_append_dead_left [[0], [3], [3]] (F z)
    (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
    (DisjointVerts_symm (DisjointVerts_F_left z _))

/-- In `Q x y z` with `y ≥ 2`, connecting `2` to the 2nd `0` in `0^y` yields `F z ⊕ Q1 x (y - 2)`. -/
theorem Q_M_to_second_zero (x y z : Nat) (hy : y ≥ 2) :
    ∃ q, RawStep (Q x y z) q ∧ G q = G (F z) ^^^ G (Q1 x (y - 2)) := by
  have hsplit : 1 :: List.replicate x 0 ++ [2] ++ List.replicate y 0 =
      (1 :: List.replicate x 0) ++ [2] ++ [0] ++ [0] ++ List.replicate (y - 2) 0 := by
    have h1 : y = 2 + (y - 2) := by omega
    rw [h1, ← replicate_append]; simp [List.append_assoc]
  have hw : FreshIn 3 ([[1, 0]] ++ ((1 :: List.replicate x 0) ++ [2] ++ [0] ++ [0] ++ List.replicate (y - 2) 0) :: [2 :: List.replicate z 0]) := by
    refine ⟨by omega, ?_⟩
    intro hm; rw [← hsplit, mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h3r⟩ := hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp at h3r
    · simp only [List.mem_cons, List.mem_append] at h3r
      rcases h3r with h | (h | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · rcases List.mem_cons.mp h3r with h | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
  have hst := RawStep.move [[1, 0]] [2 :: List.replicate z 0]
    (1 :: List.replicate x 0) [0] (List.replicate (y - 2) 0) 2 0 3 hw
  rw [← hsplit] at hst
  have hrm1 : removeVerts 2 0 [1, 0] = [1, 0] := by decide
  have hrm2 : removeVerts 2 0 (2 :: List.replicate z 0) = List.replicate z 0 := by
    simp [removeVerts]
  simp only [List.map_cons, List.map_nil, hrm1, hrm2] at hst
  refine ⟨[[1, 0], [3, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0), List.replicate z 0], hst, ?_⟩
  -- Permute F z to front, then match Q1 x (y - 2)
  have hperm : G [[1, 0], [3, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0), List.replicate z 0] =
      G (F z ++ [[1, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0), [3, 0]]) := by
    apply G_perm
    have h1 : ([[1, 0], [3, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0)] ++ [List.replicate z 0]).Perm
        ([List.replicate z 0] ++ [[1, 0], [3, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0)]) :=
      List.perm_append_comm
    have h2 : ([[1, 0], [3, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0)] : Pos).Perm
        [[1, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0), [3, 0]] :=
      List.Perm.cons _ (List.Perm.swap _ _ [])
    exact h1.trans (List.Perm.append_left _ h2)
  rw [hperm, G_append_disjoint (DisjointVerts_F_left z _)]
  congr 1
  -- Rotate middle region: 3 :: 0^(y-2) ++ 1 :: 0^x -> 1 :: 0^x ++ 3 :: 0^(y-2)
  have hrot : DihedralRegion
      (3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0))
      (1 :: List.replicate x 0 ++ [3] ++ List.replicate (y - 2) 0) := by
    have h1 : 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0) =
        (3 :: List.replicate (y - 2) 0) ++ (1 :: List.replicate x 0) := by simp
    have h2 : 1 :: List.replicate x 0 ++ [3] ++ List.replicate (y - 2) 0 =
        (1 :: List.replicate x 0) ++ (3 :: List.replicate (y - 2) 0) := by simp [List.append_assoc]
    rw [h1, h2]; exact DihedralRegion.rot _ _
  have hgrot := G_dihedral_region [[1, 0]] [[3, 0]] hrot
  change G [[1, 0], 3 :: (List.replicate (y - 2) 0 ++ 1 :: List.replicate x 0), [3, 0]] =
         G [[1, 0], 1 :: List.replicate x 0 ++ [3] ++ List.replicate (y - 2) 0, [3, 0]] at hgrot
  rw [hgrot]
  let π := swapPerm 3 2 (by omega) (by omega)
  rw [← G_rename π]
  have hren : renamePos π.toFun
      [[1, 0], 1 :: List.replicate x 0 ++ [3] ++ List.replicate (y - 2) 0, [3, 0]] =
      Q1 x (y - 2) := by
    have hπ1 : π.toFun 1 = 1 := by simp [π, swapPerm, swapNat]
    have hπ3 : π.toFun 3 = 2 := by simp [π, swapPerm, swapNat]
    simp only [Q1, Q, renamePos, renameRegion, List.map_cons, List.map_nil, List.map_append,
      List.map_replicate, hπ1, hπ3, π.map_zero]
    rfl
  rw [hren]

/-! ### 6. Theorem 2B: Unconditional 2-Leaf Reduction -/

/-- Helper for Step 1 (`F_{3m}`): every `P a b` with `a + b = 3 * m - 2` (`m ≥ 1`) has `G (P a b) ≠ 0`,
given the IH on `F` and `P(1, ·)` for strictly smaller indices. -/
private theorem P_ne_zero_of_sum_mod3_eq1
    {m : Nat} (hm : m ≥ 1)
    (hF0 : ∀ j, 3 * j ≤ 3 * m - 3 → G (F (3 * j)) = 0)
    (hF2 : ∀ j, 3 * j + 2 ≤ 3 * m - 4 → G (F (3 * j + 2)) = 1)
    (hP2 : ∀ j, 1 ≤ j → 3 * j - 1 ≤ 3 * m - 4 → G (P 1 (3 * j - 1)) = 0)
    (a b : Nat) (hab : a + b = 3 * m - 2) : G (P a b) ≠ 0 := by
  have hcases : (a % 3 = 2 ∧ b % 3 = 2) ∨ (a % 3 = 1 ∧ b % 3 = 0) ∨ (a % 3 = 0 ∧ b % 3 = 1) := by omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- (2, 2): killN in a at p = 0 -> F b ⊕ P 0 (a - 1) = F b ⊕ F a = 1 ^^^ 1 = 0
    obtain ⟨q, hst, hgq⟩ := P_killN a b 0 (by omega)
    rw [Nat.sub_zero, P_symm 0 (a - 1), P_zero_right (a - 1), show a - 1 + 1 = a from by omega] at hgq
    have hfb : G (F b) = 1 := by
      have := hF2 (b / 3) (by omega)
      rwa [show 3 * (b / 3) + 2 = b from by omega] at this
    have hfa : G (F a) = 1 := by
      have := hF2 (a / 3) (by omega)
      rwa [show 3 * (a / 3) + 2 = a from by omega] at this
    rw [hfb, hfa] at hgq
    have hne := G_ne_of_step hst
    rw [hgq] at hne; exact hne
  · -- (1, 0): a = 1 -> killN at p = 0; a ≥ 4 -> killN at p = 1
    have hfb : G (F b) = 0 := by
      have := hF0 (b / 3) (by omega)
      rwa [show 3 * (b / 3) = b from by omega] at this
    by_cases ha1 : a = 1
    · obtain ⟨q, hst, hgq⟩ := P_killN a b 0 (by omega)
      rw [ha1] at hgq
      have hp00 : G (P 0 0) = 0 := by rw [P_zero_right, F_one_val]
      rw [hfb, show 1 - 1 - 0 = 0 from rfl, hp00] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · obtain ⟨q, hst, hgq⟩ := P_killN a b 1 (by omega)
      have hp1 : G (P 1 (a - 1 - 1)) = 0 := by
        have := hP2 ((a - 1) / 3) (by omega) (by omega)
        rwa [show 3 * ((a - 1) / 3) - 1 = a - 1 - 1 from by omega] at this
      rw [hfb, hp1] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
  · -- (0, 1): symmetric (swap a, b)
    rw [P_symm]
    have hfa : G (F a) = 0 := by
      have := hF0 (a / 3) (by omega)
      rwa [show 3 * (a / 3) = a from by omega] at this
    by_cases hb1 : b = 1
    · obtain ⟨q, hst, hgq⟩ := P_killN b a 0 (by omega)
      rw [hb1] at hgq
      have hp00 : G (P 0 0) = 0 := by rw [P_zero_right, F_one_val]
      rw [hfa, show 1 - 1 - 0 = 0 from rfl, hp00] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · obtain ⟨q, hst, hgq⟩ := P_killN b a 1 (by omega)
      have hp1 : G (P 1 (b - 1 - 1)) = 0 := by
        have := hP2 ((b - 1) / 3) (by omega) (by omega)
        rwa [show 3 * ((b - 1) / 3) - 1 = b - 1 - 1 from by omega] at this
      rw [hfa, hp1] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne

/-- Helper for Step 1 (`F_{3m+2}`): every `P a b` with `a + b = 3 * m` has `G (P a b) ≠ 1`. -/
private theorem P_ne_one_of_sum_mod3_eq0
    {m : Nat}
    (hF0 : ∀ j, 3 * j ≤ 3 * m → G (F (3 * j)) = 0)
    (hF2 : ∀ j, 3 * j + 2 ≤ 3 * m - 1 → G (F (3 * j + 2)) = 1)
    (hP2 : ∀ j, 1 ≤ j → 3 * j - 1 ≤ 3 * m - 4 → G (P 1 (3 * j - 1)) = 0)
    (hP1 : ∀ j, 3 * j + 1 ≤ 3 * m - 2 → G (P 1 (3 * j + 1)) = 1)
    (a b : Nat) (hab : a + b = 3 * m) : G (P a b) ≠ 1 := by
  by_cases hm0 : m = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rw [P_zero_right, F_one_val]; omega
  · have hcases : (a % 3 = 0 ∧ b % 3 = 0) ∨ (a % 3 = 2 ∧ b % 3 = 1) ∨ (a % 3 = 1 ∧ b % 3 = 2) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · -- (0, 0): WLOG a ≥ 3 or b ≥ 3
      by_cases ha3 : a ≥ 3
      · obtain ⟨q, hst, hgq⟩ := P_killN a b 1 (by omega)
        have hfb : G (F b) = 0 := by
          have := hF0 (b / 3) (by omega); rwa [show 3 * (b / 3) = b from by omega] at this
        have hp1 : G (P 1 (a - 1 - 1)) = 1 := by
          have := hP1 ((a - 2) / 3) (by omega); rwa [show 3 * ((a - 2) / 3) + 1 = a - 1 - 1 from by omega] at this
        rw [hfb, hp1] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
      · have hb3 : b ≥ 3 := by omega
        rw [P_symm]
        obtain ⟨q, hst, hgq⟩ := P_killN b a 1 (by omega)
        have hfa : G (F a) = 0 := by
          have := hF0 (a / 3) (by omega); rwa [show 3 * (a / 3) = a from by omega] at this
        have hp1 : G (P 1 (b - 1 - 1)) = 1 := by
          have := hP1 ((b - 2) / 3) (by omega); rwa [show 3 * ((b - 2) / 3) + 1 = b - 1 - 1 from by omega] at this
        rw [hfa, hp1] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · -- (2, 1): killN in b
      rw [P_symm]
      have hfa : G (F a) = 1 := by
        have := hF2 (a / 3) (by omega); rwa [show 3 * (a / 3) + 2 = a from by omega] at this
      by_cases hb1 : b = 1
      · obtain ⟨q, hst, hgq⟩ := P_killN b a 0 (by omega)
        rw [hb1] at hgq
        have hp00 : G (P 0 0) = 0 := by rw [P_zero_right, F_one_val]
        rw [hfa, show 1 - 1 - 0 = 0 from rfl, hp00] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
      · obtain ⟨q, hst, hgq⟩ := P_killN b a 1 (by omega)
        have hp1 : G (P 1 (b - 1 - 1)) = 0 := by
          have := hP2 ((b - 1) / 3) (by omega) (by omega)
          rwa [show 3 * ((b - 1) / 3) - 1 = b - 1 - 1 from by omega] at this
        rw [hfa, hp1] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · -- (1, 2): killN in a
      have hfb : G (F b) = 1 := by
        have := hF2 (b / 3) (by omega); rwa [show 3 * (b / 3) + 2 = b from by omega] at this
      by_cases ha1 : a = 1
      · obtain ⟨q, hst, hgq⟩ := P_killN a b 0 (by omega)
        rw [ha1] at hgq
        have hp00 : G (P 0 0) = 0 := by rw [P_zero_right, F_one_val]
        rw [hfb, show 1 - 1 - 0 = 0 from rfl, hp00] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
      · obtain ⟨q, hst, hgq⟩ := P_killN a b 1 (by omega)
        have hp1 : G (P 1 (a - 1 - 1)) = 0 := by
          have := hP2 ((a - 1) / 3) (by omega) (by omega)
          rwa [show 3 * ((a - 1) / 3) - 1 = a - 1 - 1 from by omega] at this
        rw [hfb, hp1] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne

/-- **Theorem 2B (Unconditional 2-Leaf Reduction):**
If `G (Q1 x y) = 0` for all `1 ≤ j ≤ M` and `x + y = 3 * j - 2` (central face length `L = 3 * j`),
then simultaneously:
1. `G (P 1 (3 * m - 1)) = 0` for all `1 ≤ m ≤ M + 2` (`k ≤ 3 * M + 5`),
2. `G (P 1 (3 * m + 1)) = 1` for all `0 ≤ m ≤ M + 1` (`k ≤ 3 * M + 4`),
3. `G (F (3 * m)) = 0` for all `0 ≤ m ≤ M + 3` (`k ≤ 3 * M + 9`),
4. `G (F (3 * m + 2)) = 1` for all `0 ≤ m ≤ M + 2` (`k ≤ 3 * M + 8`),
5. `G (F (3 * m + 1)) ≥ 2` for all `1 ≤ m ≤ M + 2` (`k ≤ 3 * M + 7`). -/
theorem thm2B_two_leaf_reduction (M : Nat)
    (hQ1 : ∀ j, 1 ≤ j → j ≤ M → ∀ x y, x + y = 3 * j - 2 → G (Q1 x y) = 0) :
    (∀ m, 1 ≤ m → m ≤ M + 2 → G (P 1 (3 * m - 1)) = 0) ∧
    (∀ m, m ≤ M + 1 → G (P 1 (3 * m + 1)) = 1) ∧
    (∀ m, m ≤ M + 3 → G (F (3 * m)) = 0) ∧
    (∀ m, m ≤ M + 2 → G (F (3 * m + 2)) = 1) ∧
    (∀ m, 1 ≤ m → m ≤ M + 2 → G (F (3 * m + 1)) ≥ 2) := by
  -- Simultaneous strong induction on bound `N` covering all `F_k` (k ≤ N) and `P(1, k)` (k + 2 ≤ N)
  suffices hmain : ∀ N,
      (∀ m, 1 ≤ m → m ≤ M + 2 → 3 * m + 1 ≤ N → G (P 1 (3 * m - 1)) = 0) ∧
      (∀ m, m ≤ M + 1 → 3 * m + 3 ≤ N → G (P 1 (3 * m + 1)) = 1) ∧
      (∀ m, m ≤ M + 3 → 3 * m ≤ N → G (F (3 * m)) = 0) ∧
      (∀ m, m ≤ M + 2 → 3 * m + 2 ≤ N → G (F (3 * m + 2)) = 1) ∧
      (∀ m, 1 ≤ m → m ≤ M + 2 → 3 * m + 1 ≤ N → G (F (3 * m + 1)) ≥ 2) by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmain (3 * M + 10)
    exact ⟨fun m hm1 hm2 => h1 m hm1 hm2 (by omega),
           fun m hm => h2 m hm (by omega),
           fun m hm => h3 m hm (by omega),
           fun m hm => h4 m hm (by omega),
           fun m hm1 hm2 => h5 m hm1 hm2 (by omega)⟩
  intro N
  induction N with
  | zero =>
    refine ⟨fun m hm1 _ hN => by omega,
            fun m _ hN => by omega,
            fun m _ hN => ?_,
            fun m _ hN => by omega,
            fun m hm1 _ hN => by omega⟩
    have hm0 : m = 0 := by omega
    subst hm0
    exact F_zero_val
  | succ N ih =>
    obtain ⟨ihP2, ihP1, ihF0, ihF2, ihF1⟩ := ih
    -- 1. Prove F (3 * m) = 0 for 3 * m ≤ N + 1
    have hF0' : ∀ m, m ≤ M + 3 → 3 * m ≤ N + 1 → G (F (3 * m)) = 0 := by
      intro m hm hle
      by_cases hm0 : m = 0
      · subst hm0; exact F_zero_val
      · apply G_eq_zero_of_all_ne
        intro q hq
        obtain ⟨a, b, hab, hgq⟩ := F_moves (3 * m) hq
        rw [hgq]
        exact P_ne_zero_of_sum_mod3_eq1 (m := m) (by omega)
          (fun j hj => ihF0 j (by omega) (by omega))
          (fun j hj => ihF2 j (by omega) (by omega))
          (fun j hj1 hj2 => ihP2 j hj1 (by omega) (by omega))
          a b (by omega)
    -- 2. Prove P 1 (3 * m - 1) = 0 for 1 ≤ m ≤ M + 2, 3 * m + 1 ≤ N + 1
    have hP2' : ∀ m, 1 ≤ m → m ≤ M + 2 → 3 * m + 1 ≤ N + 1 → G (P 1 (3 * m - 1)) = 0 := by
      intro m hm1 hm2 hle
      apply G_eq_zero_of_all_ne
      intro q hq
      rcases P1_moves (3 * m - 1) hq with hFk | ⟨a, b, hab, hgq⟩ | ⟨x, y, z, hxyz, hgq⟩
      · -- Move in leaf (N, 0) -> F (3*m - 1) = F (3*(m-1) + 2) = 1 ≠ 0
        rw [hFk]
        have hf := ihF2 (m - 1) (by omega) (by omega)
        rw [show 3 * (m - 1) + 2 = 3 * m - 1 from by omega] at hf
        rw [hf]; omega
      · -- killN -> P a b with a + b = 3 * m - 2
        rw [hgq]
        exact P_ne_zero_of_sum_mod3_eq1 hm1
          (fun j hj => ihF0 j (by omega) (by omega))
          (fun j hj => ihF2 j (by omega) (by omega))
          (fun j hj1 hj2 => ihP2 j hj1 (by omega) (by omega))
          a b (by omega)
      · -- 0-to-0 split -> Q x y z with x + y + z = 3 * m - 3
        rw [hgq]
        by_cases hz0 : z = 0
        · -- z = 0 -> Q x y 0 = P 1 (3*m - 2) = P 1 (3*(m-1) + 1) = 1 ≠ 0
          subst hz0
          rw [Q_zero_z]
          have hp := ihP1 (m - 1) (by omega) (by omega)
          rw [show 3 * (m - 1) + 1 = x + y + 1 from by omega] at hp
          rw [hp]; omega
        · have hs : (x + y) + z = 3 * m - 3 := by omega
          have hcases : ((x + y) % 3 = 2 ∧ z % 3 = 1) ∨
                        ((x + y) % 3 = 1 ∧ z % 3 = 2) ∨
                        ((x + y) % 3 = 0 ∧ z % 3 = 0) := by omega
          rcases hcases with ⟨hxy, hz⟩ | ⟨hxy, hz⟩ | ⟨hxy, hz⟩
          · -- (2, 1): killM in z at p = 0 (z = 1) or p = 1 (z ≥ 4)
            have hp_xy : G (P 1 (x + y)) = 0 := by
              have := ihP2 ((x + y + 1) / 3) (by omega) (by omega) (by omega)
              rwa [show 3 * ((x + y + 1) / 3) - 1 = x + y from by omega] at this
            by_cases hz1 : z = 1
            · obtain ⟨q', hst, hgq'⟩ := Q_killM x y z 0 (by omega)
              rw [hz1] at hgq'
              have hp00 : G (P 0 0) = 0 := by rw [P_zero_right, F_one_val]
              rw [hp_xy, show 1 - 1 - 0 = 0 from rfl, hp00] at hgq'
              have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
            · obtain ⟨q', hst, hgq'⟩ := Q_killM x y z 1 (by omega)
              have hp_z : G (P 1 (z - 1 - 1)) = 0 := by
                have := ihP2 ((z - 1) / 3) (by omega) (by omega) (by omega)
                rwa [show 3 * ((z - 1) / 3) - 1 = z - 1 - 1 from by omega] at this
              rw [hp_xy, hp_z] at hgq'
              have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
          · -- (1, 2): killM in z at p = 0 -> P 1 (x + y) ⊕ F z = 1 ^^^ 1 = 0
            obtain ⟨q', hst, hgq'⟩ := Q_killM x y z 0 (by omega)
            rw [Nat.sub_zero, P_symm 0 (z - 1), P_zero_right (z - 1), show z - 1 + 1 = z from by omega] at hgq'
            have hp_xy : G (P 1 (x + y)) = 1 := by
              have := ihP1 ((x + y) / 3) (by omega) (by omega)
              rwa [show 3 * ((x + y) / 3) + 1 = x + y from by omega] at this
            have hf_z : G (F z) = 1 := by
              have := ihF2 (z / 3) (by omega) (by omega)
              rwa [show 3 * (z / 3) + 2 = z from by omega] at this
            rw [hp_xy, hf_z] at hgq'
            have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
          · -- (0, 0): z ≥ 3; if x + y = 0 connect N to M, else M to 2nd 0 -> F z ⊕ Q1 = 0
            have hf_z : G (F z) = 0 := by
              have := ihF0 (z / 3) (by omega) (by omega)
              rwa [show 3 * (z / 3) = z from by omega] at this
            by_cases hxy0 : x + y = 0
            · have hx0 : x = 0 := by omega
              have hy0 : y = 0 := by omega
              subst hx0; subst hy0
              obtain ⟨q', hst, hgq'⟩ := Q_zero_xy z
              rw [hf_z] at hgq'
              have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
            · have hxy3 : x + y ≥ 3 := by omega
              by_cases hy2 : y ≥ 2
              · obtain ⟨q', hst, hgq'⟩ := Q_M_to_second_zero x y z hy2
                have hq1 : G (Q1 x (y - 2)) = 0 :=
                  hQ1 ((x + y) / 3) (by omega) (by omega) x (y - 2) (by omega)
                rw [hf_z, hq1] at hgq'
                have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
              · have hx2 : x ≥ 2 := by omega
                rw [Q_symm]
                obtain ⟨q', hst, hgq'⟩ := Q_M_to_second_zero y x z hx2
                have hq1 : G (Q1 y (x - 2)) = 0 :=
                  hQ1 ((x + y) / 3) (by omega) (by omega) y (x - 2) (by omega)
                rw [hf_z, hq1] at hgq'
                have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
    -- 3. Prove F (3 * m + 2) = 1 for m ≤ M + 2, 3 * m + 2 ≤ N + 1
    have hF2' : ∀ m, m ≤ M + 2 → 3 * m + 2 ≤ N + 1 → G (F (3 * m + 2)) = 1 := by
      intro m hm hle
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨q0, hst0, hgq0⟩ := F_step_P 0 0
        have hg0 : G q0 = 0 := by rw [hgq0, P_zero_right, F_one_val]
        apply G_eq_one_of hst0 hg0
        intro q hq
        obtain ⟨a, b, hab, hgq⟩ := F_moves 2 hq
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha; subst hb
        rw [hgq, P_zero_right, F_one_val]; omega
      · obtain ⟨q0, hst0, hgq0⟩ := F_step_P 1 (3 * m - 1)
        have heq_idx : 1 + (3 * m - 1) + 2 = 3 * m + 2 := by omega
        rw [heq_idx] at hst0
        have hg0 : G q0 = 0 := by rw [hgq0]; exact hP2' m (by omega) hm (by omega)
        apply G_eq_one_of hst0 hg0
        intro q hq
        obtain ⟨a, b, hab, hgq⟩ := F_moves (3 * m + 2) hq
        rw [hgq]
        exact P_ne_one_of_sum_mod3_eq0 (m := m)
          (fun j hj => ihF0 j (by omega) (by omega))
          (fun j hj => ihF2 j (by omega) (by omega))
          (fun j hj1 hj2 => ihP2 j hj1 (by omega) (by omega))
          (fun j hj => ihP1 j (by omega) (by omega))
          a b (by omega)
    -- 4. Prove F (3 * m + 1) ≥ 2 for 1 ≤ m ≤ M + 2, 3 * m + 1 ≤ N + 1
    have hF1' : ∀ m, 1 ≤ m → m ≤ M + 2 → 3 * m + 1 ≤ N + 1 → G (F (3 * m + 1)) ≥ 2 := by
      intro m hm1 hm2 hle
      obtain ⟨q0, hst0, hgq0⟩ := F_step_P (3 * m - 1) 0
      have heq0 : 3 * m - 1 + 0 + 2 = 3 * m + 1 := by omega
      rw [heq0] at hst0
      have hg0 : G q0 = 0 := by
        rw [hgq0, P_zero_right, show 3 * m - 1 + 1 = 3 * m from by omega]
        exact ihF0 m (by omega) (by omega)
      obtain ⟨q1, hst1, hgq1⟩ := F_step_P 1 (3 * (m - 1) + 1)
      have heq1 : 1 + (3 * (m - 1) + 1) + 2 = 3 * m + 1 := by omega
      rw [heq1] at hst1
      have hg1 : G q1 = 1 := by
        rw [hgq1]; exact ihP1 (m - 1) (by omega) (by omega)
      exact G_ge_two_of hst0 hg0 hst1 hg1
    -- 5. Prove P 1 (3 * m + 1) = 1 for m ≤ M + 1, 3 * m + 3 ≤ N + 1
    have hP1' : ∀ m, m ≤ M + 1 → 3 * m + 3 ≤ N + 1 → G (P 1 (3 * m + 1)) = 1 := by
      intro m hm hle
      by_cases hm0 : m = 0
      · subst hm0
        -- Base case P 1 1 = 1: move in leaf gives F 1 = 0, and every move gives 0 ≠ 1
        obtain ⟨q0, hst0, hgq0⟩ := P_killN 1 1 0 (by omega)
        have hg0 : G q0 = 0 := by
          rw [hgq0, F_one_val, show 1 - 1 - 0 = 0 from rfl, P_zero_right, F_one_val]; rfl
        apply G_eq_one_of hst0 hg0
        intro q hq
        rcases P1_moves 1 hq with hFk | ⟨a, b, hab, hgq⟩ | ⟨x, y, z, hxyz, _⟩
        · rw [hFk, F_one_val]; omega
        · have ha : a = 0 := by omega
          have hb : b = 0 := by omega
          subst ha; subst hb
          rw [hgq, P_zero_right, F_one_val]; omega
        · omega
      · -- Option 0 exists (via P_symm + P_killN at p = 1 -> F 1 ⊕ P 1 (3*m - 1) = 0)
        have hne0 : G (P 1 (3 * m + 1)) ≠ 0 := by
          rw [P_symm]
          obtain ⟨q0, hst0, hgq0⟩ := P_killN (3 * m + 1) 1 1 (by omega)
          have hg0 : G q0 = 0 := by
            rw [hgq0, F_one_val, Nat.zero_xor, show 3 * m + 1 - 1 - 1 = 3 * m - 1 from by omega]
            exact ihP2 m (by omega) (by omega) (by omega)
          have hne := G_ne_of_step hst0; rw [hg0] at hne; exact hne
        -- No option has nimber 1:
        have hno1 : ∀ q, RawStep (P 1 (3 * m + 1)) q → G q ≠ 1 := by
          intro q hq
          rcases P1_moves (3 * m + 1) hq with hFk | ⟨a, b, hab, hgq⟩ | ⟨x, y, z, hxyz, hgq⟩
          · -- Leaf move -> F (3 * m + 1) ≥ 2 ≠ 1
            rw [hFk]
            have hge2 := ihF1 m (by omega) (by omega) (by omega)
            omega
          · -- killN -> P a b with a + b = 3 * m
            rw [hgq]
            exact P_ne_one_of_sum_mod3_eq0 (m := m)
              (fun j hj => ihF0 j (by omega) (by omega))
              (fun j hj => ihF2 j (by omega) (by omega))
              (fun j hj1 hj2 => ihP2 j hj1 (by omega) (by omega))
              (fun j hj => ihP1 j (by omega) (by omega))
              a b (by omega)
          · -- 0-to-0 split -> Q x y z with x + y + z = 3 * m - 1
            rw [hgq]
            by_cases hz0 : z = 0
            · -- z = 0 -> Q x y 0 = P 1 (3 * m), which has killN at p = 1 to P 1 (3 * m - 2) = 1
              subst hz0
              rw [Q_zero_z, P_symm]
              obtain ⟨q', hst, hgq'⟩ := P_killN (x + y + 1) 1 1 (by omega)
              have hp1 : G (P 1 (x + y + 1 - 1 - 1)) = 1 := by
                have := ihP1 (m - 1) (by omega) (by omega)
                rwa [show 3 * (m - 1) + 1 = x + y + 1 - 1 - 1 from by omega] at this
              rw [F_one_val, Nat.zero_xor, hp1] at hgq'
              have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
            · have hs : (x + y) + z = 3 * m - 1 := by omega
              have hcases : ((x + y) % 3 = 2 ∧ z % 3 = 0) ∨
                            ((x + y) % 3 = 1 ∧ z % 3 = 1) ∨
                            ((x + y) % 3 = 0 ∧ z % 3 = 2) := by omega
              rcases hcases with ⟨hxy, hz⟩ | ⟨hxy, hz⟩ | ⟨hxy, hz⟩
              · -- (2, 0), z ≥ 3: killM at p = 1 -> P 1 (x + y) ⊕ P 1 (z - 2) = 0 ^^^ 1 = 1
                obtain ⟨q', hst, hgq'⟩ := Q_killM x y z 1 (by omega)
                have hp_xy : G (P 1 (x + y)) = 0 := by
                  have := ihP2 ((x + y + 1) / 3) (by omega) (by omega) (by omega)
                  rwa [show 3 * ((x + y + 1) / 3) - 1 = x + y from by omega] at this
                have hp_z : G (P 1 (z - 1 - 1)) = 1 := by
                  have := ihP1 ((z - 2) / 3) (by omega) (by omega)
                  rwa [show 3 * ((z - 2) / 3) + 1 = z - 1 - 1 from by omega] at this
                rw [hp_xy, hp_z] at hgq'
                have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
              · -- (1, 1): killM at p = 0 (z = 1) or p = 1 (z ≥ 4) -> 1 ^^^ 0 = 1
                have hp_xy : G (P 1 (x + y)) = 1 := by
                  have := ihP1 ((x + y) / 3) (by omega) (by omega)
                  rwa [show 3 * ((x + y) / 3) + 1 = x + y from by omega] at this
                by_cases hz1 : z = 1
                · obtain ⟨q', hst, hgq'⟩ := Q_killM x y z 0 (by omega)
                  rw [hz1] at hgq'
                  have hp00 : G (P 0 0) = 0 := by rw [P_zero_right, F_one_val]
                  rw [hp_xy, show 1 - 1 - 0 = 0 from rfl, hp00] at hgq'
                  have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
                · obtain ⟨q', hst, hgq'⟩ := Q_killM x y z 1 (by omega)
                  have hp_z : G (P 1 (z - 1 - 1)) = 0 := by
                    have := ihP2 ((z - 1) / 3) (by omega) (by omega) (by omega)
                    rwa [show 3 * ((z - 1) / 3) - 1 = z - 1 - 1 from by omega] at this
                  rw [hp_xy, hp_z] at hgq'
                  have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
              · -- (0, 2), z ≥ 2: if x + y = 0 connect N to M, else M to 2nd 0 -> F z ⊕ Q1 = 1 ^^^ 0 = 1
                have hf_z : G (F z) = 1 := by
                  have := ihF2 (z / 3) (by omega) (by omega)
                  rwa [show 3 * (z / 3) + 2 = z from by omega] at this
                by_cases hxy0 : x + y = 0
                · have hx0 : x = 0 := by omega
                  have hy0 : y = 0 := by omega
                  subst hx0; subst hy0
                  obtain ⟨q', hst, hgq'⟩ := Q_zero_xy z
                  rw [hf_z] at hgq'
                  have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
                · have hxy3 : x + y ≥ 3 := by omega
                  by_cases hy2 : y ≥ 2
                  · obtain ⟨q', hst, hgq'⟩ := Q_M_to_second_zero x y z hy2
                    have hq1 : G (Q1 x (y - 2)) = 0 :=
                      hQ1 ((x + y) / 3) (by omega) (by omega) x (y - 2) (by omega)
                    rw [hf_z, hq1] at hgq'
                    have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
                  · have hx2 : x ≥ 2 := by omega
                    rw [Q_symm]
                    obtain ⟨q', hst, hgq'⟩ := Q_M_to_second_zero y x z hx2
                    have hq1 : G (Q1 y (x - 2)) = 0 :=
                      hQ1 ((x + y) / 3) (by omega) (by omega) y (x - 2) (by omega)
                    rw [hf_z, hq1] at hgq'
                    have hne := G_ne_of_step hst; rw [hgq'] at hne; exact hne
        -- Combine hne0 and hno1 to conclude G (P 1 (3 * m + 1)) = 1
        by_cases h1 : G (P 1 (3 * m + 1)) = 1
        · exact h1
        · exfalso
          have hgt : 1 < G (P 1 (3 * m + 1)) := by omega
          cases hN : G_spec (P 1 (3 * m + 1)) with
          | mk _ g _ _ cover_mem cover_nim =>
            exact hno1 (g 1) (cover_mem 1 hgt) (G_eq_iff.mpr (cover_nim 1 hgt))
    exact ⟨hP2', hP1', hF0', hF2', hF1'⟩

/-! ### 7. Theorem 2C: Separating Path Closure (`R a1 a2 b1 b2`) -/

theorem R_symm_a (a1 a2 b1 b2 : Nat) : G (R a1 a2 b1 b2) = G (R a2 a1 b1 b2) := by
  unfold R
  have hrev : DihedralRegion
      (1 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0)
      (1 :: List.replicate a2 0 ++ [3] ++ List.replicate a1 0) := by
    have h1 := DihedralRegion.rev (1 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0)
    have hrev_eq : (1 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0).reverse =
        (List.replicate a2 0 ++ [3] ++ List.replicate a1 0) ++ [1] := by
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hrev_eq] at h1
    exact h1.trans (DihedralRegion.rot1_inv _ 1)
  exact G_dihedral_region [[1, 0]] [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]] hrev

theorem R_symm_sides (a1 a2 b1 b2 : Nat) : G (R a1 a2 b1 b2) = G (R b1 b2 a1 a2) := by
  let π := swapPerm 1 2 (by omega) (by omega)
  rw [← G_rename π]
  have hren : renamePos π.toFun (R a1 a2 b1 b2) =
      [[2, 0],
       2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0,
       3 :: List.replicate b1 0 ++ [1] ++ List.replicate b2 0,
       [1, 0]] := by
    simp [R, renamePos, renameRegion, List.map_append, π, swapPerm, swapNat]
  rw [hren]
  -- Permute [r0, r1, r2, r3] -> [r3, r2, r1, r0]
  have hperm : G [[2, 0],
       2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0,
       3 :: List.replicate b1 0 ++ [1] ++ List.replicate b2 0,
       [1, 0]] =
      G [[1, 0],
       3 :: List.replicate b1 0 ++ [1] ++ List.replicate b2 0,
       2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0,
       [2, 0]] := by
    apply G_perm
    have hrev_perm : ∀ {α : Type} (l : List α), l.Perm l.reverse := fun l => List.reverse_perm l |>.symm
    exact hrev_perm _
  rw [hperm]
  -- Rotate middle two regions so 1 leads region 1 and 3 leads region 2
  have hrot1 : DihedralRegion
      (3 :: List.replicate b1 0 ++ [1] ++ List.replicate b2 0)
      (1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0) := by
    have h1 : 3 :: List.replicate b1 0 ++ [1] ++ List.replicate b2 0 =
        (3 :: List.replicate b1 0) ++ (1 :: List.replicate b2 0) := by simp [List.append_assoc]
    have h2 : 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0 =
        (1 :: List.replicate b2 0) ++ (3 :: List.replicate b1 0) := by simp [List.append_assoc]
    rw [h1, h2]; exact DihedralRegion.rot _ _
  have hrot2 : DihedralRegion
      (2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0)
      (3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0) := by
    have h1 : 2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0 =
        (2 :: List.replicate a1 0) ++ (3 :: List.replicate a2 0) := by simp [List.append_assoc]
    have h2 : 3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0 =
        (3 :: List.replicate a2 0) ++ (2 :: List.replicate a1 0) := by simp [List.append_assoc]
    rw [h1, h2]; exact DihedralRegion.rot _ _
  have hg1 := G_dihedral_region [[1, 0]] [2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0, [2, 0]] hrot1
  change G [[1, 0], 3 :: List.replicate b1 0 ++ [1] ++ List.replicate b2 0,
            2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0, [2, 0]] =
         G [[1, 0], 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0,
            2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0, [2, 0]] at hg1
  rw [hg1]
  have hg2 := G_dihedral_region [[1, 0], 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0] [[2, 0]] hrot2
  change G [[1, 0], 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0,
            2 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0, [2, 0]] =
         G [[1, 0], 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0,
            3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0, [2, 0]] at hg2
  rw [hg2]
  have hrev_b : DihedralRegion
      (3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0)
      (3 :: List.replicate a1 0 ++ [2] ++ List.replicate a2 0) := by
    have h1 := DihedralRegion.rev (3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0)
    have hrev_eq : (3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0).reverse =
        (List.replicate a1 0 ++ [2] ++ List.replicate a2 0) ++ [3] := by
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hrev_eq] at h1
    exact h1.trans (DihedralRegion.rot1_inv _ 3)
  have hg3 := G_dihedral_region [[1, 0], 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0] [[2, 0]] hrev_b
  change G [[1, 0], 1 :: List.replicate b2 0 ++ [3] ++ List.replicate b1 0,
            3 :: List.replicate a2 0 ++ [2] ++ List.replicate a1 0, [2, 0]] =
         G (R b2 b1 a1 a2) at hg3
  rw [hg3]
  exact R_symm_a b2 b1 a1 a2

/-- Connecting `1` to `3` in `[1, 3]` of `R 0 0 b1 b2` leaves `P 1 (b1 + b2)`. -/
theorem R_zero_A (b1 b2 : Nat) :
    ∃ q, RawStep (R 0 0 b1 b2) q ∧ G q = G (P 1 (b1 + b2)) := by
  have hw : FreshIn 4 ([[1, 0]] ++ ([] ++ [1] ++ [] ++ [3] ++ []) ::
      [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]) := by
    refine ⟨by omega, ?_⟩
    intro hm; rw [mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h4r⟩ := hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp at h4r
    · simp at h4r
    · simp only [List.mem_cons, List.mem_append] at h4r
      rcases h4r with h | (h | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · simp at h4r
  have hst := RawStep.move [[1, 0]] [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]
    [] [] [] 1 3 4 hw
  have hrm1 : removeVerts 1 3 [1, 0] = [0] := by decide
  have hrm2 : removeVerts 1 3 [2, 0] = [2, 0] := by decide
  have hrm3 : removeVerts 1 3 (3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0) =
      List.replicate b1 0 ++ [2] ++ List.replicate b2 0 := by
    have h1 : removeVerts 1 3 (3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0) =
        removeVerts 1 3 (List.replicate b1 0) ++ removeVerts 1 3 [2] ++ removeVerts 1 3 (List.replicate b2 0) := by
      simp [removeVerts, List.filter_append]
    rw [h1, removeVerts_replicate_zero, removeVerts_replicate_zero]
    have h2 : removeVerts 1 3 [2] = [2] := by decide
    rw [h2]
  simp only [List.map_cons, List.map_nil, hrm1, hrm2, hrm3, List.append_nil] at hst
  refine ⟨[[0], [4], [4], List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]], hst, ?_⟩
  have hdisj : DisjointVerts [[0], [4], [4]] [List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]] := by
    intro v hv1 hv2
    rw [mem_posVerts_iff] at hv1 hv2
    obtain ⟨hv0, r1, hr1, hvr1⟩ := hv1
    obtain ⟨_, r2, hr2, hvr2⟩ := hv2
    have hv4 : v = 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
      rcases hr1 with rfl | rfl | rfl <;> simp at hvr1 <;> omega
    subst hv4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvr2
      rcases hvr2 with (h | h) | h
      · have := List.eq_of_mem_replicate h; omega
      · omega
      · have := List.eq_of_mem_replicate h; omega
    · simp at hvr2
  have h1 := G_append_dead_left [[0], [4], [4]] [List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]
    (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp) hdisj
  simp only [List.cons_append, List.nil_append] at h1
  rw [h1]
  -- Rotate 0^b1 ++ [2] ++ 0^b2 -> 2 :: 0^(b1 + b2)
  have hrot : DihedralRegion
      (List.replicate b1 0 ++ [2] ++ List.replicate b2 0)
      (2 :: List.replicate (b1 + b2) 0) := by
    have ha : List.replicate b1 0 ++ [2] ++ List.replicate b2 0 =
        List.replicate b1 0 ++ (2 :: List.replicate b2 0) := by simp [List.append_assoc]
    have hb : 2 :: List.replicate (b1 + b2) 0 =
        (2 :: List.replicate b2 0) ++ List.replicate b1 0 := by
      simp [Nat.add_comm]
    rw [ha, hb]; exact DihedralRegion.rot _ _
  have hgrot := G_dihedral_region [] [[2, 0]] hrot
  simp only [List.nil_append] at hgrot
  rw [hgrot, G_perm (List.Perm.swap _ _ [])]
  let π := swapPerm 2 1 (by omega) (by omega)
  rw [← G_rename π]
  have hren : renamePos π.toFun [[2, 0], 2 :: List.replicate (b1 + b2) 0] = P 1 (b1 + b2) := by
    simp [P, renamePos, renameRegion, π, swapPerm, swapNat]
  rw [hren]

/-- In `R a1 a2 b1 b2` with `a2 ≥ 2`, connecting `3` to the 2nd `0` in `0^{a2}` yields
`Q1 a1 (a2 - 2) ⊕ P 1 (b1 + b2)`. -/
theorem R_K_to_second_zero (a1 a2 b1 b2 : Nat) (ha2 : a2 ≥ 2) :
    ∃ q, RawStep (R a1 a2 b1 b2) q ∧ G q = G (Q1 a1 (a2 - 2)) ^^^ G (P 1 (b1 + b2)) := by
  have hsplit : 1 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0 =
      (1 :: List.replicate a1 0) ++ [3] ++ [0] ++ [0] ++ List.replicate (a2 - 2) 0 := by
    have h1 : a2 = 2 + (a2 - 2) := by omega
    rw [h1, ← replicate_append]; simp [List.append_assoc]
  have hw : FreshIn 4 ([[1, 0]] ++
      ((1 :: List.replicate a1 0) ++ [3] ++ [0] ++ [0] ++ List.replicate (a2 - 2) 0) ::
      [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]) := by
    refine ⟨by omega, ?_⟩
    intro hm; rw [← hsplit, mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h4r⟩ := hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp at h4r
    · simp only [List.mem_cons, List.mem_append] at h4r
      rcases h4r with h | (h | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · simp only [List.mem_cons, List.mem_append] at h4r
      rcases h4r with h | (h | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · simp at h4r
  have hst := RawStep.move [[1, 0]] [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]
    (1 :: List.replicate a1 0) [0] (List.replicate (a2 - 2) 0) 3 0 4 hw
  rw [← hsplit] at hst
  have hrm1 : removeVerts 3 0 [1, 0] = [1, 0] := by decide
  have hrm2 : removeVerts 3 0 [2, 0] = [2, 0] := by decide
  have hrm3 : removeVerts 3 0 (3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0) =
      List.replicate b1 0 ++ [2] ++ List.replicate b2 0 := by
    have h1 : removeVerts 3 0 (3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0) =
        removeVerts 3 0 (List.replicate b1 0) ++ removeVerts 3 0 [2] ++ removeVerts 3 0 (List.replicate b2 0) := by
      simp [removeVerts, List.filter_append]
    rw [h1, removeVerts_replicate_zero, removeVerts_replicate_zero]
    have h2 : removeVerts 3 0 [2] = [2] := by decide
    rw [h2]
  simp only [List.map_cons, List.map_nil, hrm1, hrm2, hrm3] at hst
  refine ⟨[[1, 0], [4, 0], 4 :: (List.replicate (a2 - 2) 0 ++ 1 :: List.replicate a1 0),
           List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]], hst, ?_⟩
  let leftPart : Pos := [[1, 0], [4, 0], 4 :: (List.replicate (a2 - 2) 0 ++ 1 :: List.replicate a1 0)]
  let rightPart : Pos := [List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]
  have hdisj : DisjointVerts leftPart rightPart := by
    intro v hv1 hv2
    rw [mem_posVerts_iff] at hv1 hv2
    obtain ⟨hv0, r1, hr1, hvr1⟩ := hv1
    obtain ⟨_, r2, hr2, hvr2⟩ := hv2
    have hv14 : v = 1 ∨ v = 4 := by
      simp only [leftPart, List.mem_cons, List.not_mem_nil, or_false] at hr1
      rcases hr1 with rfl | rfl | rfl
      · simp at hvr1; rcases hvr1 with rfl | rfl <;> first | (left; rfl) | omega
      · simp at hvr1; rcases hvr1 with rfl | rfl <;> first | (right; rfl) | omega
      · rcases List.mem_cons.mp hvr1 with rfl | hm
        · right; rfl
        · simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with h | rfl | h
          · exact absurd (List.eq_of_mem_replicate h) hv0
          · left; rfl
          · exact absurd (List.eq_of_mem_replicate h) hv0
    have hv2' : v = 2 := by
      simp only [rightPart, List.mem_cons, List.not_mem_nil, or_false] at hr2
      rcases hr2 with rfl | rfl
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvr2
        rcases hvr2 with (h | h) | h
        · exact absurd (List.eq_of_mem_replicate h) hv0
        · exact h
        · exact absurd (List.eq_of_mem_replicate h) hv0
      · simp at hvr2; rcases hvr2 with rfl | rfl <;> first | rfl | omega
    omega
  change G (leftPart ++ rightPart) = _
  rw [G_append_disjoint hdisj]
  congr 1
  · -- leftPart = Q1 a1 (a2 - 2)
    have hperm : G leftPart =
        G [[1, 0], 4 :: (List.replicate (a2 - 2) 0 ++ 1 :: List.replicate a1 0), [4, 0]] :=
      G_perm (List.Perm.cons _ (List.Perm.swap _ _ []))
    rw [hperm]
    have hrot : DihedralRegion
        (4 :: (List.replicate (a2 - 2) 0 ++ 1 :: List.replicate a1 0))
        (1 :: List.replicate a1 0 ++ [4] ++ List.replicate (a2 - 2) 0) := by
      have h1 : 4 :: (List.replicate (a2 - 2) 0 ++ 1 :: List.replicate a1 0) =
          (4 :: List.replicate (a2 - 2) 0) ++ (1 :: List.replicate a1 0) := by simp
      have h2 : 1 :: List.replicate a1 0 ++ [4] ++ List.replicate (a2 - 2) 0 =
          (1 :: List.replicate a1 0) ++ (4 :: List.replicate (a2 - 2) 0) := by simp [List.append_assoc]
      rw [h1, h2]; exact DihedralRegion.rot _ _
    have hgrot := G_dihedral_region [[1, 0]] [[4, 0]] hrot
    change G [[1, 0], 4 :: (List.replicate (a2 - 2) 0 ++ 1 :: List.replicate a1 0), [4, 0]] =
           G [[1, 0], 1 :: List.replicate a1 0 ++ [4] ++ List.replicate (a2 - 2) 0, [4, 0]] at hgrot
    rw [hgrot]
    let π := swapPerm 4 2 (by omega) (by omega)
    rw [← G_rename π]
    have hren : renamePos π.toFun
        [[1, 0], 1 :: List.replicate a1 0 ++ [4] ++ List.replicate (a2 - 2) 0, [4, 0]] =
        Q1 a1 (a2 - 2) := by
      have hπ1 : π.toFun 1 = 1 := by simp [π, swapPerm, swapNat]
      have hπ4 : π.toFun 4 = 2 := by simp [π, swapPerm, swapNat]
      simp only [Q1, Q, renamePos, renameRegion, List.map_cons, List.map_nil, List.map_append,
        List.map_replicate, hπ1, hπ4, π.map_zero]
      rfl
    rw [hren]
  · -- rightPart = P 1 (b1 + b2)
    have hrot : DihedralRegion
        (List.replicate b1 0 ++ [2] ++ List.replicate b2 0)
        (2 :: List.replicate (b1 + b2) 0) := by
      have ha : List.replicate b1 0 ++ [2] ++ List.replicate b2 0 =
          List.replicate b1 0 ++ (2 :: List.replicate b2 0) := by simp [List.append_assoc]
      have hb : 2 :: List.replicate (b1 + b2) 0 =
          (2 :: List.replicate b2 0) ++ List.replicate b1 0 := by simp [Nat.add_comm]
      rw [ha, hb]; exact DihedralRegion.rot _ _
    have hgrot := G_dihedral_region [] [[2, 0]] hrot
    simp only [List.nil_append] at hgrot
    change G ([List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]) = _
    rw [hgrot, G_perm (List.Perm.swap _ _ [])]
    let π := swapPerm 2 1 (by omega) (by omega)
    rw [← G_rename π]
    have hren : renamePos π.toFun [[2, 0], 2 :: List.replicate (b1 + b2) 0] = P 1 (b1 + b2) := by
      simp [P, renamePos, renameRegion, π, swapPerm, swapNat]
    rw [hren]

/-- In `R a1 a2 b1 b2` with `a2 ≥ 1`, connecting `3` to its immediate neighbor `0` in `0^{a2}`
yields `P 1 (a1 + a2) ⊕ P 1 (b1 + b2)`. -/
theorem R_K_to_first_zero (a1 a2 b1 b2 : Nat) (ha2 : a2 ≥ 1) :
    ∃ q, RawStep (R a1 a2 b1 b2) q ∧ G q = G (P 1 (a1 + a2)) ^^^ G (P 1 (b1 + b2)) := by
  have hsplit : 1 :: List.replicate a1 0 ++ [3] ++ List.replicate a2 0 =
      (1 :: List.replicate a1 0) ++ [3] ++ [] ++ [0] ++ List.replicate (a2 - 1) 0 := by
    have h1 : a2 = 1 + (a2 - 1) := by omega
    rw [h1, ← replicate_append]; simp [List.append_assoc]
  have hw : FreshIn 4 ([[1, 0]] ++
      ((1 :: List.replicate a1 0) ++ [3] ++ [] ++ [0] ++ List.replicate (a2 - 1) 0) ::
      [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]) := by
    refine ⟨by omega, ?_⟩
    intro hm; rw [← hsplit, mem_posVerts_iff] at hm
    obtain ⟨_, r, hr, h4r⟩ := hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp at h4r
    · simp only [List.mem_cons, List.mem_append] at h4r
      rcases h4r with h | (h | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · simp only [List.mem_cons, List.mem_append] at h4r
      rcases h4r with h | (h | h) | h
      · omega
      · have := List.eq_of_mem_replicate h; omega
      · simp at h
      · have := List.eq_of_mem_replicate h; omega
    · simp at h4r
  have hst := RawStep.move [[1, 0]] [3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]
    (1 :: List.replicate a1 0) [] (List.replicate (a2 - 1) 0) 3 0 4 hw
  rw [← hsplit] at hst
  have hrm1 : removeVerts 3 0 [1, 0] = [1, 0] := by decide
  have hrm2 : removeVerts 3 0 [2, 0] = [2, 0] := by decide
  have hrm3 : removeVerts 3 0 (3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0) =
      List.replicate b1 0 ++ [2] ++ List.replicate b2 0 := by
    have h1 : removeVerts 3 0 (3 :: List.replicate b1 0 ++ [2] ++ List.replicate b2 0) =
        removeVerts 3 0 (List.replicate b1 0) ++ removeVerts 3 0 [2] ++ removeVerts 3 0 (List.replicate b2 0) := by
      simp [removeVerts, List.filter_append]
    rw [h1, removeVerts_replicate_zero, removeVerts_replicate_zero]
    have h2 : removeVerts 3 0 [2] = [2] := by decide
    rw [h2]
  simp only [List.map_cons, List.map_nil, hrm1, hrm2, hrm3] at hst
  refine ⟨[[1, 0], [4], 4 :: (List.replicate (a2 - 1) 0 ++ 1 :: List.replicate a1 0),
           List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]], hst, ?_⟩
  let leftPart : Pos := [[1, 0], [4], 4 :: (List.replicate (a2 - 1) 0 ++ 1 :: List.replicate a1 0)]
  let rightPart : Pos := [List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]
  have hdisj : DisjointVerts leftPart rightPart := by
    intro v hv1 hv2
    rw [mem_posVerts_iff] at hv1 hv2
    obtain ⟨hv0, r1, hr1, hvr1⟩ := hv1
    obtain ⟨_, r2, hr2, hvr2⟩ := hv2
    have hv14 : v = 1 ∨ v = 4 := by
      simp only [leftPart, List.mem_cons, List.not_mem_nil, or_false] at hr1
      rcases hr1 with rfl | rfl | rfl
      · simp at hvr1; rcases hvr1 with rfl | rfl <;> first | (left; rfl) | omega
      · simp at hvr1; right; exact hvr1
      · rcases List.mem_cons.mp hvr1 with rfl | hm
        · right; rfl
        · simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with h | rfl | h
          · exact absurd (List.eq_of_mem_replicate h) hv0
          · left; rfl
          · exact absurd (List.eq_of_mem_replicate h) hv0
    have hv2' : v = 2 := by
      simp only [rightPart, List.mem_cons, List.not_mem_nil, or_false] at hr2
      rcases hr2 with rfl | rfl
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvr2
        rcases hvr2 with (h | h) | h
        · exact absurd (List.eq_of_mem_replicate h) hv0
        · exact h
        · exact absurd (List.eq_of_mem_replicate h) hv0
      · simp at hvr2; rcases hvr2 with rfl | rfl <;> first | rfl | omega
    omega
  change G (leftPart ++ rightPart) = _
  rw [G_append_disjoint hdisj]
  congr 1
  · -- leftPart: demote dead [4] -> [[1, 0], 0 :: (0^(a2-1) ++ 1 :: 0^a1)] = P 1 (a1 + a2)
    have hperm : G leftPart =
        G ([[4]] ++ [[1, 0], 4 :: (List.replicate (a2 - 1) 0 ++ 1 :: List.replicate a1 0)]) :=
      G_perm (List.Perm.swap _ _ _)
    rw [hperm]
    have h0f : ∀ n, (List.replicate n 0).filter (· == 4) = [] := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
    have hdem := G_demote_dead 4 (by omega) [[4]]
      [[1, 0], 4 :: (List.replicate (a2 - 1) 0 ++ 1 :: List.replicate a1 0)]
      (by intro r hr; simp at hr; subst hr; simp)
      (by unfold countVertPos; simp [List.filter_append, h0f])
    rw [hdem]
    have h0m : ∀ n, (List.replicate n 0).map (fun a => if (a == 4) = true then 0 else a) = List.replicate n 0 := by
      intro n; simp [List.map_replicate]
    have hd1 : demoteC 4 [1, 0] = [1, 0] := by decide
    have hd2 : demoteC 4 (4 :: (List.replicate (a2 - 1) 0 ++ 1 :: List.replicate a1 0)) =
        List.replicate a2 0 ++ (1 :: List.replicate a1 0) := by
      unfold demoteC
      simp only [List.map_cons, List.map_append, h0m]
      have h44 : (4 == 4) = true := rfl
      have h14 : (1 == 4) = false := rfl
      simp only [h44, h14, Bool.false_eq_true, ↓reduceIte]
      have ha2' : 0 :: (List.replicate (a2 - 1) 0 ++ 1 :: List.replicate a1 0) =
          (0 :: List.replicate (a2 - 1) 0) ++ (1 :: List.replicate a1 0) := rfl
      rw [ha2', ← List.replicate_succ, show a2 - 1 + 1 = a2 from by omega]
    simp only [List.map_cons, List.map_nil, hd1, hd2]
    have hrot : DihedralRegion
        (List.replicate a2 0 ++ (1 :: List.replicate a1 0))
        (1 :: List.replicate (a1 + a2) 0) := by
      have hb : 1 :: List.replicate (a1 + a2) 0 = (1 :: List.replicate a1 0) ++ List.replicate a2 0 := by
        simp
      rw [hb]; exact DihedralRegion.rot _ _
    have hgrot := G_dihedral_region [[1, 0]] [] hrot
    simpa [P] using hgrot
  · -- rightPart = P 1 (b1 + b2)
    have hrot : DihedralRegion
        (List.replicate b1 0 ++ [2] ++ List.replicate b2 0)
        (2 :: List.replicate (b1 + b2) 0) := by
      have ha : List.replicate b1 0 ++ [2] ++ List.replicate b2 0 =
          List.replicate b1 0 ++ (2 :: List.replicate b2 0) := by simp [List.append_assoc]
      have hb : 2 :: List.replicate (b1 + b2) 0 =
          (2 :: List.replicate b2 0) ++ List.replicate b1 0 := by simp [Nat.add_comm]
      rw [ha, hb]; exact DihedralRegion.rot _ _
    have hgrot := G_dihedral_region [] [[2, 0]] hrot
    simp only [List.nil_append] at hgrot
    change G ([List.replicate b1 0 ++ [2] ++ List.replicate b2 0, [2, 0]]) = _
    rw [hgrot, G_perm (List.Perm.swap _ _ [])]
    let π := swapPerm 2 1 (by omega) (by omega)
    rw [← G_rename π]
    have hren : renamePos π.toFun [[2, 0], 2 :: List.replicate (b1 + b2) 0] = P 1 (b1 + b2) := by
      simp [P, renamePos, renameRegion, π, swapPerm, swapNat]
    rw [hren]

/-- **Theorem 2C (Separating Path Closure):**
Under the induction hypothesis for `P(1, ·)` and `Q1` up to `A + B`, every 4-region separating
path `R a1 a2 b1 b2` with `(a1 + a2) + (b1 + b2) ≡ 2 [MOD 3]` has `G (R a1 a2 b1 b2) ≠ 0`. -/
theorem thm2C_separating_closure (a1 a2 b1 b2 : Nat)
    (hmod : (a1 + a2 + (b1 + b2)) % 3 = 2)
    (hP2 : ∀ m, 1 ≤ m → 3 * m - 1 ≤ a1 + a2 + (b1 + b2) → G (P 1 (3 * m - 1)) = 0)
    (hP1 : ∀ m, 3 * m + 1 ≤ a1 + a2 + (b1 + b2) → G (P 1 (3 * m + 1)) = 1)
    (hQ1 : ∀ x y, x + y + 2 ≤ a1 + a2 + (b1 + b2) → (x + y + 2) % 3 = 0 → G (Q1 x y) = 0) :
    G (R a1 a2 b1 b2) ≠ 0 := by
  let A := a1 + a2
  let B := b1 + b2
  have hcases : (A % 3 = 0 ∧ B % 3 = 2) ∨ (A % 3 = 2 ∧ B % 3 = 0) ∨ (A % 3 = 1 ∧ B % 3 = 1) := by
    omega
  rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- (A, B) ≡ (0, 2) (mod 3)
    have hPB : G (P 1 B) = 0 := by
      have := hP2 ((B + 1) / 3) (by omega) (by omega)
      rwa [show 3 * ((B + 1) / 3) - 1 = B from by omega] at this
    by_cases hA0 : A = 0
    · have ha1 : a1 = 0 := by omega
      have ha2 : a2 = 0 := by omega
      subst ha1; subst ha2
      obtain ⟨q, hst, hgq⟩ := R_zero_A b1 b2
      rw [hPB] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · have hA3 : A ≥ 3 := by omega
      by_cases ha2 : a2 ≥ 2
      · obtain ⟨q, hst, hgq⟩ := R_K_to_second_zero a1 a2 b1 b2 ha2
        have hq1 : G (Q1 a1 (a2 - 2)) = 0 := hQ1 a1 (a2 - 2) (by omega) (by omega)
        rw [hq1, hPB] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
      · have ha1 : a1 ≥ 2 := by omega
        rw [R_symm_a]
        obtain ⟨q, hst, hgq⟩ := R_K_to_second_zero a2 a1 b1 b2 ha1
        have hq1 : G (Q1 a2 (a1 - 2)) = 0 := hQ1 a2 (a1 - 2) (by omega) (by omega)
        rw [hq1, hPB] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
  · -- (A, B) ≡ (2, 0) (mod 3): symmetric via R_symm_sides
    rw [R_symm_sides]
    have hPA : G (P 1 A) = 0 := by
      have := hP2 ((A + 1) / 3) (by omega) (by omega)
      rwa [show 3 * ((A + 1) / 3) - 1 = A from by omega] at this
    by_cases hB0 : B = 0
    · have hb1 : b1 = 0 := by omega
      have hb2 : b2 = 0 := by omega
      subst hb1; subst hb2
      obtain ⟨q, hst, hgq⟩ := R_zero_A a1 a2
      rw [hPA] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · have hB3 : B ≥ 3 := by omega
      by_cases hb2 : b2 ≥ 2
      · obtain ⟨q, hst, hgq⟩ := R_K_to_second_zero b1 b2 a1 a2 hb2
        have hq1 : G (Q1 b1 (b2 - 2)) = 0 := hQ1 b1 (b2 - 2) (by omega) (by omega)
        rw [hq1, hPA] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
      · have hb1 : b1 ≥ 2 := by omega
        rw [R_symm_a]
        obtain ⟨q, hst, hgq⟩ := R_K_to_second_zero b2 b1 a1 a2 hb1
        have hq1 : G (Q1 b2 (b1 - 2)) = 0 := hQ1 b2 (b1 - 2) (by omega) (by omega)
        rw [hq1, hPA] at hgq
        have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
  · -- (A, B) ≡ (1, 1) (mod 3): K to immediate neighbor 0 -> P 1 A ⊕ P 1 B = 1 ^^^ 1 = 0
    have hPA : G (P 1 A) = 1 := by
      have := hP1 (A / 3) (by omega)
      rwa [show 3 * (A / 3) + 1 = A from by omega] at this
    have hPB : G (P 1 B) = 1 := by
      have := hP1 (B / 3) (by omega)
      rwa [show 3 * (B / 3) + 1 = B from by omega] at this
    by_cases ha2 : a2 ≥ 1
    · obtain ⟨q, hst, hgq⟩ := R_K_to_first_zero a1 a2 b1 b2 ha2
      rw [hPA, hPB] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne
    · have ha1 : a1 ≥ 1 := by omega
      rw [R_symm_a]
      obtain ⟨q, hst, hgq⟩ := R_K_to_first_zero a2 a1 b1 b2 ha1
      rw [show a2 + a1 = A from by omega, hPA, hPB] at hgq
      have hne := G_ne_of_step hst; rw [hgq] at hne; exact hne


/-! ### 8. Executable Single-Boundary Engine & Kernel-Verified Refutations -/

private def cmpListNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpListNat as bs
    | o => o

private def cmpPos : Pos → Pos → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpListNat a b with
    | .eq => cmpPos as bs
    | o => o

private def insertBy {α : Type} (cmp : α → α → Ordering) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    match cmp x y with
    | .gt => y :: insertBy cmp x ys
    | _ => x :: y :: ys

private def sortBy {α : Type} (cmp : α → α → Ordering) : List α → List α
  | [] => []
  | x :: xs => insertBy cmp x (sortBy cmp xs)

private def dedupSorted {α : Type} [BEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private def minDihedral (r : Region) : Region :=
  let n := r.length
  if n ≤ 1 then r
  else
    let rec go : Nat → Region → Region → Region
      | 0, _, best => best
      | k + 1, cur, best =>
        let best' := match cmpListNat cur best with | .lt => cur | _ => best
        match cur with
        | [] => best'
        | x :: xs => go k (xs ++ [x]) best'
    let b1 := go n r r
    go n r.reverse b1

private def countOccExec (regs : Pos) (v : Nat) : Nat :=
  regs.foldl (fun acc r => r.foldl (fun a x => if x == v then a + 1 else a) acc) 0

private def pruneOnce (regs : Pos) : Pos :=
  let nregs := regs.filter (fun r => r.length ≥ 2)
  if nregs.isEmpty then []
  else
    nregs.map fun r => r.map fun v =>
      if v > 0 && countOccExec nregs v ≤ 1 then 0 else v

private def pruneSimplifyAux : Nat → Pos → Pos
  | 0, cur => cur
  | k + 1, cur =>
    let nxt := pruneOnce cur
    if nxt == cur then cur else pruneSimplifyAux k nxt

def pruneSimplify (regs : Pos) : Pos :=
  pruneSimplifyAux (regs.length + 1) regs

private def relabelExec (regs : Pos) : Pos :=
  let lookupOrAdd (mp : List (Nat × Nat)) (nxt v : Nat) : List (Nat × Nat) × Nat × Nat :=
    match mp.find? (fun p => p.1 == v) with
    | some (_, id) => (mp, nxt, id)
    | none => ((v, nxt) :: mp, nxt + 1, nxt)
  let rec goR (mp : List (Nat × Nat)) (nxt : Nat) : Region → List (Nat × Nat) × Nat × Region
    | [] => (mp, nxt, [])
    | v :: vs =>
      if v == 0 then
        let (mp', nxt', vs') := goR mp nxt vs
        (mp', nxt', 0 :: vs')
      else
        let (mp1, nxt1, v') := lookupOrAdd mp nxt v
        let (mp2, nxt2, vs') := goR mp1 nxt1 vs
        (mp2, nxt2, v' :: vs')
  let rec goP (mp : List (Nat × Nat)) (nxt : Nat) : Pos → Pos
    | [] => []
    | r :: rs =>
      let (mp1, nxt1, r') := goR mp nxt r
      r' :: goP mp1 nxt1 rs
  goP [] 1 regs

private def maskReg (r : Region) : Region :=
  r.map (fun v => if v > 0 then 1 else 0)

private def bestMaskedDihedral (r : Region) : Region :=
  let n := r.length
  if n ≤ 1 then r
  else
    let rec go : Nat → Region → Region → Region
      | 0, _, best => best
      | k + 1, cur, best =>
        let best' :=
          match cmpListNat (maskReg cur) (maskReg best) with
          | .lt => cur
          | .eq => match cmpListNat cur best with | .lt => cur | _ => best
          | .gt => best
        match cur with
        | [] => best'
        | x :: xs => go k (xs ++ [x]) best'
    let b1 := go n r r
    go n r.reverse b1

private def cmpPreReg (r1 r2 : Region) : Ordering :=
  match compare r1.length r2.length with
  | .eq =>
    match cmpListNat (maskReg r1) (maskReg r2) with
    | .eq => cmpListNat r1 r2
    | o => o
  | o => o

/-- Canonical normal form of a single-boundary planar Sprouts position. -/
def normPos (regs : Pos) : Pos :=
  let ps := pruneSimplify regs
  if ps.isEmpty then []
  else
    let pre := sortBy cmpPreReg (ps.map bestMaskedDihedral)
    let rel := relabelExec pre
    let fin := sortBy cmpListNat (rel.map minDihedral)
    relabelExec fin

private def freshIdExec (pos : Pos) : Nat :=
  (pos.foldl (fun acc r => r.foldl (fun a v => if v > a then v else a) acc) 0) + 1

/-- Exact executable move generator for single-boundary planar Sprouts, returning the sorted,
deduplicated list of normalized successor positions. -/
def sbMoves (pos : Pos) : List Pos :=
  if pos.isEmpty then []
  else
    let nxt := freshIdExec pos
    let numRegs := pos.length
    let perReg (ri : Nat) : List Pos :=
      match pos[ri]? with
      | none => []
      | some r =>
        let otherRegs := pos.take ri ++ pos.drop (ri + 1)
        let m := r.length
        (List.range m).flatMap fun i =>
          match r[i]? with
          | none => []
          | some u =>
            (List.range m).filterMap fun j =>
              if i < j then
                match r[j]? with
                | none => none
                | some v =>
                  let cleaned := otherRegs.map fun lk =>
                    lk.filter fun x => (u == 0 || x != u) && (v == 0 || x != v)
                  let r1 := nxt :: (r.drop (i + 1)).take (j - i - 1)
                  let r2 := nxt :: (r.drop (j + 1) ++ r.take i)
                  some (normPos (cleaned ++ [r1, r2]))
              else none
    dedupSorted (sortBy cmpPos ((List.range numRegs).flatMap perReg))

/-- Executable Sprague–Grundy nimber predicate on `sbMoves`. -/
inductive ExecHasNimber : Pos → Nat → Prop where
  | mk {p : Pos} {v : Nat}
      (f : Pos → Nat) (g : Nat → Pos)
      (avoid_nim : ∀ q ∈ sbMoves p, ExecHasNimber q (f q))
      (avoid_ne : ∀ q ∈ sbMoves p, f q ≠ v)
      (cover_mem : ∀ j < v, g j ∈ sbMoves p)
      (cover_nim : ∀ j < v, ExecHasNimber (g j) j) :
      ExecHasNimber p v

theorem ExecHasNimber_unique {p : Pos} {v1 v2 : Nat}
    (h1 : ExecHasNimber p v1) (h2 : ExecHasNimber p v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | @mk p v1 f1 g1 _ avoid_ne1 cover_mem1 _ ih1 ih2 =>
    cases h2 with
    | mk f2 g2 avoid_nim2 avoid_ne2 cover_mem2 cover_nim2 =>
      by_cases hlt : v1 < v2
      · have hq := cover_mem2 v1 hlt
        have heq := ih1 (g2 v1) hq (cover_nim2 v1 hlt)
        exact absurd heq (avoid_ne1 (g2 v1) hq)
      · by_cases hgt : v2 < v1
        · have hq := ih2 v2 hgt (avoid_nim2 _ (cover_mem1 v2 hgt))
          exact absurd hq.symm (avoid_ne2 _ (cover_mem1 v2 hgt))
        · omega

/-! Normal-play P/N outcome predicates on `sbMoves`. -/
mutual
  inductive IsNPos : Pos → Prop where
    | move {p q : Pos} (hq : q ∈ sbMoves p) (hp : IsPPos q) : IsNPos p

  inductive IsPPos : Pos → Prop where
    | mk {p : Pos} (hall : ∀ q ∈ sbMoves p, IsNPos q) : IsPPos p
end

/-- An N-position cannot have Sprague–Grundy nimber `0`. -/
theorem IsNPos_not_nimber_zero {p : Pos} (hN : IsNPos p) : ¬ ExecHasNimber p 0 := by
  have hboth : ∀ {q : Pos} {v : Nat}, ExecHasNimber q v →
      (v = 0 → ¬ IsNPos q) ∧ (v ≠ 0 → ¬ IsPPos q) := by
    intro q v hE
    induction hE with
    | @mk q v f g _ avoid_ne cover_mem _ ih_avoid ih_cover =>
      constructor
      · intro hv0 hNq
        subst hv0
        cases hNq with
        | move hmem hPq' =>
          exact (ih_avoid _ hmem).2 (avoid_ne _ hmem) hPq'
      · intro hvne hPq
        cases hPq with
        | mk hall =>
          have h0lt : 0 < v := by omega
          exact (ih_cover 0 h0lt).1 rfl (hall (g 0) (cover_mem 0 h0lt))
  intro h0
  exact (hboth h0).1 rfl hN

/-! #### 8.1 Bottom-Up DAG Certificate Checkers & Soundness Theorems -/

def lookupCert {α : Type} (tbl : List (Pos × α)) (p : Pos) : Option α :=
  match tbl.find? (fun entry => entry.1 == p) with
  | some (_, v) => some v
  | none => none

/-- Bottom-up checker for a Sprague–Grundy nimber DAG certificate `tbl`. -/
def checkNimberTable : List (Pos × Nat) → Bool
  | [] => true
  | (p, v) :: rest =>
    let ms := sbMoves p
    let avoidOk := ms.all fun q =>
      match lookupCert rest q with
      | some w => w != v
      | none => false
    let coverOk := (List.range v).all fun j =>
      ms.any fun q =>
        match lookupCert rest q with
        | some w => w == j
        | none => false
    avoidOk && coverOk && checkNimberTable rest

theorem checkNimberTable_sound :
    ∀ (tbl : List (Pos × Nat)), checkNimberTable tbl = true →
      ∀ p v, lookupCert tbl p = some v → ExecHasNimber p v
  | [], _, p, v, h => by simp [lookupCert] at h
  | (p0, v0) :: rest, hchk, p, v, hlu => by
    simp only [checkNimberTable, Bool.and_eq_true] at hchk
    obtain ⟨⟨havoid, hcover⟩, hrest⟩ := hchk
    have ih := checkNimberTable_sound rest hrest
    have hp0 : ExecHasNimber p0 v0 := by
      let f : Pos → Nat := fun q => (lookupCert rest q).getD 0
      let g : Nat → Pos := fun j =>
        ((sbMoves p0).find? (fun q => lookupCert rest q == some j)).getD []
      refine ExecHasNimber.mk f g ?_ ?_ ?_ ?_
      · intro q hq
        have hall := List.all_eq_true.mp havoid q hq
        cases hq_lu : lookupCert rest q with
        | none => simp [hq_lu] at hall
        | some w => simpa [f, hq_lu] using ih q w hq_lu
      · intro q hq
        have hall := List.all_eq_true.mp havoid q hq
        cases hq_lu : lookupCert rest q with
        | none => simp [hq_lu] at hall
        | some w =>
          simp only [hq_lu, bne_iff_ne, ne_eq] at hall
          simpa [f, hq_lu] using hall
      · intro j hj
        have hany := List.all_eq_true.mp hcover j (List.mem_range.mpr hj)
        obtain ⟨q, hq, hq_eq⟩ := List.any_eq_true.mp hany
        have hfind : ∃ q', (sbMoves p0).find? (fun q => lookupCert rest q == some j) = some q' := by
          cases hf : (sbMoves p0).find? (fun q => lookupCert rest q == some j) with
          | some q' => exact ⟨q', rfl⟩
          | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hf q hq
            cases hq_lu : lookupCert rest q with
            | none => simp [hq_lu] at hq_eq
            | some w =>
              simp only [hq_lu, beq_iff_eq] at hq_eq
              subst hq_eq
              simp [hq_lu] at hfalse
        obtain ⟨q', hq'⟩ := hfind
        simpa [g, hq'] using List.mem_of_find?_eq_some hq'
      · intro j hj
        have hany := List.all_eq_true.mp hcover j (List.mem_range.mpr hj)
        obtain ⟨q, hq, hq_eq⟩ := List.any_eq_true.mp hany
        have hfind : ∃ q', (sbMoves p0).find? (fun q => lookupCert rest q == some j) = some q' := by
          cases hf : (sbMoves p0).find? (fun q => lookupCert rest q == some j) with
          | some q' => exact ⟨q', rfl⟩
          | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hf q hq
            cases hq_lu : lookupCert rest q with
            | none => simp [hq_lu] at hq_eq
            | some w =>
              simp only [hq_lu, beq_iff_eq] at hq_eq
              subst hq_eq
              simp [hq_lu] at hfalse
        obtain ⟨q', hq'⟩ := hfind
        have hpred : (lookupCert rest q' == some j) = true :=
          List.find?_some (p := fun q => lookupCert rest q == some j) hq'
        have hlu' : lookupCert rest q' = some j := beq_iff_eq.mp hpred
        simpa [g, hq'] using ih q' j hlu'
    unfold lookupCert at hlu
    simp only [List.find?_cons] at hlu
    cases hpeq : (p0 == p) with
    | true =>
      simp only [hpeq] at hlu
      have hp_eq : p0 = p := beq_iff_eq.mp hpeq
      have hv_eq : v0 = v := Option.some.inj hlu
      subst hp_eq; subst hv_eq
      exact hp0
    | false =>
      simp only [hpeq] at hlu
      exact ih p v hlu

/-- Chunked bottom-up checker for nimber certificates. -/
def checkNimberChunk (pref rest : List (Pos × Nat)) : Bool :=
  match pref with
  | [] => true
  | (p, v) :: tail =>
    let fullRest := tail ++ rest
    let ms := sbMoves p
    let avoidOk := ms.all fun q =>
      match lookupCert fullRest q with
      | some w => w != v
      | none => false
    let coverOk := (List.range v).all fun j =>
      ms.any fun q =>
        match lookupCert fullRest q with
        | some w => w == j
        | none => false
    avoidOk && coverOk && checkNimberChunk tail rest

theorem checkNimberChunk_append (pref rest : List (Pos × Nat))
    (hp : checkNimberChunk pref rest = true) (hr : checkNimberTable rest = true) :
    checkNimberTable (pref ++ rest) = true := by
  induction pref with
  | nil => exact hr
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    simp only [checkNimberChunk, Bool.and_eq_true] at hp
    simp only [List.cons_append, checkNimberTable, Bool.and_eq_true]
    exact ⟨hp.1, ih hp.2⟩

/-- Bottom-up checker for a normal-play P/N strategy DAG certificate (`true` = N, `false` = P). -/
def checkPNTable : List (Pos × Bool) → Bool
  | [] => true
  | (p, true) :: rest =>
    (sbMoves p).any (fun q => lookupCert rest q == some false) && checkPNTable rest
  | (p, false) :: rest =>
    (sbMoves p).all (fun q => lookupCert rest q == some true) && checkPNTable rest

theorem checkPNTable_sound :
    ∀ (tbl : List (Pos × Bool)), checkPNTable tbl = true →
      ∀ p b, lookupCert tbl p = some b →
        if b then IsNPos p else IsPPos p
  | [], _, p, b, h => by simp [lookupCert] at h
  | (p0, true) :: rest, hchk, p, b, hlu => by
    simp only [checkPNTable, Bool.and_eq_true] at hchk
    obtain ⟨hany, hrest⟩ := hchk
    have ih := checkPNTable_sound rest hrest
    have hp0 : IsNPos p0 := by
      obtain ⟨q, hq, hqlu⟩ := List.any_eq_true.mp hany
      exact IsNPos.move hq (ih q false (beq_iff_eq.mp hqlu))
    unfold lookupCert at hlu
    simp only [List.find?_cons] at hlu
    cases hpeq : (p0 == p) with
    | true =>
      simp only [hpeq] at hlu
      have hp_eq : p0 = p := beq_iff_eq.mp hpeq
      have hb_eq : true = b := Option.some.inj hlu
      subst hp_eq; subst hb_eq
      exact hp0
    | false =>
      simp only [hpeq] at hlu
      exact ih p b hlu
  | (p0, false) :: rest, hchk, p, b, hlu => by
    simp only [checkPNTable, Bool.and_eq_true] at hchk
    obtain ⟨hall, hrest⟩ := hchk
    have ih := checkPNTable_sound rest hrest
    have hp0 : IsPPos p0 := by
      refine IsPPos.mk fun q hq => ?_
      exact ih q true (beq_iff_eq.mp (List.all_eq_true.mp hall q hq))
    unfold lookupCert at hlu
    simp only [List.find?_cons] at hlu
    cases hpeq : (p0 == p) with
    | true =>
      simp only [hpeq] at hlu
      have hp_eq : p0 = p := beq_iff_eq.mp hpeq
      have hb_eq : false = b := Option.some.inj hlu
      subst hp_eq; subst hb_eq
      exact hp0
    | false =>
      simp only [hpeq] at hlu
      exact ih p b hlu

/-! #### 8.2 Kernel-Verified Refutations (`decide`, zero `ofReduceBool`) -/

/-- Canonical normal form of `P(7, 5) = [(1, 0^7), (1, 0^5)]`. -/
def posP75 : Pos := normPos (P 7 5)

/-- Canonical normal form of the `m = 6, L = 6` multi-leaf central face. -/
def posM6L6 : Pos :=
  normPos [[1, 2, 3, 4, 5, 6], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0], [6, 0]]

/-- Canonical normal form of the `m = 4, L = 9` multi-leaf central face `(0, 1, 3, 5)`. -/
def posM4L9 : Pos :=
  normPos [[1, 2, 0, 3, 0, 4, 0, 0, 0], [1, 0], [2, 0], [3, 0], [4, 0]]

-- certM6L6: norm=[[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 2, 3, 4, 5, 6]], G=1, states=40
private def certM6L6 : List (Pos × Nat) := [
  ([[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 2, 3, 4, 5, 6]], 1),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 5], [2, 3, 4, 5]], 2),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 4, 5], [2, 3, 5]], 2),
  ([[0, 1], [0, 2], [0, 2], [0, 3], [1, 3]], 3),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 4, 3, 5], [2, 5]], 2),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 2, 5, 4], [3, 5]], 2),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 2, 5], [3, 4, 5]], 2),
  ([[0, 1], [0, 2], [0, 3], [0, 3], [1, 2]], 3),
  ([[0, 1], [0, 1], [0, 2], [0, 3], [2, 3]], 3),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 2, 3, 5], [4, 5]], 2),
  ([[0, 1], [0, 2], [1, 3], [2, 4], [3, 4]], 3),
  ([[0, 0], [0, 1], [0, 2], [1, 3], [2, 3]], 1),
  ([[0, 0], [0, 1], [0, 1, 2], [0, 2]], 1),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2, 3, 4, 5]], 0),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 2, 3, 4]], 1),
  ([[0, 1], [0, 1, 2, 3], [0, 3], [0, 2]], 1),
  ([[0, 1], [0, 2], [0, 3], [0, 3, 2, 1, 4], [0, 4]], 4),
  ([[0, 1], [0, 2], [0, 3], [1, 3, 4], [2, 4]], 1),
  ([[0, 1], [0, 2], [0, 2, 1, 3, 4], [0, 4], [0, 3]], 4),
  ([[0, 1], [0, 2], [0, 2, 1, 3], [0, 3]], 1),
  ([[0, 1], [0, 1, 2, 3, 4], [0, 4], [0, 3], [0, 2]], 4),
  ([[0, 1], [0, 1, 2, 3, 4], [0, 2], [0, 3], [0, 4]], 4),
  ([[0, 1], [0, 2], [0, 3], [1, 4], [2, 3, 4]], 1),
  ([[0, 1], [0, 2], [0, 3], [1, 2, 4], [3, 4]], 1),
  ([[0, 1], [0, 2], [0, 3], [1, 2, 3]], 0),
  ([[0, 1], [0, 2], [0, 2, 3], [1, 3]], 3),
  ([[0, 1], [0, 1, 2, 3], [0, 2], [0, 3]], 1),
  ([[0, 1], [0, 1, 2], [0, 3], [3, 2]], 3),
  ([[0, 0], [0, 1], [0, 1]], 0),
  ([[0, 0], [0, 0]], 0),
  ([[0, 1], [0, 1, 0, 2], [0, 2]], 2),
  ([[0, 1], [0, 2], [1, 3], [2, 3]], 0),
  ([[0, 0, 1, 2], [0, 1], [0, 2]], 1),
  ([[0, 1], [0, 2], [1, 2]], 2),
  ([[0, 1], [0, 1, 2], [0, 2]], 0),
  ([[0, 0, 1], [0, 1]], 0),
  ([[0, 1], [0, 1]], 1),
  ([[0, 0, 0]], 0),
  ([[0, 0]], 1),
  ([], 0)
]

-- certP75: norm=[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]], isN=True, states=63
private def certP75 : List (Pos × Bool) := [
  ([[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]], true),
  ([[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1], [0, 1]], false),
  ([[0, 0, 0, 1], [0, 0, 0, 2], [0, 0, 2], [0, 1]], true),
  ([[0, 0, 0, 1], [0, 0, 0, 2], [0, 1], [0, 2]], false),
  ([[0, 0, 0, 1], [0, 2], [0, 1], [0, 3], [2, 3]], true),
  ([[0, 0, 0, 1], [0, 0, 2], [0, 1], [0, 2]], true),
  ([[0, 0, 0, 0, 1], [0, 0, 0, 2], [0, 2], [0, 1]], true),
  ([[0, 0, 0, 0, 1], [0, 1], [0, 2], [0, 2]], false),
  ([[0, 0, 0, 0, 0, 0, 0], [0, 1], [0, 2], [1, 2]], true),
  ([[0, 0, 0, 1], [0, 0, 1], [0, 2], [0, 3], [2, 3]], false),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 4], [2, 3], [4, 1]], true),
  ([[0, 0, 1], [0, 0, 1], [0, 2], [0, 3], [2, 3]], true),
  ([[0, 0], [0, 0, 1], [0, 0, 1]], false),
  ([[0, 0, 1], [0, 0, 1]], true),
  ([[0, 0, 0, 1], [0, 1], [0, 2], [0, 3], [2, 3]], true),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 4], [2, 3]], false),
  ([[0, 1], [0, 2], [1, 2]], true),
  ([[0, 0], [0, 1], [0, 2], [1, 2]], true),
  ([[0, 0, 0, 1], [0, 0, 1]], true),
  ([[0, 0], [0, 1], [0, 2], [0, 3], [0, 3], [1, 2]], true),
  ([[0, 0], [0, 0, 0, 1], [0, 0, 1]], true),
  ([[0, 0], [0, 0, 0], [0, 1], [0, 2], [1, 2]], true),
  ([[0, 0, 0, 0, 0, 0, 0], [0, 1], [0, 1]], true),
  ([[0, 0, 0, 0, 1], [0, 2], [0, 2], [0, 1]], false),
  ([[0, 1], [0, 1, 2], [0, 3], [0, 3], [0, 2]], true),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 3], [2, 1]], true),
  ([[0, 0, 0, 1], [0, 1], [0, 2], [0, 2]], true),
  ([[0, 0, 0, 0, 1], [0, 1]], true),
  ([[0, 0, 0, 0, 0, 0, 0], [0, 0, 1], [0, 1]], true),
  ([[0, 0, 0, 0, 0, 0], [0, 0, 1], [0, 1]], false),
  ([[0, 0, 1], [0, 0, 2], [0, 0, 2], [0, 1]], true),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 1]], false),
  ([[0, 0], [0, 0], [0, 1], [0, 1]], true),
  ([[0, 0, 0, 1], [0, 0, 2], [0, 2], [0, 1]], true),
  ([[0, 0, 0], [0, 0, 1], [0, 1]], false),
  ([[0, 0, 0], [0, 1], [0, 1]], true),
  ([[0, 0, 0, 0, 0, 0], [0, 1], [0, 1]], true),
  ([[0, 0, 0, 0, 0], [0, 1], [0, 1]], false),
  ([[0, 0, 1], [0, 2], [0, 2], [0, 1]], true),
  ([[0, 0, 0, 0], [0, 1], [0, 1]], true),
  ([[0, 1], [0, 1], [0, 2], [0, 2]], false),
  ([[0, 0, 0, 0, 0], [0, 0, 1], [0, 1]], true),
  ([[0, 0, 0, 0, 0, 0], [0, 0, 0, 1], [0, 1]], true),
  ([[0, 0, 0], [0, 0, 0, 0, 0, 0, 0]], true),
  ([[0, 0, 0], [0, 0, 0, 0, 0, 0]], false),
  ([[0, 0, 0], [0, 0, 1], [0, 0, 1]], true),
  ([[0, 0], [0, 0], [0, 0, 0]], false),
  ([[0, 0], [0, 0], [0, 0]], true),
  ([[0, 0, 0], [0, 0, 0, 1], [0, 1]], true),
  ([[0, 0, 0], [0, 0, 0]], false),
  ([[0, 0], [0, 0, 0]], true),
  ([[0, 0, 0], [0, 0, 0, 0, 0]], true),
  ([[0, 0], [0, 0, 0, 0, 0, 0]], true),
  ([[0, 0], [0, 0, 0, 0, 0]], false),
  ([[0, 0, 0, 0, 0]], true),
  ([[0, 0, 1], [0, 1]], false),
  ([[0, 0], [0, 0, 1], [0, 1]], true),
  ([[0, 0], [0, 0]], false),
  ([[0, 0], [0, 0, 0, 0]], true),
  ([[0, 0], [0, 1], [0, 1]], false),
  ([[0, 1], [0, 1]], true),
  ([[0, 0]], true),
  ([], false)
]

-- certM4L9: norm=[[0, 0, 0, 1, 2, 0, 3, 0, 4], [0, 1], [0, 2], [0, 3], [0, 4]], isN=True, states=47
private def certM4L9 : List (Pos × Bool) := [
  ([[0, 0, 0, 1, 2, 0, 3, 0, 4], [0, 1], [0, 2], [0, 3], [0, 4]], true),
  ([[0, 0, 1, 2], [0, 3], [0, 4], [0, 4, 3, 2, 5], [0, 5], [0, 1]], false),
  ([[0, 1], [0, 2], [0, 3], [0, 3, 2, 4], [0, 4], [0, 5], [1, 5]], true),
  ([[0, 1], [0, 2], [0, 2, 1, 3, 4], [0, 4], [0, 5], [5, 3]], true),
  ([[0, 1], [0, 1, 2], [0, 3], [0, 4], [0, 4, 3, 2, 5], [0, 5]], true),
  ([[0, 0, 1, 2], [0, 1], [0, 3], [0, 4], [3, 5], [4, 5, 2]], true),
  ([[0, 0, 1, 2], [0, 1], [0, 3], [0, 4], [3, 4, 2]], true),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 4], [2, 3]], false),
  ([[0, 1], [0, 2], [1, 2]], true),
  ([[0, 0, 1, 2], [0, 1], [0, 3], [0, 4], [0, 4, 3, 2]], true),
  ([[0, 0, 1, 2], [0, 1], [0, 3], [0, 3, 4], [2, 4]], true),
  ([[0, 0, 1, 2], [0, 1], [0, 3], [0, 3, 2, 4], [0, 4]], true),
  ([[0, 0, 0], [0, 1], [0, 1, 2], [0, 2]], false),
  ([[0, 0, 1, 2], [0, 0, 3, 2], [0, 1], [0, 3]], true),
  ([[0, 0, 0], [0, 0, 1], [0, 1]], false),
  ([[0, 0, 0], [0, 1], [0, 1]], true),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 3, 2, 1, 4], [0, 4]], true),
  ([[0, 0, 1], [0, 1], [0, 2], [0, 3], [0, 4], [2, 3, 5], [4, 5]], true),
  ([[0, 0], [0, 0, 1], [0, 1], [0, 2], [0, 2]], false),
  ([[0, 0], [0, 1], [0, 1], [0, 2], [0, 2]], true),
  ([[0, 0, 1], [0, 1], [0, 2], [0, 3], [0, 3, 4], [2, 4]], true),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 1]], false),
  ([[0, 0], [0, 0], [0, 1], [0, 1]], true),
  ([[0, 0], [0, 0], [0, 0]], true),
  ([[0, 0, 1], [0, 1], [0, 2], [0, 3], [0, 3, 2, 4], [0, 4]], true),
  ([[0, 0, 1], [0, 1], [0, 2], [0, 2, 0, 3], [0, 3]], true),
  ([[0, 0, 1], [0, 0, 2], [0, 1], [0, 2]], false),
  ([[0, 0, 1], [0, 2], [0, 2], [0, 1]], true),
  ([[0, 0, 1], [0, 1], [0, 2], [0, 2]], true),
  ([[0, 0], [0, 1], [0, 1]], false),
  ([[0, 0, 1], [0, 0, 2, 3], [0, 1], [0, 2], [0, 3]], true),
  ([[0, 0], [0, 0, 1, 2], [0, 1], [0, 2]], false),
  ([[0, 0, 1, 2], [0, 1], [0, 2]], true),
  ([[0, 0, 0]], false),
  ([[0, 0], [0, 0, 0]], true),
  ([[0, 0, 0], [0, 1], [0, 2], [0, 2, 1, 3], [0, 3]], true),
  ([[0, 0], [0, 1], [0, 2], [0, 2, 1, 3], [0, 3]], false),
  ([[0, 1], [0, 2], [0, 2, 1, 3], [0, 3]], true),
  ([[0, 0, 1], [0, 1]], false),
  ([[0, 1], [0, 1]], true),
  ([[0, 0], [0, 1], [0, 2], [1, 3], [2, 3]], true),
  ([[0, 0], [0, 1], [0, 2], [1, 2]], true),
  ([[0, 0], [0, 1], [0, 1, 2], [0, 2]], true),
  ([[0, 0], [0, 0, 1], [0, 1]], true),
  ([[0, 0], [0, 0]], false),
  ([[0, 0]], true),
  ([], false)
]

private theorem certM6L6_ok : checkNimberTable certM6L6 = true := by decide

/-- Chunked bottom-up checker for normal-play P/N strategy certificates. -/
def checkPNChunk (pref rest : List (Pos × Bool)) : Bool :=
  match pref with
  | [] => true
  | (p, true) :: tail =>
    let fullRest := tail ++ rest
    (sbMoves p).any (fun q => lookupCert fullRest q == some false) && checkPNChunk tail rest
  | (p, false) :: tail =>
    let fullRest := tail ++ rest
    (sbMoves p).all (fun q => lookupCert fullRest q == some true) && checkPNChunk tail rest

theorem checkPNChunk_append (pref rest : List (Pos × Bool))
    (hp : checkPNChunk pref rest = true) (hr : checkPNTable rest = true) :
    checkPNTable (pref ++ rest) = true := by
  induction pref with
  | nil => exact hr
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    cases b with
    | true =>
      simp only [checkPNChunk, Bool.and_eq_true] at hp
      simp only [List.cons_append, checkPNTable, Bool.and_eq_true]
      exact ⟨hp.1, ih hp.2⟩
    | false =>
      simp only [checkPNChunk, Bool.and_eq_true] at hp
      simp only [List.cons_append, checkPNTable, Bool.and_eq_true]
      exact ⟨hp.1, ih hp.2⟩

private theorem certP75_c4 : checkPNTable (certP75.drop 45) = true := by decide
private theorem certP75_c3 : checkPNChunk ((certP75.drop 30).take 15) (certP75.drop 45) = true := by decide
private theorem certP75_c2 : checkPNChunk ((certP75.drop 15).take 15) (certP75.drop 30) = true := by decide
private theorem certP75_c1b : checkPNChunk ((certP75.drop 5).take 10) (certP75.drop 15) = true := by decide
private theorem certP75_c1a : checkPNChunk (certP75.take 5) (certP75.drop 5) = true := by decide

private theorem certP75_ok : checkPNTable certP75 = true := by
  have e3 : (certP75.drop 30).take 15 ++ certP75.drop 45 = certP75.drop 30 := by decide
  have h3 : checkPNTable (certP75.drop 30) = true := e3 ▸ checkPNChunk_append _ _ certP75_c3 certP75_c4
  have e2 : (certP75.drop 15).take 15 ++ certP75.drop 30 = certP75.drop 15 := by decide
  have h2 : checkPNTable (certP75.drop 15) = true := e2 ▸ checkPNChunk_append _ _ certP75_c2 h3
  have e1b : (certP75.drop 5).take 10 ++ certP75.drop 15 = certP75.drop 5 := by decide
  have h1b : checkPNTable (certP75.drop 5) = true := e1b ▸ checkPNChunk_append _ _ certP75_c1b h2
  have e1a : certP75.take 5 ++ certP75.drop 5 = certP75 := by decide
  exact e1a ▸ checkPNChunk_append _ _ certP75_c1a h1b

private theorem certM4L9_c4 : checkPNTable (certM4L9.drop 36) = true := by decide
private theorem certM4L9_c3 : checkPNChunk ((certM4L9.drop 24).take 12) (certM4L9.drop 36) = true := by decide
private theorem certM4L9_c2 : checkPNChunk ((certM4L9.drop 12).take 12) (certM4L9.drop 24) = true := by decide
private theorem certM4L9_c1b : checkPNChunk ((certM4L9.drop 4).take 8) (certM4L9.drop 12) = true := by decide
private theorem certM4L9_c1a : checkPNChunk (certM4L9.take 4) (certM4L9.drop 4) = true := by decide

private theorem certM4L9_ok : checkPNTable certM4L9 = true := by
  have e3 : (certM4L9.drop 24).take 12 ++ certM4L9.drop 36 = certM4L9.drop 24 := by decide
  have h3 : checkPNTable (certM4L9.drop 24) = true := e3 ▸ checkPNChunk_append _ _ certM4L9_c3 certM4L9_c4
  have e2 : (certM4L9.drop 12).take 12 ++ certM4L9.drop 24 = certM4L9.drop 12 := by decide
  have h2 : checkPNTable (certM4L9.drop 12) = true := e2 ▸ checkPNChunk_append _ _ certM4L9_c2 h3
  have e1b : (certM4L9.drop 4).take 8 ++ certM4L9.drop 12 = certM4L9.drop 4 := by decide
  have h1b : checkPNTable (certM4L9.drop 4) = true := e1b ▸ checkPNChunk_append _ _ certM4L9_c1b h2
  have e1a : certM4L9.take 4 ++ certM4L9.drop 4 = certM4L9 := by decide
  exact e1a ▸ checkPNChunk_append _ _ certM4L9_c1a h1b

/-- **Refutation of the Naive 2-Parameter Conjecture (`P(7, 5) ≠ 0`):**
`P(7, 5)` is an N-position, so `¬ ExecHasNimber (normPos (P 7 5)) 0`. -/
theorem refutation_P7_5_nonzero : IsNPos posP75 ∧ ¬ ExecHasNimber posP75 0 := by
  have hN : IsNPos posP75 := checkPNTable_sound certP75 certP75_ok posP75 true (by decide)
  exact ⟨hN, IsNPos_not_nimber_zero hN⟩

/-- **Refutation of the `m`-Leaf Closure Conjecture at `m = 6, L = 6`:**
The 6-leaf length-6 central face has exact Sprague–Grundy nimber `1 ≠ 0`. -/
theorem refutation_m6_L6_nimber_one : ExecHasNimber posM6L6 1 :=
  checkNimberTable_sound certM6L6 certM6L6_ok posM6L6 1 (by decide)

/-- **Refutation of the `m`-Leaf Closure Conjecture at `m = 4, L = 9`:**
The 4-leaf length-9 central face `(0, 1, 3, 5)` is an N-position (`≠ 0`). -/
theorem refutation_m4_L9_nonzero : IsNPos posM4L9 ∧ ¬ ExecHasNimber posM4L9 0 := by
  have hN : IsNPos posM4L9 := checkPNTable_sound certM4L9 certM4L9_ok posM4L9 true (by decide)
  exact ⟨hN, IsNPos_not_nimber_zero hN⟩

end Sprouts.SingleBoundaryPeriod3
