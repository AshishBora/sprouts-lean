/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Surface `(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts & Theorem 3

Formalizes the exact topological surface transition system for generalized
`(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts on arbitrary compact connected surfaces
(orientable `S_g` of genus `g ≥ 0`, non-orientable `N_h` of crosscap genus `h ≥ 1`)
and proves **Theorem 3** (Boundary Arm Invariant, Generalized Euler Move Formula,
Exact Move Spectra on `S_g` and `N_h`, Length–Parity Trichotomy, and Orientability Separation).
-/

namespace Sprouts.SurfaceBrussels

/-- A connected surface face with orientability flag `ori`, genus/crosscap count `genus`,
and multiset (represented as a `List`) of free-arm counts on its boundary components. -/
structure SurfaceFace where
  ori : Bool
  genus : Nat
  boundaries : List Nat
  deriving Repr, DecidableEq

/-- Well-formedness: a non-orientable surface face has at least 1 crosscap. -/
def SurfaceFace.wf (f : SurfaceFace) : Prop :=
  f.ori = false → f.genus ≥ 1

/-- Euler genus `c(f)`: `2g` if orientable of genus `g`, `h` if non-orientable of `h` crosscaps. -/
def eulerGenus (f : SurfaceFace) : Nat :=
  if f.ori then 2 * f.genus else f.genus

/-- Number of free arms on the boundary of face `f`. -/
def faceArms (f : SurfaceFace) : Nat :=
  f.boundaries.sum

/-- Euler characteristic of face `f`: `χ(f) = 2 - c(f) - b(f)`. -/
def faceChi (f : SurfaceFace) : Int :=
  2 - (eulerGenus f : Int) - (f.boundaries.length : Int)

/-- Euler characteristic of a closed compact connected surface `S`. -/
def surfaceChi (ori : Bool) (g : Nat) : Int :=
  if ori then 2 - 2 * (g : Int) else 2 - (g : Int)

/-- A game state is a finite collection (list) of surface faces. -/
abbrev BrusselsState := List SurfaceFace

/-- Total number of free arms across all faces. -/
def totalArms (s : BrusselsState) : Nat :=
  (s.map faceArms).sum

/-- Sum of Euler characteristics across all faces. -/
def totalChi (s : BrusselsState) : Int :=
  (s.map faceChi).sum

/-- Sum of Euler genera across all faces. -/
def totalEulerGenus (s : BrusselsState) : Nat :=
  (s.map eulerGenus).sum

/-- All faces in the state are orientable. -/
def allOrientable (s : BrusselsState) : Prop :=
  ∀ f ∈ s, f.ori = true

/-- All faces in the state are well-formed. -/
def allWF (s : BrusselsState) : Prop :=
  ∀ f ∈ s, f.wf

/-- Every boundary component of every face has at least 1 free arm. -/
def allBoundariesPos (s : BrusselsState) : Prop :=
  ∀ f ∈ s, ∀ b ∈ f.boundaries, b ≥ 1

/-- Every face has at least 1 boundary component. -/
def allFacesNonEmpty (s : BrusselsState) : Prop :=
  ∀ f ∈ s, f.boundaries.length ≥ 1

/-- A Brussels Sprouts state is terminal iff no face contains 2 or more free arms. -/
def isTerminal (s : BrusselsState) : Prop :=
  ∀ f ∈ s, faceArms f ≤ 1

/-- Initial state of `(k₁, …, kₙ)`-Brussels Sprouts on surface `(ori, g)`:
a single face with `n` boundary components bearing `k₁, …, kₙ` free arms. -/
def initState (ori : Bool) (g : Nat) (ks : List Nat) : BrusselsState :=
  [{ ori := ori, genus := g, boundaries := ks }]

/-! ### Auxiliary `List.Perm` and sum lemmas -/

theorem perm_sum_nat {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem perm_sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem perm_totalArms {s₁ s₂ : BrusselsState} (h : s₁.Perm s₂) :
    totalArms s₁ = totalArms s₂ :=
  perm_sum_nat (h.map faceArms)

theorem perm_totalChi {s₁ s₂ : BrusselsState} (h : s₁.Perm s₂) :
    totalChi s₁ = totalChi s₂ :=
  perm_sum_int (h.map faceChi)

theorem perm_totalEulerGenus {s₁ s₂ : BrusselsState} (h : s₁.Perm s₂) :
    totalEulerGenus s₁ = totalEulerGenus s₂ :=
  perm_sum_nat (h.map eulerGenus)

theorem list_sum_append_nat (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem list_sum_append_int (l₁ l₂ : List Int) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-! ### Exact Surface Move Relation for `(dL, dR)`-Brussels Sprouts -/

/-- One legal move in `(dL, dR)`-Brussels Sprouts on a compact surface.
The four constructors capture the four exact topological cut types of a simple arc
joining two distinct free arms inside a face:
1. `merge`: arc between two distinct boundary components of a face;
2. `sepCut`: separating arc on one boundary component, splitting the face in two;
3. `nonSepTwoSided`: two-sided non-separating arc on one boundary component (`c ↦ c - 2`);
4. `nonSepOneSided`: one-sided non-separating arc on a non-orientable face (`c ↦ c - 1`). -/
inductive BrusselsStep (dL dR : Nat) : BrusselsState → BrusselsState → Prop where
  | merge {s s' sRest : BrusselsState} {f : SurfaceFace} {b1 b2 : Nat} {bRest : List Nat} :
      s.Perm (f :: sRest) →
      f.boundaries.Perm (b1 :: b2 :: bRest) →
      b1 ≥ 1 → b2 ≥ 1 →
      s'.Perm ({ ori := f.ori, genus := f.genus,
                 boundaries := (b1 + b2 - 2 + dL + dR) :: bRest } :: sRest) →
      BrusselsStep dL dR s s'
  | sepCut {s s' sRest : BrusselsState} {f f1 f2 : SurfaceFace}
      {b a1 a2 e1 e2 : Nat} {bRest r1 r2 : List Nat} :
      s.Perm (f :: sRest) →
      f.boundaries.Perm (b :: bRest) →
      b ≥ 2 →
      a1 + a2 = b - 2 →
      ((e1 = dL ∧ e2 = dR) ∨ (e1 = dR ∧ e2 = dL)) →
      bRest.Perm (r1 ++ r2) →
      f1.wf → f2.wf →
      (f.ori = true → f1.ori = true ∧ f2.ori = true) →
      eulerGenus f1 + eulerGenus f2 = eulerGenus f →
      f1.boundaries = (a1 + e1) :: r1 →
      f2.boundaries = (a2 + e2) :: r2 →
      s'.Perm (f1 :: f2 :: sRest) →
      BrusselsStep dL dR s s'
  | nonSepTwoSided {s s' sRest : BrusselsState} {f f' : SurfaceFace}
      {b a1 a2 e1 e2 : Nat} {bRest : List Nat} :
      s.Perm (f :: sRest) →
      f.boundaries.Perm (b :: bRest) →
      b ≥ 2 →
      a1 + a2 = b - 2 →
      ((e1 = dL ∧ e2 = dR) ∨ (e1 = dR ∧ e2 = dL)) →
      f'.wf →
      (f.ori = true → f'.ori = true) →
      eulerGenus f' + 2 = eulerGenus f →
      f'.boundaries = (a1 + e1) :: (a2 + e2) :: bRest →
      s'.Perm (f' :: sRest) →
      BrusselsStep dL dR s s'
  | nonSepOneSided {s s' sRest : BrusselsState} {f f' : SurfaceFace}
      {b : Nat} {bRest : List Nat} :
      s.Perm (f :: sRest) →
      f.boundaries.Perm (b :: bRest) →
      b ≥ 2 →
      f.ori = false →
      f'.wf →
      eulerGenus f' + 1 = eulerGenus f →
      f'.boundaries = (b - 2 + dL + dR) :: bRest →
      s'.Perm (f' :: sRest) →
      BrusselsStep dL dR s s'

/-- A sequence of `m` legal `(dL, dR)`-Brussels Sprouts moves. -/
inductive BrusselsPlay (dL dR : Nat) : Nat → BrusselsState → BrusselsState → Prop where
  | nil {s : BrusselsState} : BrusselsPlay dL dR 0 s s
  | cons {m : Nat} {s1 s2 s3 : BrusselsState} :
      BrusselsStep dL dR s1 s2 →
      BrusselsPlay dL dR m s2 s3 →
      BrusselsPlay dL dR (m + 1) s1 s3

/-- Concatenation of two plays. -/
theorem BrusselsPlay.trans {dL dR m1 m2 : Nat} {s1 s2 s3 : BrusselsState}
    (h1 : BrusselsPlay dL dR m1 s1 s2) (h2 : BrusselsPlay dL dR m2 s2 s3) :
    BrusselsPlay dL dR (m1 + m2) s1 s3 := by
  induction h1 with
  | nil => simpa using h2
  | cons hstep _ ih =>
    have := BrusselsPlay.cons hstep (ih h2)
    rwa [Nat.add_right_comm]

/-- `m` lies in the move spectrum of `(ks; dL, dR)`-Brussels Sprouts on surface `(ori, g)`. -/
def inBrusselsSpec (dL dR : Nat) (ori : Bool) (g : Nat) (ks : List Nat) (m : Nat) : Prop :=
  ∃ s, BrusselsPlay dL dR m (initState ori g ks) s ∧ isTerminal s

/-! ### Universal Step Invariants (for all `dL, dR : Nat`) -/

theorem step_totalArms {dL dR : Nat} {s s' : BrusselsState} (h : BrusselsStep dL dR s s') :
    (totalArms s' : Int) = (totalArms s : Int) + (dL : Int) + (dR : Int) - 2 := by
  cases h with
  | merge hs hb hb1 hb2 hs' =>
    have h1 := perm_totalArms hs
    have h2 := perm_totalArms hs'
    have h3 := perm_sum_nat hb
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms] at h1 h2 h3 ⊢
    omega
  | sepCut hs hb hge ha he hr _ _ _ _ hf1b hf2b hs' =>
    have h1 := perm_totalArms hs
    have h2 := perm_totalArms hs'
    have h3 := perm_sum_nat hb
    have h4 := perm_sum_nat hr
    rw [list_sum_append_nat] at h4
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms, hf1b, hf2b] at h1 h2 h3 ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  | nonSepTwoSided hs hb hge ha he _ _ _ hfb hs' =>
    have h1 := perm_totalArms hs
    have h2 := perm_totalArms hs'
    have h3 := perm_sum_nat hb
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms, hfb] at h1 h2 h3 ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  | nonSepOneSided hs hb hge _ _ _ hfb hs' =>
    have h1 := perm_totalArms hs
    have h2 := perm_totalArms hs'
    have h3 := perm_sum_nat hb
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms, hfb] at h1 h2 h3 ⊢
    omega

theorem play_totalArms {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) :
    (totalArms s2 : Int) = (totalArms s1 : Int) + (m : Int) * ((dL : Int) + (dR : Int) - 2) := by
  induction h with
  | nil => simp
  | cons hstep _ ih =>
    rename_i m' _ _ _ _
    have hs := step_totalArms hstep
    have hmul : ((m' + 1 : Nat) : Int) * ((dL : Int) + (dR : Int) - 2) =
        (m' : Int) * ((dL : Int) + (dR : Int) - 2) + ((dL : Int) + (dR : Int) - 2) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem step_totalChi {dL dR : Nat} {s s' : BrusselsState} (h : BrusselsStep dL dR s s') :
    totalChi s' = totalChi s + 1 := by
  cases h with
  | merge hs hb _ _ hs' =>
    have h1 := perm_totalChi hs
    have h2 := perm_totalChi hs'
    have hlen := hb.length_eq
    simp only [totalChi, List.map_cons, List.sum_cons, faceChi, eulerGenus, List.length_cons] at h1 h2 hlen ⊢
    omega
  | sepCut hs hb _ _ _ hr _ _ _ hgen hf1b hf2b hs' =>
    have h1 := perm_totalChi hs
    have h2 := perm_totalChi hs'
    have hlen := hb.length_eq
    have hrlen := hr.length_eq
    rw [List.length_append] at hrlen
    simp only [totalChi, List.map_cons, List.sum_cons, faceChi, hf1b, hf2b, List.length_cons] at h1 h2 hlen ⊢
    omega
  | nonSepTwoSided hs hb _ _ _ _ _ hgen hfb hs' =>
    have h1 := perm_totalChi hs
    have h2 := perm_totalChi hs'
    have hlen := hb.length_eq
    simp only [totalChi, List.map_cons, List.sum_cons, faceChi, hfb, List.length_cons] at h1 h2 hlen ⊢
    omega
  | nonSepOneSided hs hb _ _ _ hgen hfb hs' =>
    have h1 := perm_totalChi hs
    have h2 := perm_totalChi hs'
    have hlen := hb.length_eq
    simp only [totalChi, List.map_cons, List.sum_cons, faceChi, hfb, List.length_cons] at h1 h2 hlen ⊢
    omega

theorem play_totalChi {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) :
    totalChi s2 = totalChi s1 + (m : Int) := by
  induction h with
  | nil => simp
  | cons hstep _ ih =>
    have hs := step_totalChi hstep
    omega

theorem step_length_le {dL dR : Nat} {s s' : BrusselsState} (h : BrusselsStep dL dR s s') :
    s'.length ≤ s.length + 1 := by
  cases h with
  | merge hs _ _ _ hs' =>
    have h1 := hs.length_eq
    have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2
    omega
  | sepCut hs _ _ _ _ _ _ _ _ _ _ _ hs' =>
    have h1 := hs.length_eq
    have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2
    omega
  | nonSepTwoSided hs _ _ _ _ _ _ _ _ hs' =>
    have h1 := hs.length_eq
    have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2
    omega
  | nonSepOneSided hs _ _ _ _ _ _ hs' =>
    have h1 := hs.length_eq
    have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2
    omega

theorem play_length_le {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) :
    s2.length ≤ s1.length + m := by
  induction h with
  | nil => simp
  | cons hstep _ ih =>
    have hs := step_length_le hstep
    omega

theorem step_allOrientable {dL dR : Nat} {s s' : BrusselsState}
    (h : BrusselsStep dL dR s s') (hori : allOrientable s) : allOrientable s' := by
  intro g hg
  cases h with
  | merge hs _ _ _ hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simpa using hori _ (hs.mem_iff.mpr (List.Mem.head _))
    · exact hori _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | sepCut hs _ _ _ _ _ _ _ horiCut _ _ _ hs' =>
    have hf : _ = true := hori _ (hs.mem_iff.mpr (List.Mem.head _))
    have ⟨hf1, hf2⟩ := horiCut hf
    rw [hs'.mem_iff, List.mem_cons, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · exact hf1
    · exact hf2
    · exact hori _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | nonSepTwoSided hs _ _ _ _ _ horiCut _ _ hs' =>
    have hf : _ = true := hori _ (hs.mem_iff.mpr (List.Mem.head _))
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact horiCut hf
    · exact hori _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | nonSepOneSided hs _ _ hnonori _ _ _ _ =>
    have hf : _ = true := hori _ (hs.mem_iff.mpr (List.Mem.head _))
    simp [hf] at hnonori

theorem play_allOrientable {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) (hori : allOrientable s1) : allOrientable s2 := by
  induction h with
  | nil => exact hori
  | cons hstep _ ih => exact ih (step_allOrientable hstep hori)

theorem step_allWF {dL dR : Nat} {s s' : BrusselsState}
    (h : BrusselsStep dL dR s s') (hwf : allWF s) : allWF s' := by
  intro g hg
  cases h with
  | merge hs _ _ _ hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simpa [SurfaceFace.wf] using hwf _ (hs.mem_iff.mpr (List.Mem.head _))
    · exact hwf _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | sepCut hs _ _ _ _ _ hwf1 hwf2 _ _ _ _ hs' =>
    rw [hs'.mem_iff, List.mem_cons, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · exact hwf1
    · exact hwf2
    · exact hwf _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | nonSepTwoSided hs _ _ _ _ hwf' _ _ _ hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hwf'
    · exact hwf _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | nonSepOneSided hs _ _ _ hwf' _ _ hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hwf'
    · exact hwf _ (hs.mem_iff.mpr (List.Mem.tail _ hg))

theorem play_allWF {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) (hwf : allWF s1) : allWF s2 := by
  induction h with
  | nil => exact hwf
  | cons hstep _ ih => exact ih (step_allWF hstep hwf)

theorem step_allFacesNonEmpty {dL dR : Nat} {s s' : BrusselsState}
    (h : BrusselsStep dL dR s s') (hne : allFacesNonEmpty s) : allFacesNonEmpty s' := by
  intro g hg
  cases h with
  | merge hs _ _ _ hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · exact hne _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | sepCut hs _ _ _ _ _ _ _ _ _ hf1b hf2b hs' =>
    rw [hs'.mem_iff, List.mem_cons, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · simp [hf1b]
    · simp [hf2b]
    · exact hne _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | nonSepTwoSided hs _ _ _ _ _ _ _ hfb hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [hfb]
    · exact hne _ (hs.mem_iff.mpr (List.Mem.tail _ hg))
  | nonSepOneSided hs _ _ _ _ _ hfb hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [hfb]
    · exact hne _ (hs.mem_iff.mpr (List.Mem.tail _ hg))

theorem play_allFacesNonEmpty {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) (hne : allFacesNonEmpty s1) : allFacesNonEmpty s2 := by
  induction h with
  | nil => exact hne
  | cons hstep _ ih => exact ih (step_allFacesNonEmpty hstep hne)

theorem step_totalEulerGenus_le {dL dR : Nat} {s s' : BrusselsState}
    (h : BrusselsStep dL dR s s') :
    totalEulerGenus s' ≤ totalEulerGenus s := by
  cases h with
  | merge hs _ _ _ hs' =>
    have h1 := perm_totalEulerGenus hs
    have h2 := perm_totalEulerGenus hs'
    simp only [totalEulerGenus, List.map_cons, List.sum_cons, eulerGenus] at h1 h2 ⊢
    omega
  | sepCut hs _ _ _ _ _ _ _ _ hgen _ _ hs' =>
    have h1 := perm_totalEulerGenus hs
    have h2 := perm_totalEulerGenus hs'
    simp only [totalEulerGenus, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega
  | nonSepTwoSided hs _ _ _ _ _ _ hgen _ hs' =>
    have h1 := perm_totalEulerGenus hs
    have h2 := perm_totalEulerGenus hs'
    simp only [totalEulerGenus, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega
  | nonSepOneSided hs _ _ _ _ hgen _ hs' =>
    have h1 := perm_totalEulerGenus hs
    have h2 := perm_totalEulerGenus hs'
    simp only [totalEulerGenus, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega

theorem play_totalEulerGenus_le {dL dR m : Nat} {s1 s2 : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) :
    totalEulerGenus s2 ≤ totalEulerGenus s1 := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hstep _ ih => exact Nat.le_trans ih (step_totalEulerGenus_le hstep)

/-! ### Theorem 3(1): Boundary Arm Invariant for `(1, 1)`-Brussels Sprouts -/

/-- When `dL ≥ 1` and `dR ≥ 1`, every boundary component of every face keeps at least 1 free arm. -/
theorem step_boundary_arm_invariant {dL dR : Nat} (hdL : dL ≥ 1) (hdR : dR ≥ 1)
    {s s' : BrusselsState} (h : BrusselsStep dL dR s s') (hpos : allBoundariesPos s) :
    allBoundariesPos s' := by
  intro g hg b hb
  cases h with
  | merge hs hfb hb1 hb2 hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · exact hpos _ (hs.mem_iff.mpr (List.Mem.head _)) b
          (hfb.mem_iff.mpr (List.Mem.tail _ (List.Mem.tail _ hb)))
    · exact hpos _ (hs.mem_iff.mpr (List.Mem.tail _ hg)) b hb
  | sepCut hs hfb _ _ he hr _ _ _ _ hf1b hf2b hs' =>
    rw [hs'.mem_iff, List.mem_cons, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · rw [hf1b] at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exact hpos _ (hs.mem_iff.mpr (List.Mem.head _)) b
          (hfb.mem_iff.mpr (List.Mem.tail _ (hr.mem_iff.mpr (List.mem_append_left _ hb))))
    · rw [hf2b] at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exact hpos _ (hs.mem_iff.mpr (List.Mem.head _)) b
          (hfb.mem_iff.mpr (List.Mem.tail _ (hr.mem_iff.mpr (List.mem_append_right _ hb))))
    · exact hpos _ (hs.mem_iff.mpr (List.Mem.tail _ hg)) b hb
  | nonSepTwoSided hs hfb _ _ he _ _ _ hfb' hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · rw [hfb'] at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exact hpos _ (hs.mem_iff.mpr (List.Mem.head _)) b
          (hfb.mem_iff.mpr (List.Mem.tail _ hb))
    · exact hpos _ (hs.mem_iff.mpr (List.Mem.tail _ hg)) b hb
  | nonSepOneSided hs hfb hge _ _ _ hfb' hs' =>
    rw [hs'.mem_iff, List.mem_cons] at hg
    rcases hg with rfl | hg
    · rw [hfb'] at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · exact hpos _ (hs.mem_iff.mpr (List.Mem.head _)) b
          (hfb.mem_iff.mpr (List.Mem.tail _ hb))
    · exact hpos _ (hs.mem_iff.mpr (List.Mem.tail _ hg)) b hb

theorem play_boundary_arm_invariant {dL dR m : Nat} (hdL : dL ≥ 1) (hdR : dR ≥ 1)
    {s1 s2 : BrusselsState} (h : BrusselsPlay dL dR m s1 s2) (hpos : allBoundariesPos s1) :
    allBoundariesPos s2 := by
  induction h with
  | nil => exact hpos
  | cons hstep _ ih => exact ih (step_boundary_arm_invariant hdL hdR hstep hpos)

/-- **Theorem 3(1) (Boundary Arm Invariant & Terminal Face Structure):**
In `(1, 1)`-Brussels Sprouts with all `k_i ≥ 1` and `ks ≠ []`, at termination:
1. Every face has exactly 1 boundary component with 1 free arm (`f.boundaries = [1]`).
2. The total number of terminal faces equals `A₀ = ks.sum`. -/
theorem boundary_arm_invariant_terminal {ori : Bool} {g m : Nat} {ks : List Nat} {s : BrusselsState}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1)
    (hplay : BrusselsPlay 1 1 m (initState ori g ks) s) (hterm : isTerminal s) :
    (∀ f ∈ s, f.boundaries = [1]) ∧ s.length = ks.sum := by
  have hpos0 : allBoundariesPos (initState ori g ks) := by
    intro f hf b hb
    simp only [initState, List.mem_singleton] at hf
    subst hf
    exact hpos b hb
  have hne0 : allFacesNonEmpty (initState ori g ks) := by
    intro f hf
    simp only [initState, List.mem_singleton] at hf
    subst hf
    cases ks with
    | nil => contradiction
    | cons _ _ => simp
  have hposS := play_boundary_arm_invariant (by omega) (by omega) hplay hpos0
  have hneS := play_allFacesNonEmpty hplay hne0
  have h1 : ∀ f ∈ s, f.boundaries = [1] := by
    intro f hf
    have hfa : f.boundaries.sum ≤ 1 := hterm f hf
    have hfl : f.boundaries.length ≥ 1 := hneS f hf
    have hfb : ∀ b ∈ f.boundaries, b ≥ 1 := hposS f hf
    cases h : f.boundaries with
    | nil => simp [h] at hfl
    | cons b1 rest =>
      cases rest with
      | nil =>
        have hb1 : b1 ≥ 1 := hfb b1 (by simp [h])
        simp only [h, List.sum_cons, List.sum_nil] at hfa
        have : b1 = 1 := by omega
        subst this; rfl
      | cons b2 rest2 =>
        have hb1 : b1 ≥ 1 := hfb b1 (by simp [h])
        have hb2 : b2 ≥ 1 := hfb b2 (by simp [h])
        simp only [h, List.sum_cons] at hfa
        omega
  have harms := play_totalArms hplay
  simp only [initState, totalArms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    faceArms] at harms
  have hlen : (s.map faceArms).sum = s.length := by
    clear harms hplay hposS hneS hterm
    induction s with
    | nil => simp
    | cons f fs ih =>
      have hf1 : f.boundaries = [1] := h1 f (List.Mem.head _)
      have ih' := ih (fun g hg => h1 g (List.Mem.tail _ hg))
      simp [faceArms, hf1, ih']
      omega
  refine ⟨h1, ?_⟩
  omega

/-! ### Theorem 3(2): Generalized Euler Formula & Exact Move Spectra -/

private theorem totalChi_terminal_eq {s : BrusselsState} (h1 : ∀ f ∈ s, f.boundaries = [1]) :
    totalChi s = (s.length : Int) - (totalEulerGenus s : Int) := by
  induction s with
  | nil => simp [totalChi, totalEulerGenus]
  | cons f fs ih =>
    have hf : f.boundaries = [1] := h1 f (List.Mem.head _)
    have ih' := ih (fun g hg => h1 g (List.Mem.tail _ hg))
    simp only [totalChi, totalEulerGenus, List.map_cons, List.sum_cons, faceChi, hf,
      List.length_cons, List.length_nil] at ih' ⊢
    omega

private theorem totalEulerGenus_orientable_even {s : BrusselsState} (hori : allOrientable s) :
    totalEulerGenus s = 2 * (s.map (·.genus)).sum := by
  induction s with
  | nil => simp [totalEulerGenus]
  | cons f fs ih =>
    have hf : f.ori = true := hori f (List.Mem.head _)
    have ih' := ih (fun g hg => hori g (List.Mem.tail _ hg))
    simp only [totalEulerGenus, List.map_cons, List.sum_cons, eulerGenus, hf, ite_true] at ih' ⊢
    omega

/-- **Soundness (Orientable `S_g`):** Every terminal play of `(1, 1)`-Brussels Sprouts
on orientable `S_g` has length `m = A₀ + n - 2 + 2 * j` for some `0 ≤ j ≤ g`. -/
theorem brussels11_orientable_sound {g m : Nat} {ks : List Nat}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1)
    (hspec : inBrusselsSpec 1 1 true g ks m) :
    ∃ j, j ≤ g ∧ m = ks.sum + ks.length - 2 + 2 * j := by
  rcases hspec with ⟨s, hplay, hterm⟩
  have ⟨h1, hlen⟩ := boundary_arm_invariant_terminal hne hpos hplay hterm
  have hchi := play_totalChi hplay
  have hchiTerm := totalChi_terminal_eq h1
  have hori0 : allOrientable (initState true g ks) := by
    intro f hf; simp only [initState, List.mem_singleton] at hf; subst hf; rfl
  have horiS := play_allOrientable hplay hori0
  have heven := totalEulerGenus_orientable_even horiS
  have hgenLe := play_totalEulerGenus_le hplay
  simp only [initState, totalChi, totalEulerGenus, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, faceChi, eulerGenus, ite_true] at hchi hgenLe
  have hksSum : ks.sum ≥ ks.length := by
    clear hne hplay hterm h1 hlen hchi hchiTerm hori0 horiS heven hgenLe
    induction ks with
    | nil => simp
    | cons k rest ih =>
      have hk := hpos k (List.Mem.head _)
      have ih' := ih (fun x hx => hpos x (List.Mem.tail _ hx))
      simp; omega
  have hksLen : ks.length ≥ 1 := by
    cases ks with | nil => contradiction | cons _ _ => simp
  let G := (s.map (·.genus)).sum
  refine ⟨g - G, by omega, ?_⟩
  simp only [totalChi, totalEulerGenus] at hchiTerm heven
  omega

/-- **Soundness (Non-orientable `N_h`, `h ≥ 1`):** Every terminal play of `(1, 1)`-Brussels Sprouts
on non-orientable `N_h` has length `m = A₀ + n - 2 + j` for some `0 ≤ j ≤ h`. -/
theorem brussels11_nonorientable_sound {h m : Nat} {ks : List Nat}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1)
    (hspec : inBrusselsSpec 1 1 false h ks m) :
    ∃ j, j ≤ h ∧ m = ks.sum + ks.length - 2 + j := by
  rcases hspec with ⟨s, hplay, hterm⟩
  have ⟨h1, hlen⟩ := boundary_arm_invariant_terminal hne hpos hplay hterm
  have hchi := play_totalChi hplay
  have hchiTerm := totalChi_terminal_eq h1
  have hgenLe := play_totalEulerGenus_le hplay
  simp only [initState, totalChi, totalEulerGenus, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, faceChi, eulerGenus, Bool.false_eq_true, ite_false] at hchi hgenLe
  have hksSum : ks.sum ≥ ks.length := by
    clear hne hplay hterm h1 hlen hchi hchiTerm hgenLe
    induction ks with
    | nil => simp
    | cons k rest ih =>
      have hk := hpos k (List.Mem.head _)
      have ih' := ih (fun x hx => hpos x (List.Mem.tail _ hx))
      simp; omega
  have hksLen : ks.length ≥ 1 := by
    cases ks with | nil => contradiction | cons _ _ => simp
  refine ⟨h - totalEulerGenus s, by omega, ?_⟩
  simp only [totalChi, totalEulerGenus] at hchiTerm ⊢
  omega

/-! ### Constructive Achievability Witnesses for Theorem 3(2) -/

/-- Merge all `n` boundary components of a single face into one boundary component
of size `ks.sum` in `ks.length - 1` moves (for `dL = dR = 1`). -/
private theorem play_merge_all (ori : Bool) (g : Nat) :
    ∀ (ks : List Nat), ks ≠ [] → (∀ k ∈ ks, k ≥ 1) →
    BrusselsPlay 1 1 (ks.length - 1)
      [{ ori := ori, genus := g, boundaries := ks }]
      [{ ori := ori, genus := g, boundaries := [ks.sum] }]
  | [], hne, _ => absurd rfl hne
  | [k], _, _ => by simpa using BrusselsPlay.nil
  | k1 :: k2 :: rest, _, hpos => by
    have hk1 : k1 ≥ 1 := hpos k1 (List.Mem.head _)
    have hk2 : k2 ≥ 1 := hpos k2 (List.Mem.tail _ (List.Mem.head _))
    have hstep : BrusselsStep 1 1
        [{ ori := ori, genus := g, boundaries := k1 :: k2 :: rest }]
        [{ ori := ori, genus := g, boundaries := (k1 + k2) :: rest }] := by
      have heq : k1 + k2 - 2 + 1 + 1 = k1 + k2 := by omega
      rw [← heq]
      exact BrusselsStep.merge (List.Perm.refl _) (List.Perm.refl _) hk1 hk2 (List.Perm.refl _)
    have hpos' : ∀ k ∈ (k1 + k2) :: rest, k ≥ 1 := by
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · omega
      · exact hpos k (List.Mem.tail _ (List.Mem.tail _ hk))
    have ih := play_merge_all ori g ((k1 + k2) :: rest) (by simp) hpos'
    have hplay := BrusselsPlay.cons hstep ih
    have hlen : ((k1 + k2) :: rest).length - 1 + 1 = (k1 :: k2 :: rest).length - 1 := by simp
    have hsum : ((k1 + k2) :: rest).sum = (k1 :: k2 :: rest).sum := by simp; omega
    rwa [hlen, hsum] at hplay

/-- Cut `j` handles on an orientable single-boundary face with `a ≥ 2` arms
in `2 * j` moves, preserving the boundary `[a]`. -/
private theorem play_cut_handles (g a : Nat) (ha : a ≥ 2) :
    ∀ j : Nat,
    BrusselsPlay 1 1 (2 * j)
      [{ ori := true, genus := g + j, boundaries := [a] }]
      [{ ori := true, genus := g, boundaries := [a] }]
  | 0 => by simpa using BrusselsPlay.nil
  | j + 1 => by
    let fMid : SurfaceFace := { ori := true, genus := g + j, boundaries := [a - 1, 1] }
    have hstep1 : BrusselsStep 1 1
        [{ ori := true, genus := g + (j + 1), boundaries := [a] }]
        [fMid] :=
      BrusselsStep.nonSepTwoSided
        (f := { ori := true, genus := g + (j + 1), boundaries := [a] })
        (f' := fMid)
        (b := a) (a1 := a - 2) (a2 := 0) (e1 := 1) (e2 := 1) (bRest := [])
        (List.Perm.refl _) (List.Perm.refl _) ha (by omega) (Or.inl ⟨rfl, rfl⟩)
        (by intro h; simp [fMid] at h) (by intro _; rfl)
        (by simp [fMid, eulerGenus]; omega)
        (by simp [fMid]; omega) (List.Perm.refl _)
    have hstep2 : BrusselsStep 1 1
        [fMid]
        [{ ori := true, genus := g + j, boundaries := [a] }] := by
      have heq : (a - 1) + 1 - 2 + 1 + 1 = a := by omega
      rw [← heq]
      exact BrusselsStep.merge (f := fMid) (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega)
        (List.Perm.refl _)
    have ih := play_cut_handles g a ha j
    have hplay := BrusselsPlay.cons hstep1 (BrusselsPlay.cons hstep2 ih)
    have hcount : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rwa [hcount] at hplay

/-- Cut `j` crosscaps on a non-orientable single-boundary face with `a ≥ 2` arms
in `j` moves, preserving the boundary `[a]`. -/
private theorem play_cut_crosscaps (a : Nat) (ha : a ≥ 2) :
    ∀ (j h : Nat), h + j ≥ 1 →
    ∃ fEnd : SurfaceFace,
      fEnd.boundaries = [a] ∧
      BrusselsPlay 1 1 j
        [{ ori := false, genus := h + j, boundaries := [a] }]
        [fEnd]
  | 0, h, _ =>
    ⟨{ ori := false, genus := h, boundaries := [a] }, rfl, BrusselsPlay.nil⟩
  | j + 1, h, _ => by
    by_cases hrem : h + j = 0
    · have hh : h = 0 := by omega
      have hj : j = 0 := by omega
      subst hh; subst hj
      let fEnd : SurfaceFace := { ori := true, genus := 0, boundaries := [a] }
      have hstep : BrusselsStep 1 1
          [{ ori := false, genus := 0 + (0 + 1), boundaries := [a] }]
          [fEnd] :=
        BrusselsStep.nonSepOneSided
          (f := { ori := false, genus := 0 + (0 + 1), boundaries := [a] })
          (f' := fEnd)
          (b := a) (bRest := [])
          (List.Perm.refl _) (List.Perm.refl _) ha rfl
          (by intro h; simp [fEnd] at h)
          (by simp [fEnd, eulerGenus])
          (by simp [fEnd]; omega) (List.Perm.refl _)
      exact ⟨fEnd, rfl, BrusselsPlay.cons hstep BrusselsPlay.nil⟩
    · have hremPos : h + j ≥ 1 := by omega
      let fNext : SurfaceFace := { ori := false, genus := h + j, boundaries := [a] }
      have hstep : BrusselsStep 1 1
          [{ ori := false, genus := h + (j + 1), boundaries := [a] }]
          [fNext] :=
        BrusselsStep.nonSepOneSided
          (f := { ori := false, genus := h + (j + 1), boundaries := [a] })
          (f' := fNext)
          (b := a) (bRest := [])
          (List.Perm.refl _) (List.Perm.refl _) ha rfl
          (by intro _; exact hremPos)
          (by simp [fNext, eulerGenus]; omega)
          (by simp [fNext]; omega) (List.Perm.refl _)
      obtain ⟨fEnd, hfEndB, hrest⟩ := play_cut_crosscaps a ha j h hremPos
      exact ⟨fEnd, hfEndB, BrusselsPlay.cons hstep hrest⟩

/-- Peel a single-boundary face with `a ≥ 1` arms down to a terminal state in `a - 1` moves
by separating off disks of boundary `[1]`. -/
private theorem play_split_to_terminal :
    ∀ (a : Nat) (f : SurfaceFace), f.wf → f.boundaries = [a] → a ≥ 1 →
    ∃ s, BrusselsPlay 1 1 (a - 1) [f] s ∧ isTerminal s
  | 0, _, _, _, ha => absurd ha (by omega)
  | 1, f, _, hfb, _ => by
    refine ⟨[f], BrusselsPlay.nil, ?_⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    simp [faceArms, hfb]
  | a + 2, f, hwf, hfb, _ => by
    let fRem : SurfaceFace := { ori := f.ori, genus := f.genus, boundaries := [a + 1] }
    let fDisk : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
    have hstep : BrusselsStep 1 1 [f] [fRem, fDisk] :=
      BrusselsStep.sepCut
        (f := f) (f1 := fRem) (f2 := fDisk)
        (b := a + 2) (a1 := a) (a2 := 0) (e1 := 1) (e2 := 1)
        (bRest := []) (r1 := []) (r2 := [])
        (List.Perm.refl _) (by rw [hfb]) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
        (List.Perm.refl _) hwf (by intro h; simp [fDisk] at h)
        (fun hori => ⟨hori, rfl⟩) (by simp [fRem, fDisk, eulerGenus])
        rfl rfl (List.Perm.refl _)
    have ⟨sRest, hplayRest, htermRest⟩ :=
      play_split_to_terminal (a + 1) fRem hwf rfl (by omega)
    -- Lift `hplayRest` by appending `fDisk` to every state
    have hlift : ∀ {m : Nat} {s1 s2 : BrusselsState},
        BrusselsPlay 1 1 m s1 s2 → BrusselsPlay 1 1 m (s1 ++ [fDisk]) (s2 ++ [fDisk]) := by
      intro m s1 s2 hp
      induction hp with
      | nil => exact BrusselsPlay.nil
      | cons hs _ ih =>
        apply BrusselsPlay.cons _ ih
        cases hs with
        | merge h1 h2 h3 h4 h5 =>
          exact BrusselsStep.merge (h1.append_right [fDisk]) h2 h3 h4 (h5.append_right [fDisk])
        | sepCut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
          exact BrusselsStep.sepCut (h1.append_right [fDisk]) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
            (h13.append_right [fDisk])
        | nonSepTwoSided h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
          exact BrusselsStep.nonSepTwoSided (h1.append_right [fDisk]) h2 h3 h4 h5 h6 h7 h8 h9
            (h10.append_right [fDisk])
        | nonSepOneSided h1 h2 h3 h4 h5 h6 h7 h8 =>
          exact BrusselsStep.nonSepOneSided (h1.append_right [fDisk]) h2 h3 h4 h5 h6 h7
            (h8.append_right [fDisk])
    refine ⟨sRest ++ [fDisk], BrusselsPlay.cons hstep (hlift hplayRest), ?_⟩
    intro g hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact htermRest g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      simp [fDisk, faceArms]

/-- **Completeness (Orientable `S_g`):** Every `m = A₀ + n - 2 + 2 * j` (`0 ≤ j ≤ g`)
is achieved on `S_g` whenever `A₀ ≥ 2` and all `k_i ≥ 1`. -/
theorem brussels11_orientable_complete {g j : Nat} {ks : List Nat}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) (hj : j ≤ g) :
    inBrusselsSpec 1 1 true g ks (ks.sum + ks.length - 2 + 2 * j) := by
  have hmerge := play_merge_all true g ks hne hpos
  have hcut := play_cut_handles (g - j) ks.sum hA0 j
  have hge : g - j + j = g := by omega
  rw [hge] at hcut
  obtain ⟨sEnd, hsplit, hterm⟩ :=
    play_split_to_terminal ks.sum { ori := true, genus := g - j, boundaries := [ks.sum] }
      (by intro h; simp at h) rfl (by omega)
  have hfull := (hmerge.trans hcut).trans hsplit
  have hlen : ks.length ≥ 1 := by
    cases ks with | nil => contradiction | cons _ _ => simp
  have hm : ks.length - 1 + 2 * j + (ks.sum - 1) = ks.sum + ks.length - 2 + 2 * j := by omega
  rw [hm] at hfull
  exact ⟨sEnd, hfull, hterm⟩

/-- **Completeness (Non-orientable `N_h`, `h ≥ 1`):** Every `m = A₀ + n - 2 + j` (`0 ≤ j ≤ h`)
is achieved on `N_h` whenever `A₀ ≥ 2` and all `k_i ≥ 1`. -/
theorem brussels11_nonorientable_complete {h j : Nat} {ks : List Nat}
    (hh : h ≥ 1) (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) (hj : j ≤ h) :
    inBrusselsSpec 1 1 false h ks (ks.sum + ks.length - 2 + j) := by
  have hmerge := play_merge_all false h ks hne hpos
  obtain ⟨fEnd, hfEndB, hcut⟩ := play_cut_crosscaps ks.sum hA0 j (h - j) (by omega)
  have hhe : h - j + j = h := by omega
  rw [hhe] at hcut
  have hwf0 : allWF (initState false h ks) := by
    intro f hf; simp only [initState, List.mem_singleton] at hf; subst hf
    intro _; exact hh
  have hwfEnd : fEnd.wf :=
    play_allWF (hmerge.trans hcut) hwf0 fEnd (List.Mem.head _)
  obtain ⟨sEnd, hsplit, hterm⟩ := play_split_to_terminal ks.sum fEnd hwfEnd hfEndB (by omega)
  have hfull := (hmerge.trans hcut).trans hsplit
  have hlen : ks.length ≥ 1 := by
    cases ks with | nil => contradiction | cons _ _ => simp
  have hm : ks.length - 1 + j + (ks.sum - 1) = ks.sum + ks.length - 2 + j := by omega
  rw [hm] at hfull
  exact ⟨sEnd, hfull, hterm⟩

/-! ### Headline Theorem 3 Statements -/

/-- **Theorem 3(2a) (Exact Move Spectrum on Orientable `S_g`):**
For `A₀ ≥ 2` and all `k_i ≥ 1`,
`Spec_{(1,1)}(k₁, …, kₙ; S_g) = { A₀ + n - 2 + 2j : 0 ≤ j ≤ g }`. -/
theorem brussels11_orientable_spectrum {g m : Nat} {ks : List Nat}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) :
    inBrusselsSpec 1 1 true g ks m ↔ ∃ j, j ≤ g ∧ m = ks.sum + ks.length - 2 + 2 * j := by
  constructor
  · exact brussels11_orientable_sound hne hpos
  · rintro ⟨j, hj, rfl⟩
    exact brussels11_orientable_complete hne hpos hA0 hj

/-- **Theorem 3(2b) (Exact Move Spectrum on Non-orientable `N_h`, `h ≥ 1`):**
For `A₀ ≥ 2` and all `k_i ≥ 1`,
`Spec_{(1,1)}(k₁, …, kₙ; N_h) = { A₀ + n - 2 + j : 0 ≤ j ≤ h }`. -/
theorem brussels11_nonorientable_spectrum {h m : Nat} {ks : List Nat}
    (hh : h ≥ 1) (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) :
    inBrusselsSpec 1 1 false h ks m ↔ ∃ j, j ≤ h ∧ m = ks.sum + ks.length - 2 + j := by
  constructor
  · exact brussels11_nonorientable_sound hne hpos
  · rintro ⟨j, hj, rfl⟩
    exact brussels11_nonorientable_complete hh hne hpos hA0 hj

/-- **Theorem 3(3) (Length–Parity Trichotomy & Orientability Separation):**
For every `ks` with `A₀ ≥ 2` and all `k_i ≥ 1`:
1. On `S²` (`ori = true, g = 0`), the game is **length-invariant** (all plays have length `A₀ + n - 2`).
2. On `S_g` (`g ≥ 1`), the game is **parity-invariant** (all plays have the same parity) yet
   **length-variable** (at least two distinct lengths exist).
3. On `N_h` (`h ≥ 1`), the game is **parity-variable** (plays of both parities exist).
4. For any `g ≥ 1`, `S_g` and `N_{2g}` have identical Euler characteristic `2 - 2g`,
   yet `A₀ + n - 1 ∈ Spec(N_{2g})` while `A₀ + n - 1 ∉ Spec(S_g)` (orientability separation). -/
theorem length_parity_trichotomy {ks : List Nat}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) :
    -- (1) S² is length-invariant
    (∀ m1 m2, inBrusselsSpec 1 1 true 0 ks m1 → inBrusselsSpec 1 1 true 0 ks m2 → m1 = m2) ∧
    -- (2) S_g (g ≥ 1) is parity-invariant yet length-variable
    (∀ g, g ≥ 1 →
      (∀ m1 m2, inBrusselsSpec 1 1 true g ks m1 → inBrusselsSpec 1 1 true g ks m2 →
        m1 % 2 = m2 % 2) ∧
      (∃ m1 m2, inBrusselsSpec 1 1 true g ks m1 ∧ inBrusselsSpec 1 1 true g ks m2 ∧ m1 ≠ m2)) ∧
    -- (3) N_h (h ≥ 1) is parity-variable
    (∀ h, h ≥ 1 →
      ∃ m1 m2, inBrusselsSpec 1 1 false h ks m1 ∧ inBrusselsSpec 1 1 false h ks m2 ∧
        m1 % 2 ≠ m2 % 2) ∧
    -- (4) Orientability separation at identical Euler characteristic χ(S_g) = χ(N_{2g}) = 2 - 2g
    (∀ g, g ≥ 1 →
      surfaceChi true g = surfaceChi false (2 * g) ∧
      inBrusselsSpec 1 1 false (2 * g) ks (ks.sum + ks.length - 1) ∧
      ¬ inBrusselsSpec 1 1 true g ks (ks.sum + ks.length - 1)) := by
  have hlen : ks.length ≥ 1 := by
    cases ks with | nil => contradiction | cons _ _ => simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m1 m2 h1 h2
    obtain ⟨j1, hj1, rfl⟩ := (brussels11_orientable_spectrum hne hpos hA0).mp h1
    obtain ⟨j2, hj2, rfl⟩ := (brussels11_orientable_spectrum hne hpos hA0).mp h2
    omega
  · intro g hg
    refine ⟨?_, ?_⟩
    · intro m1 m2 h1 h2
      obtain ⟨j1, _, rfl⟩ := (brussels11_orientable_spectrum hne hpos hA0).mp h1
      obtain ⟨j2, _, rfl⟩ := (brussels11_orientable_spectrum hne hpos hA0).mp h2
      omega
    · refine ⟨ks.sum + ks.length - 2, ks.sum + ks.length - 2 + 2, ?_, ?_, by omega⟩
      · exact (brussels11_orientable_spectrum hne hpos hA0).mpr ⟨0, by omega, by omega⟩
      · exact (brussels11_orientable_spectrum hne hpos hA0).mpr ⟨1, by omega, by omega⟩
  · intro h hh
    refine ⟨ks.sum + ks.length - 2, ks.sum + ks.length - 2 + 1, ?_, ?_, by omega⟩
    · exact (brussels11_nonorientable_spectrum hh hne hpos hA0).mpr ⟨0, by omega, by omega⟩
    · exact (brussels11_nonorientable_spectrum hh hne hpos hA0).mpr ⟨1, by omega, by omega⟩
  · intro g hg
    refine ⟨?_, ?_, ?_⟩
    · simp [surfaceChi]
    · have h1 := (brussels11_nonorientable_spectrum (h := 2 * g) (by omega) hne hpos hA0).mpr
        ⟨1, by omega, by rfl⟩
      have heq : ks.sum + ks.length - 2 + 1 = ks.sum + ks.length - 1 := by omega
      rwa [heq] at h1
    · intro hbad
      obtain ⟨j, _, heq⟩ := (brussels11_orientable_spectrum hne hpos hA0).mp hbad
      omega

end Sprouts.SurfaceBrussels
