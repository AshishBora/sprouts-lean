/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Sprouts.SurfaceBrussels

/-!
# Chiral `(1, 0)`- and Saturation `(0, 0)`-Brussels Sprouts (Theorem 4)

Formalizes **Theorem 4** on arbitrary compact connected surfaces `S`:
1. **Chiral `(1, 0)`-Brussels Sprouts:** Exact surface-invariant move spectrum
   `Spec_{(1,0)}(k₁, …, kₙ; S) = [⌊A₀ / 2⌋, A₀ - 1] ∩ ℤ` with `s = A₀ - m` for all `k_i ≥ 2`.
2. **Saturation `(0, 0)`-Brussels Sprouts:** Universal bounds
   `⌈(A₀ - 1) / 3⌉ ≤ m ≤ ⌊A₀ / 2⌋` with `s = A₀ - 2m`, exact sharpness for all `n = 1` (`k ≥ 2`)
   and all `k_i ≡ 0 (mod 3)`, and the sharp modular obstruction `Spec_{(0,0)}(5, 5; S²) = {4, 5}`.
-/

namespace Sprouts.ChiralAndSaturation

open Sprouts.SurfaceBrussels

/-! ### Shared helper: lifting a play by appending extra faces -/

theorem brusselsStep_append_right {dL dR : Nat} {s1 s2 extra : BrusselsState}
    (h : BrusselsStep dL dR s1 s2) :
    BrusselsStep dL dR (s1 ++ extra) (s2 ++ extra) := by
  cases h with
  | merge h1 h2 h3 h4 h5 =>
    exact BrusselsStep.merge (h1.append_right extra) h2 h3 h4 (h5.append_right extra)
  | sepCut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact BrusselsStep.sepCut (h1.append_right extra) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      (h13.append_right extra)
  | nonSepTwoSided h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact BrusselsStep.nonSepTwoSided (h1.append_right extra) h2 h3 h4 h5 h6 h7 h8 h9
      (h10.append_right extra)
  | nonSepOneSided h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact BrusselsStep.nonSepOneSided (h1.append_right extra) h2 h3 h4 h5 h6 h7
      (h8.append_right extra)

theorem brusselsPlay_append_right {dL dR m : Nat} {s1 s2 extra : BrusselsState}
    (h : BrusselsPlay dL dR m s1 s2) :
    BrusselsPlay dL dR m (s1 ++ extra) (s2 ++ extra) := by
  induction h with
  | nil => exact BrusselsPlay.nil
  | cons hs _ ih => exact BrusselsPlay.cons (brusselsStep_append_right hs) ih

theorem brusselsPlay_perm_start {dL dR m : Nat} {s1 s1' s2 : BrusselsState}
    (hp : s1'.Perm s1) (h : BrusselsPlay dL dR m s1 s2) :
    ∃ s2', BrusselsPlay dL dR m s1' s2' ∧ s2'.Perm s2 := by
  cases h with
  | nil => exact ⟨s1', BrusselsPlay.nil, hp⟩
  | cons hstep hrest =>
    rename_i m' sMid
    have hstep' : BrusselsStep dL dR s1' sMid := by
      cases hstep with
      | merge h1 h2 h3 h4 h5 => exact BrusselsStep.merge (hp.trans h1) h2 h3 h4 h5
      | sepCut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        exact BrusselsStep.sepCut (hp.trans h1) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      | nonSepTwoSided h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        exact BrusselsStep.nonSepTwoSided (hp.trans h1) h2 h3 h4 h5 h6 h7 h8 h9 h10
      | nonSepOneSided h1 h2 h3 h4 h5 h6 h7 h8 =>
        exact BrusselsStep.nonSepOneSided (hp.trans h1) h2 h3 h4 h5 h6 h7 h8
    exact ⟨_, BrusselsPlay.cons hstep' hrest, List.Perm.refl _⟩

theorem brusselsPlay_face_perm {dL dR m : Nat} {ori : Bool} {g : Nat}
    {bs1 bs2 : List Nat} {s2 : BrusselsState}
    (hp : bs2.Perm bs1)
    (h : BrusselsPlay dL dR m [{ ori := ori, genus := g, boundaries := bs1 }] s2) :
    ∃ s2', BrusselsPlay dL dR m [{ ori := ori, genus := g, boundaries := bs2 }] s2' ∧
      (isTerminal s2 → isTerminal s2') := by
  cases h with
  | nil =>
    refine ⟨[{ ori := ori, genus := g, boundaries := bs2 }], BrusselsPlay.nil, ?_⟩
    intro ht f hf
    simp only [List.mem_singleton] at hf
    subst hf
    have h1 := ht _ (List.Mem.head _)
    simp only [faceArms] at h1 ⊢
    rw [perm_sum_nat hp]
    exact h1
  | cons hstep hrest =>
    rename_i m' sMid
    have hstep' : BrusselsStep dL dR [{ ori := ori, genus := g, boundaries := bs2 }] sMid := by
      cases hstep with
      | merge h1 h2 h3 h4 h5 =>
        rename_i sRest f _ _ _
        have hf : f = { ori := ori, genus := g, boundaries := bs1 } := by
          have := h1.mem_iff.mpr (List.Mem.head _)
          simp only [List.mem_singleton] at this
          exact this
        have hsRest : sRest = [] := by
          have hlen := h1.length_eq
          simp only [List.length_cons, List.length_nil] at hlen
          cases sRest with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hf; subst hsRest
        exact BrusselsStep.merge (List.Perm.refl _) (hp.trans h2) h3 h4 h5
      | sepCut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        rename_i sRest f _ _ _ _ _ _ _ _ _ _
        have hf : f = { ori := ori, genus := g, boundaries := bs1 } := by
          have := h1.mem_iff.mpr (List.Mem.head _)
          simp only [List.mem_singleton] at this
          exact this
        have hsRest : sRest = [] := by
          have hlen := h1.length_eq
          simp only [List.length_cons, List.length_nil] at hlen
          cases sRest with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hf; subst hsRest
        exact BrusselsStep.sepCut (List.Perm.refl _) (hp.trans h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      | nonSepTwoSided h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        rename_i sRest f _ _ _ _ _ _ _
        have hf : f = { ori := ori, genus := g, boundaries := bs1 } := by
          have := h1.mem_iff.mpr (List.Mem.head _)
          simp only [List.mem_singleton] at this
          exact this
        have hsRest : sRest = [] := by
          have hlen := h1.length_eq
          simp only [List.length_cons, List.length_nil] at hlen
          cases sRest with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hf; subst hsRest
        exact BrusselsStep.nonSepTwoSided (List.Perm.refl _) (hp.trans h2) h3 h4 h5 h6 h7 h8 h9 h10
      | nonSepOneSided h1 h2 h3 h4 h5 h6 h7 h8 =>
        rename_i sRest f _ _ _
        have hf : f = { ori := ori, genus := g, boundaries := bs1 } := by
          have := h1.mem_iff.mpr (List.Mem.head _)
          simp only [List.mem_singleton] at this
          exact this
        have hsRest : sRest = [] := by
          have hlen := h1.length_eq
          simp only [List.length_cons, List.length_nil] at hlen
          cases sRest with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hf; subst hsRest
        exact BrusselsStep.nonSepOneSided (List.Perm.refl _) (hp.trans h2) h3 h4 h5 h6 h7 h8
    exact ⟨_, BrusselsPlay.cons hstep' hrest, id⟩

theorem totalArms_le_length_of_terminal {s : BrusselsState} (ht : isTerminal s) :
    totalArms s ≤ s.length := by
  induction s with
  | nil => simp [totalArms]
  | cons f fs ih =>
    have hf := ht f (List.Mem.head _)
    have ih' := ih (fun g hg => ht g (List.Mem.tail _ hg))
    simp only [totalArms, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    omega

/-! ### Part 1: Chiral `(1, 0)`-Brussels Sprouts -/

/-- Every `(1, 0)`-Brussels Sprouts move leaves at least 1 surviving free arm. -/
theorem chiral_step_totalArms_pos {s s' : BrusselsState} (h : BrusselsStep 1 0 s s') :
    totalArms s' ≥ 1 := by
  cases h with
  | merge _ _ hb1 hb2 hs' =>
    have h2 := perm_totalArms hs'
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms] at h2 ⊢
    omega
  | sepCut _ _ _ _ he _ _ _ _ _ hf1b hf2b hs' =>
    have h2 := perm_totalArms hs'
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms, hf1b, hf2b] at h2 ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  | nonSepTwoSided _ _ _ _ he _ _ _ hfb hs' =>
    have h2 := perm_totalArms hs'
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms, hfb] at h2 ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  | nonSepOneSided _ _ hge _ _ _ hfb hs' =>
    have h2 := perm_totalArms hs'
    simp only [totalArms, List.map_cons, List.sum_cons, faceArms, hfb] at h2 ⊢
    omega

private theorem chiral_play_totalArms_pos {m : Nat} {s0 s1 s2 : BrusselsState}
    (hstep : BrusselsStep 1 0 s0 s1) (hrest : BrusselsPlay 1 0 m s1 s2) :
    totalArms s2 ≥ 1 := by
  induction hrest generalizing s0 with
  | nil => exact chiral_step_totalArms_pos hstep
  | cons hs' _ ih => exact ih hs'

/-- **Theorem 4(1) Soundness (Chiral `(1, 0)` Universal Bounds):**
On any compact surface `(ori, g)`, every terminal play of `(1, 0)`-Brussels Sprouts
with `A₀ = ks.sum ≥ 1` has `s = A₀ - m` surviving arms and satisfies `⌊A₀ / 2⌋ ≤ m ≤ A₀ - 1`. -/
theorem chiral_sound {ori : Bool} {g m : Nat} {ks : List Nat} {s : BrusselsState}
    (hA0 : ks.sum ≥ 1)
    (hplay : BrusselsPlay 1 0 m (initState ori g ks) s) (hterm : isTerminal s) :
    totalArms s = ks.sum - m ∧ ks.sum / 2 ≤ m ∧ m ≤ ks.sum - 1 := by
  have harms := play_totalArms hplay
  simp only [initState, totalArms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    faceArms] at harms
  have hlen := play_length_le hplay
  simp only [initState, List.length_cons, List.length_nil] at hlen
  have htermLe := totalArms_le_length_of_terminal hterm
  have hposEnd : totalArms s ≥ 1 := by
    cases hplay with
    | nil =>
      simp only [initState, totalArms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        faceArms]
      exact hA0
    | cons hstep hrest => exact chiral_play_totalArms_pos hstep hrest
  simp only [totalArms] at htermLe hposEnd ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem list_sum_ge_length_of_pos : ∀ (l : List Nat), (∀ b ∈ l, b ≥ 1) → l.sum ≥ l.length
  | [], _ => by simp
  | x :: xs, hpos => by
    have hx := hpos x (List.Mem.head _)
    have ih := list_sum_ge_length_of_pos xs (fun y hy => hpos y (List.Mem.tail _ hy))
    simp; omega

/-- Merge all boundary components in `(1, 0)`-Brussels Sprouts:
reduces `bs` (all `≥ 1`, nonempty) to `[bs.sum - bs.length + 1]` in `bs.length - 1` moves. -/
private theorem chiral_merge_all (ori : Bool) (g : Nat) :
    ∀ (bs : List Nat), bs ≠ [] → (∀ b ∈ bs, b ≥ 1) →
    BrusselsPlay 1 0 (bs.length - 1)
      [{ ori := ori, genus := g, boundaries := bs }]
      [{ ori := ori, genus := g, boundaries := [bs.sum - bs.length + 1] }]
  | [], hne, _ => absurd rfl hne
  | [b], _, hpos => by
    have hb : b ≥ 1 := hpos b (List.Mem.head _)
    have heq : [b].sum - [b].length + 1 = b := by simp; omega
    rw [heq]
    simpa using BrusselsPlay.nil
  | b1 :: b2 :: rest, _, hpos => by
    have hb1 : b1 ≥ 1 := hpos b1 (List.Mem.head _)
    have hb2 : b2 ≥ 1 := hpos b2 (List.Mem.tail _ (List.Mem.head _))
    have hstep : BrusselsStep 1 0
        [{ ori := ori, genus := g, boundaries := b1 :: b2 :: rest }]
        [{ ori := ori, genus := g, boundaries := (b1 + b2 - 1) :: rest }] := by
      have heq : b1 + b2 - 2 + 1 + 0 = b1 + b2 - 1 := by omega
      rw [← heq]
      exact BrusselsStep.merge (List.Perm.refl _) (List.Perm.refl _) hb1 hb2 (List.Perm.refl _)
    have hpos' : ∀ b ∈ (b1 + b2 - 1) :: rest, b ≥ 1 := by
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · exact hpos b (List.Mem.tail _ (List.Mem.tail _ hb))
    have ih := chiral_merge_all ori g ((b1 + b2 - 1) :: rest) (by simp) hpos'
    have hplay := BrusselsPlay.cons hstep ih
    have hlen : ((b1 + b2 - 1) :: rest).length - 1 + 1 = (b1 :: b2 :: rest).length - 1 := by simp
    have hrest : rest.sum ≥ rest.length :=
      list_sum_ge_length_of_pos rest (fun y hy => hpos y (List.Mem.tail _ (List.Mem.tail _ hy)))
    have hsum : ((b1 + b2 - 1) :: rest).sum - ((b1 + b2 - 1) :: rest).length + 1 =
        (b1 :: b2 :: rest).sum - (b1 :: b2 :: rest).length + 1 := by
      simp; omega
    rwa [hlen, hsum] at hplay

/-- Peel a single-boundary face `[a]` (`a ≥ 1`) in `(1, 0)`-Brussels Sprouts down to terminal
in `a - 1` moves by cutting off `[0]`-disks. -/
private theorem chiral_peel_max (ori : Bool) (g : Nat) (hwf : ori = false → g ≥ 1) :
    ∀ a : Nat, a ≥ 1 →
    ∃ s, BrusselsPlay 1 0 (a - 1) [{ ori := ori, genus := g, boundaries := [a] }] s ∧ isTerminal s
  | 0, ha => absurd ha (by omega)
  | 1, _ => by
    refine ⟨[{ ori := ori, genus := g, boundaries := [1] }], BrusselsPlay.nil, ?_⟩
    intro f hf; simp only [List.mem_singleton] at hf; subst hf; simp [faceArms]
  | a + 2, _ => by
    let fRem : SurfaceFace := { ori := ori, genus := g, boundaries := [a + 1] }
    let fZero : SurfaceFace := { ori := true, genus := 0, boundaries := [0] }
    have hstep : BrusselsStep 1 0
        [{ ori := ori, genus := g, boundaries := [a + 2] }]
        [fRem, fZero] :=
      BrusselsStep.sepCut
        (f := { ori := ori, genus := g, boundaries := [a + 2] })
        (f1 := fRem) (f2 := fZero)
        (b := a + 2) (a1 := a) (a2 := 0) (e1 := 1) (e2 := 0)
        (bRest := []) (r1 := []) (r2 := [])
        (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
        (List.Perm.refl _) hwf (by intro h; simp [fZero] at h)
        (fun hori => ⟨hori, rfl⟩) (by simp [fRem, fZero, eulerGenus])
        rfl rfl (List.Perm.refl _)
    obtain ⟨sRest, hplayRest, htermRest⟩ := chiral_peel_max ori g hwf (a + 1) (by omega)
    refine ⟨sRest ++ [fZero], BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest), ?_⟩
    intro f hf
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · exact htermRest f hf
    · simp only [List.mem_singleton] at hf; subst hf; simp [fZero, faceArms]

/-- Maximum-length finish in `(1, 0)`-Brussels Sprouts: `bs.sum - 1` moves from any `bs` with all `b ≥ 1`. -/
private theorem chiral_max_finish (ori : Bool) (g : Nat) (hwf : ori = false → g ≥ 1)
    {bs : List Nat} (hne : bs ≠ []) (hpos : ∀ b ∈ bs, b ≥ 1) :
    ∃ s, BrusselsPlay 1 0 (bs.sum - 1) [{ ori := ori, genus := g, boundaries := bs }] s ∧
      isTerminal s := by
  have hmerge := chiral_merge_all ori g bs hne hpos
  have hsumGe : bs.sum ≥ bs.length := list_sum_ge_length_of_pos bs hpos
  have hlenGe : bs.length ≥ 1 := by cases bs with | nil => contradiction | cons _ _ => simp
  obtain ⟨sEnd, hpeel, hterm⟩ := chiral_peel_max ori g hwf (bs.sum - bs.length + 1) (by omega)
  have hfull := hmerge.trans hpeel
  have hm : bs.length - 1 + (bs.sum - bs.length + 1 - 1) = bs.sum - 1 := by omega
  rw [hm] at hfull
  exact ⟨sEnd, hfull, hterm⟩

/-- Helper: extract an element `x ∈ l` via `List.Perm`. -/
private theorem exists_perm_cons_of_mem {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ rest, l.Perm (x :: rest) := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨ys, List.Perm.refl _⟩
    · obtain ⟨rest, hperm⟩ := ih h
      exact ⟨y :: rest, (hperm.cons y).trans (List.Perm.swap x y rest)⟩

/-- Helper: count of `1` in a list is invariant under `List.Perm`. -/
private theorem perm_count {l1 l2 : List Nat} (hp : l1.Perm l2) (x : Nat) :
    l1.count x = l2.count x := by
  induction hp with
  | nil => rfl
  | cons y _ ih => simp [List.count_cons, ih]
  | swap y z l => simp [List.count_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Strong inductive completeness for Chiral `(1, 0)`-Brussels Sprouts on any compact surface `(ori, g)`. -/
private theorem chiral_complete_aux (ori : Bool) (g : Nat) (hwf : ori = false → g ≥ 1) :
    ∀ (N : Nat) (bs : List Nat) (m : Nat),
      bs.sum ≤ N →
      bs ≠ [] →
      (∀ b ∈ bs, b ≥ 1) →
      bs.count 1 ≤ 1 →
      bs.sum / 2 ≤ m →
      m ≤ bs.sum - 1 →
      ∃ s, BrusselsPlay 1 0 m [{ ori := ori, genus := g, boundaries := bs }] s ∧ isTerminal s := by
  intro N
  induction N with
  | zero =>
    intro bs m hsum hne hpos _ _ _
    cases bs with
    | nil => contradiction
    | cons b rest =>
      have hb := hpos b (List.Mem.head _)
      simp at hsum; omega
  | succ N ih =>
    intro bs m hsum hne hpos hcnt hmLo hmHi
    -- If m = bs.sum - 1, finish directly via chiral_max_finish
    by_cases hmax : m = bs.sum - 1
    · subst hmax
      exact chiral_max_finish ori g hwf hne hpos
    have hmLt : m < bs.sum - 1 := by omega
    have hA2 : bs.sum ≥ 2 := by omega
    -- Case A: some b ∈ bs has b ≥ 4
    by_cases h4 : ∃ b ∈ bs, b ≥ 4
    · obtain ⟨b, hbMem, hb4⟩ := h4
      obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem hbMem
      let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := (b - 2) :: rest }
      let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
      have hstep : BrusselsStep 1 0 [{ ori := ori, genus := g, boundaries := b :: rest }] [f1, f2] :=
        BrusselsStep.sepCut
          (f := { ori := ori, genus := g, boundaries := b :: rest })
          (f1 := f1) (f2 := f2)
          (b := b) (a1 := b - 3) (a2 := 1) (e1 := 1) (e2 := 0)
          (bRest := rest) (r1 := rest) (r2 := [])
          (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
          (by simp) hwf (by intro h; simp [f2] at h)
          (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
          (by simp [f1]; omega) rfl (List.Perm.refl _)
      have hsumPerm := perm_sum_nat hperm
      have hcntPerm := perm_count hperm 1
      have hpos' : ∀ x ∈ (b - 2) :: rest, x ≥ 1 := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hpos x (hperm.mem_iff.mpr (List.Mem.tail _ hx))
      have hcnt' : ((b - 2) :: rest).count 1 ≤ 1 := by
        simp only [List.count_cons] at hcntPerm ⊢
        have hbne : (b == 1) = false := by
          cases h : (b == 1)
          · rfl
          · exfalso; have := beq_iff_eq.mp h; omega
        have hb2ne : ((b - 2) == 1) = false := by
          cases h : ((b - 2) == 1)
          · rfl
          · exfalso; have := beq_iff_eq.mp h; omega
        simp [hbne, hb2ne] at hcntPerm ⊢; omega
      obtain ⟨sRest, hplayRest, htermRest⟩ := ih ((b - 2) :: rest) (m - 1)
        (by simp at hsumPerm ⊢; omega) (by simp) hpos' hcnt'
        (by simp at hsumPerm ⊢; omega) (by simp at hsumPerm ⊢; omega)
      have hplay1 : BrusselsPlay 1 0 m [{ ori := ori, genus := g, boundaries := b :: rest }]
          (sRest ++ [f2]) := by
        have hm1 : m - 1 + 1 = m := by omega
        rw [← hm1]
        exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
      have hterm1 : isTerminal (sRest ++ [f2]) := by
        intro f hf; rw [List.mem_append] at hf
        rcases hf with hf | hf
        · exact htermRest f hf
        · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]
      obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
      exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
    -- Case B: some b ∈ bs has b = 3
    by_cases h3 : 3 ∈ bs
    · obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem h3
      have hsumPerm := perm_sum_nat hperm
      have hcntPerm := perm_count hperm 1
      -- Subcase B1: 1 ∈ rest
      by_cases h1 : 1 ∈ rest
      · obtain ⟨rest', hpermR⟩ := exists_perm_cons_of_mem h1
        let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := 2 :: rest' }
        let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [0, 1] }
        have hstep : BrusselsStep 1 0 [{ ori := ori, genus := g, boundaries := 3 :: rest }] [f1, f2] :=
          BrusselsStep.sepCut
            (f := { ori := ori, genus := g, boundaries := 3 :: rest })
            (f1 := f1) (f2 := f2)
            (b := 3) (a1 := 1) (a2 := 0) (e1 := 1) (e2 := 0)
            (bRest := rest) (r1 := rest') (r2 := [1])
            (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
            (hpermR.trans (List.perm_append_comm_assoc [1] rest' [] |> fun _ => by
              simpa using List.perm_append_comm (l₁ := [1]) (l₂ := rest')))
            hwf (by intro h; simp [f2] at h)
            (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
            rfl rfl (List.Perm.refl _)
        have hsumR := perm_sum_nat hpermR
        have hcntR := perm_count hpermR 1
        have hpos' : ∀ x ∈ (2 :: rest'), x ≥ 1 := by
          intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hpos x (hperm.mem_iff.mpr (List.Mem.tail _ (hpermR.mem_iff.mpr (List.Mem.tail _ hx))))
        have hcnt' : (2 :: rest').count 1 ≤ 1 := by
          simp only [List.count_cons, beq_iff_eq] at hcntPerm hcntR ⊢
          simp at hcntPerm hcntR ⊢; omega
        obtain ⟨sRest, hplayRest, htermRest⟩ := ih (2 :: rest') (m - 1)
          (by simp at hsumPerm hsumR ⊢; omega) (by simp) hpos' hcnt'
          (by simp at hsumPerm hsumR ⊢; omega) (by simp at hsumPerm hsumR ⊢; omega)
        have hplay1 : BrusselsPlay 1 0 m [{ ori := ori, genus := g, boundaries := 3 :: rest }]
            (sRest ++ [f2]) := by
          have hm1 : m - 1 + 1 = m := by omega
          rw [← hm1]
          exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
        have hterm1 : isTerminal (sRest ++ [f2]) := by
          intro f hf; rw [List.mem_append] at hf
          rcases hf with hf | hf
          · exact htermRest f hf
          · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]
        obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
        exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
      -- Subcase B2: 1 ∉ rest
      · cases rest with
        | nil =>
          -- bs = [3], m = 1
          have hm1 : m = 1 := by simp at hsumPerm; omega
          subst hm1
          let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := [1] }
          let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
          have hstep : BrusselsStep 1 0 [{ ori := ori, genus := g, boundaries := [3] }] [f1, f2] :=
            BrusselsStep.sepCut
              (f := { ori := ori, genus := g, boundaries := [3] })
              (f1 := f1) (f2 := f2)
              (b := 3) (a1 := 0) (a2 := 1) (e1 := 1) (e2 := 0)
              (bRest := []) (r1 := []) (r2 := [])
              (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
              (List.Perm.refl _) hwf (by intro h; simp [f2] at h)
              (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
              rfl rfl (List.Perm.refl _)
          have hterm1 : isTerminal [f1, f2] := by
            intro f hf; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
            rcases hf with rfl | rfl <;> simp [f1, f2, faceArms]
          obtain ⟨sEnd, hplayEnd, htermEnd⟩ :=
            brusselsPlay_face_perm hperm (BrusselsPlay.cons hstep BrusselsPlay.nil)
          exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
        | cons r0 rest' =>
          let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := 1 :: r0 :: rest' }
          let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
          have hstep : BrusselsStep 1 0
              [{ ori := ori, genus := g, boundaries := 3 :: r0 :: rest' }] [f1, f2] :=
            BrusselsStep.sepCut
              (f := { ori := ori, genus := g, boundaries := 3 :: r0 :: rest' })
              (f1 := f1) (f2 := f2)
              (b := 3) (a1 := 0) (a2 := 1) (e1 := 1) (e2 := 0)
              (bRest := r0 :: rest') (r1 := r0 :: rest') (r2 := [])
              (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
              (by simp) hwf (by intro h; simp [f2] at h)
              (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
              rfl rfl (List.Perm.refl _)
          have hpos' : ∀ x ∈ (1 :: r0 :: rest'), x ≥ 1 := by
            intro x hx
            cases hx with
            | head => omega
            | tail _ hx => exact hpos x (hperm.mem_iff.mpr (List.Mem.tail _ hx))
          have hcnt0 : (r0 :: rest').count 1 = 0 := List.count_eq_zero.mpr h1
          have hcnt' : (1 :: r0 :: rest').count 1 ≤ 1 := by simp [hcnt0]
          obtain ⟨sRest, hplayRest, htermRest⟩ := ih (1 :: r0 :: rest') (m - 1)
            (by simp at hsumPerm ⊢; omega) (by simp) hpos' hcnt'
            (by simp at hsumPerm ⊢; omega) (by simp at hsumPerm ⊢; omega)
          have hplay1 : BrusselsPlay 1 0 m
              [{ ori := ori, genus := g, boundaries := 3 :: r0 :: rest' }] (sRest ++ [f2]) := by
            have hm1 : m - 1 + 1 = m := by omega
            rw [← hm1]
            exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
          have hterm1 : isTerminal (sRest ++ [f2]) := by
            intro f hf; rw [List.mem_append] at hf
            rcases hf with hf | hf
            · exact htermRest f hf
            · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]
          obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
          exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
    -- Case C: all elements of bs are in {1, 2}, and at least one is 2 (since bs.sum ≥ 2 and count 1 ≤ 1)
    · have h2Mem : 2 ∈ bs := by
        exact Classical.byContradiction fun hno2 => by
          have hall1 : ∀ b ∈ bs, b = 1 := by
            intro b hb
            have hb1 := hpos b hb
            have hb3 : b ≠ 3 := fun heq => h3 (heq ▸ hb)
            have hb4 : ¬ (b ≥ 4) := fun hge => h4 ⟨b, hb, hge⟩
            have hb2 : b ≠ 2 := fun heq => hno2 (heq ▸ hb)
            omega
          have hsumEq : bs.sum = bs.count 1 := by
            clear hA2 hmLo hmHi hmLt hmax hcnt h4 h3 hno2 hpos hne hsum
            induction bs with
            | nil => simp
            | cons x xs ihx =>
              have hx := hall1 x (List.Mem.head _)
              subst hx
              have ihx' := ihx (fun y hy => hall1 y (List.Mem.tail _ hy))
              simp [ihx']; omega
          omega
      obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem h2Mem
      have hsumPerm := perm_sum_nat hperm
      have hcntPerm := perm_count hperm 1
      -- Subcase C1: 1 ∈ rest
      by_cases h1 : 1 ∈ rest
      · obtain ⟨rest', hpermR⟩ := exists_perm_cons_of_mem h1
        have hsumR := perm_sum_nat hpermR
        have hcntR := perm_count hpermR 1
        cases rest' with
        | nil =>
          -- bs ~ [2, 1], sum = 3, m = 1
          have hm1 : m = 1 := by simp at hsumPerm hsumR; omega
          subst hm1
          let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := [1] }
          let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [0, 1] }
          have hstep : BrusselsStep 1 0 [{ ori := ori, genus := g, boundaries := 2 :: rest }] [f1, f2] :=
            BrusselsStep.sepCut
              (f := { ori := ori, genus := g, boundaries := 2 :: rest })
              (f1 := f1) (f2 := f2)
              (b := 2) (a1 := 0) (a2 := 0) (e1 := 1) (e2 := 0)
              (bRest := rest) (r1 := []) (r2 := [1])
              (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
              (by simpa using hpermR) hwf (by intro h; simp [f2] at h)
              (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
              rfl rfl (List.Perm.refl _)
          have hterm1 : isTerminal [f1, f2] := by
            intro f hf; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
            rcases hf with rfl | rfl <;> simp [f1, f2, faceArms]
          obtain ⟨sEnd, hplayEnd, htermEnd⟩ :=
            brusselsPlay_face_perm hperm (BrusselsPlay.cons hstep BrusselsPlay.nil)
          exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
        | cons r0 rest'' =>
          let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := 1 :: r0 :: rest'' }
          let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [0, 1] }
          have hstep : BrusselsStep 1 0
              [{ ori := ori, genus := g, boundaries := 2 :: rest }] [f1, f2] :=
            BrusselsStep.sepCut
              (f := { ori := ori, genus := g, boundaries := 2 :: rest })
              (f1 := f1) (f2 := f2)
              (b := 2) (a1 := 0) (a2 := 0) (e1 := 1) (e2 := 0)
              (bRest := rest) (r1 := r0 :: rest'') (r2 := [1])
              (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
              (hpermR.trans (by simpa using List.perm_append_comm (l₁ := [1]) (l₂ := r0 :: rest'')))
              hwf (by intro h; simp [f2] at h)
              (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
              rfl rfl (List.Perm.refl _)
          have hpos' : ∀ x ∈ (1 :: r0 :: rest''), x ≥ 1 := by
            intro x hx
            cases hx with
            | head => omega
            | tail _ hx =>
              exact hpos x (hperm.mem_iff.mpr (List.Mem.tail _ (hpermR.mem_iff.mpr (List.Mem.tail _ hx))))
          have hcnt' : (1 :: r0 :: rest'').count 1 ≤ 1 := by
            simp only [List.count_cons] at hcntPerm hcntR ⊢; omega
          obtain ⟨sRest, hplayRest, htermRest⟩ := ih (1 :: r0 :: rest'') (m - 1)
            (by simp at hsumPerm hsumR ⊢; omega) (by simp) hpos' hcnt'
            (by simp at hsumPerm hsumR ⊢; omega) (by simp at hsumPerm hsumR ⊢; omega)
          have hplay1 : BrusselsPlay 1 0 m
              [{ ori := ori, genus := g, boundaries := 2 :: rest }] (sRest ++ [f2]) := by
            have hm1 : m - 1 + 1 = m := by omega
            rw [← hm1]
            exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
          have hterm1 : isTerminal (sRest ++ [f2]) := by
            intro f hf; rw [List.mem_append] at hf
            rcases hf with hf | hf
            · exact htermRest f hf
            · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]
          obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
          exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
      -- Subcase C2: 1 ∉ rest, so every element of rest is 2!
      · have hall2 : ∀ x ∈ rest, x = 2 := by
          intro x hx
          have hxMem : x ∈ bs := hperm.mem_iff.mpr (List.Mem.tail _ hx)
          have hx1 := hpos x hxMem
          have hxne1 : x ≠ 1 := fun heq => h1 (heq ▸ hx)
          have hxne3 : x ≠ 3 := fun heq => h3 (heq ▸ hxMem)
          have hxlt4 : ¬ (x ≥ 4) := fun hge => h4 ⟨x, hxMem, hge⟩
          omega
        cases rest with
        | nil =>
          -- bs = [2], sum = 2, contradicts m < bs.sum - 1 = 1 with m ≥ 1
          simp at hsumPerm; omega
        | cons r0 rest' =>
          have hr0 : r0 = 2 := hall2 r0 (List.Mem.head _)
          subst hr0
          -- Split off f2 = [0, 2] and finish f2 in 1 more move into [1] and [0, 0]
          let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := 1 :: rest' }
          let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [0, 2] }
          let f2a : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
          let f2b : SurfaceFace := { ori := true, genus := 0, boundaries := [0, 0] }
          have hstep1 : BrusselsStep 1 0
              [{ ori := ori, genus := g, boundaries := 2 :: 2 :: rest' }] [f1, f2] :=
            BrusselsStep.sepCut
              (f := { ori := ori, genus := g, boundaries := 2 :: 2 :: rest' })
              (f1 := f1) (f2 := f2)
              (b := 2) (a1 := 0) (a2 := 0) (e1 := 1) (e2 := 0)
              (bRest := 2 :: rest') (r1 := rest') (r2 := [2])
              (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
              (by simpa using List.perm_append_comm (l₁ := [2]) (l₂ := rest'))
              hwf (by intro h; simp [f2] at h)
              (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
              rfl rfl (List.Perm.refl _)
          have hstep2 : BrusselsStep 1 0 [f1, f2] [f1, f2a, f2b] :=
            BrusselsStep.sepCut
              (f := f2) (f1 := f2a) (f2 := f2b) (sRest := [f1])
              (b := 2) (a1 := 0) (a2 := 0) (e1 := 1) (e2 := 0)
              (bRest := [0]) (r1 := []) (r2 := [0])
              (List.Perm.swap f2 f1 []) (List.Perm.swap 2 0 []) (by omega) (by omega)
              (Or.inl ⟨rfl, rfl⟩) (List.Perm.refl _)
              (by intro h; simp [f2a] at h) (by intro h; simp [f2b] at h)
              (fun _ => ⟨rfl, rfl⟩) (by simp [f2, f2a, f2b, eulerGenus])
              rfl rfl
              ((List.Perm.swap f2a f1 [f2b]).trans
                (List.Perm.cons f2a (List.Perm.swap f2b f1 [])))
          have hsumEvenAux : ∀ L : List Nat, (∀ x ∈ L, x = 2) → L.sum = 2 * L.length := by
            intro L hL
            induction L with
            | nil => simp
            | cons x xs ihx =>
              have hx := hL x (List.Mem.head _)
              subst hx
              have ihx' := ihx (fun y hy => hL y (List.Mem.tail _ hy))
              simp; omega
          have hsumEven : rest'.sum = 2 * rest'.length :=
            hsumEvenAux rest' (fun y hy => hall2 y (List.Mem.tail _ hy))
          cases rest' with
          | nil =>
            -- bs ~ [2, 2], sum = 4, m = 2
            have hm2 : m = 2 := by simp at hsumPerm; omega
            subst hm2
            have hterm1 : isTerminal [f1, f2a, f2b] := by
              intro f hf; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> simp [f1, f2a, f2b, faceArms]
            obtain ⟨sEnd, hplayEnd, htermEnd⟩ :=
              brusselsPlay_face_perm hperm
                (BrusselsPlay.cons hstep1 (BrusselsPlay.cons hstep2 BrusselsPlay.nil))
            exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
          | cons r1 rest'' =>
            have hpos' : ∀ x ∈ (1 :: r1 :: rest''), x ≥ 1 := by
              intro x hx
              cases hx with
              | head => omega
              | tail _ hx => exact hpos x (hperm.mem_iff.mpr (List.Mem.tail _ (List.Mem.tail _ hx)))
            have hcnt0 : (r1 :: rest'').count 1 = 0 :=
              List.count_eq_zero.mpr (fun hmem => h1 (List.Mem.tail _ hmem))
            have hcnt' : (1 :: r1 :: rest'').count 1 ≤ 1 := by simp [hcnt0]
            have hsumRest : (r1 :: rest'').sum = 2 * (r1 :: rest'').length := hsumEven
            obtain ⟨sRest, hplayRest, htermRest⟩ := ih (1 :: r1 :: rest'') (m - 2)
              (by simp at hsumPerm ⊢; omega) (by simp) hpos' hcnt'
              (by simp at hsumPerm hsumRest ⊢; omega)
              (by simp at hsumPerm hsumRest ⊢; omega)
            have hplay1 : BrusselsPlay 1 0 m
                [{ ori := ori, genus := g, boundaries := 2 :: 2 :: r1 :: rest'' }]
                (sRest ++ [f2a, f2b]) := by
              have hm2 : m - 2 + 1 + 1 = m := by simp at hsumPerm hsumRest; omega
              rw [← hm2]
              exact BrusselsPlay.cons hstep1
                (BrusselsPlay.cons hstep2 (brusselsPlay_append_right hplayRest))
            have hterm1 : isTerminal (sRest ++ [f2a, f2b]) := by
              intro f hf; rw [List.mem_append] at hf
              rcases hf with hf | hf
              · exact htermRest f hf
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
                rcases hf with rfl | rfl <;> simp [f2a, f2b, faceArms]
            obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
            exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩

/-- **Theorem 4(1) (Exact Surface-Invariant Spectrum for Chiral `(1, 0)`-Brussels Sprouts):**
On every compact surface `(ori, g)` (well-formed: `ori = false → g ≥ 1`), for all `k_i ≥ 2`
(`ks ≠ []`),
`Spec_{(1,0)}(k₁, …, kₙ; S) = [⌊A₀ / 2⌋, A₀ - 1] ∩ ℤ`. -/
theorem chiral_brussels_spectrum {ori : Bool} {g m : Nat} {ks : List Nat}
    (hwf : ori = false → g ≥ 1) (hne : ks ≠ []) (hge2 : ∀ k ∈ ks, k ≥ 2) :
    inBrusselsSpec 1 0 ori g ks m ↔ ks.sum / 2 ≤ m ∧ m ≤ ks.sum - 1 := by
  have hA0 : ks.sum ≥ 2 := by
    cases ks with
    | nil => contradiction
    | cons k rest =>
      have hk := hge2 k (List.Mem.head _)
      simp; omega
  constructor
  · rintro ⟨s, hplay, hterm⟩
    have ⟨_, hlo, hhi⟩ := chiral_sound (by omega) hplay hterm
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hpos : ∀ k ∈ ks, k ≥ 1 := fun k hk => by have := hge2 k hk; omega
    have hcnt : ks.count 1 ≤ 1 := by
      have h0 : ks.count 1 = 0 := List.count_eq_zero.mpr (fun hmem => by have := hge2 1 hmem; omega)
      omega
    exact chiral_complete_aux ori g hwf ks.sum ks m (Nat.le_refl _) hne hpos hcnt hlo hhi

/-! ### Part 2: Saturation `(0, 0)`-Brussels Sprouts -/

/-- **Theorem 4(2a) Soundness (Saturation `(0, 0)` Universal Bounds):**
On any compact surface `(ori, g)`, every terminal play of `(0, 0)`-Brussels Sprouts
has `s = A₀ - 2m` surviving arms and satisfies `3m + 1 ≥ A₀` (i.e. `m ≥ ⌈(A₀ - 1)/3⌉`)
and `2m ≤ A₀` (i.e. `m ≤ ⌊A₀ / 2⌋`). -/
theorem saturation_sound {ori : Bool} {g m : Nat} {ks : List Nat} {s : BrusselsState}
    (hplay : BrusselsPlay 0 0 m (initState ori g ks) s) (hterm : isTerminal s) :
    totalArms s = ks.sum - 2 * m ∧ 3 * m + 1 ≥ ks.sum ∧ 2 * m ≤ ks.sum := by
  have harms := play_totalArms hplay
  simp only [initState, totalArms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    faceArms] at harms
  have hlen := play_length_le hplay
  simp only [initState, List.length_cons, List.length_nil] at hlen
  have htermLe := totalArms_le_length_of_terminal hterm
  simp only [totalArms] at htermLe ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Maximum-length finish in `(0, 0)`-Brussels Sprouts:
from any well-formed face `{ ori, genus, boundaries := bs }`, finish in `bs.sum / 2` moves. -/
private theorem sat_max_finish (ori : Bool) (g : Nat) (hwf : ori = false → g ≥ 1) :
    ∀ (N : Nat) (bs : List Nat), bs.sum ≤ N →
    ∃ s, BrusselsPlay 0 0 (bs.sum / 2) [{ ori := ori, genus := g, boundaries := bs }] s ∧
      isTerminal s := by
  intro N
  induction N with
  | zero =>
    intro bs hsum
    have h0 : bs.sum = 0 := by omega
    refine ⟨[{ ori := ori, genus := g, boundaries := bs }], by simp [h0]; exact BrusselsPlay.nil, ?_⟩
    intro f hf; simp only [List.mem_singleton] at hf; subst hf; simp [faceArms, h0]
  | succ N ih =>
    intro bs hsum
    by_cases hterm0 : bs.sum ≤ 1
    · have h0 : bs.sum / 2 = 0 := by omega
      rw [h0]
      refine ⟨[{ ori := ori, genus := g, boundaries := bs }], BrusselsPlay.nil, ?_⟩
      intro f hf; simp only [List.mem_singleton] at hf; subst hf; exact hterm0
    -- bs.sum ≥ 2: either some b ≥ 2 (sepCut off [0]-disk), or two elements ≥ 1 (merge them)
    by_cases h2 : ∃ b ∈ bs, b ≥ 2
    · obtain ⟨b, hbMem, hb2⟩ := h2
      obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem hbMem
      have hsumPerm := perm_sum_nat hperm
      let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := (b - 2) :: rest }
      let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [0] }
      have hstep : BrusselsStep 0 0 [{ ori := ori, genus := g, boundaries := b :: rest }] [f1, f2] :=
        BrusselsStep.sepCut
          (f := { ori := ori, genus := g, boundaries := b :: rest })
          (f1 := f1) (f2 := f2)
          (b := b) (a1 := b - 2) (a2 := 0) (e1 := 0) (e2 := 0)
          (bRest := rest) (r1 := rest) (r2 := [])
          (List.Perm.refl _) (List.Perm.refl _) hb2 (by omega) (Or.inl ⟨rfl, rfl⟩)
          (by simp) hwf (by intro h; simp [f2] at h)
          (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
          rfl rfl (List.Perm.refl _)
      obtain ⟨sRest, hplayRest, htermRest⟩ := ih ((b - 2) :: rest) (by simp at hsumPerm ⊢; omega)
      have hplay1 : BrusselsPlay 0 0 (bs.sum / 2)
          [{ ori := ori, genus := g, boundaries := b :: rest }] (sRest ++ [f2]) := by
        have hm : ((b - 2) :: rest).sum / 2 + 1 = bs.sum / 2 := by simp at hsumPerm ⊢; omega
        rw [← hm]
        exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
      have hterm1 : isTerminal (sRest ++ [f2]) := by
        intro f hf; rw [List.mem_append] at hf
        rcases hf with hf | hf
        · exact htermRest f hf
        · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]
      obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
      exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩
    · -- All elements are ≤ 1, and sum ≥ 2, so there are at least two 1s
      have h1Mem : 1 ∈ bs :=
        Classical.byContradiction fun hno1 => by
          have h0 : bs.sum = 0 := by
            clear hterm0 hsum
            induction bs with
            | nil => rfl
            | cons x xs ihx =>
              have hx0 : x = 0 := by
                have hlt : ¬ (x ≥ 2) := fun h => h2 ⟨x, List.Mem.head _, h⟩
                have hne1 : x ≠ 1 := fun h => hno1 (h ▸ List.Mem.head _)
                omega
              subst hx0
              simp [ihx (fun ⟨b, hb, hge⟩ => h2 ⟨b, List.Mem.tail _ hb, hge⟩)
                (fun h => hno1 (List.Mem.tail _ h))]
          omega
      obtain ⟨rest, hperm1⟩ := exists_perm_cons_of_mem h1Mem
      have hsum1 := perm_sum_nat hperm1
      have h1Mem2 : 1 ∈ rest :=
        Classical.byContradiction fun hno1 => by
          have h0 : rest.sum = 0 := by
            clear hterm0 hsum hsum1
            have hrestLe : ∀ x ∈ rest, x = 0 := by
              intro x hx
              have hxMem : x ∈ bs := hperm1.mem_iff.mpr (List.Mem.tail _ hx)
              have hlt : ¬ (x ≥ 2) := fun h => h2 ⟨x, hxMem, h⟩
              have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
              omega
            clear hperm1 h2 hno1 h1Mem
            induction rest with
            | nil => rfl
            | cons x xs ihx =>
              have hx0 := hrestLe x (List.Mem.head _)
              subst hx0
              simp [ihx (fun y hy => hrestLe y (List.Mem.tail _ hy))]
          simp at hsum1; omega
      obtain ⟨rest', hperm2⟩ := exists_perm_cons_of_mem h1Mem2
      have hperm : bs.Perm (1 :: 1 :: rest') := hperm1.trans (hperm2.cons 1)
      have hsumPerm := perm_sum_nat hperm
      have hstep : BrusselsStep 0 0
          [{ ori := ori, genus := g, boundaries := 1 :: 1 :: rest' }]
          [{ ori := ori, genus := g, boundaries := 0 :: rest' }] :=
        BrusselsStep.merge (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega)
          (List.Perm.refl _)
      obtain ⟨sRest, hplayRest, htermRest⟩ := ih (0 :: rest') (by simp at hsumPerm ⊢; omega)
      have hplay1 : BrusselsPlay 0 0 (bs.sum / 2)
          [{ ori := ori, genus := g, boundaries := 1 :: 1 :: rest' }] sRest := by
        have hm : (0 :: rest').sum / 2 + 1 = bs.sum / 2 := by simp at hsumPerm ⊢; omega
        rw [← hm]
        exact BrusselsPlay.cons hstep hplayRest
      obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
      exact ⟨sEnd, hplayEnd, htermEnd htermRest⟩

/-- **Theorem 4(2b) (Exact Spectrum for Single-Star Saturation `(0, 0)`-Brussels Sprouts):**
On every compact surface `(ori, g)`, for every `k ≥ 2`,
`Spec_{(0,0)}(k; S) = { m : 3m + 1 ≥ k ∧ 2m ≤ k }`. -/
theorem saturation_single_star_spectrum {ori : Bool} {g k m : Nat}
    (hwf : ori = false → g ≥ 1) (hk : k ≥ 2) :
    inBrusselsSpec 0 0 ori g [k] m ↔ 3 * m + 1 ≥ k ∧ 2 * m ≤ k := by
  constructor
  · rintro ⟨s, hplay, hterm⟩
    have ⟨_, hlo, hhi⟩ := saturation_sound hplay hterm
    simp at hlo hhi
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    -- Strong induction on k
    suffices ∀ N k m, k ≤ N → k ≥ 2 → 3 * m + 1 ≥ k → 2 * m ≤ k →
        inBrusselsSpec 0 0 ori g [k] m from this k k m (Nat.le_refl _) hk hlo hhi
    intro N
    induction N with
    | zero => intro k _ hkN hk2 _ _; omega
    | succ N ih =>
      intro k m hkN hk2 hlo hhi
      by_cases hmax : m = k / 2
      · subst hmax
        simpa [inBrusselsSpec, initState] using sat_max_finish ori g hwf k [k] (by simp)
      by_cases hk4 : k = 4
      · subst hk4
        have hm1 : m = 1 := by omega
        subst hm1
        let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := [1] }
        let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
        have hstep : BrusselsStep 0 0 (initState ori g [4]) [f1, f2] :=
          BrusselsStep.sepCut
            (f := { ori := ori, genus := g, boundaries := [4] })
            (f1 := f1) (f2 := f2)
            (b := 4) (a1 := 1) (a2 := 1) (e1 := 0) (e2 := 0)
            (bRest := []) (r1 := []) (r2 := [])
            (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
            (List.Perm.refl _) hwf (by intro h; simp [f2] at h)
            (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
            rfl rfl (List.Perm.refl _)
        refine ⟨[f1, f2], BrusselsPlay.cons hstep BrusselsPlay.nil, ?_⟩
        intro f hf; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with rfl | rfl <;> simp [f1, f2, faceArms]
      · -- k ≥ 5 and m < k / 2: peel off [1]-disk, reducing k ↦ k - 3, m ↦ m - 1
        have hk5 : k ≥ 5 := by omega
        let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := [k - 3] }
        let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
        have hstep : BrusselsStep 0 0 (initState ori g [k]) [f1, f2] :=
          BrusselsStep.sepCut
            (f := { ori := ori, genus := g, boundaries := [k] })
            (f1 := f1) (f2 := f2)
            (b := k) (a1 := k - 3) (a2 := 1) (e1 := 0) (e2 := 0)
            (bRest := []) (r1 := []) (r2 := [])
            (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
            (List.Perm.refl _) hwf (by intro h; simp [f2] at h)
            (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
            rfl rfl (List.Perm.refl _)
        obtain ⟨sRest, hplayRest, htermRest⟩ :=
          ih (k - 3) (m - 1) (by omega) (by omega) (by omega) (by omega)
        have hm1 : m - 1 + 1 = m := by omega
        refine ⟨sRest ++ [f2], ?_, ?_⟩
        · rw [← hm1]
          exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
        · intro f hf; rw [List.mem_append] at hf
          rcases hf with hf | hf
          · exact htermRest f hf
          · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]

/-- **Theorem 4(2c) (Exact Spectrum for Multi-Star Saturation `(0, 0)` when all `k_i ≡ 0 (mod 3)`):**
On every compact surface `(ori, g)`, whenever `∀ k ∈ ks, k % 3 = 0`,
`Spec_{(0,0)}(k₁, …, kₙ; S) = { m : 3m + 1 ≥ A₀ ∧ 2m ≤ A₀ }`. -/
theorem saturation_mod3_spectrum {ori : Bool} {g m : Nat} {ks : List Nat}
    (hwf : ori = false → g ≥ 1) (hmod3 : ∀ k ∈ ks, k % 3 = 0) :
    inBrusselsSpec 0 0 ori g ks m ↔ 3 * m + 1 ≥ ks.sum ∧ 2 * m ≤ ks.sum := by
  constructor
  · rintro ⟨s, hplay, hterm⟩
    have ⟨_, hlo, hhi⟩ := saturation_sound hplay hterm
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    suffices ∀ N (bs : List Nat) (m : Nat), bs.sum ≤ N → (∀ b ∈ bs, b % 3 = 0) →
        3 * m + 1 ≥ bs.sum → 2 * m ≤ bs.sum →
        inBrusselsSpec 0 0 ori g bs m from this ks.sum ks m (Nat.le_refl _) hmod3 hlo hhi
    intro N
    induction N with
    | zero =>
      intro bs m hsum _ _ hhi
      have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨initState ori g bs, BrusselsPlay.nil, ?_⟩
      intro f hf; simp only [initState, List.mem_singleton] at hf; subst hf
      simp [faceArms]; omega
    | succ N ih =>
      intro bs m hsum hmod hlo hhi
      by_cases hmax : m = bs.sum / 2
      · subst hmax
        exact sat_max_finish ori g hwf bs.sum bs (Nat.le_refl _)
      have hge3 : ∃ b ∈ bs, b ≥ 3 :=
        Classical.byContradiction fun hno3 => by
          have h0 : bs.sum = 0 := by
            clear hmax hlo hhi hsum
            induction bs with
            | nil => rfl
            | cons x xs ihx =>
              have hxmod := hmod x (List.Mem.head _)
              have hxlt : ¬ (x ≥ 3) := fun h => hno3 ⟨x, List.Mem.head _, h⟩
              have hx0 : x = 0 := by omega
              subst hx0
              simp [ihx (fun y hy => hmod y (List.Mem.tail _ hy))
                (fun ⟨b, hb, hge⟩ => hno3 ⟨b, List.Mem.tail _ hb, hge⟩)]
          omega
      obtain ⟨b, hbMem, hb3⟩ := hge3
      obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem hbMem
      have hsumPerm := perm_sum_nat hperm
      have hbmod := hmod b hbMem
      let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := (b - 3) :: rest }
      let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
      have hstep : BrusselsStep 0 0 [{ ori := ori, genus := g, boundaries := b :: rest }] [f1, f2] :=
        BrusselsStep.sepCut
          (f := { ori := ori, genus := g, boundaries := b :: rest })
          (f1 := f1) (f2 := f2)
          (b := b) (a1 := b - 3) (a2 := 1) (e1 := 0) (e2 := 0)
          (bRest := rest) (r1 := rest) (r2 := [])
          (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
          (by simp) hwf (by intro h; simp [f2] at h)
          (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
          rfl rfl (List.Perm.refl _)
      have hmod' : ∀ x ∈ (b - 3) :: rest, x % 3 = 0 := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hmod x (hperm.mem_iff.mpr (List.Mem.tail _ hx))
      have hsumMod : bs.sum % 3 = 0 := by
        clear hstep hperm hsumPerm hb3 hbMem hmax hlo hhi hsum
        induction bs with
        | nil => simp
        | cons x xs ihx =>
          have hx := hmod x (List.Mem.head _)
          have ihx' := ihx (fun y hy => hmod y (List.Mem.tail _ hy))
          simp; omega
      obtain ⟨sRest, hplayRest, htermRest⟩ := ih ((b - 3) :: rest) (m - 1)
        (by simp at hsumPerm ⊢; omega) hmod'
        (by simp at hsumPerm ⊢; omega) (by simp at hsumPerm ⊢; omega)
      have hplay1 : BrusselsPlay 0 0 m [{ ori := ori, genus := g, boundaries := b :: rest }]
          (sRest ++ [f2]) := by
        have hm1 : m - 1 + 1 = m := by simp at hsumPerm; omega
        rw [← hm1]
        exact BrusselsPlay.cons hstep (brusselsPlay_append_right hplayRest)
      have hterm1 : isTerminal (sRest ++ [f2]) := by
        intro f hf; rw [List.mem_append] at hf
        rcases hf with hf | hf
        · exact htermRest f hf
        · simp only [List.mem_singleton] at hf; subst hf; simp [f2, faceArms]
      obtain ⟨sEnd, hplayEnd, htermEnd⟩ := brusselsPlay_face_perm hperm hplay1
      exact ⟨sEnd, hplayEnd, htermEnd hterm1⟩

/-! ### Part 3: Sharp Modular Obstruction for `(5, 5)` on `S²` -/

/-- Pure boundary-splitting step (no merges): replaces one boundary `b ≥ 2` with `a1, a2`
where `a1 + a2 = b - 2`. -/
private inductive SplitStep : List Nat → List Nat → Prop where
  | mk {L L' rest : List Nat} {b a1 a2 : Nat} :
      L.Perm (b :: rest) → b ≥ 2 → a1 + a2 = b - 2 →
      L'.Perm (a1 :: a2 :: rest) → SplitStep L L'

private inductive SplitPlay : Nat → List Nat → List Nat → Prop where
  | nil {L : List Nat} : SplitPlay 0 L L
  | cons {k : Nat} {L1 L2 L3 : List Nat} :
      SplitStep L1 L2 → SplitPlay k L2 L3 → SplitPlay (k + 1) L1 L3

private theorem splitStep_split {A B L' : List Nat} (h : SplitStep (A ++ B) L') :
    (∃ A', SplitStep A A' ∧ L'.Perm (A' ++ B)) ∨
    (∃ B', SplitStep B B' ∧ L'.Perm (A ++ B')) := by
  cases h with
  | mk hperm hb ha hperm' =>
    rename_i rest b a1 a2
    have hbMem : b ∈ A ++ B := hperm.mem_iff.mpr (List.Mem.head _)
    rw [List.mem_append] at hbMem
    rcases hbMem with hbA | hbB
    · obtain ⟨Arest, hA⟩ := exists_perm_cons_of_mem hbA
      have hAB : (A ++ B).Perm (b :: (Arest ++ B)) := hA.append_right B
      have hrest : rest.Perm (Arest ++ B) :=
        (List.Perm.cons_inv (hperm.symm.trans hAB))
      refine Or.inl ⟨a1 :: a2 :: Arest, SplitStep.mk hA hb ha (List.Perm.refl _), ?_⟩
      exact hperm'.trans ((hrest.cons a2).cons a1)
    · obtain ⟨Brest, hB⟩ := exists_perm_cons_of_mem hbB
      have hAB : (A ++ B).Perm (b :: (A ++ Brest)) :=
        (hB.append_left A).trans (List.perm_middle (l₁ := A) (l₂ := Brest) (a := b))
      have hrest : rest.Perm (A ++ Brest) :=
        (List.Perm.cons_inv (hperm.symm.trans hAB))
      refine Or.inr ⟨a1 :: a2 :: Brest, SplitStep.mk hB hb ha (List.Perm.refl _), ?_⟩
      have hmid : (a1 :: a2 :: (A ++ Brest)).Perm (A ++ a1 :: a2 :: Brest) := by
        have h1 := (List.perm_middle (l₁ := A) (l₂ := Brest) (a := a2)).symm
        have h2 := (List.perm_middle (l₁ := A) (l₂ := a2 :: Brest) (a := a1)).symm
        exact (h1.cons a1).trans h2
      exact hperm'.trans (((hrest.cons a2).cons a1).trans hmid)

private theorem splitPlay_perm_start {k : Nat} {L1 L1' L2 : List Nat}
    (hp : L1'.Perm L1) (h : SplitPlay k L1 L2) :
    ∃ L2', SplitPlay k L1' L2' ∧ L2'.Perm L2 := by
  cases h with
  | nil => exact ⟨L1', SplitPlay.nil, hp⟩
  | cons hs hr =>
    cases hs with
    | mk h1 h2 h3 h4 =>
      exact ⟨_, SplitPlay.cons (SplitStep.mk (hp.trans h1) h2 h3 h4) hr, List.Perm.refl _⟩

private theorem splitPlay_split : ∀ {k : Nat} {A B L' : List Nat},
    SplitPlay k (A ++ B) L' →
    ∃ k1 k2 A' B', k1 + k2 = k ∧ SplitPlay k1 A A' ∧ SplitPlay k2 B B' ∧
      L'.Perm (A' ++ B')
  | 0, A, B, _, SplitPlay.nil =>
    ⟨0, 0, A, B, rfl, SplitPlay.nil, SplitPlay.nil, List.Perm.refl _⟩
  | k + 1, A, B, L', SplitPlay.cons hs hrest => by
    rcases splitStep_split hs with ⟨A1, hA, hP⟩ | ⟨B1, hB, hP⟩
    · obtain ⟨L3', hrest', hP3⟩ := splitPlay_perm_start hP.symm hrest
      obtain ⟨k1, k2, A', B', hk, hpA, hpB, hPend⟩ := splitPlay_split hrest'
      exact ⟨k1 + 1, k2, A', B', by omega, SplitPlay.cons hA hpA, hpB, hP3.symm.trans hPend⟩
    · obtain ⟨L3', hrest', hP3⟩ := splitPlay_perm_start hP.symm hrest
      obtain ⟨k1, k2, A', B', hk, hpA, hpB, hPend⟩ := splitPlay_split hrest'
      exact ⟨k1, k2 + 1, A', B', by omega, hpA, SplitPlay.cons hB hpB, hP3.symm.trans hPend⟩

private theorem splitPlay_stats {k : Nat} {L1 L2 : List Nat} (h : SplitPlay k L1 L2) :
    L2.length = L1.length + k ∧ L2.sum + 2 * k = L1.sum := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    cases hs with
    | mk h1 h2 h3 h4 =>
      have hl1 := h1.length_eq
      have hl2 := h4.length_eq
      have hs1 := perm_sum_nat h1
      have hs2 := perm_sum_nat h4
      simp only [List.length_cons, List.sum_cons] at hl1 hl2 hs1 hs2
      omega

private def allBounds (s : BrusselsState) : List Nat :=
  (s.map (·.boundaries)).flatten

private theorem perm_allBounds {s1 s2 : BrusselsState} (h : s1.Perm s2) :
    (allBounds s1).Perm (allBounds s2) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    simp only [allBounds, List.map_cons, List.flatten_cons]
    exact ih.append_left x.boundaries
  | swap x y l =>
    simp only [allBounds, List.map_cons, List.flatten_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact (List.perm_append_comm (l₁ := y.boundaries) (l₂ := x.boundaries)).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sepCut_gives_splitStep {s1 s2 : BrusselsState}
    (hstep : BrusselsStep 0 0 s1 s2) (hlen : s2.length = s1.length + 1) :
    SplitStep (allBounds s1) (allBounds s2) := by
  cases hstep with
  | merge hs _ _ _ hs' =>
    have h1 := hs.length_eq; have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2; omega
  | nonSepTwoSided hs _ _ _ _ _ _ _ _ hs' =>
    have h1 := hs.length_eq; have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2; omega
  | nonSepOneSided hs _ _ _ _ _ _ hs' =>
    have h1 := hs.length_eq; have h2 := hs'.length_eq
    simp only [List.length_cons] at h1 h2; omega
  | sepCut hs hfb hge ha he hr hwf1 hwf2 hori hgen hf1b hf2b hs' =>
    rename_i sRest f f1 f2 b a1 a2 e1 e2 bRest r1 r2
    have hp1 := perm_allBounds hs
    have hp2 := perm_allBounds hs'
    simp only [allBounds, List.map_cons, List.flatten_cons, hf1b, hf2b] at hp1 hp2
    have hL1 : (allBounds s1).Perm (b :: (bRest ++ allBounds sRest)) :=
      hp1.trans (hfb.append_right (allBounds sRest))
    have he0 : e1 = 0 ∧ e2 = 0 := by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have hL2 : (allBounds s2).Perm (a1 :: a2 :: (bRest ++ allBounds sRest)) := by
      rw [he0.1, he0.2, Nat.add_zero, Nat.add_zero] at hp2
      have hmid : (a1 :: (r1 ++ (a2 :: (r2 ++ allBounds sRest)))).Perm
          (a1 :: a2 :: ((r1 ++ r2) ++ allBounds sRest)) := by
        apply List.Perm.cons
        rw [List.append_assoc]
        exact List.perm_middle (l₁ := r1) (l₂ := r2 ++ allBounds sRest) (a := a2)
      exact hp2.trans (hmid.trans (((hr.symm.append_right _).cons a2).cons a1))
    exact SplitStep.mk hL1 hge ha hL2

private theorem play_allSepCuts_gives_splitPlay {m : Nat} {s1 s2 : BrusselsState}
    (hplay : BrusselsPlay 0 0 m s1 s2) (hlen : s2.length = s1.length + m) :
    SplitPlay m (allBounds s1) (allBounds s2) := by
  induction hplay with
  | nil => exact SplitPlay.nil
  | cons hstep hrest ih =>
    rename_i m' sA sB sC
    have hsLe := step_length_le hstep
    have hrLe := play_length_le hrest
    have hsEq : sB.length = sA.length + 1 := by omega
    have hrEq : sC.length = sB.length + m' := by omega
    exact SplitPlay.cons (sepCut_gives_splitStep hstep hsEq) (ih hrEq)

/-- **Theorem 4(2d) (Sharp Modular Obstruction for `(5, 5)` on `S²`):**
In Saturation `(0, 0)`-Brussels Sprouts on `S²`, despite `⌈(A₀ - 1)/3⌉ = ⌈9/3⌉ = 3`,
`3 ∉ Spec_{(0,0)}(5, 5; S²)`; the exact spectrum is `{4, 5}`. -/
theorem saturation_5_5_obstruction (m : Nat) :
    inBrusselsSpec 0 0 true 0 [5, 5] m ↔ m = 4 ∨ m = 5 := by
  constructor
  · rintro ⟨s, hplay, hterm⟩
    have ⟨harms, hlo, hhi⟩ := saturation_sound hplay hterm
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at harms hlo hhi
    -- hlo : 3 * m + 1 ≥ 10 (so m ≥ 3), hhi : 2 * m ≤ 10 (so m ≤ 5)
    by_cases hm3 : m = 3
    · exfalso
      subst hm3
      have hlenLe := play_length_le hplay
      simp only [initState, List.length_cons, List.length_nil] at hlenLe
      have htermLe := totalArms_le_length_of_terminal hterm
      have hlenEq : s.length = (initState true 0 [5, 5]).length + 3 := by
        simp only [initState, List.length_cons, List.length_nil]; omega
      have hsplit := play_allSepCuts_gives_splitPlay hplay hlenEq
      have hinitB : allBounds (initState true 0 [5, 5]) = [5] ++ [5] := rfl
      rw [hinitB] at hsplit
      obtain ⟨k1, k2, A', B', hk, hp1, hp2, hperm⟩ := splitPlay_split hsplit
      have ⟨hA'len, hA'sum⟩ := splitPlay_stats hp1
      have ⟨hB'len, hB'sum⟩ := splitPlay_stats hp2
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] at hA'len hA'sum hB'len hB'sum
      -- Every element of allBounds s is ≤ 1 (since isTerminal s)
      have hallLe1 : ∀ x ∈ allBounds s, x ≤ 1 := by
        intro x hx
        simp only [allBounds, List.mem_flatten, List.mem_map] at hx
        obtain ⟨bs, ⟨f, hf, rfl⟩, hxbs⟩ := hx
        have hfa : f.boundaries.sum ≤ 1 := hterm f hf
        have hxle : ∀ (L : List Nat), x ∈ L → x ≤ L.sum := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons y ys ihy =>
            simp only [List.mem_cons] at hL
            rcases hL with rfl | hL
            · simp
            · have := ihy hL; simp; omega
        have := hxle f.boundaries hxbs
        omega
      have hsumLeLen : ∀ L : List Nat, (∀ x ∈ L, x ≤ 1) → L.sum ≤ L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons x xs ihx =>
          have hx := hL x (List.Mem.head _)
          have ihx' := ihx (fun y hy => hL y (List.Mem.tail _ hy))
          simp; omega
      have hA'le : A'.sum ≤ A'.length :=
        hsumLeLen A' (fun x hx => hallLe1 x (hperm.mem_iff.mpr (List.mem_append_left _ hx)))
      have hB'le : B'.sum ≤ B'.length :=
        hsumLeLen B' (fun x hx => hallLe1 x (hperm.mem_iff.mpr (List.mem_append_right _ hx)))
      omega
    · omega
  · rintro (rfl | rfl)
    · -- Achieve m = 4: peel 1 arm from first 5 (5 -> 2, +[1]), peel 1 arm from second 5 (5 -> 2, +[1]),
      -- then finish [2, 2] in 2 moves via sat_max_finish!
      let f1 : SurfaceFace := { ori := true, genus := 0, boundaries := [2, 5] }
      let fD1 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
      have hstep1 : BrusselsStep 0 0 (initState true 0 [5, 5]) [f1, fD1] :=
        BrusselsStep.sepCut
          (f := { ori := true, genus := 0, boundaries := [5, 5] })
          (f1 := f1) (f2 := fD1)
          (b := 5) (a1 := 2) (a2 := 1) (e1 := 0) (e2 := 0)
          (bRest := [5]) (r1 := [5]) (r2 := [])
          (List.Perm.refl _) (List.Perm.refl _) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
          (List.Perm.refl _) (by intro h; simp [f1] at h) (by intro h; simp [fD1] at h)
          (fun _ => ⟨rfl, rfl⟩) (by simp [f1, fD1, eulerGenus])
          rfl rfl (List.Perm.refl _)
      let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [2, 2] }
      let fD2 : SurfaceFace := { ori := true, genus := 0, boundaries := [1] }
      have hstep2 : BrusselsStep 0 0 [f1] [f2, fD2] :=
        BrusselsStep.sepCut
          (f := f1) (f1 := f2) (f2 := fD2)
          (b := 5) (a1 := 2) (a2 := 1) (e1 := 0) (e2 := 0)
          (bRest := [2]) (r1 := [2]) (r2 := [])
          (List.Perm.refl _) (List.Perm.swap 5 2 []) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
          (List.Perm.refl _) (by intro h; simp [f2] at h) (by intro h; simp [fD2] at h)
          (fun _ => ⟨rfl, rfl⟩) (by simp [f1, f2, fD2, eulerGenus])
          rfl rfl (List.Perm.refl _)
      obtain ⟨sRest, hplayRest, htermRest⟩ := sat_max_finish true 0 (by intro h; simp at h) 4 [2, 2] (by simp)
      refine ⟨sRest ++ [fD2] ++ [fD1],
        BrusselsPlay.cons hstep1
          (brusselsPlay_append_right (BrusselsPlay.cons hstep2 (brusselsPlay_append_right hplayRest))),
        ?_⟩
      intro f hf
      rw [List.mem_append, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · exact htermRest f hf
      · simp only [List.mem_singleton] at hf; subst hf; simp [fD2, faceArms]
      · simp only [List.mem_singleton] at hf; subst hf; simp [fD1, faceArms]
    · -- Achieve m = 5 via sat_max_finish
      simpa [inBrusselsSpec, initState] using
        sat_max_finish true 0 (by intro h; simp at h) 10 [5, 5] (by simp)

end Sprouts.ChiralAndSaturation
