/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Sprouts.SurfaceBrussels
import Sprouts.UniversalFTOZOM

/-!
# Termination Phase Transition (Theorem 1)

Formalizes **Theorem 1** for both topological game families on arbitrary compact connected surfaces:
1. **`(k₁, …, kₙ; d)`-Sprouts (`L₀ ≥ 2`):** Every game terminates (`WellFounded`, with explicit
   move bound `m ≤ (L₀ - d) / (2 - d)`) if and only if `d ∈ {0, 1}`; for every `d ≥ 2`, an
   explicit infinite legal play exists.
2. **`(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts (`A₀ ≥ 2`):** Every game terminates (`WellFounded`,
   via total-arm potential for `d_L + d_R ≤ 1` and Euler-characteristic potential
   `A₀ - ∑ χ(f)` for `(1, 1)`) if and only if `max d_L d_R ≤ 1`; for every `(d_L, d_R)` with
   `max d_L d_R ≥ 2`, an explicit infinite legal play exists.
-/

namespace Sprouts.Termination

open Sprouts.SurfaceBrussels
open Sprouts.UniversalFTOZOM

/-! ### Helper: WellFounded implies no infinite sequence -/

theorem no_infinite_chain_of_wf {α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    (f : Nat → α) (hchain : ∀ t, r (f (t + 1)) (f t)) : False := by
  have hacc : ∀ (x : α), (∃ t, f t = x) → False := by
    intro x
    refine hwf.induction (C := fun x => (∃ t, f t = x) → False) x ?_
    intro y ih ⟨t, ht⟩
    subst ht
    exact ih (f (t + 1)) (hchain t) ⟨t + 1, rfl⟩
  exact hacc (f 0) ⟨0, rfl⟩

/-! ### Part 1: `(k₁, …, kₙ; d)`-Sprouts Termination Phase Transition -/

/-- For `d ≤ 1`, `(k₁, …, kₙ; d)`-Sprouts is globally well-founded (every game terminates). -/
theorem sprouts_wellFounded_of_le_one {d : Nat} (hd : d ≤ 1) :
    WellFounded (fun s' s => SproutsStep d s s') := by
  apply Subrelation.wf (r := InvImage (· < ·) totalLives)
  · intro s' s hstep
    have hsum := sproutsStep_lives_sum hstep
    change totalLives s' < totalLives s
    omega
  · exact InvImage.wf totalLives Nat.lt_wfRel.wf

/-- Every `(k₁, …, kₙ; d)`-Sprouts move leaves at least `d` lives (the newly created spot). -/
theorem sproutsStep_totalLives_ge_d {d : Nat} {s1 s2 : SproutsState} (h : SproutsStep d s1 s2) :
    totalLives s2 ≥ d := by
  have hsum : ∀ (l : List Nat), (l ++ [d]).sum = l.sum + d := by
    intro l; induction l with | nil => simp | cons x xs ih => simp [ih]; omega
  cases h with
  | joinNonSep _ _ _ _ _ _ _ _ hlives _ =>
    simp only [totalLives, hlives, hsum]
    omega
  | loopMove _ _ _ _ _ _ _ hlives _ =>
    simp only [totalLives, hlives, hsum]
    omega

private theorem sproutsPlay_totalLives_ge_d {d m : Nat} {s0 s1 s2 : SproutsState}
    (hstep : SproutsStep d s0 s1) (hrest : SproutsPlay d m s1 s2) :
    totalLives s2 ≥ d := by
  induction hrest generalizing s0 with
  | nil => exact sproutsStep_totalLives_ge_d hstep
  | cons hs' _ ih => exact ih hs'

/-- Explicit move-count upper bound for `d ≤ 1`: `m ≤ (L₀ - d) / (2 - d)`. -/
theorem sprouts_move_bound_of_le_one {d m : Nat} {ks : List Nat} {st : SproutsState}
    (hd : d ≤ 1) (hplay : SproutsPlay d m (initSprouts ks) st) :
    m ≤ (ks.sum - d) / (2 - d) := by
  have hsum := sproutsPlay_lives_sum hplay
  simp only [initSprouts, totalLives] at hsum
  cases hplay with
  | nil => exact Nat.zero_le _
  | cons hstep hrest =>
    have hge := sproutsPlay_totalLives_ge_d hstep hrest
    simp only [totalLives] at hge
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with rfl | rfl <;> omega

/-- A Sprouts state that has an active spot with `≥ 2` lives in its head region. -/
private structure LiveLoopState where
  st : SproutsState
  R : List Nat
  restR : List (List Nat)
  w : Nat
  hreg : st.regions = R :: restR
  hwR : w ∈ R
  hwLt : w < st.lives.length
  hwLives : st.lives.getD w 0 ≥ 2

/-- From any `LiveLoopState`, when `d ≥ 2`, one `loopMove` produces a new `LiveLoopState`. -/
private def LiveLoopState.next {d : Nat} (hd : d ≥ 2) (s : LiveLoopState) :
    { s' : LiveLoopState // SproutsStep d s.st s'.st } :=
  let w' := s.st.lives.length
  let lives' := decLife s.st.lives s.w 2 ++ [d]
  let st' : SproutsState :=
    { lives := lives', regions := [w', s.w] :: (w' :: s.w :: s.R) :: s.restR }
  let hstep : SproutsStep d s.st st' :=
    SproutsStep.loopMove
      (by rw [s.hreg])
      s.hwR s.hwLt s.hwLives
      (fun x hx => Or.inr (Or.inr hx))
      (fun _ h => by cases h)
      (fun x hx => hx)
      rfl (List.Perm.refl _)
  let s' : LiveLoopState :=
    { st := st'
      R := [w', s.w]
      restR := (w' :: s.w :: s.R) :: s.restR
      w := w'
      hreg := rfl
      hwR := List.Mem.head _
      hwLt := by simp [st', lives', w', decLife_length]
      hwLives := by
        have hl : (decLife s.st.lives s.w 2).length = w' := by simp [w', decLife_length]
        have hget := getD_append_last (decLife s.st.lives s.w 2) d
        simp only [st', lives', ← hl, hget]
        exact hd }
  ⟨s', hstep⟩

/-- Iterate `LiveLoopState.next` to produce an infinite legal play from any `LiveLoopState`. -/
private def LiveLoopState.stream {d : Nat} (hd : d ≥ 2) (s0 : LiveLoopState) : Nat → LiveLoopState
  | 0 => s0
  | t + 1 => (LiveLoopState.next hd (LiveLoopState.stream hd s0 t)).val

private theorem LiveLoopState.stream_step {d : Nat} (hd : d ≥ 2) (s0 : LiveLoopState) (t : Nat) :
    SproutsStep d (LiveLoopState.stream hd s0 t).st (LiveLoopState.stream hd s0 (t + 1)).st :=
  (LiveLoopState.next hd (LiveLoopState.stream hd s0 t)).property

/-- For `d ≥ 2` and `L₀ = ks.sum ≥ 2`, an explicit infinite legal play exists in `(ks; d)`-Sprouts. -/
theorem sprouts_infinite_play_of_ge_two {d : Nat} {ks : List Nat}
    (hd : d ≥ 2) (hL0 : ks.sum ≥ 2) :
    ∃ f : Nat → SproutsState, f 0 = initSprouts ks ∧ ∀ t, SproutsStep d (f t) (f (t + 1)) := by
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
        | cons a as iha => simp only [List.map_cons, iha]; congr 1
      simp only [List.length_cons, List.range_succ_eq_map, regionLives, List.map_cons, List.sum_cons]
      rw [hmap]
      simp only [regionLives] at ih
      rw [ih]
      simp [List.getD]
  -- Take one initial step to reach a LiveLoopState
  have hfirst : ∃ s1 : LiveLoopState, SproutsStep d (initSprouts ks) s1.st := by
    rcases exists_move_in_region List.nodup_range (by omega : regionLives ks (List.range ks.length) ≥ 2) with
      ⟨u, huR, hlu2⟩ | ⟨u, huR, v, hvR, hne, hlu1, hlv1⟩
    · have hu : u < ks.length := List.mem_range.mp huR
      let w := ks.length
      let lives1 := decLife ks u 2 ++ [d]
      let st1 : SproutsState :=
        { lives := lives1, regions := [[w, u], w :: u :: List.range ks.length] }
      have hstep : SproutsStep d (initSprouts ks) st1 :=
        SproutsStep.loopMove (List.Perm.refl _) huR hu hlu2
          (fun x hx => Or.inr (Or.inr hx))
          (fun _ h => by cases h) (fun x hx => hx) rfl (List.Perm.refl _)
      let s1 : LiveLoopState :=
        { st := st1, R := [w, u], restR := [w :: u :: List.range ks.length], w := w,
          hreg := rfl, hwR := List.Mem.head _,
          hwLt := by simp [st1, lives1, w, decLife_length],
          hwLives := by
            have hl : (decLife ks u 2).length = w := by simp [w, decLife_length]
            have hget := getD_append_last (decLife ks u 2) d
            simp only [st1, lives1, ← hl, hget]; exact hd }
      exact ⟨s1, hstep⟩
    · have hu : u < ks.length := List.mem_range.mp huR
      have hv : v < ks.length := List.mem_range.mp hvR
      let w := ks.length
      let lives1 := decLife (decLife ks u 1) v 1 ++ [d]
      let st1 : SproutsState := { lives := lives1, regions := [w :: List.range ks.length] }
      have hstep : SproutsStep d (initSprouts ks) st1 :=
        SproutsStep.joinNonSep (List.Perm.refl _) huR hvR hne hu hv hlu1 hlv1 rfl (List.Perm.refl _)
      let s1 : LiveLoopState :=
        { st := st1, R := w :: List.range ks.length, restR := [], w := w,
          hreg := rfl, hwR := List.Mem.head _,
          hwLt := by simp [st1, lives1, w, decLife_length],
          hwLives := by
            have hl : (decLife (decLife ks u 1) v 1).length = w := by simp [w, decLife_length]
            have hget := getD_append_last (decLife (decLife ks u 1) v 1) d
            simp only [st1, lives1, ← hl, hget]
            exact hd }
      exact ⟨s1, hstep⟩
  obtain ⟨s1, hstep0⟩ := hfirst
  refine ⟨fun t => match t with | 0 => initSprouts ks | t' + 1 => (LiveLoopState.stream hd s1 t').st,
    rfl, ?_⟩
  intro t
  cases t with
  | zero => exact hstep0
  | succ t' => exact LiveLoopState.stream_step hd s1 t'

/-- **Theorem 1(1) (Sprouts Termination Phase Transition):**
For `(k₁, …, kₙ; d)`-Sprouts with `L₀ = ks.sum ≥ 2`, every play terminates (no infinite play exists)
if and only if `d ≤ 1` (`d ∈ {0, 1}`). -/
theorem sprouts_termination_phase_transition {d : Nat} {ks : List Nat} (hL0 : ks.sum ≥ 2) :
    (¬ ∃ f : Nat → SproutsState, f 0 = initSprouts ks ∧ ∀ t, SproutsStep d (f t) (f (t + 1))) ↔
      d ≤ 1 := by
  constructor
  · intro hnoInf
    exact Classical.byContradiction fun hge =>
      hnoInf (sprouts_infinite_play_of_ge_two (by omega) hL0)
  · intro hd ⟨f, _, hchain⟩
    exact no_infinite_chain_of_wf (sprouts_wellFounded_of_le_one hd) f hchain

/-! ### Part 2: `(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts Termination Phase Transition -/

/-- When `dL + dR ≤ 1` (regimes `(0, 0)`, `(1, 0)`, `(0, 1)`), Brussels Sprouts is globally well-founded. -/
theorem brussels_wellFounded_of_sum_le_one {dL dR : Nat} (hsum : dL + dR ≤ 1) :
    WellFounded (fun s' s => BrusselsStep dL dR s s') := by
  apply Subrelation.wf (r := InvImage (· < ·) totalArms)
  · intro s' s hstep
    have ha := step_totalArms hstep
    change totalArms s' < totalArms s
    omega
  · exact InvImage.wf totalArms Nat.lt_wfRel.wf

/-- In any state where every face is non-empty and every boundary has `≥ 1` arm,
`totalChi s ≤ (totalArms s : Int)` (since each face has `faceChi f ≤ 1 ≤ faceArms f`). -/
theorem totalChi_le_totalArms {s : BrusselsState}
    (hpos : allBoundariesPos s) (hne : allFacesNonEmpty s) :
    totalChi s ≤ (totalArms s : Int) := by
  induction s with
  | nil => simp [totalChi, totalArms]
  | cons f fs ih =>
    have hfl : f.boundaries.length ≥ 1 := hne f (List.Mem.head _)
    have hfa : faceArms f ≥ 1 := by
      cases h : f.boundaries with
      | nil => simp [h] at hfl
      | cons b rest =>
        have hb : b ≥ 1 := hpos f (List.Mem.head _) b (by simp [h])
        simp only [faceArms, h, List.sum_cons]
        omega
    have hfc : faceChi f ≤ 1 := by simp only [faceChi]; omega
    have ih' := ih (fun g hg => hpos g (List.Mem.tail _ hg)) (fun g hg => hne g (List.Mem.tail _ hg))
    simp only [totalChi, totalArms, List.map_cons, List.sum_cons] at ih' ⊢
    omega

/-- Potential `Int.toNat ((totalArms s : Int) - totalChi s)` for `(1, 1)`-Brussels Sprouts. -/
def brussels11Potential (s : BrusselsState) : Nat :=
  Int.toNat ((totalArms s : Int) - totalChi s)

/-- On reachable `(1, 1)`-Brussels Sprouts states (`allBoundariesPos ∧ allFacesNonEmpty`),
`BrusselsStep 1 1` is well-founded (potential strictly decreases by 1 per move). -/
theorem brussels11_wellFounded :
    WellFounded (fun (s' s : { st : BrusselsState // allBoundariesPos st ∧ allFacesNonEmpty st }) =>
      BrusselsStep 1 1 s.val s'.val) := by
  let pot : { st : BrusselsState // allBoundariesPos st ∧ allFacesNonEmpty st } → Nat :=
    fun x => brussels11Potential x.val
  apply Subrelation.wf (r := InvImage (· < ·) pot)
  · intro s' s hstep
    have ha := step_totalArms hstep
    have hc := step_totalChi hstep
    have hle := totalChi_le_totalArms s'.property.1 s'.property.2
    change brussels11Potential s'.val < brussels11Potential s.val
    simp only [brussels11Potential]
    omega
  · exact InvImage.wf pot Nat.lt_wfRel.wf

/-- Explicit move-count upper bound for `(1, 1)`-Brussels Sprouts: `m ≤ A₀ + n - χ(S)`. -/
theorem brussels11_move_bound {ori : Bool} {g m : Nat} {ks : List Nat} {s : BrusselsState}
    (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1)
    (hplay : BrusselsPlay 1 1 m (initState ori g ks) s) :
    (m : Int) ≤ (ks.sum : Int) + (ks.length : Int) - surfaceChi ori g := by
  have hpos0 : allBoundariesPos (initState ori g ks) := by
    intro f hf b hb; simp only [initState, List.mem_singleton] at hf; subst hf; exact hpos b hb
  have hne0 : allFacesNonEmpty (initState ori g ks) := by
    intro f hf; simp only [initState, List.mem_singleton] at hf; subst hf
    cases ks with | nil => contradiction | cons _ _ => simp
  have hposS := play_boundary_arm_invariant (by omega) (by omega) hplay hpos0
  have hneS := play_allFacesNonEmpty hplay hne0
  have hle := totalChi_le_totalArms hposS hneS
  have ha := play_totalArms hplay
  have hc := play_totalChi hplay
  simp only [initState, totalArms, totalChi, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, faceArms, faceChi, surfaceChi, eulerGenus] at ha hc hle ⊢
  cases ori <;> simp at ha hc ⊢ <;> omega

/-- A Brussels Sprouts state with a well-formed head face having a head boundary `≥ 2`. -/
private structure ActiveBrusselsState where
  st : BrusselsState
  f : SurfaceFace
  sRest : BrusselsState
  b : Nat
  bRest : List Nat
  hst : st = f :: sRest
  hfb : f.boundaries = b :: bRest
  hwf : f.wf
  hb2 : b ≥ 2

/-- From any `ActiveBrusselsState`, when `max dL dR ≥ 2`, one `sepCut` produces a new `ActiveBrusselsState`. -/
private def ActiveBrusselsState.next {dL dR : Nat} (hmax : max dL dR ≥ 2) (s : ActiveBrusselsState) :
    { s' : ActiveBrusselsState // BrusselsStep dL dR s.st s'.st } :=
  let e1 := if dL ≥ 2 then dL else dR
  let e2 := if dL ≥ 2 then dR else dL
  have he : (e1 = dL ∧ e2 = dR) ∨ (e1 = dR ∧ e2 = dL) := by
    by_cases h : dL ≥ 2
    · exact Or.inl ⟨by simp [e1, h], by simp [e2, h]⟩
    · exact Or.inr ⟨by simp [e1, h], by simp [e2, h]⟩
  have he1 : e1 ≥ 2 := by
    by_cases h : dL ≥ 2
    · simp [e1, h]
    · simp [e1, h]; omega
  let f1 : SurfaceFace := { ori := s.f.ori, genus := s.f.genus, boundaries := (s.b - 2 + e1) :: s.bRest }
  let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [e2] }
  let st' : BrusselsState := f1 :: f2 :: s.sRest
  let hstep : BrusselsStep dL dR s.st st' :=
    BrusselsStep.sepCut
      (f := s.f) (f1 := f1) (f2 := f2)
      (b := s.b) (a1 := s.b - 2) (a2 := 0) (e1 := e1) (e2 := e2)
      (bRest := s.bRest) (r1 := s.bRest) (r2 := [])
      (by rw [s.hst])
      (by rw [s.hfb])
      s.hb2 (by omega) he (by simp)
      s.hwf (by intro h; simp [f2] at h)
      (fun hori => ⟨hori, rfl⟩) (by simp [f1, f2, eulerGenus])
      rfl (by simp [f2]) (List.Perm.refl _)
  let s' : ActiveBrusselsState :=
    { st := st'
      f := f1
      sRest := f2 :: s.sRest
      b := s.b - 2 + e1
      bRest := s.bRest
      hst := rfl
      hfb := rfl
      hwf := s.hwf
      hb2 := by omega }
  ⟨s', hstep⟩

private def ActiveBrusselsState.stream {dL dR : Nat} (hmax : max dL dR ≥ 2)
    (s0 : ActiveBrusselsState) : Nat → ActiveBrusselsState
  | 0 => s0
  | t + 1 => (ActiveBrusselsState.next hmax (ActiveBrusselsState.stream hmax s0 t)).val

private theorem ActiveBrusselsState.stream_step {dL dR : Nat} (hmax : max dL dR ≥ 2)
    (s0 : ActiveBrusselsState) (t : Nat) :
    BrusselsStep dL dR (ActiveBrusselsState.stream hmax s0 t).st
                       (ActiveBrusselsState.stream hmax s0 (t + 1)).st :=
  (ActiveBrusselsState.next hmax (ActiveBrusselsState.stream hmax s0 t)).property

/-- Helper: extract an element `x ∈ l` via `List.Perm`. -/
private theorem perm_of_mem {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ rest, l.Perm (x :: rest) := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact ⟨ys, List.Perm.refl _⟩
    | tail _ h =>
      obtain ⟨rest, hp⟩ := ih h
      exact ⟨y :: rest, (hp.cons y).trans (List.Perm.swap x y rest)⟩

/-- For `max dL dR ≥ 2` and `A₀ = ks.sum ≥ 2`, an explicit infinite legal play exists
in `(ks; dL, dR)`-Brussels Sprouts on any compact surface `(ori, g)`. -/
theorem brussels_infinite_play_of_max_ge_two {dL dR : Nat} {ori : Bool} {g : Nat} {ks : List Nat}
    (hmax : max dL dR ≥ 2) (hwf : ori = false → g ≥ 1)
    (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) :
    ∃ f : Nat → BrusselsState, f 0 = initState ori g ks ∧
      ∀ t, BrusselsStep dL dR (f t) (f (t + 1)) := by
  -- Find an initial ActiveBrusselsState after 1 move (either sepCut if ∃ b ≥ 2, or merge if two ≥ 1)
  have hfirst : ∃ s1 : ActiveBrusselsState, BrusselsStep dL dR (initState ori g ks) s1.st := by
    by_cases h2 : ∃ b ∈ ks, b ≥ 2
    · obtain ⟨b, hbMem, hb2⟩ := h2
      obtain ⟨bRest, hperm⟩ := perm_of_mem hbMem
      let e1 := if dL ≥ 2 then dL else dR
      let e2 := if dL ≥ 2 then dR else dL
      have he : (e1 = dL ∧ e2 = dR) ∨ (e1 = dR ∧ e2 = dL) := by
        by_cases h : dL ≥ 2
        · exact Or.inl ⟨by simp [e1, h], by simp [e2, h]⟩
        · exact Or.inr ⟨by simp [e1, h], by simp [e2, h]⟩
      have he1 : e1 ≥ 2 := by
        by_cases h : dL ≥ 2 <;> simp [e1, h] <;> omega
      let f1 : SurfaceFace := { ori := ori, genus := g, boundaries := (b - 2 + e1) :: bRest }
      let f2 : SurfaceFace := { ori := true, genus := 0, boundaries := [e2] }
      have hstep : BrusselsStep dL dR (initState ori g ks) [f1, f2] :=
        BrusselsStep.sepCut
          (f := { ori := ori, genus := g, boundaries := ks }) (f1 := f1) (f2 := f2)
          (b := b) (a1 := b - 2) (a2 := 0) (e1 := e1) (e2 := e2)
          (bRest := bRest) (r1 := bRest) (r2 := [])
          (List.Perm.refl _) hperm hb2 (by omega) he (by simp)
          hwf (by intro h; simp [f2] at h) (fun hori => ⟨hori, rfl⟩)
          (by simp [f1, f2, eulerGenus]) rfl (by simp [f2]) (List.Perm.refl _)
      let s1 : ActiveBrusselsState :=
        { st := [f1, f2], f := f1, sRest := [f2], b := b - 2 + e1, bRest := bRest,
          hst := rfl, hfb := rfl, hwf := hwf, hb2 := by omega }
      exact ⟨s1, hstep⟩
    · -- No element ≥ 2 and sum ≥ 2 => ks has at least two elements, both ≥ 1
      cases ks with
      | nil => simp at hA0
      | cons k1 rest =>
        cases rest with
        | nil =>
          have hk1 : ¬ (k1 ≥ 2) := fun h => h2 ⟨k1, List.Mem.head _, h⟩
          simp at hA0; omega
        | cons k2 rest' =>
          have hk1 : k1 ≥ 1 := hpos k1 (List.Mem.head _)
          have hk2 : k2 ≥ 1 := hpos k2 (List.Mem.tail _ (List.Mem.head _))
          let f1 : SurfaceFace :=
            { ori := ori, genus := g, boundaries := (k1 + k2 - 2 + dL + dR) :: rest' }
          have hstep : BrusselsStep dL dR (initState ori g (k1 :: k2 :: rest')) [f1] :=
            BrusselsStep.merge (List.Perm.refl _) (List.Perm.refl _) hk1 hk2 (List.Perm.refl _)
          let s1 : ActiveBrusselsState :=
            { st := [f1], f := f1, sRest := [], b := k1 + k2 - 2 + dL + dR, bRest := rest',
              hst := rfl, hfb := rfl, hwf := hwf, hb2 := by omega }
          exact ⟨s1, hstep⟩
  obtain ⟨s1, hstep0⟩ := hfirst
  refine ⟨fun t => match t with | 0 => initState ori g ks | t' + 1 => (ActiveBrusselsState.stream hmax s1 t').st,
    rfl, ?_⟩
  intro t
  cases t with
  | zero => exact hstep0
  | succ t' => exact ActiveBrusselsState.stream_step hmax s1 t'

/-- **Theorem 1(2) (Brussels Sprouts Termination Phase Transition):**
For `(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts on any compact surface `(ori, g)` with `ks ≠ []`,
all `k_i ≥ 1`, and `A₀ = ks.sum ≥ 2`, every play terminates (no infinite play exists)
if and only if `max dL dR ≤ 1` (i.e. up to symmetry, `(1, 1)`, `(1, 0)`, or `(0, 0)`). -/
theorem brussels_termination_phase_transition {dL dR : Nat} {ori : Bool} {g : Nat} {ks : List Nat}
    (hwf : ori = false → g ≥ 1) (hne : ks ≠ []) (hpos : ∀ k ∈ ks, k ≥ 1) (hA0 : ks.sum ≥ 2) :
    (¬ ∃ f : Nat → BrusselsState, f 0 = initState ori g ks ∧
        ∀ t, BrusselsStep dL dR (f t) (f (t + 1))) ↔
      max dL dR ≤ 1 := by
  constructor
  · intro hnoInf
    exact Classical.byContradiction fun hge =>
      hnoInf (brussels_infinite_play_of_max_ge_two (by omega) hwf hpos hA0)
  · intro hle ⟨f, hf0, hchain⟩
    by_cases hsum : dL + dR ≤ 1
    · exact no_infinite_chain_of_wf (brussels_wellFounded_of_sum_le_one hsum) f hchain
    · have hdL : dL = 1 := by omega
      have hdR : dR = 1 := by omega
      subst hdL; subst hdR
      -- Every f t preserves allBoundariesPos ∧ allFacesNonEmpty
      have hinv : ∀ t, allBoundariesPos (f t) ∧ allFacesNonEmpty (f t) := by
        intro t
        induction t with
        | zero =>
          rw [hf0]
          refine ⟨?_, ?_⟩
          · intro x hx b hb; simp only [initState, List.mem_singleton] at hx; subst hx; exact hpos b hb
          · intro x hx; simp only [initState, List.mem_singleton] at hx; subst hx
            cases ks with | nil => contradiction | cons _ _ => simp
        | succ t' ih =>
          exact ⟨step_boundary_arm_invariant (by omega) (by omega) (hchain t') ih.1,
                 step_allFacesNonEmpty (hchain t') ih.2⟩
      exact no_infinite_chain_of_wf brussels11_wellFounded
        (fun t => ⟨f t, hinv t⟩) (fun t => hchain t)

end Sprouts.Termination
