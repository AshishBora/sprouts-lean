/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Exact Planar Sprouts Semantics, Termination, Bisimulation & Algebraic Laws

Zero-dependency Lean 4 formalization of:
1. Planar Sprouts vertex/boundary/region/position representation and initial position `startPos n`.
2. Exact raw planar Sprouts transition relation `RawStep : Pos → Pos → Prop`
   (Kind I `merge`, Kind IIa `selfLoop`, Kind IIb `sameSplit`).
3. Unconditional well-foundedness (`RawStep_lives_lt`, `wf_RawStep`) via `totalLives`.
4. Exact game-theoretic semantics: `NormalWin`, `MisereWin`, and Sprague–Grundy nimber `HasNimber`
   with existence, uniqueness, and `NormalWin p ↔ ¬ HasNimber p 0`.
5. Strong bisimulation (`Bisim`, `PosBisim`), equivalence & invariance properties,
   region permutation invariance (`posBisim_perm_regions`), congruence under disjoint `++`,
   Sprague–Grundy disjunctive sum (`hasNimber_append_disjoint`), identical-land cancellation
   (`hasNimber_self_cancel`), and universal misère `*-pair` cancellation (`misereWin_star_pair`).
-/

namespace Sprouts.PlanarSemantics

/-! ### 1. Data Types & Initial Positions -/

/-- Vertex encoding:
- `0` (`vTHREE`) = 3-life isolated spot
- `1` (`vTWO`) = 2-life vertex
- `2` (`vLONE`) = lone 1-life vertex
- `v ≥ 3` = paired 1-life vertex with identifier `v` -/
abbrev Vertex := Nat

def vTHREE : Vertex := 0
def vTWO   : Vertex := 1
def vLONE  : Vertex := 2

abbrev Boundary := List Vertex
abbrev Region := List Boundary
abbrev Pos := List Region

/-- Standard starting position of `n`-spot planar Sprouts: one region with `n` isolated spots `[0]`. -/
def startPos (n : Nat) : Pos := [List.replicate n [0]]

/-! ### 2. Exact Raw Planar Sprouts Transition Relation -/

/-- Paired 1-life vertices (`v ≥ 3`) occurring in a boundary. -/
def boundaryPairedVerts (b : Boundary) : List Nat := b.filter (· ≥ 3)

/-- Paired 1-life vertices (`v ≥ 3`) occurring in a region. -/
def regionPairedVerts (r : Region) : List Nat := r.flatMap boundaryPairedVerts

/-- Paired 1-life vertices (`v ≥ 3`) occurring in a position. -/
def pairedVerts (p : Pos) : List Nat := p.flatMap regionPairedVerts

/-- `w` is a fresh paired vertex ID for position `p`. -/
def FreshIn (w : Nat) (p : Pos) : Prop := w ≥ 3 ∧ w ∉ pairedVerts p

/-- Remove dead paired vertices from a boundary. -/
def removeDeadBoundary (dead : List Nat) (b : Boundary) : Boundary :=
  b.filter (fun v => !dead.contains v)

/-- Remove dead paired vertices from a region. -/
def removeDeadRegion (dead : List Nat) (r : Region) : Region :=
  r.map (removeDeadBoundary dead)

/-- Remove dead paired vertices from every boundary of every region in `p`. -/
def removeDead (dead : List Nat) (p : Pos) : Pos :=
  p.map (removeDeadRegion dead)

/-- Order-preserving bipartition of a list into two sublists. -/
inductive Bipartition {α : Type} : List α → List α → List α → Prop where
  | nil : Bipartition [] [] []
  | left {x : α} {xs l r : List α} : Bipartition xs l r → Bipartition (x :: xs) (x :: l) r
  | right {x : α} {xs l r : List α} : Bipartition xs l r → Bipartition (x :: xs) l (x :: r)

/-- Boundary walk and newly dead paired vertices for one endpoint of a Kind I (`merge`) move. -/
def walkMerge (u : Vertex) (pre suf : Boundary) (uNew : Vertex) : Boundary × List Nat :=
  if u = 0 then ([1], [])
  else if u = 1 then (uNew :: suf ++ pre ++ [uNew], [])
  else if u = 2 then (suf ++ pre, [])
  else (suf ++ pre, [u])

/-- Kept endpoint vertex and newly dead paired vertices for one endpoint of a Kind IIb (`sameSplit`) move. -/
def splitKeep (u : Vertex) (uNew : Vertex) : Boundary × List Nat :=
  if u = 1 then ([uNew], [])
  else if u ≥ 3 then ([], [u])
  else ([], [])

/-- Exact raw planar Sprouts transition relation:
- `merge` (Kind I): connect `u` on boundary `bp` to `v` on a distinct boundary `bq` of the same region.
- `selfLoop` (Kind IIa): connect `u ∈ {0, 1}` to itself on boundary `bp`, splitting the region and bipartitioning other boundaries.
- `sameSplit` (Kind IIb): connect distinct occurrences `u, v` on the same boundary `bp`, splitting the region and bipartitioning other boundaries. -/
inductive RawStep : Pos → Pos → Prop where
  | merge (rPre rSuf : Pos) (bPre bMid bSuf : Region)
      (pPre pSuf qPre qSuf : Boundary) (u v c uNew vNew : Vertex)
      (hu0 : u = 0 → pPre = [] ∧ pSuf = [])
      (hv0 : v = 0 → qPre = [] ∧ qSuf = [])
      (hneq : ¬ (u ≥ 3 ∧ u = v))
      (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (hvNew : FreshIn vNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (hcu : c ≠ uNew) (hcv : c ≠ vNew) (huv : uNew ≠ vNew) :
      RawStep
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf)
        (let (walkP, deadP) := walkMerge u pPre pSuf uNew
         let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
         let merged := walkP ++ [c] ++ walkQ ++ [c]
         removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf))
  | selfLoop (rPre rSuf : Pos) (bPre bSuf o1 o2 : Region)
      (pPre pSuf : Boundary) (u c uNew : Vertex)
      (hu : u = 0 ∨ u = 1)
      (hu0 : u = 0 → pPre = [] ∧ pSuf = [])
      (hbip : Bipartition (bPre ++ bSuf) o1 o2)
      (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf))
      (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf))
      (hcu : c ≠ uNew) :
      RawStep
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf)
        (let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
         let b2 := if u = 0 then [uNew, c] else [c]
         rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
  | sameSplit (rPre rSuf : Pos) (bPre bSuf o1 o2 : Region)
      (pPre pMid pSuf : Boundary) (u v c uNew vNew : Vertex)
      (hu0 : u ≠ 0) (hv0 : v ≠ 0)
      (hneq : ¬ (u ≥ 3 ∧ u = v))
      (hbip : Bipartition (bPre ++ bSuf) o1 o2)
      (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (hvNew : FreshIn vNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (hcu : c ≠ uNew) (hcv : c ≠ vNew) (huv : uNew ≠ vNew) :
      RawStep
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf)
        (let (uKeep, deadU) := splitKeep u uNew
         let (vKeep, deadV) := splitKeep v vNew
         let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
         let b2 := uKeep ++ pMid ++ vKeep ++ [c]
         removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf))

/-! ### 3. Unconditional Well-Foundedness via `totalLives` -/

/-- Deduplicate a list of natural numbers (preserving membership and order of last occurrence). -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- Local lives contributed by a single vertex (`0 ↦ 3`, `1 ↦ 2`, `2 ↦ 1`, `v ≥ 3 ↦ 0`). -/
def localVertexLives (v : Vertex) : Nat :=
  if v = 0 then 3 else if v = 1 then 2 else if v = 2 then 1 else 0

/-- Sum of local lives in a boundary. -/
def localBoundaryLives : Boundary → Nat
  | [] => 0
  | v :: vs => localVertexLives v + localBoundaryLives vs

/-- Sum of local lives in a region. -/
def localRegionLives : Region → Nat
  | [] => 0
  | b :: bs => localBoundaryLives b + localRegionLives bs

/-- Sum of local lives in a position. -/
def localPosLives : Pos → Nat
  | [] => 0
  | r :: rs => localRegionLives r + localPosLives rs

/-- Total lives in a position: local lives (`0 ↦ 3`, `1 ↦ 2`, `2 ↦ 1`) plus the number of
distinct paired 1-life vertices (`v ≥ 3`). -/
def totalLives (p : Pos) : Nat :=
  localPosLives p + (dedup (pairedVerts p)).length

/-! #### 3.1 Core List, `dedup`, and `pairedVerts` Helper Lemmas -/

private theorem not_contains_iff_not_mem {l : List Nat} {x : Nat} :
    (!l.contains x) = true ↔ x ∉ l := by
  simp only [Bool.not_eq_true']
  constructor
  · intro h hm
    have := List.contains_iff_mem.mpr hm
    rw [h] at this
    cases this
  · intro h
    cases hc : l.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) h

private theorem list_map_eq_self {α : Type} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a List.mem_cons_self]
    exact congrArg (a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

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
    (hsub : ∀ x ∈ l1, x ∈ l2) : (dedup l1).length ≤ (dedup l2).length := by
  apply nodup_length_le_of_subset (nodup_dedup l1)
  intro x hx
  exact mem_dedup.mpr (hsub x (mem_dedup.mp hx))

private theorem dedup_append_length_le (l1 l2 : List Nat) :
    (dedup (l1 ++ l2)).length ≤ l1.length + (dedup l2).length := by
  induction l1 with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, dedup, List.length_cons]
    split
    · omega
    · simp only [List.length_cons]; omega

private theorem dedup_append_disjoint_length {d l : List Nat}
    (hnd : d.Nodup) (hdisj : ∀ x ∈ d, x ∉ l) :
    (dedup (d ++ l)).length = d.length + (dedup l).length := by
  induction d with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ as ++ l := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnd.1 h1
      · exact hdisj a List.mem_cons_self h2
    simp only [List.cons_append, dedup, ha_not, ↓reduceIte, List.length_cons]
    have hih := ih hnd.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    omega

private theorem dedup_delta_bound {l1 l2 dead added : List Nat}
    (hnd : dead.Nodup)
    (hdead_in : ∀ d ∈ dead, d ∈ l2)
    (hdead_out : ∀ d ∈ dead, d ∉ l1)
    (hsub : ∀ x ∈ l1, x ∈ added ∨ x ∈ l2) :
    (dedup l1).length + dead.length ≤ (dedup l2).length + added.length := by
  have h1 : (dedup (dead ++ l1)).length = dead.length + (dedup l1).length :=
    dedup_append_disjoint_length hnd hdead_out
  have h2 : (dedup (dead ++ l1)).length ≤ (dedup (added ++ l2)).length := by
    apply dedup_length_le_of_subset
    intro x hx
    rcases List.mem_append.mp hx with hd | hl
    · exact List.mem_append_right added (hdead_in x hd)
    · rcases hsub x hl with ha | hl2
      · exact List.mem_append_left l2 ha
      · exact List.mem_append_right added hl2
  have h3 : (dedup (added ++ l2)).length ≤ added.length + (dedup l2).length :=
    dedup_append_length_le added l2
  omega

private theorem mem_boundaryPairedVerts_iff {v : Nat} {b : Boundary} :
    v ∈ boundaryPairedVerts b ↔ v ∈ b ∧ v ≥ 3 := by
  simp [boundaryPairedVerts]

private theorem mem_regionPairedVerts_iff {v : Nat} {r : Region} :
    v ∈ regionPairedVerts r ↔ ∃ b ∈ r, v ∈ b ∧ v ≥ 3 := by
  simp [regionPairedVerts, mem_boundaryPairedVerts_iff]

theorem mem_pairedVerts_iff {v : Nat} {p : Pos} :
    v ∈ pairedVerts p ↔ ∃ r ∈ p, ∃ b ∈ r, v ∈ b ∧ v ≥ 3 := by
  simp [pairedVerts, mem_regionPairedVerts_iff]

private theorem pairedVerts_append (p q : Pos) :
    pairedVerts (p ++ q) = pairedVerts p ++ pairedVerts q := by
  simp [pairedVerts, List.flatMap_append]

private theorem mem_pairedVerts_removeDead_iff {dead : List Nat} {p : Pos} {v : Nat} :
    v ∈ pairedVerts (removeDead dead p) ↔ v ∈ pairedVerts p ∧ v ∉ dead := by
  rw [mem_pairedVerts_iff, mem_pairedVerts_iff]
  constructor
  · rintro ⟨r', hr', b', hb', hvb', hv3⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨hvb, hnd⟩ := List.mem_filter.mp hvb'
    exact ⟨⟨r, hr, b, hb, hvb, hv3⟩, not_contains_iff_not_mem.mp hnd⟩
  · rintro ⟨⟨r, hr, b, hb, hvb, hv3⟩, hnd⟩
    refine ⟨removeDeadRegion dead r, List.mem_map_of_mem hr,
      removeDeadBoundary dead b, List.mem_map_of_mem hb, ?_, hv3⟩
    exact List.mem_filter.mpr ⟨hvb, not_contains_iff_not_mem.mpr hnd⟩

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

private theorem localPosLives_append (p1 p2 : Pos) :
    localPosLives (p1 ++ p2) = localPosLives p1 + localPosLives p2 := by
  induction p1 with
  | nil => simp [localPosLives]
  | cons r rs ih => simp [localPosLives, ih, Nat.add_assoc]

private theorem localVertexLives_ge3 {v : Nat} (h : v ≥ 3) : localVertexLives v = 0 := by
  unfold localVertexLives
  have h0 : v ≠ 0 := by omega
  have h1 : v ≠ 1 := by omega
  have h2 : v ≠ 2 := by omega
  simp [h0, h1, h2]

private theorem localBoundaryLives_removeDead {dead : List Nat}
    (hdead : ∀ d ∈ dead, d ≥ 3) (b : Boundary) :
    localBoundaryLives (removeDeadBoundary dead b) = localBoundaryLives b := by
  induction b with
  | nil => rfl
  | cons v vs ih =>
    simp only [removeDeadBoundary, List.filter_cons]
    cases h : (!dead.contains v) with
    | true =>
      simp only [localBoundaryLives]
      exact congrArg (localVertexLives v + ·) ih
    | false =>
      have hv_in : v ∈ dead := by
        have hc : dead.contains v = true := by
          cases hc' : dead.contains v
          · rw [hc'] at h; cases h
          · rfl
        exact List.contains_iff_mem.mp hc
      have hv3 : v ≥ 3 := hdead v hv_in
      have hlv : localVertexLives v = 0 := localVertexLives_ge3 hv3
      simp only [localBoundaryLives, hlv, Nat.zero_add]
      exact ih

private theorem localRegionLives_removeDead {dead : List Nat}
    (hdead : ∀ d ∈ dead, d ≥ 3) (r : Region) :
    localRegionLives (removeDeadRegion dead r) = localRegionLives r := by
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [removeDeadRegion, List.map_cons, localRegionLives]
    rw [localBoundaryLives_removeDead hdead b]
    exact congrArg (localBoundaryLives b + ·) ih

private theorem localPosLives_removeDead {dead : List Nat}
    (hdead : ∀ d ∈ dead, d ≥ 3) (p : Pos) :
    localPosLives (removeDead dead p) = localPosLives p := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [removeDead, List.map_cons, localPosLives]
    rw [localRegionLives_removeDead hdead r]
    exact congrArg (localRegionLives r + ·) ih

private theorem bipartition_localRegionLives {bs o1 o2 : Region} (h : Bipartition bs o1 o2) :
    localRegionLives o1 + localRegionLives o2 = localRegionLives bs := by
  induction h with
  | nil => simp [localRegionLives]
  | left _ ih => simp [localRegionLives]; omega
  | right _ ih => simp [localRegionLives]; omega

private theorem bipartition_mem_iff {α : Type} {bs o1 o2 : List α} (h : Bipartition bs o1 o2) (x : α) :
    x ∈ o1 ∨ x ∈ o2 ↔ x ∈ bs := by
  induction h with
  | nil => simp
  | left _ ih =>
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | h1) | h2)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp (Or.inl h1))
      · exact Or.inr (ih.mp (Or.inr h2))
    · rintro (rfl | hxs)
      · exact Or.inl (Or.inl rfl)
      · rcases ih.mpr hxs with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
  | right _ ih =>
    simp only [List.mem_cons]
    constructor
    · rintro (h1 | (rfl | h2))
      · exact Or.inr (ih.mp (Or.inl h1))
      · exact Or.inl rfl
      · exact Or.inr (ih.mp (Or.inr h2))
    · rintro (rfl | hxs)
      · exact Or.inr (Or.inl rfl)
      · rcases ih.mpr hxs with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)

/-! #### 3.2 Proof of `RawStep_lives_lt` and `wf_RawStep` -/

private theorem walkMerge_props (u : Nat) (pre suf : Boundary) (uNew : Nat)
    (hu0 : u = 0 → pre = [] ∧ suf = []) (huNew : uNew ≥ 3) :
    let (w, dead) := walkMerge u pre suf uNew
    let added : List Nat := if u = 1 then [uNew] else []
    (∀ d ∈ dead, d = u ∧ d ≥ 3) ∧
    (∀ x ∈ w, x ≥ 3 → x ∈ added ∨ x ∈ pre ∨ x ∈ suf) ∧
    localBoundaryLives w + added.length + 1 =
      localBoundaryLives pre + localVertexLives u + localBoundaryLives suf + dead.length := by
  by_cases h0 : u = 0
  · subst h0
    obtain ⟨rfl, rfl⟩ := hu0 rfl
    simp [walkMerge, localBoundaryLives, localVertexLives]
  · by_cases h1 : u = 1
    · subst h1
      have hlu : localVertexLives uNew = 0 := localVertexLives_ge3 huNew
      have hlv1 : localVertexLives 1 = 2 := rfl
      simp only [walkMerge, h0, ↓reduceIte]
      refine ⟨(fun _ h => by cases h), ?_, ?_⟩
      · intro x hx _
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with ((rfl | h2) | h3) | rfl
        · left; simp
        · right; right; exact h2
        · right; left; exact h3
        · left; simp
      · simp [localBoundaryLives, localBoundaryLives_append, hlu, hlv1]; omega
    · by_cases h2 : u = 2
      · subst h2
        have hlv2 : localVertexLives 2 = 1 := rfl
        simp only [walkMerge, h0, h1, ↓reduceIte]
        refine ⟨(fun _ h => by cases h), ?_, ?_⟩
        · intro x hx _
          rcases List.mem_append.mp hx with hs | hp
          · right; right; exact hs
          · right; left; exact hp
        · simp [localBoundaryLives_append, hlv2]; omega
      · have hu3 : u ≥ 3 := by omega
        have hlu : localVertexLives u = 0 := localVertexLives_ge3 hu3
        simp only [walkMerge, h0, h1, h2, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          exact ⟨hd, hd ▸ hu3⟩
        · intro x hx _
          rcases List.mem_append.mp hx with hs | hp
          · right; right; exact hs
          · right; left; exact hp
        · simp [localBoundaryLives_append, hlu]; omega

private theorem walkMerge_dead_nodup (u : Vertex) (pre suf : Boundary) (uNew : Vertex) :
    (walkMerge u pre suf uNew).2.Nodup := by
  unfold walkMerge
  by_cases h0 : u = 0
  · simp [h0]
  · by_cases h1 : u = 1
    · simp [h1]
    · by_cases h2 : u = 2
      · simp [h2]
      · simp [h0, h1, h2]

private theorem splitKeep_props (u uNew : Nat) (hu0 : u ≠ 0) (huNew : uNew ≥ 3) :
    let (keep, dead) := splitKeep u uNew
    let added : List Nat := if u = 1 then [uNew] else []
    (∀ d ∈ dead, d = u ∧ d ≥ 3) ∧
    (∀ x ∈ keep, x ≥ 3 → x ∈ added) ∧
    localBoundaryLives keep = 0 ∧
    dead.length + localVertexLives u = added.length + 1 := by
  by_cases h1 : u = 1
  · subst h1
    have hlu : localVertexLives uNew = 0 := localVertexLives_ge3 huNew
    have hlv1 : localVertexLives 1 = 2 := rfl
    simp [splitKeep, localBoundaryLives, hlu, hlv1]
  · by_cases h3 : u ≥ 3
    · have hlu : localVertexLives u = 0 := localVertexLives_ge3 h3
      simp [splitKeep, h1, h3, localBoundaryLives, hlu]
    · have h2 : u = 2 := by omega
      subst h2
      have hlv2 : localVertexLives 2 = 1 := rfl
      simp [splitKeep, localBoundaryLives, hlv2]

private theorem splitKeep_dead_nodup (u uNew : Vertex) :
    (splitKeep u uNew).2.Nodup := by
  unfold splitKeep
  by_cases h1 : u = 1
  · simp [h1]
  · by_cases h3 : u ≥ 3
    · simp [h1, h3]
    · simp [h1, h3]

/-- Every legal planar Sprouts move strictly decreases `totalLives`. -/
theorem RawStep_lives_lt {p q : Pos} (h : RawStep p q) : totalLives q < totalLives p := by
  cases h with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew hu0 hv0 hneq hc huNew hvNew _ _ _ =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
    let p0 : Pos := rPre ++ reg0 :: rSuf
    let wp := walkMerge u pPre pSuf uNew
    let wq := walkMerge v qPre qSuf vNew
    let merged := wp.1 ++ [c] ++ wq.1 ++ [c]
    let dead := wp.2 ++ wq.2
    let addedP : List Nat := if u = 1 then [uNew] else []
    let addedQ : List Nat := if v = 1 then [vNew] else []
    let added : List Nat := c :: (addedP ++ addedQ)
    have hP := walkMerge_props u pPre pSuf uNew hu0 huNew.1
    have hQ := walkMerge_props v qPre qSuf vNew hv0 hvNew.1
    have hdead_ge3 : ∀ d ∈ dead, d ≥ 3 := by
      intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact (hP.1 d h1).2
      · exact (hQ.1 d h2).2
    have hdead_nd : dead.Nodup := by
      rw [List.nodup_append]
      refine ⟨walkMerge_dead_nodup u pPre pSuf uNew, walkMerge_dead_nodup v qPre qSuf vNew, ?_⟩
      intro x hx y hy hxy
      have hxu := (hP.1 x hx).1
      have hyv := (hQ.1 y hy).1
      have hx3 := (hP.1 x hx).2
      subst hxu; subst hyv; subst hxy
      exact hneq ⟨hx3, rfl⟩
    have hdead_in : ∀ d ∈ dead, d ∈ pairedVerts p0 := by
      intro d hd
      rw [mem_pairedVerts_iff]
      rcases List.mem_append.mp hd with h1 | h2
      · obtain ⟨rfl, hd3⟩ := hP.1 d h1
        exact ⟨reg0, by simp [p0], pPre ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
      · obtain ⟨rfl, hd3⟩ := hQ.1 d h2
        exact ⟨reg0, by simp [p0], qPre ++ [d] ++ qSuf, by simp [reg0], by simp, hd3⟩
    let q0 := removeDead dead (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)
    have hdead_out : ∀ d ∈ dead, d ∉ pairedVerts q0 := fun d hd hmem =>
      (mem_pairedVerts_removeDead_iff.mp hmem).2 hd
    have hsub : ∀ x ∈ pairedVerts q0, x ∈ added ∨ x ∈ pairedVerts p0 := by
      intro x hx
      have hx' := (mem_pairedVerts_removeDead_iff.mp hx).1
      rw [mem_pairedVerts_iff] at hx'
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := hx'
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hrPre | rfl | hrSuf
      · right; exact mem_pairedVerts_iff.mpr ⟨r, by simp [p0, hrPre], b, hb, hxb, hx3⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with ((hbPre | hbMid) | hbSuf) | rfl
        · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, hbPre], hxb, hx3⟩
        · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, hbMid], hxb, hx3⟩
        · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, hbSuf], hxb, hx3⟩
        · simp only [merged, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
          rcases hxb with ((hwp | rfl) | hwq) | rfl
          · rcases hP.2.1 x hwp hx3 with ha | hp | hs
            · left; exact List.mem_cons_of_mem c (List.mem_append_left addedQ ha)
            · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp], hx3⟩
            · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hs], hx3⟩
          · left; exact List.mem_cons_self
          · rcases hQ.2.1 x hwq hx3 with ha | hq | hs
            · left; exact List.mem_cons_of_mem c (List.mem_append_right addedP ha)
            · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq], hx3⟩
            · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hs], hx3⟩
          · left; exact List.mem_cons_self
      · right; exact mem_pairedVerts_iff.mpr ⟨r, by simp [p0, hrSuf], b, hb, hxb, hx3⟩
    have hdedup := dedup_delta_bound hdead_nd hdead_in hdead_out hsub
    have hlc : localVertexLives c = 0 := localVertexLives_ge3 hc.1
    have hloc_q : localPosLives q0 =
        localPosLives rPre + localRegionLives bPre + localRegionLives bMid + localRegionLives bSuf +
        localBoundaryLives wp.1 + localBoundaryLives wq.1 + localPosLives rSuf := by
      dsimp only [q0]
      rw [localPosLives_removeDead hdead_ge3]
      simp [localPosLives_append, localPosLives, localRegionLives_append, localRegionLives,
        merged, localBoundaryLives_append, localBoundaryLives, hlc]
      omega
    have hloc_p : localPosLives p0 =
        localPosLives rPre + localRegionLives bPre + localBoundaryLives pPre + localVertexLives u +
        localBoundaryLives pSuf + localRegionLives bMid + localBoundaryLives qPre + localVertexLives v +
        localBoundaryLives qSuf + localRegionLives bSuf + localPosLives rSuf := by
      simp [p0, reg0, localPosLives_append, localPosLives, localRegionLives_append, localRegionLives,
        localBoundaryLives_append, localBoundaryLives]
      omega
    have hlen_dead : dead.length = wp.2.length + wq.2.length := List.length_append
    have hlen_added : added.length = 1 + addedP.length + addedQ.length := by
      simp [added, List.length_cons, List.length_append]; omega
    have hP_eq : localBoundaryLives wp.1 + addedP.length + 1 =
        localBoundaryLives pPre + localVertexLives u + localBoundaryLives pSuf + wp.2.length := hP.2.2
    have hQ_eq : localBoundaryLives wq.1 + addedQ.length + 1 =
        localBoundaryLives qPre + localVertexLives v + localBoundaryLives qSuf + wq.2.length := hQ.2.2
    have hloc_diff : localPosLives q0 + addedP.length + addedQ.length + 2 =
        localPosLives p0 + dead.length := by
      rw [hloc_q, hloc_p, hlen_dead]
      omega
    unfold totalLives
    change localPosLives q0 + (dedup (pairedVerts q0)).length <
      localPosLives p0 + (dedup (pairedVerts p0)).length
    omega
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew _ =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf
    let p0 : Pos := rPre ++ reg0 :: rSuf
    let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
    let b2 := if u = 0 then [uNew, c] else [c]
    let q0 := rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf
    let added : List Nat := if u = 0 then [uNew, c] else [c]
    have hsub : ∀ x ∈ pairedVerts q0, x ∈ added ∨ x ∈ pairedVerts p0 := by
      intro x hx
      rw [mem_pairedVerts_iff] at hx
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := hx
      simp only [q0, List.mem_append, List.mem_cons] at hr
      rcases hr with hrPre | rfl | rfl | hrSuf
      · right; exact mem_pairedVerts_iff.mpr ⟨r, by simp [p0, hrPre], b, hb, hxb, hx3⟩
      · rcases List.mem_cons.mp hb with rfl | ho1
        · rcases hu with rfl | rfl
          · simp only [b1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
            left; rcases hxb with rfl | rfl <;> simp [added]
          · simp only [b1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hxb
            rcases hxb with (hs | hp) | rfl
            · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hs], hx3⟩
            · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hp], hx3⟩
            · left; simp [added]
        · have hb' : b ∈ bPre ++ bSuf := (bipartition_mem_iff hbip b).mp (Or.inl ho1)
          rcases List.mem_append.mp hb' with h1 | h2
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h1], hxb, hx3⟩
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h2], hxb, hx3⟩
      · rcases List.mem_cons.mp hb with rfl | ho2
        · rcases hu with rfl | rfl
          · simp only [b2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
            left; rcases hxb with rfl | rfl <;> simp [added]
          · simp only [b2, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
            subst hxb; left; simp [added]
        · have hb' : b ∈ bPre ++ bSuf := (bipartition_mem_iff hbip b).mp (Or.inr ho2)
          rcases List.mem_append.mp hb' with h1 | h2
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h1], hxb, hx3⟩
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h2], hxb, hx3⟩
      · right; exact mem_pairedVerts_iff.mpr ⟨r, by simp [p0, hrSuf], b, hb, hxb, hx3⟩
    have hdedup := dedup_delta_bound (dead := []) (added := added) List.nodup_nil
      (fun _ h => by cases h) (fun _ h => by cases h) hsub
    have hbip_loc := bipartition_localRegionLives hbip
    rw [localRegionLives_append] at hbip_loc
    have hlc : localVertexLives c = 0 := localVertexLives_ge3 hc.1
    have hluNew : localVertexLives uNew = 0 := localVertexLives_ge3 huNew.1
    have hlv0 : localVertexLives 0 = 3 := rfl
    have hlv1 : localVertexLives 1 = 2 := rfl
    unfold totalLives
    change localPosLives q0 + (dedup (pairedVerts q0)).length <
      localPosLives p0 + (dedup (pairedVerts p0)).length
    rcases hu with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hu0 rfl
      simp only [q0, p0, reg0, b1, b2, added, ↓reduceIte, localPosLives_append, localPosLives,
        localRegionLives_append, localRegionLives, localBoundaryLives_append, localBoundaryLives,
        hlv0, hlc, hluNew, List.length_nil, List.length_cons] at hdedup ⊢
      omega
    · simp only [q0, p0, reg0, b1, b2, added, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
        localPosLives_append, localPosLives, localRegionLives_append, localRegionLives,
        localBoundaryLives_append, localBoundaryLives, hlv1, hlc,
        List.length_nil, List.length_cons] at hdedup ⊢
      omega
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew hu0 hv0 hneq hbip hc huNew hvNew _ _ _ =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
    let p0 : Pos := rPre ++ reg0 :: rSuf
    let spU := splitKeep u uNew
    let spV := splitKeep v vNew
    let b1 := spV.1 ++ pSuf ++ pPre ++ spU.1 ++ [c]
    let b2 := spU.1 ++ pMid ++ spV.1 ++ [c]
    let dead := spU.2 ++ spV.2
    let addedU : List Nat := if u = 1 then [uNew] else []
    let addedV : List Nat := if v = 1 then [vNew] else []
    let added : List Nat := c :: (addedU ++ addedV)
    have hU := splitKeep_props u uNew hu0 huNew.1
    have hV := splitKeep_props v vNew hv0 hvNew.1
    have hdead_ge3 : ∀ d ∈ dead, d ≥ 3 := by
      intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact (hU.1 d h1).2
      · exact (hV.1 d h2).2
    have hdead_nd : dead.Nodup := by
      rw [List.nodup_append]
      refine ⟨splitKeep_dead_nodup u uNew, splitKeep_dead_nodup v vNew, ?_⟩
      intro x hx y hy hxy
      have hxu := (hU.1 x hx).1
      have hyv := (hV.1 y hy).1
      have hx3 := (hU.1 x hx).2
      subst hxu; subst hyv; subst hxy
      exact hneq ⟨hx3, rfl⟩
    have hdead_in : ∀ d ∈ dead, d ∈ pairedVerts p0 := by
      intro d hd
      rw [mem_pairedVerts_iff]
      rcases List.mem_append.mp hd with h1 | h2
      · obtain ⟨rfl, hd3⟩ := hU.1 d h1
        exact ⟨reg0, by simp [p0], pPre ++ [d] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp, hd3⟩
      · obtain ⟨rfl, hd3⟩ := hV.1 d h2
        exact ⟨reg0, by simp [p0], pPre ++ [u] ++ pMid ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
    let q0 := removeDead dead (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
    have hdead_out : ∀ d ∈ dead, d ∉ pairedVerts q0 := fun d hd hmem =>
      (mem_pairedVerts_removeDead_iff.mp hmem).2 hd
    have hsub : ∀ x ∈ pairedVerts q0, x ∈ added ∨ x ∈ pairedVerts p0 := by
      intro x hx
      have hx' := (mem_pairedVerts_removeDead_iff.mp hx).1
      rw [mem_pairedVerts_iff] at hx'
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := hx'
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hrPre | rfl | rfl | hrSuf
      · right; exact mem_pairedVerts_iff.mpr ⟨r, by simp [p0, hrPre], b, hb, hxb, hx3⟩
      · rcases List.mem_cons.mp hb with rfl | ho1
        · simp only [b1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
          rcases hxb with (((hvK | hsuf) | hpre) | huK) | rfl
          · left; exact List.mem_cons_of_mem c (List.mem_append_right addedU (hV.2.1 x hvK hx3))
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hsuf], hx3⟩
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hpre], hx3⟩
          · left; exact List.mem_cons_of_mem c (List.mem_append_left addedV (hU.2.1 x huK hx3))
          · left; exact List.mem_cons_self
        · have hb' : b ∈ bPre ++ bSuf := (bipartition_mem_iff hbip b).mp (Or.inl ho1)
          rcases List.mem_append.mp hb' with h1 | h2
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h1], hxb, hx3⟩
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h2], hxb, hx3⟩
      · rcases List.mem_cons.mp hb with rfl | ho2
        · simp only [b2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
          rcases hxb with ((huK | hmid) | hvK) | rfl
          · left; exact List.mem_cons_of_mem c (List.mem_append_left addedV (hU.2.1 x huK hx3))
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hmid], hx3⟩
          · left; exact List.mem_cons_of_mem c (List.mem_append_right addedU (hV.2.1 x hvK hx3))
          · left; exact List.mem_cons_self
        · have hb' : b ∈ bPre ++ bSuf := (bipartition_mem_iff hbip b).mp (Or.inr ho2)
          rcases List.mem_append.mp hb' with h1 | h2
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h1], hxb, hx3⟩
          · right; exact mem_pairedVerts_iff.mpr ⟨reg0, by simp [p0], b, by simp [reg0, h2], hxb, hx3⟩
      · right; exact mem_pairedVerts_iff.mpr ⟨r, by simp [p0, hrSuf], b, hb, hxb, hx3⟩
    have hdedup := dedup_delta_bound hdead_nd hdead_in hdead_out hsub
    have hbip_loc := bipartition_localRegionLives hbip
    rw [localRegionLives_append] at hbip_loc
    have hlc : localVertexLives c = 0 := localVertexLives_ge3 hc.1
    have hloc_q : localPosLives q0 =
        localPosLives rPre + localBoundaryLives pSuf + localBoundaryLives pPre +
        localBoundaryLives pMid + localRegionLives o1 + localRegionLives o2 + localPosLives rSuf := by
      dsimp only [q0]
      rw [localPosLives_removeDead hdead_ge3]
      simp [localPosLives_append, localPosLives, localRegionLives, b1, b2, spU, spV,
        localBoundaryLives_append, localBoundaryLives, hlc]
      omega
    have hloc_p : localPosLives p0 =
        localPosLives rPre + localRegionLives bPre + localBoundaryLives pPre + localVertexLives u +
        localBoundaryLives pMid + localVertexLives v + localBoundaryLives pSuf +
        localRegionLives bSuf + localPosLives rSuf := by
      simp [p0, reg0, localPosLives_append, localPosLives, localRegionLives_append, localRegionLives,
        localBoundaryLives_append, localBoundaryLives]
      omega
    have hlen_dead : dead.length = spU.2.length + spV.2.length := List.length_append
    have hlen_added : added.length = 1 + addedU.length + addedV.length := by
      simp [added, List.length_cons, List.length_append]; omega
    have hU_eq : spU.2.length + localVertexLives u = addedU.length + 1 := hU.2.2.2
    have hV_eq : spV.2.length + localVertexLives v = addedV.length + 1 := hV.2.2.2
    unfold totalLives
    change localPosLives q0 + (dedup (pairedVerts q0)).length <
      localPosLives p0 + (dedup (pairedVerts p0)).length
    omega

/-- Unconditional well-foundedness of `RawStep`. -/
theorem wf_RawStep : WellFounded (fun q p => RawStep p q) :=
  Subrelation.wf (fun h => RawStep_lives_lt h) (InvImage.wf totalLives Nat.lt_wfRel.wf)

/-! ### 4. Exact Game-Theoretic Semantics (Normal, Misère, Sprague–Grundy Nimber) -/

/-- Normal-play winning predicate: current player wins iff there is a move to a losing position. -/
def NormalWin : Pos → Prop :=
  WellFounded.fix wf_RawStep fun p ih =>
    ∃ q, ∃ h : RawStep p q, ¬ ih q h

theorem normalWin_iff (p : Pos) : NormalWin p ↔ ∃ q, RawStep p q ∧ ¬ NormalWin q := by
  have heq : NormalWin p = (∃ q, ∃ _ : RawStep p q, ¬ NormalWin q) :=
    WellFounded.fix_eq wf_RawStep (fun p ih => ∃ q, ∃ h : RawStep p q, ¬ ih q h) p
  rw [heq]
  exact ⟨fun ⟨q, h, hnw⟩ => ⟨q, h, hnw⟩, fun ⟨q, h, hnw⟩ => ⟨q, h, hnw⟩⟩

/-- Misère-play winning predicate: current player wins iff the position is terminal or has a move to a losing position. -/
def MisereWin : Pos → Prop :=
  WellFounded.fix wf_RawStep fun p ih =>
    (∀ q, ¬ RawStep p q) ∨ ∃ q, ∃ h : RawStep p q, ¬ ih q h

theorem misereWin_iff (p : Pos) :
    MisereWin p ↔ (∀ q, ¬ RawStep p q) ∨ ∃ q, RawStep p q ∧ ¬ MisereWin q := by
  have heq : MisereWin p = ((∀ q, ¬ RawStep p q) ∨ ∃ q, ∃ _ : RawStep p q, ¬ MisereWin q) :=
    WellFounded.fix_eq wf_RawStep (fun p ih => (∀ q, ¬ RawStep p q) ∨ ∃ q, ∃ h : RawStep p q, ¬ ih q h) p
  rw [heq]
  constructor
  · rintro (ht | ⟨q, h, hmw⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨q, h, hmw⟩
  · rintro (ht | ⟨q, h, hmw⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨q, h, hmw⟩

/-- Exact Sprague–Grundy nimber predicate `HasNimber p g`. -/
def HasNimber : Pos → Nat → Prop :=
  WellFounded.fix wf_RawStep fun p ih g =>
    (∀ g' < g, ∃ q, ∃ h : RawStep p q, ih q h g') ∧
    (∀ q, ∀ h : RawStep p q, ¬ ih q h g)

theorem hasNimber_iff (p : Pos) (g : Nat) :
    HasNimber p g ↔
      (∀ g' < g, ∃ q, RawStep p q ∧ HasNimber q g') ∧
      (∀ q, RawStep p q → ¬ HasNimber q g) := by
  have heq : HasNimber p = (fun g =>
      (∀ g' < g, ∃ q, ∃ _ : RawStep p q, HasNimber q g') ∧
      (∀ q, ∀ _ : RawStep p q, ¬ HasNimber q g)) :=
    WellFounded.fix_eq (C := fun _ => Nat → Prop) wf_RawStep (fun p ih g =>
      (∀ g' < g, ∃ q, ∃ h : RawStep p q, ih q h g') ∧
      (∀ q, ∀ h : RawStep p q, ¬ ih q h g)) p
  rw [heq]
  constructor
  · rintro ⟨hcov, hav⟩
    exact ⟨fun g' hg' => let ⟨q, h, hq⟩ := hcov g' hg'; ⟨q, h, hq⟩, fun q h => hav q h⟩
  · rintro ⟨hcov, hav⟩
    exact ⟨fun g' hg' => let ⟨q, h, hq⟩ := hcov g' hg'; ⟨q, h, hq⟩, fun q h => hav q h⟩

theorem hasNimber_unique {p : Pos} {g₁ g₂ : Nat}
    (h1 : HasNimber p g₁) (h2 : HasNimber p g₂) : g₁ = g₂ := by
  rw [hasNimber_iff] at h1 h2
  by_cases hlt : g₁ < g₂
  · obtain ⟨q, hstep, hq⟩ := h2.1 g₁ hlt
    exact absurd hq (h1.2 q hstep)
  · by_cases hgt : g₂ < g₁
    · obtain ⟨q, hstep, hq⟩ := h1.1 g₂ hgt
      exact absurd hq (h2.2 q hstep)
    · omega

theorem normalWin_iff_not_nimber_zero (p : Pos) : NormalWin p ↔ ¬ HasNimber p 0 := by
  induction p using wf_RawStep.induction with
  | h p ih =>
    rw [normalWin_iff, hasNimber_iff]
    constructor
    · rintro ⟨q, hstep, hnw⟩ ⟨_, hav⟩
      exact hnw ((ih q hstep).mpr (hav q hstep))
    · intro hnot
      have hne : ¬ (∀ q, RawStep p q → ¬ HasNimber q 0) :=
        fun hall => hnot ⟨fun g' hg' => by omega, hall⟩
      exact Classical.byContradiction fun hno =>
        hne fun q hstep =>
          (ih q hstep).mp (Classical.byContradiction fun hq => hno ⟨q, hstep, hq⟩)

/-! ### 5. Bisimulation, Renaming, Nimber Existence & Algebraic Theorems -/

/-! #### 5.1 Strong Bisimulation (`Bisim` & `PosBisim`) -/

/-- Strong bisimulation relation with respect to `RawStep`. -/
def Bisim (R : Pos → Pos → Prop) : Prop :=
  (∀ p q p', R p q → RawStep p p' → ∃ q', RawStep q q' ∧ R p' q') ∧
  (∀ p q q', R p q → RawStep q q' → ∃ p', RawStep p p' ∧ R p' q')

/-- Two positions are bisimilar if related by some strong bisimulation. -/
def PosBisim (p q : Pos) : Prop := ∃ R, Bisim R ∧ R p q

theorem PosBisim.refl (p : Pos) : PosBisim p p :=
  ⟨Eq, ⟨fun _ _ p' h hs => ⟨p', h ▸ hs, rfl⟩, fun _ _ q' h hs => ⟨q', h.symm ▸ hs, rfl⟩⟩, rfl⟩

theorem PosBisim.symm {p q : Pos} (h : PosBisim p q) : PosBisim q p := by
  obtain ⟨R, ⟨hf, hb⟩, hR⟩ := h
  exact ⟨fun a b => R b a, ⟨fun a b a' hba haa' => hb b a a' hba haa',
    fun a b b' hba hbb' => hf b a b' hba hbb'⟩, hR⟩

theorem PosBisim.trans {p q r : Pos} (h1 : PosBisim p q) (h2 : PosBisim q r) : PosBisim p r := by
  obtain ⟨R1, ⟨hf1, hb1⟩, hR1⟩ := h1
  obtain ⟨R2, ⟨hf2, hb2⟩, hR2⟩ := h2
  refine ⟨fun a c => ∃ b, R1 a b ∧ R2 b c, ⟨?_, ?_⟩, q, hR1, hR2⟩
  · rintro a c a' ⟨b, hab, hbc⟩ haa'
    obtain ⟨b', hbb', ha'b'⟩ := hf1 a b a' hab haa'
    obtain ⟨c', hcc', hb'c'⟩ := hf2 b c b' hbc hbb'
    exact ⟨c', hcc', b', ha'b', hb'c'⟩
  · rintro a c c' ⟨b, hab, hbc⟩ hcc'
    obtain ⟨b', hbb', hb'c'⟩ := hb2 b c c' hbc hcc'
    obtain ⟨a', haa', ha'b'⟩ := hb1 a b b' hab hbb'
    exact ⟨a', haa', b', ha'b', hb'c'⟩

theorem PosBisim.preserves_normalWin {p q : Pos} (h : PosBisim p q) :
    NormalWin p ↔ NormalWin q := by
  induction p using wf_RawStep.induction generalizing q with
  | h p ih =>
    obtain ⟨R, ⟨hf, hb⟩, hR⟩ := h
    rw [normalWin_iff, normalWin_iff]
    constructor
    · rintro ⟨p', hpp', hnw⟩
      obtain ⟨q', hqq', hR'⟩ := hf p q p' hR hpp'
      exact ⟨q', hqq', fun hq' => hnw ((ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mpr hq')⟩
    · rintro ⟨q', hqq', hnw⟩
      obtain ⟨p', hpp', hR'⟩ := hb p q q' hR hqq'
      exact ⟨p', hpp', fun hp' => hnw ((ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mp hp')⟩

theorem PosBisim.preserves_misereWin {p q : Pos} (h : PosBisim p q) :
    MisereWin p ↔ MisereWin q := by
  induction p using wf_RawStep.induction generalizing q with
  | h p ih =>
    obtain ⟨R, ⟨hf, hb⟩, hR⟩ := h
    rw [misereWin_iff, misereWin_iff]
    constructor
    · rintro (ht | ⟨p', hpp', hmw⟩)
      · left
        intro q' hqq'
        obtain ⟨p', hpp', _⟩ := hb p q q' hR hqq'
        exact ht p' hpp'
      · right
        obtain ⟨q', hqq', hR'⟩ := hf p q p' hR hpp'
        exact ⟨q', hqq', fun hq' => hmw ((ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mpr hq')⟩
    · rintro (ht | ⟨q', hqq', hmw⟩)
      · left
        intro p' hpp'
        obtain ⟨q', hqq', _⟩ := hf p q p' hR hpp'
        exact ht q' hqq'
      · right
        obtain ⟨p', hpp', hR'⟩ := hb p q q' hR hqq'
        exact ⟨p', hpp', fun hp' => hmw ((ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mp hp')⟩

theorem PosBisim.preserves_hasNimber {p q : Pos} {g : Nat} (h : PosBisim p q) :
    HasNimber p g ↔ HasNimber q g := by
  induction p using wf_RawStep.induction generalizing q g with
  | h p ih =>
    obtain ⟨R, ⟨hf, hb⟩, hR⟩ := h
    rw [hasNimber_iff, hasNimber_iff]
    constructor
    · rintro ⟨hcov, hav⟩
      refine ⟨?_, ?_⟩
      · intro g' hg'
        obtain ⟨p', hpp', hp'⟩ := hcov g' hg'
        obtain ⟨q', hqq', hR'⟩ := hf p q p' hR hpp'
        exact ⟨q', hqq', (ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mp hp'⟩
      · intro q' hqq' hq'
        obtain ⟨p', hpp', hR'⟩ := hb p q q' hR hqq'
        exact hav p' hpp' ((ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mpr hq')
    · rintro ⟨hcov, hav⟩
      refine ⟨?_, ?_⟩
      · intro g' hg'
        obtain ⟨q', hqq', hq'⟩ := hcov g' hg'
        obtain ⟨p', hpp', hR'⟩ := hb p q q' hR hqq'
        exact ⟨p', hpp', (ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mpr hq'⟩
      · intro p' hpp' hp'
        obtain ⟨q', hqq', hR'⟩ := hf p q p' hR hpp'
        exact hav q' hqq' ((ih p' hpp' ⟨R, ⟨hf, hb⟩, hR'⟩).mp hp')

/-! #### 5.2 Paired-Vertex Renaming Invariance -/

/-- Bijection on vertex IDs fixing `0`, `1`, and `2`. -/
structure VertPerm where
  toFun : Nat → Nat
  invFun : Nat → Nat
  fix_lt3 : ∀ x, x < 3 → toFun x = x
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

private def VertPerm.inj (π : VertPerm) {x y : Nat} (h : π.toFun x = π.toFun y) : x = y := by
  have := congrArg π.invFun h
  simpa [π.left_inv] using this

private def VertPerm.symm (π : VertPerm) : VertPerm where
  toFun := π.invFun
  invFun := π.toFun
  fix_lt3 := fun x hx => by
    have h := congrArg π.invFun (π.fix_lt3 x hx)
    simpa [π.left_inv] using h.symm
  left_inv := π.right_inv
  right_inv := π.left_inv

private def VertPerm.comp (π2 π1 : VertPerm) : VertPerm where
  toFun := fun x => π2.toFun (π1.toFun x)
  invFun := fun x => π1.invFun (π2.invFun x)
  fix_lt3 := fun x hx => by rw [π1.fix_lt3 x hx, π2.fix_lt3 x hx]
  left_inv := fun x => by simp [π2.left_inv, π1.left_inv]
  right_inv := fun x => by simp [π1.right_inv, π2.right_inv]

private def swapNat (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private def swapPerm (a b : Nat) (ha : a ≥ 3) (hb : b ≥ 3) : VertPerm where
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

private theorem VertPerm.ge3_iff (π : VertPerm) (x : Nat) : π.toFun x ≥ 3 ↔ x ≥ 3 := by
  constructor
  · intro h
    exact Classical.byContradiction fun hlt => by
      have hx : x < 3 := by omega
      rw [π.fix_lt3 x hx] at h
      omega
  · intro h
    exact Classical.byContradiction fun hlt => by
      have hfx : π.toFun x < 3 := by omega
      have h1 := π.symm.fix_lt3 (π.toFun x) hfx
      simp only [VertPerm.symm, π.left_inv] at h1
      omega

private theorem VertPerm.eq_const_iff (π : VertPerm) {k : Nat} (hk : k < 3) (x : Nat) :
    π.toFun x = k ↔ x = k := by
  constructor
  · intro h; exact π.inj (h.trans (π.fix_lt3 k hk).symm)
  · intro h; rw [h]; exact π.fix_lt3 k hk

private def renameBoundary (f : Nat → Nat) (b : Boundary) : Boundary := b.map f
private def renameRegion (f : Nat → Nat) (r : Region) : Region := r.map (renameBoundary f)
private def renamePos (f : Nat → Nat) (p : Pos) : Pos := p.map (renameRegion f)

private theorem renameBoundary_append (f : Nat → Nat) (b1 b2 : Boundary) :
    renameBoundary f (b1 ++ b2) = renameBoundary f b1 ++ renameBoundary f b2 :=
  List.map_append

private theorem renameRegion_append (f : Nat → Nat) (r1 r2 : Region) :
    renameRegion f (r1 ++ r2) = renameRegion f r1 ++ renameRegion f r2 :=
  List.map_append

private theorem renamePos_append (f : Nat → Nat) (p1 p2 : Pos) :
    renamePos f (p1 ++ p2) = renamePos f p1 ++ renamePos f p2 :=
  List.map_append

private theorem renameBoundary_inv (π : VertPerm) (b : Boundary) :
    renameBoundary π.invFun (renameBoundary π.toFun b) = b := by
  unfold renameBoundary
  rw [List.map_map]
  have : (π.invFun ∘ π.toFun) = id := funext π.left_inv
  rw [this, List.map_id]

private theorem renameRegion_inv (π : VertPerm) (r : Region) :
    renameRegion π.invFun (renameRegion π.toFun r) = r := by
  unfold renameRegion
  rw [List.map_map]
  have : (renameBoundary π.invFun ∘ renameBoundary π.toFun) = id := funext (renameBoundary_inv π)
  rw [this, List.map_id]

private theorem renamePos_inv (π : VertPerm) (p : Pos) :
    renamePos π.invFun (renamePos π.toFun p) = p := by
  unfold renamePos
  rw [List.map_map]
  have : (renameRegion π.invFun ∘ renameRegion π.toFun) = id := funext (renameRegion_inv π)
  rw [this, List.map_id]

private theorem renameBoundary_id_of_fix (π : VertPerm) (b : Boundary)
    (hfix : ∀ x ∈ b, x ≥ 3 → π.toFun x = x) : renameBoundary π.toFun b = b := by
  apply list_map_eq_self
  intro x hx
  by_cases h3 : x ≥ 3
  · exact hfix x hx h3
  · exact π.fix_lt3 x (by omega)

private theorem renameRegion_id_of_fix (π : VertPerm) (r : Region)
    (hfix : ∀ b ∈ r, ∀ x ∈ b, x ≥ 3 → π.toFun x = x) : renameRegion π.toFun r = r := by
  apply list_map_eq_self
  intro b hb
  exact renameBoundary_id_of_fix π b (hfix b hb)

private theorem renamePos_id_of_fix (π : VertPerm) (p : Pos)
    (hfix : ∀ x ∈ pairedVerts p, π.toFun x = x) : renamePos π.toFun p = p := by
  apply list_map_eq_self
  intro r hr
  exact renameRegion_id_of_fix π r (fun b hb x hx h3 =>
    hfix x (mem_pairedVerts_iff.mpr ⟨r, hr, b, hb, hx, h3⟩))

private theorem renameBoundary_removeDead (π : VertPerm) (dead : List Nat) (b : Boundary) :
    renameBoundary π.toFun (removeDeadBoundary dead b) =
      removeDeadBoundary (dead.map π.toFun) (renameBoundary π.toFun b) := by
  unfold renameBoundary removeDeadBoundary
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    have hcond : (!dead.contains x) = (!(dead.map π.toFun).contains (π.toFun x)) := by
      congr 1
      cases h1 : dead.contains x <;> cases h2 : (dead.map π.toFun).contains (π.toFun x)
      · rfl
      · exfalso
        have hmem := List.contains_iff_mem.mp h2
        obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hmem
        have : d = x := π.inj hdx
        subst this
        have := List.contains_iff_mem.mpr hd
        rw [h1] at this; cases this
      · exfalso
        have hmem := List.contains_iff_mem.mp h1
        have := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := π.toFun) hmem)
        rw [h2] at this; cases this
      · rfl
    rw [← hcond]
    cases hc : (!dead.contains x)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, List.map_cons, ih]

private theorem renamePos_removeDead (π : VertPerm) (dead : List Nat) (p : Pos) :
    renamePos π.toFun (removeDead dead p) =
      removeDead (dead.map π.toFun) (renamePos π.toFun p) := by
  unfold renamePos removeDead
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, renameRegion, removeDeadRegion, List.map_map]
  apply List.map_congr_left
  intro b _
  exact renameBoundary_removeDead π dead b

private theorem FreshIn_rename (π : VertPerm) {w : Nat} {p : Pos} (hw : FreshIn w p) :
    FreshIn (π.toFun w) (renamePos π.toFun p) := by
  refine ⟨(π.ge3_iff w).mpr hw.1, ?_⟩
  intro hmem
  rw [mem_pairedVerts_iff] at hmem
  obtain ⟨_, hr', _, hb', hwb, _⟩ := hmem
  simp only [renamePos, List.mem_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  simp only [renameRegion, List.mem_map] at hb'
  obtain ⟨b, hb, rfl⟩ := hb'
  simp only [renameBoundary, List.mem_map] at hwb
  obtain ⟨x, hxb, hxw⟩ := hwb
  have hx : x = w := π.inj hxw
  subst hx
  exact hw.2 (mem_pairedVerts_iff.mpr ⟨r, hr, b, hb, hxb, hw.1⟩)

private theorem bipartition_map {α β : Type} (f : α → β) {bs o1 o2 : List α}
    (h : Bipartition bs o1 o2) : Bipartition (bs.map f) (o1.map f) (o2.map f) := by
  induction h with
  | nil => exact Bipartition.nil
  | left _ ih => exact Bipartition.left ih
  | right _ ih => exact Bipartition.right ih

private theorem walkMerge_rename (π : VertPerm) (u : Vertex) (pre suf : Boundary) (uNew : Vertex) :
    let (w, d) := walkMerge u pre suf uNew
    walkMerge (π.toFun u) (renameBoundary π.toFun pre) (renameBoundary π.toFun suf) (π.toFun uNew) =
      (renameBoundary π.toFun w, d.map π.toFun) := by
  unfold walkMerge
  by_cases h0 : u = 0
  · subst h0
    simp [π.fix_lt3 0 (by omega), π.fix_lt3 1 (by omega), renameBoundary]
  · have h0' : π.toFun u ≠ 0 := fun h => h0 ((π.eq_const_iff (by omega) u).mp h)
    by_cases h1 : u = 1
    · subst h1
      simp [π.fix_lt3 1 (by omega), renameBoundary, List.map_append]
    · have h1' : π.toFun u ≠ 1 := fun h => h1 ((π.eq_const_iff (by omega) u).mp h)
      by_cases h2 : u = 2
      · subst h2
        simp [π.fix_lt3 2 (by omega), renameBoundary, List.map_append]
      · have h2' : π.toFun u ≠ 2 := fun h => h2 ((π.eq_const_iff (by omega) u).mp h)
        simp [h0, h1, h2, h0', h1', h2', renameBoundary, List.map_append]

private theorem splitKeep_rename (π : VertPerm) (u uNew : Vertex) :
    let (k, d) := splitKeep u uNew
    splitKeep (π.toFun u) (π.toFun uNew) = (renameBoundary π.toFun k, d.map π.toFun) := by
  unfold splitKeep
  by_cases h1 : u = 1
  · subst h1
    simp [π.fix_lt3 1 (by omega), renameBoundary]
  · have h1' : π.toFun u ≠ 1 := fun h => h1 ((π.eq_const_iff (by omega) u).mp h)
    by_cases h3 : u ≥ 3
    · have h3' : π.toFun u ≥ 3 := (π.ge3_iff u).mpr h3
      simp [h1, h1', h3, h3', renameBoundary]
    · have h3' : ¬ (π.toFun u ≥ 3) := fun h => h3 ((π.ge3_iff u).mp h)
      simp [h1, h1', h3, h3', renameBoundary]

private theorem RawStep_rename (π : VertPerm) {p q : Pos} (h : RawStep p q) :
    RawStep (renamePos π.toFun p) (renamePos π.toFun q) := by
  cases h with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    have hsrc :
        renamePos π.toFun (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf) =
        renamePos π.toFun rPre ++
          (renameRegion π.toFun bPre ++
            (renameBoundary π.toFun pPre ++ [π.toFun u] ++ renameBoundary π.toFun pSuf) ::
            renameRegion π.toFun bMid ++
            (renameBoundary π.toFun qPre ++ [π.toFun v] ++ renameBoundary π.toFun qSuf) ::
            renameRegion π.toFun bSuf) :: renamePos π.toFun rSuf := by
      simp [renamePos, renameRegion, renameBoundary, List.map_append]
    have hc' := hsrc ▸ FreshIn_rename π hc
    have huNew' := hsrc ▸ FreshIn_rename π huNew
    have hvNew' := hsrc ▸ FreshIn_rename π hvNew
    have hu0' : π.toFun u = 0 → renameBoundary π.toFun pPre = [] ∧ renameBoundary π.toFun pSuf = [] := by
      intro h; obtain ⟨rfl, rfl⟩ := hu0 ((π.eq_const_iff (by omega) u).mp h); simp [renameBoundary]
    have hv0' : π.toFun v = 0 → renameBoundary π.toFun qPre = [] ∧ renameBoundary π.toFun qSuf = [] := by
      intro h; obtain ⟨rfl, rfl⟩ := hv0 ((π.eq_const_iff (by omega) v).mp h); simp [renameBoundary]
    have hneq' : ¬ (π.toFun u ≥ 3 ∧ π.toFun u = π.toFun v) := by
      rintro ⟨h3, heq⟩; exact hneq ⟨(π.ge3_iff u).mp h3, π.inj heq⟩
    have hstep := RawStep.merge
      (renamePos π.toFun rPre) (renamePos π.toFun rSuf)
      (renameRegion π.toFun bPre) (renameRegion π.toFun bMid) (renameRegion π.toFun bSuf)
      (renameBoundary π.toFun pPre) (renameBoundary π.toFun pSuf)
      (renameBoundary π.toFun qPre) (renameBoundary π.toFun qSuf)
      (π.toFun u) (π.toFun v) (π.toFun c) (π.toFun uNew) (π.toFun vNew)
      hu0' hv0' hneq' hc' huNew' hvNew'
      (fun h => hcu (π.inj h)) (fun h => hcv (π.inj h)) (fun h => huv (π.inj h))
    rw [hsrc]
    have hP := walkMerge_rename π u pPre pSuf uNew
    have hQ := walkMerge_rename π v qPre qSuf vNew
    have hdst :
        renamePos π.toFun
          (let (walkP, deadP) := walkMerge u pPre pSuf uNew
           let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
           let merged := walkP ++ [c] ++ walkQ ++ [c]
           removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)) =
        (let (walkP, deadP) := walkMerge (π.toFun u) (renameBoundary π.toFun pPre) (renameBoundary π.toFun pSuf) (π.toFun uNew)
         let (walkQ, deadQ) := walkMerge (π.toFun v) (renameBoundary π.toFun qPre) (renameBoundary π.toFun qSuf) (π.toFun vNew)
         let merged := walkP ++ [π.toFun c] ++ walkQ ++ [π.toFun c]
         removeDead (deadP ++ deadQ)
           (renamePos π.toFun rPre ++
             (renameRegion π.toFun bPre ++ renameRegion π.toFun bMid ++ renameRegion π.toFun bSuf ++ [merged]) ::
             renamePos π.toFun rSuf)) := by
      dsimp only
      rw [renamePos_removeDead, List.map_append]
      generalize hwp : walkMerge u pPre pSuf uNew = wp at hP ⊢
      generalize hwq : walkMerge v qPre qSuf vNew = wq at hQ ⊢
      rcases wp with ⟨wP, dP⟩
      rcases wq with ⟨wQ, dQ⟩
      dsimp only at hP hQ ⊢
      rw [hP, hQ]
      simp [renamePos, renameRegion, renameBoundary, List.map_append]
    rw [hdst]
    exact hstep
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    have hsrc :
        renamePos π.toFun (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf) =
        renamePos π.toFun rPre ++
          (renameRegion π.toFun bPre ++
            (renameBoundary π.toFun pPre ++ [π.toFun u] ++ renameBoundary π.toFun pSuf) ::
            renameRegion π.toFun bSuf) :: renamePos π.toFun rSuf := by
      simp [renamePos, renameRegion, renameBoundary, List.map_append]
    have hc' := hsrc ▸ FreshIn_rename π hc
    have huNew' := hsrc ▸ FreshIn_rename π huNew
    have hu' : π.toFun u = 0 ∨ π.toFun u = 1 := by
      rcases hu with rfl | rfl
      · left; exact π.fix_lt3 0 (by omega)
      · right; exact π.fix_lt3 1 (by omega)
    have hu0' : π.toFun u = 0 → renameBoundary π.toFun pPre = [] ∧ renameBoundary π.toFun pSuf = [] := by
      intro h; obtain ⟨rfl, rfl⟩ := hu0 ((π.eq_const_iff (by omega) u).mp h); simp [renameBoundary]
    have hbip' : Bipartition (renameRegion π.toFun bPre ++ renameRegion π.toFun bSuf)
        (renameRegion π.toFun o1) (renameRegion π.toFun o2) := by
      rw [← renameRegion_append]
      exact bipartition_map (renameBoundary π.toFun) hbip
    have hstep := RawStep.selfLoop
      (renamePos π.toFun rPre) (renamePos π.toFun rSuf)
      (renameRegion π.toFun bPre) (renameRegion π.toFun bSuf)
      (renameRegion π.toFun o1) (renameRegion π.toFun o2)
      (renameBoundary π.toFun pPre) (renameBoundary π.toFun pSuf)
      (π.toFun u) (π.toFun c) (π.toFun uNew)
      hu' hu0' hbip' hc' huNew' (fun h => hcu (π.inj h))
    rw [hsrc]
    have hdst :
        renamePos π.toFun
          (let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
           let b2 := if u = 0 then [uNew, c] else [c]
           rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf) =
        (let b1 := if π.toFun u = 0 then [π.toFun uNew, π.toFun c]
                   else renameBoundary π.toFun pSuf ++ renameBoundary π.toFun pPre ++ [π.toFun c]
         let b2 := if π.toFun u = 0 then [π.toFun uNew, π.toFun c] else [π.toFun c]
         renamePos π.toFun rPre ++
           (b1 :: renameRegion π.toFun o1) :: (b2 :: renameRegion π.toFun o2) :: renamePos π.toFun rSuf) := by
      rcases hu with rfl | rfl
      · simp [π.fix_lt3 0 (by omega), renamePos, renameRegion, renameBoundary, List.map_append]
      · simp [π.fix_lt3 1 (by omega), renamePos, renameRegion, renameBoundary, List.map_append]
    rw [hdst]
    exact hstep
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    have hsrc :
        renamePos π.toFun (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf) =
        renamePos π.toFun rPre ++
          (renameRegion π.toFun bPre ++
            (renameBoundary π.toFun pPre ++ [π.toFun u] ++ renameBoundary π.toFun pMid ++
              [π.toFun v] ++ renameBoundary π.toFun pSuf) ::
            renameRegion π.toFun bSuf) :: renamePos π.toFun rSuf := by
      simp [renamePos, renameRegion, renameBoundary, List.map_append]
    have hc' := hsrc ▸ FreshIn_rename π hc
    have huNew' := hsrc ▸ FreshIn_rename π huNew
    have hvNew' := hsrc ▸ FreshIn_rename π hvNew
    have hu0' : π.toFun u ≠ 0 := fun h => hu0 ((π.eq_const_iff (by omega) u).mp h)
    have hv0' : π.toFun v ≠ 0 := fun h => hv0 ((π.eq_const_iff (by omega) v).mp h)
    have hneq' : ¬ (π.toFun u ≥ 3 ∧ π.toFun u = π.toFun v) := by
      rintro ⟨h3, heq⟩; exact hneq ⟨(π.ge3_iff u).mp h3, π.inj heq⟩
    have hbip' : Bipartition (renameRegion π.toFun bPre ++ renameRegion π.toFun bSuf)
        (renameRegion π.toFun o1) (renameRegion π.toFun o2) := by
      rw [← renameRegion_append]
      exact bipartition_map (renameBoundary π.toFun) hbip
    have hstep := RawStep.sameSplit
      (renamePos π.toFun rPre) (renamePos π.toFun rSuf)
      (renameRegion π.toFun bPre) (renameRegion π.toFun bSuf)
      (renameRegion π.toFun o1) (renameRegion π.toFun o2)
      (renameBoundary π.toFun pPre) (renameBoundary π.toFun pMid) (renameBoundary π.toFun pSuf)
      (π.toFun u) (π.toFun v) (π.toFun c) (π.toFun uNew) (π.toFun vNew)
      hu0' hv0' hneq' hbip' hc' huNew' hvNew'
      (fun h => hcu (π.inj h)) (fun h => hcv (π.inj h)) (fun h => huv (π.inj h))
    rw [hsrc]
    have hU := splitKeep_rename π u uNew
    have hV := splitKeep_rename π v vNew
    have hdst :
        renamePos π.toFun
          (let (uKeep, deadU) := splitKeep u uNew
           let (vKeep, deadV) := splitKeep v vNew
           let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
           let b2 := uKeep ++ pMid ++ vKeep ++ [c]
           removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)) =
        (let (uKeep, deadU) := splitKeep (π.toFun u) (π.toFun uNew)
         let (vKeep, deadV) := splitKeep (π.toFun v) (π.toFun vNew)
         let b1 := vKeep ++ renameBoundary π.toFun pSuf ++ renameBoundary π.toFun pPre ++ uKeep ++ [π.toFun c]
         let b2 := uKeep ++ renameBoundary π.toFun pMid ++ vKeep ++ [π.toFun c]
         removeDead (deadU ++ deadV)
           (renamePos π.toFun rPre ++
             (b1 :: renameRegion π.toFun o1) :: (b2 :: renameRegion π.toFun o2) :: renamePos π.toFun rSuf)) := by
      dsimp only
      rw [renamePos_removeDead, List.map_append]
      generalize hspU : splitKeep u uNew = spU at hU ⊢
      generalize hspV : splitKeep v vNew = spV at hV ⊢
      rcases spU with ⟨kU, dU⟩
      rcases spV with ⟨kV, dV⟩
      dsimp only at hU hV ⊢
      rw [hU, hV]
      simp [renamePos, renameRegion, renameBoundary, List.map_append]
    rw [hdst]
    exact hstep

private theorem posBisim_rename (π : VertPerm) (p : Pos) : PosBisim p (renamePos π.toFun p) := by
  refine ⟨fun a b => b = renamePos π.toFun a, ⟨?_, ?_⟩, rfl⟩
  · intro a b a' hR haa'
    subst hR
    exact ⟨renamePos π.toFun a', RawStep_rename π haa', rfl⟩
  · intro a b b' hR hbb'
    subst hR
    have hstep := RawStep_rename π.symm hbb'
    rw [show renamePos π.symm.toFun (renamePos π.toFun a) = a from renamePos_inv π a] at hstep
    exact ⟨renamePos π.invFun b', hstep, (renamePos_inv π.symm b').symm⟩

private theorem exists_vertPerm_three (S : List Nat)
    {a1 a2 a3 b1 b2 b3 : Nat}
    (ha1 : a1 ≥ 3 ∧ a1 ∉ S) (ha2 : a2 ≥ 3 ∧ a2 ∉ S) (ha3 : a3 ≥ 3 ∧ a3 ∉ S)
    (hb1 : b1 ≥ 3 ∧ b1 ∉ S) (hb2 : b2 ≥ 3 ∧ b2 ∉ S) (hb3 : b3 ≥ 3 ∧ b3 ∉ S)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    ∃ π : VertPerm,
      π.toFun a1 = b1 ∧ π.toFun a2 = b2 ∧ π.toFun a3 = b3 ∧
      ∀ x ∈ S, π.toFun x = x := by
  let π1 := swapPerm a1 b1 ha1.1 hb1.1
  have hπ1_fix : ∀ x ∈ S, π1.toFun x = x := by
    intro x hx
    have hne1 : x ≠ a1 := fun h => ha1.2 (h ▸ hx)
    have hne2 : x ≠ b1 := fun h => hb1.2 (h ▸ hx)
    simp [π1, swapPerm, swapNat, hne1, hne2]
  have hπ1_a1 : π1.toFun a1 = b1 := by simp [π1, swapPerm, swapNat]
  let u1 := π1.toFun a2
  have hu1_ge3 : u1 ≥ 3 := (π1.ge3_iff a2).mpr ha2.1
  have hu1_ne_b1 : u1 ≠ b1 := fun h => ha12.symm (π1.inj (h.trans hπ1_a1.symm))
  have hu1_notS : u1 ∉ S := fun h => ha2.2 (by
    have h4 : u1 = a2 := π1.inj (hπ1_fix u1 h)
    rwa [← h4])
  let π2 := swapPerm u1 b2 hu1_ge3 hb2.1
  have hπ2_fix : ∀ x ∈ S, π2.toFun x = x := by
    intro x hx
    have hne1 : x ≠ u1 := fun h => hu1_notS (h ▸ hx)
    have hne2 : x ≠ b2 := fun h => hb2.2 (h ▸ hx)
    simp [π2, swapPerm, swapNat, hne1, hne2]
  have hπ2_b1 : π2.toFun b1 = b1 := by
    simp [π2, swapPerm, swapNat, hu1_ne_b1.symm, hb12]
  have hπ2_u1 : π2.toFun u1 = b2 := by simp [π2, swapPerm, swapNat]
  let π12 := π2.comp π1
  have hπ12_fix : ∀ x ∈ S, π12.toFun x = x := fun x hx => by
    simp [π12, VertPerm.comp, hπ1_fix x hx, hπ2_fix x hx]
  have hπ12_a1 : π12.toFun a1 = b1 := by simp [π12, VertPerm.comp, hπ1_a1, hπ2_b1]
  have hπ12_a2 : π12.toFun a2 = b2 := by simp [π12, VertPerm.comp, u1, hπ2_u1]
  let v2 := π12.toFun a3
  have hv2_ge3 : v2 ≥ 3 := (π12.ge3_iff a3).mpr ha3.1
  have hv2_ne_b1 : v2 ≠ b1 := fun h => ha13.symm (π12.inj (h.trans hπ12_a1.symm))
  have hv2_ne_b2 : v2 ≠ b2 := fun h => ha23.symm (π12.inj (h.trans hπ12_a2.symm))
  have hv2_notS : v2 ∉ S := fun h => ha3.2 (by
    have h4 : v2 = a3 := π12.inj (hπ12_fix v2 h)
    rwa [← h4])
  let π3 := swapPerm v2 b3 hv2_ge3 hb3.1
  have hπ3_fix : ∀ x ∈ S, π3.toFun x = x := by
    intro x hx
    have hne1 : x ≠ v2 := fun h => hv2_notS (h ▸ hx)
    have hne2 : x ≠ b3 := fun h => hb3.2 (h ▸ hx)
    simp [π3, swapPerm, swapNat, hne1, hne2]
  have hπ3_b1 : π3.toFun b1 = b1 := by
    simp [π3, swapPerm, swapNat, hv2_ne_b1.symm, hb13]
  have hπ3_b2 : π3.toFun b2 = b2 := by
    simp [π3, swapPerm, swapNat, hv2_ne_b2.symm, hb23]
  have hπ3_v2 : π3.toFun v2 = b3 := by simp [π3, swapPerm, swapNat]
  refine ⟨π3.comp π12, ?_, ?_, ?_, ?_⟩
  · simp [VertPerm.comp, hπ12_a1, hπ3_b1]
  · simp [VertPerm.comp, hπ12_a2, hπ3_b2]
  · simp [VertPerm.comp, v2, hπ3_v2]
  · intro x hx; simp [VertPerm.comp, hπ12_fix x hx, hπ3_fix x hx]

/-! #### 5.3 Fresh Vertex Generation & Existence of `HasNimber` -/

private def maxPairedVert (p : Pos) : Nat := (pairedVerts p).foldl Nat.max 2

private def freshVert (p : Pos) : Nat := maxPairedVert p + 1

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

private theorem freshVert_fresh (p : Pos) (k : Nat) : FreshIn (freshVert p + k) p := by
  have ⟨hge2, hmax⟩ := le_foldl_max (pairedVerts p) 2
  refine ⟨by unfold freshVert maxPairedVert; omega, ?_⟩
  intro hmem
  have hle := hmax _ hmem
  unfold freshVert maxPairedVert at hle
  omega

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
      · rw [ih.mp hmem]; rfl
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

private def allBipartitions {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
    let rest := allBipartitions xs
    rest.map (fun (l, r) => (x :: l, r)) ++ rest.map (fun (l, r) => (l, x :: r))

private theorem mem_allBipartitions_iff {α : Type} {xs l r : List α} :
    (l, r) ∈ allBipartitions xs ↔ Bipartition xs l r := by
  induction xs generalizing l r with
  | nil =>
    simp only [allBipartitions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Bipartition.nil
    · intro h; cases h; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [allBipartitions, List.mem_append, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨l', r'⟩, hm, rfl, rfl⟩ | ⟨⟨l', r'⟩, hm, rfl, rfl⟩)
      · exact Bipartition.left (ih.mp hm)
      · exact Bipartition.right (ih.mp hm)
    · intro h
      cases h with
      | left h' => exact Or.inl ⟨(_, _), ih.mpr h', rfl, rfl⟩
      | right h' => exact Or.inr ⟨(_, _), ih.mpr h', rfl, rfl⟩

/-- Finite list of concrete successor positions of `p` using fixed fresh IDs `f, f+1, f+2`. -/
private def concreteMoves (p : Pos) : List Pos :=
  let c := freshVert p
  let uNew := freshVert p + 1
  let vNew := freshVert p + 2
  let mergeMoves :=
    (allSplits p).flatMap fun (rPre, reg, rSuf) =>
      (allSplits reg).flatMap fun (bPre, bp, bRest) =>
        (allSplits bRest).flatMap fun (bMid, bq, bSuf) =>
          (allSplits bp).flatMap fun (pPre, u, pSuf) =>
            (allSplits bq).filterMap fun (qPre, v, qSuf) =>
              if (u == 0 && !(pPre.isEmpty && pSuf.isEmpty)) ||
                 (v == 0 && !(qPre.isEmpty && qSuf.isEmpty)) ||
                 (u ≥ 3 && u == v) then none
              else
                let (walkP, deadP) := walkMerge u pPre pSuf uNew
                let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
                let merged := walkP ++ [c] ++ walkQ ++ [c]
                some (removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf))
  let selfLoopMoves :=
    (allSplits p).flatMap fun (rPre, reg, rSuf) =>
      (allSplits reg).flatMap fun (bPre, bp, bSuf) =>
        (allBipartitions (bPre ++ bSuf)).flatMap fun (o1, o2) =>
          (allSplits bp).filterMap fun (pPre, u, pSuf) =>
            if (u != 0 && u != 1) || (u == 0 && !(pPre.isEmpty && pSuf.isEmpty)) then none
            else
              let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
              let b2 := if u = 0 then [uNew, c] else [c]
              some (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
  let sameSplitMoves :=
    (allSplits p).flatMap fun (rPre, reg, rSuf) =>
      (allSplits reg).flatMap fun (bPre, bp, bSuf) =>
        (allBipartitions (bPre ++ bSuf)).flatMap fun (o1, o2) =>
          (allSplits bp).flatMap fun (pPre, u, pRest) =>
            (allSplits pRest).filterMap fun (pMid, v, pSuf) =>
              if u == 0 || v == 0 || (u ≥ 3 && u == v) then none
              else
                let (uKeep, deadU) := splitKeep u uNew
                let (vKeep, deadV) := splitKeep v vNew
                let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
                let b2 := uKeep ++ pMid ++ vKeep ++ [c]
                some (removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf))
  mergeMoves ++ selfLoopMoves ++ sameSplitMoves

private theorem concreteMoves_step {p q0 : Pos} (hq0 : q0 ∈ concreteMoves p) : RawStep p q0 := by
  let c := freshVert p
  let uNew := freshVert p + 1
  let vNew := freshVert p + 2
  have hc : FreshIn c p := by simpa [c] using freshVert_fresh p 0
  have huNew : FreshIn uNew p := freshVert_fresh p 1
  have hvNew : FreshIn vNew p := freshVert_fresh p 2
  have hcu : c ≠ uNew := by dsimp [c, uNew]; omega
  have hcv : c ≠ vNew := by dsimp [c, vNew]; omega
  have huv : uNew ≠ vNew := by dsimp [uNew, vNew]; omega
  unfold concreteMoves at hq0
  simp only [List.mem_append] at hq0
  rcases hq0 with (hm | hs) | hsp
  · rw [List.mem_flatMap] at hm; obtain ⟨⟨rPre, reg, rSuf⟩, hr_sp, hm⟩ := hm
    rw [List.mem_flatMap] at hm; obtain ⟨⟨bPre, bp, bRest⟩, hb1_sp, hm⟩ := hm
    rw [List.mem_flatMap] at hm; obtain ⟨⟨bMid, bq, bSuf⟩, hb2_sp, hm⟩ := hm
    rw [List.mem_flatMap] at hm; obtain ⟨⟨pPre, u, pSuf⟩, hp_sp, hm⟩ := hm
    rw [List.mem_filterMap] at hm; obtain ⟨⟨qPre, v, qSuf⟩, hq_sp, hopt⟩ := hm
    dsimp only at hopt
    split at hopt
    · cases hopt
    · next hcond =>
      injection hopt with hq0_eq
      have hp_eq : p = rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf := by
        have h1 := mem_allSplits_iff.mp hr_sp
        have h2 := mem_allSplits_iff.mp hb1_sp
        have h3 := mem_allSplits_iff.mp hb2_sp
        have h4 := mem_allSplits_iff.mp hp_sp
        have h5 := mem_allSplits_iff.mp hq_sp
        dsimp only at h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5]
        simp [List.append_assoc]
      have hu0 : u = 0 → pPre = [] ∧ pSuf = [] := by
        intro h; subst h
        cases pPre <;> cases pSuf <;> simp_all
      have hv0 : v = 0 → qPre = [] ∧ qSuf = [] := by
        intro h; subst h
        cases qPre <;> cases qSuf <;> simp_all
      have hneq : ¬ (u ≥ 3 ∧ u = v) := by
        rintro ⟨h3, rfl⟩
        simp [h3] at hcond
      have hstep := RawStep.merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
        hu0 hv0 hneq (hp_eq ▸ hc) (hp_eq ▸ huNew) (hp_eq ▸ hvNew) hcu hcv huv
      rw [hp_eq, ← hq0_eq]
      exact hstep
  · rw [List.mem_flatMap] at hs; obtain ⟨⟨rPre, reg, rSuf⟩, hr_sp, hs⟩ := hs
    rw [List.mem_flatMap] at hs; obtain ⟨⟨bPre, bp, bSuf⟩, hb_sp, hs⟩ := hs
    rw [List.mem_flatMap] at hs; obtain ⟨⟨o1, o2⟩, hbip_m, hs⟩ := hs
    rw [List.mem_filterMap] at hs; obtain ⟨⟨pPre, u, pSuf⟩, hp_sp, hopt⟩ := hs
    dsimp only at hopt
    split at hopt
    · cases hopt
    · next hcond =>
      injection hopt with hq0_eq
      have hp_eq : p = rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf := by
        have h1 := mem_allSplits_iff.mp hr_sp
        have h2 := mem_allSplits_iff.mp hb_sp
        have h3 := mem_allSplits_iff.mp hp_sp
        dsimp only at h1 h2 h3
        rw [h1, h2, h3]
        simp [List.append_assoc]
      have hu : u = 0 ∨ u = 1 := by
        by_cases h0 : u = 0
        · exact Or.inl h0
        · by_cases h1 : u = 1
          · exact Or.inr h1
          · exfalso
            have hne0 : (u != 0) = true := by simp [h0]
            have hne1 : (u != 1) = true := by simp [h1]
            simp [hne0, hne1] at hcond
      have hu0 : u = 0 → pPre = [] ∧ pSuf = [] := by
        intro h; subst h
        cases pPre <;> cases pSuf <;> simp_all
      have hbip := mem_allBipartitions_iff.mp hbip_m
      have hstep := RawStep.selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew
        hu hu0 hbip (hp_eq ▸ hc) (hp_eq ▸ huNew) hcu
      rw [hp_eq, ← hq0_eq]
      exact hstep
  · rw [List.mem_flatMap] at hsp; obtain ⟨⟨rPre, reg, rSuf⟩, hr_sp, hsp⟩ := hsp
    rw [List.mem_flatMap] at hsp; obtain ⟨⟨bPre, bp, bSuf⟩, hb_sp, hsp⟩ := hsp
    rw [List.mem_flatMap] at hsp; obtain ⟨⟨o1, o2⟩, hbip_m, hsp⟩ := hsp
    rw [List.mem_flatMap] at hsp; obtain ⟨⟨pPre, u, pRest⟩, hp1_sp, hsp⟩ := hsp
    rw [List.mem_filterMap] at hsp; obtain ⟨⟨pMid, v, pSuf⟩, hp2_sp, hopt⟩ := hsp
    dsimp only at hopt
    split at hopt
    · cases hopt
    · next hcond =>
      injection hopt with hq0_eq
      have hp_eq : p = rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf := by
        have h1 := mem_allSplits_iff.mp hr_sp
        have h2 := mem_allSplits_iff.mp hb_sp
        have h3 := mem_allSplits_iff.mp hp1_sp
        have h4 := mem_allSplits_iff.mp hp2_sp
        dsimp only at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        simp [List.append_assoc]
      have hu0 : u ≠ 0 := by intro h; subst h; simp at hcond
      have hv0 : v ≠ 0 := by intro h; subst h; simp at hcond
      have hneq : ¬ (u ≥ 3 ∧ u = v) := by rintro ⟨h3, rfl⟩; simp [h3] at hcond
      have hbip := mem_allBipartitions_iff.mp hbip_m
      have hstep := RawStep.sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
        hu0 hv0 hneq hbip (hp_eq ▸ hc) (hp_eq ▸ huNew) (hp_eq ▸ hvNew) hcu hcv huv
      rw [hp_eq, ← hq0_eq]
      exact hstep

/-- Helper: renaming a `merge` result when `π` fixes `p_src` and maps `(c0, u0, v0) ↦ (c, uNew, vNew)`. -/
private theorem renamePos_merge_eq (π : VertPerm)
    (rPre rSuf : Pos) (bPre bMid bSuf : Region) (pPre pSuf qPre qSuf : Boundary)
    (u v c0 u0 v0 c uNew vNew : Vertex)
    (hπc : π.toFun c0 = c) (hπu : π.toFun u0 = uNew) (hπv : π.toFun v0 = vNew)
    (hπfix : ∀ x ∈ pairedVerts (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf),
      π.toFun x = x) :
    renamePos π.toFun
      (let (walkP, deadP) := walkMerge u pPre pSuf u0
       let (walkQ, deadQ) := walkMerge v qPre qSuf v0
       let merged := walkP ++ [c0] ++ walkQ ++ [c0]
       removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)) =
      (let (walkP, deadP) := walkMerge u pPre pSuf uNew
       let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
       let merged := walkP ++ [c] ++ walkQ ++ [c]
       removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)) := by
  let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
  have hrPre : renamePos π.toFun rPre = rPre :=
    renamePos_id_of_fix π rPre (fun x hx => by
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := mem_pairedVerts_iff.mp hx
      exact hπfix x (mem_pairedVerts_iff.mpr ⟨r, by simp [hr], b, hb, hxb, hx3⟩))
  have hrSuf : renamePos π.toFun rSuf = rSuf :=
    renamePos_id_of_fix π rSuf (fun x hx => by
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := mem_pairedVerts_iff.mp hx
      exact hπfix x (mem_pairedVerts_iff.mpr ⟨r, by simp [hr], b, hb, hxb, hx3⟩))
  have hbPre : renameRegion π.toFun bPre = bPre :=
    renameRegion_id_of_fix π bPre (fun b hb x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, hb], hx, h3⟩))
  have hbMid : renameRegion π.toFun bMid = bMid :=
    renameRegion_id_of_fix π bMid (fun b hb x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, hb], hx, h3⟩))
  have hbSuf : renameRegion π.toFun bSuf = bSuf :=
    renameRegion_id_of_fix π bSuf (fun b hb x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, hb], hx, h3⟩))
  have hpPre : renameBoundary π.toFun pPre = pPre :=
    renameBoundary_id_of_fix π pPre (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  have hpSuf : renameBoundary π.toFun pSuf = pSuf :=
    renameBoundary_id_of_fix π pSuf (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  have hqPre : renameBoundary π.toFun qPre = qPre :=
    renameBoundary_id_of_fix π qPre (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hx], h3⟩))
  have hqSuf : renameBoundary π.toFun qSuf = qSuf :=
    renameBoundary_id_of_fix π qSuf (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hx], h3⟩))
  have hu_eq : π.toFun u = u := by
    by_cases h3 : u ≥ 3
    · exact hπfix u (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp, h3⟩)
    · exact π.fix_lt3 u (by dsimp [Vertex] at h3 ⊢; omega)
  have hv_eq : π.toFun v = v := by
    by_cases h3 : v ≥ 3
    · exact hπfix v (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp, h3⟩)
    · exact π.fix_lt3 v (by dsimp [Vertex] at h3 ⊢; omega)
  have hP := walkMerge_rename π u pPre pSuf u0
  have hQ := walkMerge_rename π v qPre qSuf v0
  rw [hu_eq, hpPre, hpSuf, hπu] at hP
  rw [hv_eq, hqPre, hqSuf, hπv] at hQ
  dsimp only
  generalize hwp0 : walkMerge u pPre pSuf u0 = wp0 at hP ⊢
  generalize hwq0 : walkMerge v qPre qSuf v0 = wq0 at hQ ⊢
  rcases wp0 with ⟨wP, dP⟩
  rcases wq0 with ⟨wQ, dQ⟩
  dsimp only at hP hQ ⊢
  rw [hP, hQ, renamePos_removeDead, List.map_append]
  congr 1
  rw [renamePos_append, hrPre]
  simp only [renamePos, List.map_cons]
  rw [show rSuf.map (renameRegion π.toFun) = renamePos π.toFun rSuf from rfl, hrSuf]
  congr 2
  rw [renameRegion_append, renameRegion_append, renameRegion_append, hbPre, hbMid, hbSuf]
  congr 1
  simp only [renameRegion, List.map_cons, List.map_nil]
  congr 1
  rw [renameBoundary_append, renameBoundary_append, renameBoundary_append]
  simp only [renameBoundary, List.map_cons, List.map_nil, hπc]

/-- Helper: renaming a `selfLoop` result when `π` fixes `p_src` and maps `(c0, u0) ↦ (c, uNew)`. -/
private theorem renamePos_selfLoop_eq (π : VertPerm)
    (rPre rSuf : Pos) (bPre bSuf o1 o2 : Region) (pPre pSuf : Boundary)
    (u c0 u0 c uNew : Vertex) (hu : u = 0 ∨ u = 1) (hbip : Bipartition (bPre ++ bSuf) o1 o2)
    (hπc : π.toFun c0 = c) (hπu : π.toFun u0 = uNew)
    (hπfix : ∀ x ∈ pairedVerts (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf),
      π.toFun x = x) :
    renamePos π.toFun
      (let b1 := if u = 0 then [u0, c0] else pSuf ++ pPre ++ [c0]
       let b2 := if u = 0 then [u0, c0] else [c0]
       rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf) =
      (let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
       let b2 := if u = 0 then [uNew, c] else [c]
       rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf) := by
  let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf
  have hrPre : renamePos π.toFun rPre = rPre :=
    renamePos_id_of_fix π rPre (fun x hx => by
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := mem_pairedVerts_iff.mp hx
      exact hπfix x (mem_pairedVerts_iff.mpr ⟨r, by simp [hr], b, hb, hxb, hx3⟩))
  have hrSuf : renamePos π.toFun rSuf = rSuf :=
    renamePos_id_of_fix π rSuf (fun x hx => by
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := mem_pairedVerts_iff.mp hx
      exact hπfix x (mem_pairedVerts_iff.mpr ⟨r, by simp [hr], b, hb, hxb, hx3⟩))
  have ho1 : renameRegion π.toFun o1 = o1 :=
    renameRegion_id_of_fix π o1 (fun b hb x hx h3 => by
      rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl hb)) with h1 | h2
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hx, h3⟩)
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hx, h3⟩))
  have ho2 : renameRegion π.toFun o2 = o2 :=
    renameRegion_id_of_fix π o2 (fun b hb x hx h3 => by
      rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr hb)) with h1 | h2
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hx, h3⟩)
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hx, h3⟩))
  have hpPre : renameBoundary π.toFun pPre = pPre :=
    renameBoundary_id_of_fix π pPre (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  have hpSuf : renameBoundary π.toFun pSuf = pSuf :=
    renameBoundary_id_of_fix π pSuf (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  dsimp only
  rw [renamePos_append, hrPre]
  simp only [renamePos, List.map_cons]
  rw [show rSuf.map (renameRegion π.toFun) = renamePos π.toFun rSuf from rfl, hrSuf]
  rcases hu with rfl | rfl
  · simp only [↓reduceIte]
    change rPre ++ (renameBoundary π.toFun [u0, c0] :: renameRegion π.toFun o1) ::
        (renameBoundary π.toFun [u0, c0] :: renameRegion π.toFun o2) :: rSuf = _
    rw [ho1, ho2]
    simp [renameBoundary, hπu, hπc]
  · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
    change rPre ++ (renameBoundary π.toFun (pSuf ++ pPre ++ [c0]) :: renameRegion π.toFun o1) ::
        (renameBoundary π.toFun [c0] :: renameRegion π.toFun o2) :: rSuf = _
    rw [ho1, ho2, renameBoundary_append, renameBoundary_append, hpSuf, hpPre]
    simp [renameBoundary, hπc]

/-- Helper: renaming a `sameSplit` result when `π` fixes `p_src` and maps `(c0, u0, v0) ↦ (c, uNew, vNew)`. -/
private theorem renamePos_sameSplit_eq (π : VertPerm)
    (rPre rSuf : Pos) (bPre bSuf o1 o2 : Region) (pPre pMid pSuf : Boundary)
    (u v c0 u0 v0 c uNew vNew : Vertex) (hbip : Bipartition (bPre ++ bSuf) o1 o2)
    (hπc : π.toFun c0 = c) (hπu : π.toFun u0 = uNew) (hπv : π.toFun v0 = vNew)
    (hπfix : ∀ x ∈ pairedVerts (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf),
      π.toFun x = x) :
    renamePos π.toFun
      (let (uKeep, deadU) := splitKeep u u0
       let (vKeep, deadV) := splitKeep v v0
       let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c0]
       let b2 := uKeep ++ pMid ++ vKeep ++ [c0]
       removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)) =
      (let (uKeep, deadU) := splitKeep u uNew
       let (vKeep, deadV) := splitKeep v vNew
       let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
       let b2 := uKeep ++ pMid ++ vKeep ++ [c]
       removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)) := by
  let reg0 : Region := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
  have hrPre : renamePos π.toFun rPre = rPre :=
    renamePos_id_of_fix π rPre (fun x hx => by
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := mem_pairedVerts_iff.mp hx
      exact hπfix x (mem_pairedVerts_iff.mpr ⟨r, by simp [hr], b, hb, hxb, hx3⟩))
  have hrSuf : renamePos π.toFun rSuf = rSuf :=
    renamePos_id_of_fix π rSuf (fun x hx => by
      obtain ⟨r, hr, b, hb, hxb, hx3⟩ := mem_pairedVerts_iff.mp hx
      exact hπfix x (mem_pairedVerts_iff.mpr ⟨r, by simp [hr], b, hb, hxb, hx3⟩))
  have ho1 : renameRegion π.toFun o1 = o1 :=
    renameRegion_id_of_fix π o1 (fun b hb x hx h3 => by
      rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl hb)) with h1 | h2
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hx, h3⟩)
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hx, h3⟩))
  have ho2 : renameRegion π.toFun o2 = o2 :=
    renameRegion_id_of_fix π o2 (fun b hb x hx h3 => by
      rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr hb)) with h1 | h2
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hx, h3⟩)
      · exact hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hx, h3⟩))
  have hpPre : renameBoundary π.toFun pPre = pPre :=
    renameBoundary_id_of_fix π pPre (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  have hpMid : renameBoundary π.toFun pMid = pMid :=
    renameBoundary_id_of_fix π pMid (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  have hpSuf : renameBoundary π.toFun pSuf = pSuf :=
    renameBoundary_id_of_fix π pSuf (fun x hx h3 =>
      hπfix x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hx], h3⟩))
  have hu_eq : π.toFun u = u := by
    by_cases h3 : u ≥ 3
    · exact hπfix u (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp, h3⟩)
    · exact π.fix_lt3 u (by dsimp [Vertex] at h3 ⊢; omega)
  have hv_eq : π.toFun v = v := by
    by_cases h3 : v ≥ 3
    · exact hπfix v (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp, h3⟩)
    · exact π.fix_lt3 v (by dsimp [Vertex] at h3 ⊢; omega)
  have hU := splitKeep_rename π u u0
  have hV := splitKeep_rename π v v0
  rw [hu_eq, hπu] at hU
  rw [hv_eq, hπv] at hV
  dsimp only
  generalize hspU0 : splitKeep u u0 = spU0 at hU ⊢
  generalize hspV0 : splitKeep v v0 = spV0 at hV ⊢
  rcases spU0 with ⟨kU, dU⟩
  rcases spV0 with ⟨kV, dV⟩
  dsimp only at hU hV ⊢
  rw [hU, hV, renamePos_removeDead, List.map_append]
  congr 1
  rw [renamePos_append, hrPre]
  simp only [renamePos, List.map_cons]
  rw [show rSuf.map (renameRegion π.toFun) = renamePos π.toFun rSuf from rfl, hrSuf]
  change rPre ++ (renameBoundary π.toFun (kV ++ pSuf ++ pPre ++ kU ++ [c0]) :: renameRegion π.toFun o1) ::
      (renameBoundary π.toFun (kU ++ pMid ++ kV ++ [c0]) :: renameRegion π.toFun o2) :: rSuf = _
  rw [ho1, ho2]
  simp only [renameBoundary_append, hpPre, hpMid, hpSuf]
  simp only [renameBoundary, List.map_cons, List.map_nil, hπc]

private theorem RawStep_mem_concreteMoves {p q : Pos} (h : RawStep p q) :
    ∃ q0 ∈ concreteMoves p, PosBisim q0 q := by
  have hc0 : FreshIn (freshVert p) p := by simpa using freshVert_fresh p 0
  have hu0_f : FreshIn (freshVert p + 1) p := freshVert_fresh p 1
  have hv0_f : FreshIn (freshVert p + 2) p := freshVert_fresh p 2
  have h01 : freshVert p ≠ freshVert p + 1 := by omega
  have h02 : freshVert p ≠ freshVert p + 2 := by omega
  have h12 : freshVert p + 1 ≠ freshVert p + 2 := by omega
  cases h with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    let p_src := rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf
    obtain ⟨π, hπc, hπu, hπv, hπfix⟩ := exists_vertPerm_three (pairedVerts p_src)
      hc0 hu0_f hv0_f hc huNew hvNew h01 h02 h12 hcu hcv huv
    let q0 :=
      let (walkP, deadP) := walkMerge u pPre pSuf (freshVert p_src + 1)
      let (walkQ, deadQ) := walkMerge v qPre qSuf (freshVert p_src + 2)
      let merged := walkP ++ [freshVert p_src] ++ walkQ ++ [freshVert p_src]
      removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)
    have hq0_mem : q0 ∈ concreteMoves p_src := by
      unfold concreteMoves
      apply List.mem_append_left
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨(rPre, _, rSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(bPre, pPre ++ [u] ++ pSuf, bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf),
        mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(bMid, qPre ++ [v] ++ qSuf, bSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(pPre, u, pSuf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      rw [List.mem_filterMap]
      refine ⟨(qPre, v, qSuf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      have hcond :
          ((u == 0 && !(pPre.isEmpty && pSuf.isEmpty)) ||
           (v == 0 && !(qPre.isEmpty && qSuf.isEmpty)) ||
           (u ≥ 3 && u == v)) = false := by
        have h1 : (u == 0 && !(pPre.isEmpty && pSuf.isEmpty)) = false := by
          by_cases h : u = 0
          · obtain ⟨rfl, rfl⟩ := hu0 h; simp [h]
          · simp [h]
        have h2 : (v == 0 && !(qPre.isEmpty && qSuf.isEmpty)) = false := by
          by_cases h : v = 0
          · obtain ⟨rfl, rfl⟩ := hv0 h; simp [h]
          · simp [h]
        have h3 : (u ≥ 3 && u == v) = false := by
          by_cases h : u ≥ 3
          · have hne : u ≠ v := fun heq => hneq ⟨h, heq⟩
            simp [h, hne]
          · simp [h]
        rw [h1, h2, h3]; rfl
      dsimp only
      rw [hcond]
      rfl
    have hren := renamePos_merge_eq π rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v
      (freshVert p_src) (freshVert p_src + 1) (freshVert p_src + 2) c uNew vNew hπc hπu hπv hπfix
    exact ⟨q0, hq0_mem, hren ▸ posBisim_rename π q0⟩
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    let p_src := rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf
    let v_dummy : Nat := freshVert p_src + 2 + c + uNew
    have hv_dummy : FreshIn v_dummy p_src := by
      have h := freshVert_fresh p_src (2 + c + uNew)
      simpa [v_dummy, Nat.add_assoc] using h
    have hcd : c ≠ v_dummy := by dsimp [v_dummy, Vertex]; omega
    have hud : uNew ≠ v_dummy := by dsimp [v_dummy, Vertex]; omega
    obtain ⟨π, hπc, hπu, _, hπfix⟩ := exists_vertPerm_three (pairedVerts p_src)
      hc0 hu0_f hv0_f hc huNew hv_dummy h01 h02 h12 hcu hcd hud
    let q0 :=
      let b1 := if u = 0 then [freshVert p_src + 1, freshVert p_src] else pSuf ++ pPre ++ [freshVert p_src]
      let b2 := if u = 0 then [freshVert p_src + 1, freshVert p_src] else [freshVert p_src]
      rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf
    have hq0_mem : q0 ∈ concreteMoves p_src := by
      unfold concreteMoves
      apply List.mem_append_left
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨(rPre, _, rSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(bPre, pPre ++ [u] ++ pSuf, bSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(o1, o2), mem_allBipartitions_iff.mpr hbip, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨(pPre, u, pSuf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      rcases hu with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := hu0 rfl; simp [q0]
      · simp [q0]
    have hren := renamePos_selfLoop_eq π rPre rSuf bPre bSuf o1 o2 pPre pSuf u
      (freshVert p_src) (freshVert p_src + 1) c uNew hu hbip hπc hπu hπfix
    exact ⟨q0, hq0_mem, hren ▸ posBisim_rename π q0⟩
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    let p_src := rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf
    obtain ⟨π, hπc, hπu, hπv, hπfix⟩ := exists_vertPerm_three (pairedVerts p_src)
      hc0 hu0_f hv0_f hc huNew hvNew h01 h02 h12 hcu hcv huv
    let q0 :=
      let (uKeep, deadU) := splitKeep u (freshVert p_src + 1)
      let (vKeep, deadV) := splitKeep v (freshVert p_src + 2)
      let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [freshVert p_src]
      let b2 := uKeep ++ pMid ++ vKeep ++ [freshVert p_src]
      removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
    have hq0_mem : q0 ∈ concreteMoves p_src := by
      unfold concreteMoves
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨(rPre, _, rSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(bPre, pPre ++ [u] ++ pMid ++ [v] ++ pSuf, bSuf), mem_allSplits_iff.mpr rfl, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(o1, o2), mem_allBipartitions_iff.mpr hbip, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(pPre, u, pMid ++ [v] ++ pSuf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      rw [List.mem_filterMap]
      refine ⟨(pMid, v, pSuf), mem_allSplits_iff.mpr (by simp [List.append_assoc]), ?_⟩
      have hcond : (u == 0 || v == 0 || (u ≥ 3 && u == v)) = false := by
        have h3 : (u ≥ 3 && u == v) = false := by
          by_cases h : u ≥ 3
          · have hne : u ≠ v := fun heq => hneq ⟨h, heq⟩
            simp [h, hne]
          · simp [h]
        simp [hu0, hv0, h3]
      simp [hcond, q0]
    have hren := renamePos_sameSplit_eq π rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v
      (freshVert p_src) (freshVert p_src + 1) (freshVert p_src + 2) c uNew vNew hbip hπc hπu hπv hπfix
    exact ⟨q0, hq0_mem, hren ▸ posBisim_rename π q0⟩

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
      have hnot : k ∉ s := fun hmem => by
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
  suffices ∀ n (l : List Nat), l.length < n → ∃ m, m < n ∧ m ∉ l from
    this (s.length + 1) s (Nat.lt_succ_self _)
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
      exact hm2 ((List.mem_erase_of_ne (by omega)).mpr hml)
    · exact ⟨n, Nat.lt_succ_self n, hmem⟩

private def listMex (s : List Nat) : Nat := mexAux s 0 (s.length + 1)

private theorem listMex_spec (s : List Nat) :
    listMex s ∉ s ∧ ∀ j < listMex s, j ∈ s := by
  unfold listMex
  apply mexAux_spec s 0 (s.length + 1)
  · intro j hj; omega
  · obtain ⟨m, hm1, hm2⟩ := exists_not_mem_list s
    exact ⟨m, Nat.zero_le m, by omega, hm2⟩

/-- Every planar Sprouts position has an exact Sprague–Grundy nimber. -/
theorem hasNimber_exists : ∀ p, ∃ g, HasNimber p g := by
  intro p
  induction p using wf_RawStep.induction with
  | h p ih =>
    classical
    let f : Pos → Nat := fun q => if h : RawStep p q then (ih q h).choose else 0
    have hf_spec : ∀ q, RawStep p q → HasNimber q (f q) := by
      intro q hq; simp only [f, dif_pos hq]; exact (ih q hq).choose_spec
    let ms := concreteMoves p
    let vals := ms.map f
    let g := listMex vals
    have ⟨hg_not, hg_cov⟩ := listMex_spec vals
    refine ⟨g, (hasNimber_iff p g).mpr ⟨?_, ?_⟩⟩
    · intro g' hg'
      obtain ⟨q0, hq0_mem, hfq0⟩ := List.mem_map.mp (hg_cov g' hg')
      have hstep0 := concreteMoves_step hq0_mem
      exact ⟨q0, hstep0, hfq0 ▸ hf_spec q0 hstep0⟩
    · intro q hq hqg
      obtain ⟨q0, hq0_mem, hbis⟩ := RawStep_mem_concreteMoves hq
      have hstep0 := concreteMoves_step hq0_mem
      have hq0g : HasNimber q0 g := hbis.preserves_hasNimber.mpr hqg
      have heq : f q0 = g := hasNimber_unique (hf_spec q0 hstep0) hq0g
      have hmem : f q0 ∈ vals := List.mem_map_of_mem hq0_mem
      rw [heq] at hmem
      exact hg_not hmem

/-! #### 5.4 Region Permutation Invariance (`posBisim_perm_regions`) -/

private theorem perm_split {α : Type} {l1 l2 pre suf : List α} {x : α}
    (hp : l1.Perm l2) (heq : l1 = pre ++ x :: suf) :
    ∃ pre' suf', l2 = pre' ++ x :: suf' ∧ (pre ++ suf).Perm (pre' ++ suf') := by
  have hmem : x ∈ l2 := hp.subset (by rw [heq]; simp)
  obtain ⟨pre', suf', hl2⟩ := List.append_of_mem hmem
  refine ⟨pre', suf', hl2, ?_⟩
  have h1 : (x :: (pre ++ suf)).Perm l1 := by
    rw [heq]; exact List.perm_middle.symm
  have h2 : l2.Perm (x :: (pre' ++ suf')) := by
    rw [hl2]; exact List.perm_middle
  exact (List.perm_cons x).mp ((h1.trans hp).trans h2)

private theorem FreshIn_perm {w : Nat} {p q : Pos} (hp : p.Perm q) (hw : FreshIn w p) :
    FreshIn w q := by
  refine ⟨hw.1, ?_⟩
  intro hmem
  rw [mem_pairedVerts_iff] at hmem
  obtain ⟨r, hr, b, hb, hwb, hw3⟩ := hmem
  exact hw.2 (mem_pairedVerts_iff.mpr ⟨r, hp.symm.subset hr, b, hb, hwb, hw3⟩)

private theorem perm_insert1 {α : Type} {a1 b1 a2 b2 : List α} {x : α}
    (h : (a1 ++ b1).Perm (a2 ++ b2)) : (a1 ++ x :: b1).Perm (a2 ++ x :: b2) :=
  List.perm_middle.trans ((List.Perm.cons x h).trans List.perm_middle.symm)

private theorem perm_insert2 {α : Type} {a1 b1 a2 b2 : List α} {x y : α}
    (h : (a1 ++ b1).Perm (a2 ++ b2)) : (a1 ++ x :: y :: b1).Perm (a2 ++ x :: y :: b2) := by
  have h1 : (a1 ++ x :: y :: b1).Perm (x :: (a1 ++ y :: b1)) := List.perm_middle
  have h2 : (x :: (a1 ++ y :: b1)).Perm (x :: (a2 ++ y :: b2)) := List.Perm.cons x (perm_insert1 h)
  have h3 : (x :: (a2 ++ y :: b2)).Perm (a2 ++ x :: y :: b2) := List.perm_middle.symm
  exact (h1.trans h2).trans h3

private theorem removeDead_perm (dead : List Nat) {p q : Pos} (h : p.Perm q) :
    (removeDead dead p).Perm (removeDead dead q) :=
  h.map (removeDeadRegion dead)

private theorem RawStep_perm_step {p q p' : Pos} (hpq : p.Perm q) (hstep : RawStep p p') :
    ∃ q', RawStep q q' ∧ p'.Perm q' := by
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    obtain ⟨qPreR, qSufR, hq, hrest⟩ := perm_split hpq rfl
    have hc' : FreshIn c (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq hc
    have huNew' : FreshIn uNew (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq huNew
    have hvNew' : FreshIn vNew (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq hvNew
    refine ⟨_, hq ▸ RawStep.merge qPreR qSufR bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
      hu0 hv0 hneq hc' huNew' hvNew' hcu hcv huv, ?_⟩
    exact removeDead_perm _ (perm_insert1 hrest)
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    obtain ⟨qPreR, qSufR, hq, hrest⟩ := perm_split hpq rfl
    have hc' : FreshIn c (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq hc
    have huNew' : FreshIn uNew (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq huNew
    refine ⟨_, hq ▸ RawStep.selfLoop qPreR qSufR bPre bSuf o1 o2 pPre pSuf u c uNew
      hu hu0 hbip hc' huNew' hcu, ?_⟩
    exact perm_insert2 hrest
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    obtain ⟨qPreR, qSufR, hq, hrest⟩ := perm_split hpq rfl
    have hc' : FreshIn c (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq hc
    have huNew' : FreshIn uNew (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq huNew
    have hvNew' : FreshIn vNew (qPreR ++ _ :: qSufR) := hq ▸ FreshIn_perm hpq hvNew
    refine ⟨_, hq ▸ RawStep.sameSplit qPreR qSufR bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
      hu0 hv0 hneq hbip hc' huNew' hvNew' hcu hcv huv, ?_⟩
    exact removeDead_perm _ (perm_insert2 hrest)

/-- Permuting regions of a position yields a strongly bisimilar position. -/
theorem posBisim_perm_regions {p q : Pos} (h : p.Perm q) : PosBisim p q :=
  ⟨List.Perm, ⟨fun _ _ _ hab hs => RawStep_perm_step hab hs,
    fun _ _ _ hab hs =>
      let ⟨p', hp', hperm⟩ := RawStep_perm_step hab.symm hs
      ⟨p', hp', hperm.symm⟩⟩, h⟩

/-! #### 5.5 Disjoint Append Decomposition, Lifting & Congruence -/

/-- Two positions share no paired 1-life vertex IDs. -/
def DisjointPaired (p q : Pos) : Prop := ∀ v, v ∈ pairedVerts p → v ∉ pairedVerts q

theorem DisjointPaired.symm {p q : Pos} (h : DisjointPaired p q) : DisjointPaired q p :=
  fun v hv hvp => h v hvp hv

private theorem disjointPaired_append_left {a b c : Pos}
    (h1 : DisjointPaired a c) (h2 : DisjointPaired b c) : DisjointPaired (a ++ b) c := by
  intro v hv
  rw [pairedVerts_append, List.mem_append] at hv
  rcases hv with ha | hb
  · exact h1 v ha
  · exact h2 v hb

private theorem disjointPaired_append_right {a b c : Pos}
    (h1 : DisjointPaired a b) (h2 : DisjointPaired a c) : DisjointPaired a (b ++ c) :=
  (disjointPaired_append_left h1.symm h2.symm).symm

private theorem removeDead_append (dead : List Nat) (p q : Pos) :
    removeDead dead (p ++ q) = removeDead dead p ++ removeDead dead q :=
  List.map_append

private theorem removeDead_eq_self {dead : List Nat} {p : Pos}
    (hdead : ∀ d ∈ dead, d ≥ 3) (hdisj : ∀ d ∈ dead, d ∉ pairedVerts p) :
    removeDead dead p = p := by
  apply list_map_eq_self
  intro r hr
  apply list_map_eq_self
  intro b hb
  unfold removeDeadBoundary
  rw [List.filter_eq_self]
  intro v hv
  apply not_contains_iff_not_mem.mpr
  intro hvd
  exact hdisj v hvd (mem_pairedVerts_iff.mpr ⟨r, hr, b, hb, hv, hdead v hvd⟩)

private theorem FreshIn_append_left {w : Nat} {p q : Pos} (h : FreshIn w (p ++ q)) : FreshIn w p :=
  ⟨h.1, fun hm => h.2 (by rw [pairedVerts_append]; exact List.mem_append_left _ hm)⟩

private theorem FreshIn_append_right {w : Nat} {p q : Pos} (h : FreshIn w (p ++ q)) : FreshIn w q :=
  ⟨h.1, fun hm => h.2 (by rw [pairedVerts_append]; exact List.mem_append_right _ hm)⟩

private theorem FreshIn_append {w : Nat} {p q : Pos} (hp : FreshIn w p) (hq : FreshIn w q) :
    FreshIn w (p ++ q) :=
  ⟨hp.1, fun hm => by
    rw [pairedVerts_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact hp.2 h1
    · exact hq.2 h2⟩

private theorem list_append_eq_append_cons {α : Type} {p q rPre rSuf : List α} {x : α}
    (h : p ++ q = rPre ++ x :: rSuf) :
    (∃ s, p = rPre ++ x :: s ∧ rSuf = s ++ q) ∨
    (∃ t, q = t ++ x :: rSuf ∧ rPre = p ++ t) := by
  induction p generalizing rPre with
  | nil =>
    simp only [List.nil_append] at h
    exact Or.inr ⟨rPre, h, rfl⟩
  | cons a as ih =>
    cases rPre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨as, by simp [h.1], h.2.symm⟩
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨s, hp, hsuf⟩ | ⟨t, hq, hpre⟩
      · exact Or.inl ⟨s, by simp [h.1, hp], hsuf⟩
      · exact Or.inr ⟨t, hq, by simp [h.1, hpre]⟩

/-- Every move in `p ++ q` (with `DisjointPaired p q`) acts exclusively on `p` or on `q` and preserves disjointness. -/
private theorem RawStep_append_cases {p q r : Pos} (hdisj : DisjointPaired p q)
    (hstep : RawStep (p ++ q) r) :
    (∃ p', RawStep p p' ∧ r = p' ++ q ∧ DisjointPaired p' q) ∨
    (∃ q', RawStep q q' ∧ r = p ++ q' ∧ DisjointPaired p q') := by
  generalize hpq : p ++ q = pq at hstep
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
    have hsplit := list_append_eq_append_cons hpq
    have hP := walkMerge_props u pPre pSuf uNew hu0 huNew.1
    have hQ := walkMerge_props v qPre qSuf vNew hv0 hvNew.1
    rcases hsplit with ⟨s, hp_eq, hsuf_eq⟩ | ⟨t, hq_eq, hpre_eq⟩
    · left
      subst hsuf_eq
      have hp_f : ∀ w, FreshIn w (rPre ++ reg0 :: (s ++ q)) → FreshIn w p := fun w hw => by
        rw [hp_eq]
        have : rPre ++ reg0 :: (s ++ q) = (rPre ++ reg0 :: s) ++ q := by simp [List.append_assoc]
        rw [this] at hw
        exact FreshIn_append_left hw
      have hdead_ge3 : ∀ d ∈ (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2, d ≥ 3 := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (hP.1 d h1).2
        · exact (hQ.1 d h2).2
      have hdead_in_p : ∀ d ∈ (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2, d ∈ pairedVerts p := by
        intro d hd
        rw [hp_eq, mem_pairedVerts_iff]
        rcases List.mem_append.mp hd with h1 | h2
        · obtain ⟨rfl, hd3⟩ := hP.1 d h1
          exact ⟨reg0, by simp [reg0], pPre ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
        · obtain ⟨rfl, hd3⟩ := hQ.1 d h2
          exact ⟨reg0, by simp [reg0], qPre ++ [d] ++ qSuf, by simp [reg0], by simp, hd3⟩
      let wp := walkMerge u pPre pSuf uNew
      let wq := walkMerge v qPre qSuf vNew
      let merged := wp.1 ++ [c] ++ wq.1 ++ [c]
      let p' := removeDead (wp.2 ++ wq.2) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: s)
      refine ⟨p', ?_, ?_, ?_⟩
      · rw [hp_eq]
        exact RawStep.merge rPre s bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
          hu0 hv0 hneq (hp_eq ▸ hp_f c hc) (hp_eq ▸ hp_f uNew huNew) (hp_eq ▸ hp_f vNew hvNew) hcu hcv huv
      · dsimp only
        have hassoc : rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: (s ++ q) =
            (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: s) ++ q := by simp [List.append_assoc]
        change removeDead (wp.2 ++ wq.2) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: (s ++ q)) = p' ++ q
        rw [hassoc, removeDead_append]
        congr 1
        exact removeDead_eq_self hdead_ge3 (fun d hd => hdisj d (hdead_in_p d hd))
      · intro x hx hxq
        have hx' := (mem_pairedVerts_removeDead_iff.mp hx).1
        rw [mem_pairedVerts_iff] at hx'
        obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx'
        have hc_notq : c ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ hc)).2
        have hu_notq : uNew ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ huNew)).2
        have hv_notq : vNew ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ hvNew)).2
        simp only [List.mem_append, List.mem_cons] at hreg
        rcases hreg with h1 | rfl | h2
        · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩) hxq
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with ((h1 | h1) | h1) | rfl
          · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · simp only [merged, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with ((hwp | rfl) | hwq) | rfl
            · rcases hP.2.1 x hwp hx3 with ha | hp1 | hp2
              · split at ha
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hu_notq hxq
                · cases ha
              · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp1], hx3⟩) hxq
              · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp2], hx3⟩) hxq
            · exact hc_notq hxq
            · rcases hQ.2.1 x hwq hx3 with ha | hq1 | hq2
              · split at ha
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hv_notq hxq
                · cases ha
              · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq1], hx3⟩) hxq
              · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq2], hx3⟩) hxq
            · exact hc_notq hxq
        · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩) hxq
    · right
      subst hpre_eq
      have hq_f : ∀ w, FreshIn w ((p ++ t) ++ reg0 :: rSuf) → FreshIn w q := fun w hw => by
        rw [hq_eq]
        have : (p ++ t) ++ reg0 :: rSuf = p ++ (t ++ reg0 :: rSuf) := by simp [List.append_assoc]
        rw [this] at hw
        exact FreshIn_append_right hw
      have hdead_ge3 : ∀ d ∈ (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2, d ≥ 3 := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (hP.1 d h1).2
        · exact (hQ.1 d h2).2
      have hdead_in_q : ∀ d ∈ (walkMerge u pPre pSuf uNew).2 ++ (walkMerge v qPre qSuf vNew).2, d ∈ pairedVerts q := by
        intro d hd
        rw [hq_eq, mem_pairedVerts_iff]
        rcases List.mem_append.mp hd with h1 | h2
        · obtain ⟨rfl, hd3⟩ := hP.1 d h1
          exact ⟨reg0, by simp [reg0], pPre ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
        · obtain ⟨rfl, hd3⟩ := hQ.1 d h2
          exact ⟨reg0, by simp [reg0], qPre ++ [d] ++ qSuf, by simp [reg0], by simp, hd3⟩
      let wp := walkMerge u pPre pSuf uNew
      let wq := walkMerge v qPre qSuf vNew
      let merged := wp.1 ++ [c] ++ wq.1 ++ [c]
      let q' := removeDead (wp.2 ++ wq.2) (t ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)
      refine ⟨q', ?_, ?_, ?_⟩
      · rw [hq_eq]
        exact RawStep.merge t rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew
          hu0 hv0 hneq (hq_eq ▸ hq_f c hc) (hq_eq ▸ hq_f uNew huNew) (hq_eq ▸ hq_f vNew hvNew) hcu hcv huv
      · dsimp only
        have hassoc : (p ++ t) ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf =
            p ++ (t ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf) := by simp [List.append_assoc]
        change removeDead (wp.2 ++ wq.2) ((p ++ t) ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf) = p ++ q'
        rw [hassoc, removeDead_append]
        congr 1
        exact removeDead_eq_self hdead_ge3 (fun d hd => hdisj.symm d (hdead_in_q d hd))
      · intro x hxp hxq
        have hx' := (mem_pairedVerts_removeDead_iff.mp hxq).1
        rw [mem_pairedVerts_iff] at hx'
        obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx'
        have hc_notp : c ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ hc)).2
        have hu_notp : uNew ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ huNew)).2
        have hv_notp : vNew ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ hvNew)).2
        simp only [List.mem_append, List.mem_cons] at hreg
        rcases hreg with h1 | rfl | h2
        · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩)
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with ((h1 | h1) | h1) | rfl
          · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
          · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
          · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
          · simp only [merged, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with ((hwp | rfl) | hwq) | rfl
            · rcases hP.2.1 x hwp hx3 with ha | hp1 | hp2
              · split at ha
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hu_notp hxp
                · cases ha
              · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp1], hx3⟩)
              · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp2], hx3⟩)
            · exact hc_notp hxp
            · rcases hQ.2.1 x hwq hx3 with ha | hq1 | hq2
              · split at ha
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hv_notp hxp
                · cases ha
              · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq1], hx3⟩)
              · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq2], hx3⟩)
            · exact hc_notp hxp
        · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩)
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf
    have hsplit := list_append_eq_append_cons hpq
    rcases hsplit with ⟨s, hp_eq, hsuf_eq⟩ | ⟨t, hq_eq, hpre_eq⟩
    · left
      subst hsuf_eq
      have hp_f : ∀ w, FreshIn w (rPre ++ reg0 :: (s ++ q)) → FreshIn w p := fun w hw => by
        rw [hp_eq]
        have : rPre ++ reg0 :: (s ++ q) = (rPre ++ reg0 :: s) ++ q := by simp [List.append_assoc]
        rw [this] at hw
        exact FreshIn_append_left hw
      let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
      let b2 := if u = 0 then [uNew, c] else [c]
      let p' := rPre ++ (b1 :: o1) :: (b2 :: o2) :: s
      refine ⟨p', ?_, by dsimp only [p', b1, b2]; simp [List.append_assoc], ?_⟩
      · rw [hp_eq]
        exact RawStep.selfLoop rPre s bPre bSuf o1 o2 pPre pSuf u c uNew
          hu hu0 hbip (hp_eq ▸ hp_f c hc) (hp_eq ▸ hp_f uNew huNew) hcu
      · intro x hx hxq
        have hc_notq : c ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ hc)).2
        have hu_notq : uNew ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ huNew)).2
        rw [mem_pairedVerts_iff] at hx
        obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx
        simp only [p', List.mem_append, List.mem_cons] at hreg
        rcases hreg with h1 | rfl | rfl | h2
        · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩) hxq
        · rcases List.mem_cons.mp hb with rfl | ho1
          · rcases hu with rfl | rfl
            · simp only [b1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hxb with rfl | rfl
              · exact hu_notq hxq
              · exact hc_notq hxq
            · simp only [b1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hxb with (hs | hp1) | rfl
              · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hs], hx3⟩) hxq
              · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hp1], hx3⟩) hxq
              · exact hc_notq hxq
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl ho1)) with h1 | h2
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
        · rcases List.mem_cons.mp hb with rfl | ho2
          · rcases hu with rfl | rfl
            · simp only [b2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hxb with rfl | rfl
              · exact hu_notq hxq
              · exact hc_notq hxq
            · simp only [b2, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false] at hxb
              subst hxb; exact hc_notq hxq
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr ho2)) with h1 | h2
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
        · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩) hxq
    · right
      subst hpre_eq
      have hq_f : ∀ w, FreshIn w ((p ++ t) ++ reg0 :: rSuf) → FreshIn w q := fun w hw => by
        rw [hq_eq]
        have : (p ++ t) ++ reg0 :: rSuf = p ++ (t ++ reg0 :: rSuf) := by simp [List.append_assoc]
        rw [this] at hw
        exact FreshIn_append_right hw
      let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
      let b2 := if u = 0 then [uNew, c] else [c]
      let q' := t ++ (b1 :: o1) :: (b2 :: o2) :: rSuf
      refine ⟨q', ?_, by dsimp only [q', b1, b2]; simp [List.append_assoc], ?_⟩
      · rw [hq_eq]
        exact RawStep.selfLoop t rSuf bPre bSuf o1 o2 pPre pSuf u c uNew
          hu hu0 hbip (hq_eq ▸ hq_f c hc) (hq_eq ▸ hq_f uNew huNew) hcu
      · intro x hxp hxq
        have hc_notp : c ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ hc)).2
        have hu_notp : uNew ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ huNew)).2
        rw [mem_pairedVerts_iff] at hxq
        obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hxq
        simp only [q', List.mem_append, List.mem_cons] at hreg
        rcases hreg with h1 | rfl | rfl | h2
        · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩)
        · rcases List.mem_cons.mp hb with rfl | ho1
          · rcases hu with rfl | rfl
            · simp only [b1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hxb with rfl | rfl
              · exact hu_notp hxp
              · exact hc_notp hxp
            · simp only [b1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hxb with (hs | hp1) | rfl
              · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hs], hx3⟩)
              · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hp1], hx3⟩)
              · exact hc_notp hxp
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl ho1)) with h1 | h2
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩)
        · rcases List.mem_cons.mp hb with rfl | ho2
          · rcases hu with rfl | rfl
            · simp only [b2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
              rcases hxb with rfl | rfl
              · exact hu_notp hxp
              · exact hc_notp hxp
            · simp only [b2, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false] at hxb
              subst hxb; exact hc_notp hxp
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr ho2)) with h1 | h2
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩)
        · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩)
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
    have hsplit := list_append_eq_append_cons hpq
    have hU := splitKeep_props u uNew hu0 huNew.1
    have hV := splitKeep_props v vNew hv0 hvNew.1
    rcases hsplit with ⟨s, hp_eq, hsuf_eq⟩ | ⟨t, hq_eq, hpre_eq⟩
    · left
      subst hsuf_eq
      have hp_f : ∀ w, FreshIn w (rPre ++ reg0 :: (s ++ q)) → FreshIn w p := fun w hw => by
        rw [hp_eq]
        have : rPre ++ reg0 :: (s ++ q) = (rPre ++ reg0 :: s) ++ q := by simp [List.append_assoc]
        rw [this] at hw
        exact FreshIn_append_left hw
      have hdead_ge3 : ∀ d ∈ (splitKeep u uNew).2 ++ (splitKeep v vNew).2, d ≥ 3 := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (hU.1 d h1).2
        · exact (hV.1 d h2).2
      have hdead_in_p : ∀ d ∈ (splitKeep u uNew).2 ++ (splitKeep v vNew).2, d ∈ pairedVerts p := by
        intro d hd
        rw [hp_eq, mem_pairedVerts_iff]
        rcases List.mem_append.mp hd with h1 | h2
        · obtain ⟨rfl, hd3⟩ := hU.1 d h1
          exact ⟨reg0, by simp [reg0], pPre ++ [d] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp, hd3⟩
        · obtain ⟨rfl, hd3⟩ := hV.1 d h2
          exact ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
      let spU := splitKeep u uNew
      let spV := splitKeep v vNew
      let b1 := spV.1 ++ pSuf ++ pPre ++ spU.1 ++ [c]
      let b2 := spU.1 ++ pMid ++ spV.1 ++ [c]
      let p' := removeDead (spU.2 ++ spV.2) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: s)
      refine ⟨p', ?_, ?_, ?_⟩
      · rw [hp_eq]
        exact RawStep.sameSplit rPre s bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
          hu0 hv0 hneq hbip (hp_eq ▸ hp_f c hc) (hp_eq ▸ hp_f uNew huNew) (hp_eq ▸ hp_f vNew hvNew) hcu hcv huv
      · dsimp only
        have hassoc : rPre ++ (b1 :: o1) :: (b2 :: o2) :: (s ++ q) =
            (rPre ++ (b1 :: o1) :: (b2 :: o2) :: s) ++ q := by simp [List.append_assoc]
        change removeDead (spU.2 ++ spV.2) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: (s ++ q)) = p' ++ q
        rw [hassoc, removeDead_append]
        congr 1
        exact removeDead_eq_self hdead_ge3 (fun d hd => hdisj d (hdead_in_p d hd))
      · intro x hx hxq
        have hx' := (mem_pairedVerts_removeDead_iff.mp hx).1
        rw [mem_pairedVerts_iff] at hx'
        obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx'
        have hc_notq : c ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ hc)).2
        have hu_notq : uNew ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ huNew)).2
        have hv_notq : vNew ∉ pairedVerts q := (FreshIn_append_right (hpq ▸ hvNew)).2
        simp only [List.mem_append, List.mem_cons] at hreg
        rcases hreg with h1 | rfl | rfl | h2
        · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩) hxq
        · rcases List.mem_cons.mp hb with rfl | ho1
          · simp only [b1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with (((hvK | hsuf) | hpre) | huK) | rfl
            · have ha := hV.2.1 x hvK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hv_notq hxq
              · cases ha
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hsuf], hx3⟩) hxq
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hpre], hx3⟩) hxq
            · have ha := hU.2.1 x huK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hu_notq hxq
              · cases ha
            · exact hc_notq hxq
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl ho1)) with h1 | h2
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
        · rcases List.mem_cons.mp hb with rfl | ho2
          · simp only [b2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with ((huK | hmid) | hvK) | rfl
            · have ha := hU.2.1 x huK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hu_notq hxq
              · cases ha
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hmid], hx3⟩) hxq
            · have ha := hV.2.1 x hvK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hv_notq hxq
              · cases ha
            · exact hc_notq hxq
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr ho2)) with h1 | h2
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
            · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
        · exact hdisj x (hp_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩) hxq
    · right
      subst hpre_eq
      have hq_f : ∀ w, FreshIn w ((p ++ t) ++ reg0 :: rSuf) → FreshIn w q := fun w hw => by
        rw [hq_eq]
        have : (p ++ t) ++ reg0 :: rSuf = p ++ (t ++ reg0 :: rSuf) := by simp [List.append_assoc]
        rw [this] at hw
        exact FreshIn_append_right hw
      have hdead_ge3 : ∀ d ∈ (splitKeep u uNew).2 ++ (splitKeep v vNew).2, d ≥ 3 := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (hU.1 d h1).2
        · exact (hV.1 d h2).2
      have hdead_in_q : ∀ d ∈ (splitKeep u uNew).2 ++ (splitKeep v vNew).2, d ∈ pairedVerts q := by
        intro d hd
        rw [hq_eq, mem_pairedVerts_iff]
        rcases List.mem_append.mp hd with h1 | h2
        · obtain ⟨rfl, hd3⟩ := hU.1 d h1
          exact ⟨reg0, by simp [reg0], pPre ++ [d] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp, hd3⟩
        · obtain ⟨rfl, hd3⟩ := hV.1 d h2
          exact ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
      let spU := splitKeep u uNew
      let spV := splitKeep v vNew
      let b1 := spV.1 ++ pSuf ++ pPre ++ spU.1 ++ [c]
      let b2 := spU.1 ++ pMid ++ spV.1 ++ [c]
      let q' := removeDead (spU.2 ++ spV.2) (t ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
      refine ⟨q', ?_, ?_, ?_⟩
      · rw [hq_eq]
        exact RawStep.sameSplit t rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew
          hu0 hv0 hneq hbip (hq_eq ▸ hq_f c hc) (hq_eq ▸ hq_f uNew huNew) (hq_eq ▸ hq_f vNew hvNew) hcu hcv huv
      · dsimp only
        have hassoc : (p ++ t) ++ (b1 :: o1) :: (b2 :: o2) :: rSuf =
            p ++ (t ++ (b1 :: o1) :: (b2 :: o2) :: rSuf) := by simp [List.append_assoc]
        change removeDead (spU.2 ++ spV.2) ((p ++ t) ++ (b1 :: o1) :: (b2 :: o2) :: rSuf) = p ++ q'
        rw [hassoc, removeDead_append]
        congr 1
        exact removeDead_eq_self hdead_ge3 (fun d hd => hdisj.symm d (hdead_in_q d hd))
      · intro x hxp hxq
        have hx' := (mem_pairedVerts_removeDead_iff.mp hxq).1
        rw [mem_pairedVerts_iff] at hx'
        obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx'
        have hc_notp : c ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ hc)).2
        have hu_notp : uNew ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ huNew)).2
        have hv_notp : vNew ∉ pairedVerts p := (FreshIn_append_left (hpq ▸ hvNew)).2
        simp only [List.mem_append, List.mem_cons] at hreg
        rcases hreg with h1 | rfl | rfl | h2
        · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩)
        · rcases List.mem_cons.mp hb with rfl | ho1
          · simp only [b1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with (((hvK | hsuf) | hpre) | huK) | rfl
            · have ha := hV.2.1 x hvK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hv_notp hxp
              · cases ha
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hsuf], hx3⟩)
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hpre], hx3⟩)
            · have ha := hU.2.1 x huK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hu_notp hxp
              · cases ha
            · exact hc_notp hxp
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl ho1)) with h1 | h2
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩)
        · rcases List.mem_cons.mp hb with rfl | ho2
          · simp only [b2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with ((huK | hmid) | hvK) | rfl
            · have ha := hU.2.1 x huK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hu_notp hxp
              · cases ha
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hmid], hx3⟩)
            · have ha := hV.2.1 x hvK hx3
              split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hv_notp hxp
              · cases ha
            · exact hc_notp hxp
          · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr ho2)) with h1 | h2
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩)
            · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩)
        · exact hdisj x hxp (hq_eq ▸ mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩)

/-- Lift a move `RawStep p p'` to both `p ++ q` and `q ++ p` simultaneously, avoiding `pairedVerts q`. -/
private theorem RawStep_lift_both {p q p' : Pos} (hdisj : DisjointPaired p q) (hstep : RawStep p p') :
    ∃ p'', RawStep p p'' ∧ RawStep (p ++ q) (p'' ++ q) ∧ RawStep (q ++ p) (q ++ p'') ∧
      DisjointPaired p'' q ∧ PosBisim p' p'' := by
  have hc1 : FreshIn (freshVert (p ++ q)) (p ++ q) := by simpa using freshVert_fresh (p ++ q) 0
  have hu1 : FreshIn (freshVert (p ++ q) + 1) (p ++ q) := freshVert_fresh (p ++ q) 1
  have hv1 : FreshIn (freshVert (p ++ q) + 2) (p ++ q) := freshVert_fresh (p ++ q) 2
  have hc1_qp : FreshIn (freshVert (p ++ q)) (q ++ p) := FreshIn_perm List.perm_append_comm hc1
  have hu1_qp : FreshIn (freshVert (p ++ q) + 1) (q ++ p) := FreshIn_perm List.perm_append_comm hu1
  have hv1_qp : FreshIn (freshVert (p ++ q) + 2) (q ++ p) := FreshIn_perm List.perm_append_comm hv1
  have h01 : freshVert (p ++ q) ≠ freshVert (p ++ q) + 1 := by omega
  have h02 : freshVert (p ++ q) ≠ freshVert (p ++ q) + 2 := by omega
  have h12 : freshVert (p ++ q) + 1 ≠ freshVert (p ++ q) + 2 := by omega
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c uNew vNew hu0 hv0 hneq hc huNew hvNew hcu hcv huv =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf
    let p_src : Pos := rPre ++ reg0 :: rSuf
    let c1 := freshVert (p_src ++ q)
    let u1 := freshVert (p_src ++ q) + 1
    let v1 := freshVert (p_src ++ q) + 2
    obtain ⟨π, hπc, hπu, hπv, hπfix⟩ := exists_vertPerm_three (pairedVerts p_src)
      hc huNew hvNew (FreshIn_append_left hc1) (FreshIn_append_left hu1) (FreshIn_append_left hv1)
      hcu hcv huv h01 h02 h12
    let wp := walkMerge u pPre pSuf u1
    let wq := walkMerge v qPre qSuf v1
    let merged := wp.1 ++ [c1] ++ wq.1 ++ [c1]
    let p'' := removeDead (wp.2 ++ wq.2) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf)
    have hP := walkMerge_props u pPre pSuf u1 hu0 hu1.1
    have hQ := walkMerge_props v qPre qSuf v1 hv0 hv1.1
    have hdead_ge3 : ∀ d ∈ wp.2 ++ wq.2, d ≥ 3 := by
      intro d hd; rcases List.mem_append.mp hd with h1 | h2
      · exact (hP.1 d h1).2
      · exact (hQ.1 d h2).2
    have hdead_in_p : ∀ d ∈ wp.2 ++ wq.2, d ∈ pairedVerts p_src := by
      intro d hd; rw [mem_pairedVerts_iff]
      rcases List.mem_append.mp hd with h1 | h2
      · obtain ⟨rfl, hd3⟩ := hP.1 d h1; exact ⟨reg0, by simp [p_src], pPre ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
      · obtain ⟨rfl, hd3⟩ := hQ.1 d h2; exact ⟨reg0, by simp [p_src], qPre ++ [d] ++ qSuf, by simp [reg0], by simp, hd3⟩
    have hrm_q : removeDead (wp.2 ++ wq.2) q = q :=
      removeDead_eq_self hdead_ge3 (fun d hd => hdisj d (hdead_in_p d hd))
    have hp''_step : RawStep p_src p'' :=
      RawStep.merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c1 u1 v1
        hu0 hv0 hneq (FreshIn_append_left hc1) (FreshIn_append_left hu1) (FreshIn_append_left hv1) h01 h02 h12
    have hpq_step : RawStep (p_src ++ q) (p'' ++ q) := by
      have h1 : p_src ++ q = rPre ++ reg0 :: (rSuf ++ q) := by simp [p_src, List.append_assoc]
      have h2 : p'' ++ q = removeDead (wp.2 ++ wq.2) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: (rSuf ++ q)) := by
        have ha : rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: (rSuf ++ q) =
            (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf) ++ q := by simp [List.append_assoc]
        rw [ha, removeDead_append, hrm_q]
      rw [h1, h2]
      exact RawStep.merge rPre (rSuf ++ q) bPre bMid bSuf pPre pSuf qPre qSuf u v c1 u1 v1
        hu0 hv0 hneq (h1 ▸ hc1) (h1 ▸ hu1) (h1 ▸ hv1) h01 h02 h12
    have hqp_step : RawStep (q ++ p_src) (q ++ p'') := by
      have h1 : q ++ p_src = (q ++ rPre) ++ reg0 :: rSuf := by simp [p_src, List.append_assoc]
      have h2 : q ++ p'' = removeDead (wp.2 ++ wq.2) ((q ++ rPre) ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf) := by
        have ha : (q ++ rPre) ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf =
            q ++ (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf) := by simp [List.append_assoc]
        rw [ha, removeDead_append, hrm_q]
      rw [h1, h2]
      exact RawStep.merge (q ++ rPre) rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v c1 u1 v1
        hu0 hv0 hneq (h1 ▸ hc1_qp) (h1 ▸ hu1_qp) (h1 ▸ hv1_qp) h01 h02 h12
    have hdisj'' : DisjointPaired p'' q := by
      intro x hx hxq
      have hx' := (mem_pairedVerts_removeDead_iff.mp hx).1
      rw [mem_pairedVerts_iff] at hx'
      obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx'
      simp only [List.mem_append, List.mem_cons] at hreg
      rcases hreg with h1 | rfl | h2
      · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩) hxq
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with ((h1 | h1) | h1) | rfl
        · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
        · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
        · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
        · simp only [merged, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
          rcases hxb with ((hwp | rfl) | hwq) | rfl
          · rcases hP.2.1 x hwp hx3 with ha | hp1 | hp2
            · split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (FreshIn_append_right hu1).2 hxq
              · cases ha
            · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp1], hx3⟩) hxq
            · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pSuf, by simp [reg0], by simp [hp2], hx3⟩) hxq
          · exact (FreshIn_append_right hc1).2 hxq
          · rcases hQ.2.1 x hwq hx3 with ha | hq1 | hq2
            · split at ha
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (FreshIn_append_right hv1).2 hxq
              · cases ha
            · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq1], hx3⟩) hxq
            · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], qPre ++ [v] ++ qSuf, by simp [reg0], by simp [hq2], hx3⟩) hxq
          · exact (FreshIn_append_right hc1).2 hxq
      · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩) hxq
    have hren := renamePos_merge_eq π rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v
      c uNew vNew c1 u1 v1 hπc hπu hπv hπfix
    have hbis : PosBisim _ p'' := hren ▸ posBisim_rename π _
    exact ⟨p'', hp''_step, hpq_step, hqp_step, hdisj'', hbis⟩
  | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf
    let p_src : Pos := rPre ++ reg0 :: rSuf
    let c1 := freshVert (p_src ++ q)
    let u1 := freshVert (p_src ++ q) + 1
    let v_dummy : Nat := freshVert (p_src ++ q) + 2 + c + uNew
    have hv_dummy : FreshIn v_dummy p_src := by
      have h := FreshIn_append_left (freshVert_fresh (p_src ++ q) (2 + c + uNew))
      simpa [v_dummy, Nat.add_assoc] using h
    have hcd : c ≠ v_dummy := by dsimp [v_dummy, Vertex]; omega
    have hud : uNew ≠ v_dummy := by dsimp [v_dummy, Vertex]; omega
    obtain ⟨π, hπc, hπu, _, hπfix⟩ := exists_vertPerm_three (pairedVerts p_src)
      hc huNew hv_dummy (FreshIn_append_left hc1) (FreshIn_append_left hu1) (FreshIn_append_left hv1)
      hcu hcd hud h01 h02 h12
    let b1' := if u = 0 then [u1, c1] else pSuf ++ pPre ++ [c1]
    let b2' := if u = 0 then [u1, c1] else [c1]
    let p'' := rPre ++ (b1' :: o1) :: (b2' :: o2) :: rSuf
    have hp''_step : RawStep p_src p'' :=
      RawStep.selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c1 u1 hu hu0 hbip
        (FreshIn_append_left hc1) (FreshIn_append_left hu1) h01
    have hpq_step : RawStep (p_src ++ q) (p'' ++ q) := by
      have h1 : p_src ++ q = rPre ++ reg0 :: (rSuf ++ q) := by simp [p_src, List.append_assoc]
      have h2 : p'' ++ q = rPre ++ (b1' :: o1) :: (b2' :: o2) :: (rSuf ++ q) := by simp [p'', List.append_assoc]
      rw [h1, h2]
      exact RawStep.selfLoop rPre (rSuf ++ q) bPre bSuf o1 o2 pPre pSuf u c1 u1 hu hu0 hbip
        (h1 ▸ hc1) (h1 ▸ hu1) h01
    have hqp_step : RawStep (q ++ p_src) (q ++ p'') := by
      have h1 : q ++ p_src = (q ++ rPre) ++ reg0 :: rSuf := by simp [p_src, List.append_assoc]
      have h2 : q ++ p'' = (q ++ rPre) ++ (b1' :: o1) :: (b2' :: o2) :: rSuf := by simp [p'', List.append_assoc]
      rw [h1, h2]
      exact RawStep.selfLoop (q ++ rPre) rSuf bPre bSuf o1 o2 pPre pSuf u c1 u1 hu hu0 hbip
        (h1 ▸ hc1_qp) (h1 ▸ hu1_qp) h01
    have hdisj'' : DisjointPaired p'' q := by
      intro x hx hxq
      rw [mem_pairedVerts_iff] at hx
      obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx
      simp only [p'', List.mem_append, List.mem_cons] at hreg
      rcases hreg with h1 | rfl | rfl | h2
      · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩) hxq
      · rcases List.mem_cons.mp hb with rfl | ho1
        · rcases hu with rfl | rfl
          · simp only [b1', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with rfl | rfl
            · exact (FreshIn_append_right hu1).2 hxq
            · exact (FreshIn_append_right hc1).2 hxq
          · simp only [b1', show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with (hs | hp1) | rfl
            · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hs], hx3⟩) hxq
            · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [1] ++ pSuf, by simp [reg0], by simp [hp1], hx3⟩) hxq
            · exact (FreshIn_append_right hc1).2 hxq
        · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl ho1)) with h1 | h2
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
      · rcases List.mem_cons.mp hb with rfl | ho2
        · rcases hu with rfl | rfl
          · simp only [b2', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with rfl | rfl
            · exact (FreshIn_append_right hu1).2 hxq
            · exact (FreshIn_append_right hc1).2 hxq
          · simp only [b2', show (1 : Nat) ≠ 0 by omega, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hxb
            subst hxb; exact (FreshIn_append_right hc1).2 hxq
        · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr ho2)) with h1 | h2
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
      · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩) hxq
    have hren := renamePos_selfLoop_eq π rPre rSuf bPre bSuf o1 o2 pPre pSuf u
      c uNew c1 u1 hu hbip hπc hπu hπfix
    have hbis : PosBisim _ p'' := hren ▸ posBisim_rename π _
    exact ⟨p'', hp''_step, hpq_step, hqp_step, hdisj'', hbis⟩
  | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c uNew vNew hu0 hv0 hneq hbip hc huNew hvNew hcu hcv huv =>
    let reg0 : Region := bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf
    let p_src : Pos := rPre ++ reg0 :: rSuf
    let c1 := freshVert (p_src ++ q)
    let u1 := freshVert (p_src ++ q) + 1
    let v1 := freshVert (p_src ++ q) + 2
    obtain ⟨π, hπc, hπu, hπv, hπfix⟩ := exists_vertPerm_three (pairedVerts p_src)
      hc huNew hvNew (FreshIn_append_left hc1) (FreshIn_append_left hu1) (FreshIn_append_left hv1)
      hcu hcv huv h01 h02 h12
    let spU1 := splitKeep u u1
    let spV1 := splitKeep v v1
    let b1' := spV1.1 ++ pSuf ++ pPre ++ spU1.1 ++ [c1]
    let b2' := spU1.1 ++ pMid ++ spV1.1 ++ [c1]
    let p'' := removeDead (spU1.2 ++ spV1.2) (rPre ++ (b1' :: o1) :: (b2' :: o2) :: rSuf)
    have hU1 := splitKeep_props u u1 hu0 hu1.1
    have hV1 := splitKeep_props v v1 hv0 hv1.1
    have hdead_ge3 : ∀ d ∈ spU1.2 ++ spV1.2, d ≥ 3 := by
      intro d hd; rcases List.mem_append.mp hd with h1 | h2
      · exact (hU1.1 d h1).2
      · exact (hV1.1 d h2).2
    have hdead_in_p : ∀ d ∈ spU1.2 ++ spV1.2, d ∈ pairedVerts p_src := by
      intro d hd; rw [mem_pairedVerts_iff]
      rcases List.mem_append.mp hd with h1 | h2
      · obtain ⟨rfl, hd3⟩ := hU1.1 d h1; exact ⟨reg0, by simp [p_src], pPre ++ [d] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp, hd3⟩
      · obtain ⟨rfl, hd3⟩ := hV1.1 d h2; exact ⟨reg0, by simp [p_src], pPre ++ [u] ++ pMid ++ [d] ++ pSuf, by simp [reg0], by simp, hd3⟩
    have hrm_q : removeDead (spU1.2 ++ spV1.2) q = q :=
      removeDead_eq_self hdead_ge3 (fun d hd => hdisj d (hdead_in_p d hd))
    have hp''_step : RawStep p_src p'' :=
      RawStep.sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c1 u1 v1
        hu0 hv0 hneq hbip (FreshIn_append_left hc1) (FreshIn_append_left hu1) (FreshIn_append_left hv1)
        h01 h02 h12
    have hpq_step : RawStep (p_src ++ q) (p'' ++ q) := by
      have h1 : p_src ++ q = rPre ++ reg0 :: (rSuf ++ q) := by simp [p_src, List.append_assoc]
      have h2 : p'' ++ q = removeDead (spU1.2 ++ spV1.2) (rPre ++ (b1' :: o1) :: (b2' :: o2) :: (rSuf ++ q)) := by
        have ha : rPre ++ (b1' :: o1) :: (b2' :: o2) :: (rSuf ++ q) =
            (rPre ++ (b1' :: o1) :: (b2' :: o2) :: rSuf) ++ q := by simp [List.append_assoc]
        rw [ha, removeDead_append, hrm_q]
      rw [h1, h2]
      exact RawStep.sameSplit rPre (rSuf ++ q) bPre bSuf o1 o2 pPre pMid pSuf u v c1 u1 v1
        hu0 hv0 hneq hbip (h1 ▸ hc1) (h1 ▸ hu1) (h1 ▸ hv1) h01 h02 h12
    have hqp_step : RawStep (q ++ p_src) (q ++ p'') := by
      have h1 : q ++ p_src = (q ++ rPre) ++ reg0 :: rSuf := by simp [p_src, List.append_assoc]
      have h2 : q ++ p'' = removeDead (spU1.2 ++ spV1.2) ((q ++ rPre) ++ (b1' :: o1) :: (b2' :: o2) :: rSuf) := by
        have ha : (q ++ rPre) ++ (b1' :: o1) :: (b2' :: o2) :: rSuf =
            q ++ (rPre ++ (b1' :: o1) :: (b2' :: o2) :: rSuf) := by simp [List.append_assoc]
        rw [ha, removeDead_append, hrm_q]
      rw [h1, h2]
      exact RawStep.sameSplit (q ++ rPre) rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c1 u1 v1
        hu0 hv0 hneq hbip (h1 ▸ hc1_qp) (h1 ▸ hu1_qp) (h1 ▸ hv1_qp) h01 h02 h12
    have hdisj'' : DisjointPaired p'' q := by
      intro x hx hxq
      have hx' := (mem_pairedVerts_removeDead_iff.mp hx).1
      rw [mem_pairedVerts_iff] at hx'
      obtain ⟨reg, hreg, b, hb, hxb, hx3⟩ := hx'
      simp only [List.mem_append, List.mem_cons] at hreg
      rcases hreg with h1 | rfl | rfl | h2
      · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg, by simp [h1], b, hb, hxb, hx3⟩) hxq
      · rcases List.mem_cons.mp hb with rfl | ho1
        · simp only [b1', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
          rcases hxb with (((hvK | hsuf) | hpre) | huK) | rfl
          · have ha := hV1.2.1 x hvK hx3
            split at ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (FreshIn_append_right hv1).2 hxq
            · cases ha
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hsuf], hx3⟩) hxq
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hpre], hx3⟩) hxq
          · have ha := hU1.2.1 x huK hx3
            split at ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (FreshIn_append_right hu1).2 hxq
            · cases ha
          · exact (FreshIn_append_right hc1).2 hxq
        · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inl ho1)) with h1 | h2
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
      · rcases List.mem_cons.mp hb with rfl | ho2
        · simp only [b2', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
          rcases hxb with ((huK | hmid) | hvK) | rfl
          · have ha := hU1.2.1 x huK hx3
            split at ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (FreshIn_append_right hu1).2 hxq
            · cases ha
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], pPre ++ [u] ++ pMid ++ [v] ++ pSuf, by simp [reg0], by simp [hmid], hx3⟩) hxq
          · have ha := hV1.2.1 x hvK hx3
            split at ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (FreshIn_append_right hv1).2 hxq
            · cases ha
          · exact (FreshIn_append_right hc1).2 hxq
        · rcases List.mem_append.mp ((bipartition_mem_iff hbip b).mp (Or.inr ho2)) with h1 | h2
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h1], hxb, hx3⟩) hxq
          · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg0, by simp [reg0], b, by simp [reg0, h2], hxb, hx3⟩) hxq
      · exact hdisj x (mem_pairedVerts_iff.mpr ⟨reg, by simp [h2], b, hb, hxb, hx3⟩) hxq
    have hren := renamePos_sameSplit_eq π rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v
      c uNew vNew c1 u1 v1 hbip hπc hπu hπv hπfix
    have hbis : PosBisim _ p'' := hren ▸ posBisim_rename π _
    exact ⟨p'', hp''_step, hpq_step, hqp_step, hdisj'', hbis⟩

private theorem RawStep_lift_left {p q p' : Pos} (hdisj : DisjointPaired p q) (hstep : RawStep p p') :
    ∃ p'', RawStep p p'' ∧ RawStep (p ++ q) (p'' ++ q) ∧ DisjointPaired p'' q ∧ PosBisim p' p'' :=
  let ⟨p'', h1, h2, _, h4, h5⟩ := RawStep_lift_both hdisj hstep
  ⟨p'', h1, h2, h4, h5⟩

private theorem RawStep_lift_right {p q q' : Pos} (hdisj : DisjointPaired p q) (hstep : RawStep q q') :
    ∃ q'', RawStep q q'' ∧ RawStep (p ++ q) (p ++ q'') ∧ DisjointPaired p q'' ∧ PosBisim q' q'' :=
  let ⟨q'', h1, _, h3, h4, h5⟩ := RawStep_lift_both hdisj.symm hstep
  ⟨q'', h1, h3, h4.symm, h5⟩

/-! #### 5.6 `PosBisim` Congruence under Disjoint `++` -/

/-- Bisimulation is a congruence under `++` for paired-vertex-disjoint positions. -/
theorem PosBisim.append_disjoint {p₁ q₁ p₂ q₂ : Pos}
    (hd1 : DisjointPaired p₁ q₁) (hd2 : DisjointPaired p₂ q₂)
    (hp : PosBisim p₁ p₂) (hq : PosBisim q₁ q₂) :
    PosBisim (p₁ ++ q₁) (p₂ ++ q₂) := by
  let R : Pos → Pos → Prop := fun a b =>
    ∃ x₁ y₁ x₂ y₂, a = x₁ ++ y₁ ∧ b = x₂ ++ y₂ ∧
      DisjointPaired x₁ y₁ ∧ DisjointPaired x₂ y₂ ∧ PosBisim x₁ x₂ ∧ PosBisim y₁ y₂
  refine ⟨R, ⟨?_, ?_⟩, p₁, q₁, p₂, q₂, rfl, rfl, hd1, hd2, hp, hq⟩
  · rintro a b a' ⟨x₁, y₁, x₂, y₂, rfl, rfl, hdx1, hdx2, hx, hy⟩ haa'
    rcases RawStep_append_cases hdx1 haa' with ⟨x₁', hx₁', rfl, hdx1'⟩ | ⟨y₁', hy₁', rfl, hdy1'⟩
    · obtain ⟨Rx, ⟨hfx, hbx⟩, hRx⟩ := hx
      obtain ⟨x₂', hx₂', hRx'⟩ := hfx x₁ x₂ x₁' hRx hx₁'
      obtain ⟨x₂'', _, hstep2, hdx2'', hbis2⟩ := RawStep_lift_left hdx2 hx₂'
      exact ⟨x₂'' ++ y₂, hstep2, x₁', y₁, x₂'', y₂, rfl, rfl, hdx1', hdx2'',
        PosBisim.trans ⟨Rx, ⟨hfx, hbx⟩, hRx'⟩ hbis2, hy⟩
    · obtain ⟨Ry, ⟨hfy, hby⟩, hRy⟩ := hy
      obtain ⟨y₂', hy₂', hRy'⟩ := hfy y₁ y₂ y₁' hRy hy₁'
      obtain ⟨y₂'', _, hstep2, hdy2'', hbis2⟩ := RawStep_lift_right hdx2 hy₂'
      exact ⟨x₂ ++ y₂'', hstep2, x₁, y₁', x₂, y₂'', rfl, rfl, hdy1', hdy2'',
        hx, PosBisim.trans ⟨Ry, ⟨hfy, hby⟩, hRy'⟩ hbis2⟩
  · rintro a b b' ⟨x₁, y₁, x₂, y₂, rfl, rfl, hdx1, hdx2, hx, hy⟩ hbb'
    rcases RawStep_append_cases hdx2 hbb' with ⟨x₂', hx₂', rfl, hdx2'⟩ | ⟨y₂', hy₂', rfl, hdy2'⟩
    · obtain ⟨Rx, ⟨hfx, hbx⟩, hRx⟩ := hx
      obtain ⟨x₁', hx₁', hRx'⟩ := hbx x₁ x₂ x₂' hRx hx₂'
      obtain ⟨x₁'', _, hstep1, hdx1'', hbis1⟩ := RawStep_lift_left hdx1 hx₁'
      exact ⟨x₁'' ++ y₁, hstep1, x₁'', y₁, x₂', y₂, rfl, rfl, hdx1'', hdx2',
        PosBisim.trans hbis1.symm ⟨Rx, ⟨hfx, hbx⟩, hRx'⟩, hy⟩
    · obtain ⟨Ry, ⟨hfy, hby⟩, hRy⟩ := hy
      obtain ⟨y₁', hy₁', hRy'⟩ := hby y₁ y₂ y₂' hRy hy₂'
      obtain ⟨y₁'', _, hstep1, hdy1'', hbis1⟩ := RawStep_lift_right hdx1 hy₁'
      exact ⟨x₁ ++ y₁'', hstep1, x₁, y₁'', x₂, y₂', rfl, rfl, hdy1'', hdy2',
        hx, PosBisim.trans hbis1.symm ⟨Ry, ⟨hfy, hby⟩, hRy'⟩⟩

/-! #### 5.7 Sprague–Grundy Disjunctive Sum & Identical-Land Cancellation -/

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
  have hx' : x = 0 ∨ x = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide

private theorem xor_lt_cases : ∀ a b j : Nat, j < a ^^^ b → j ^^^ b < a ∨ j ^^^ a < b := by
  suffices ∀ n a b j, a + b + j ≤ n → j < a ^^^ b → j ^^^ b < a ∨ j ^^^ a < b from
    fun a b j h => this (a + b + j) a b j (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro a b j hsum hlt
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp at hlt
  | succ n ih =>
    intro a b j hsum hlt
    have ha := Nat.div_add_mod a 2
    have hb := Nat.div_add_mod b 2
    have hj := Nat.div_add_mod j 2
    have hab := Nat.div_add_mod (a ^^^ b) 2
    have hjb := Nat.div_add_mod (j ^^^ b) 2
    have hja := Nat.div_add_mod (j ^^^ a) 2
    rw [xor_div_two, xor_mod_two] at hab hjb hja
    have hma : a % 2 < 2 := Nat.mod_lt a (by omega)
    have hmb : b % 2 < 2 := Nat.mod_lt b (by omega)
    have hmj : j % 2 < 2 := Nat.mod_lt j (by omega)
    have hmab : (a % 2) ^^^ (b % 2) < 2 := xor_mod_lt_two _ _ hma hmb
    have hmjb : (j % 2) ^^^ (b % 2) < 2 := xor_mod_lt_two _ _ hmj hmb
    have hmja : (j % 2) ^^^ (a % 2) < 2 := xor_mod_lt_two _ _ hmj hma
    by_cases hdiv : j / 2 < (a / 2) ^^^ (b / 2)
    · have hlt_sum : a / 2 + b / 2 + j / 2 ≤ n := by omega
      rcases ih (a / 2) (b / 2) (j / 2) hlt_sum hdiv with h1 | h2
      · left; omega
      · right; omega
    · have hdiv_eq : j / 2 = (a / 2) ^^^ (b / 2) := by omega
      have hmod_lt : j % 2 < (a % 2) ^^^ (b % 2) := by omega
      have hjb_div : (j / 2) ^^^ (b / 2) = a / 2 := by
        rw [hdiv_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hja_div : (j / 2) ^^^ (a / 2) = b / 2 := by
        rw [hdiv_eq, Nat.xor_comm (a / 2) (b / 2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hma_cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hmb_cases : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hmj_cases : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hma_cases with hma0 | hma1 <;>
        rcases hmb_cases with hmb0 | hmb1 <;>
        rcases hmj_cases with hmj0 | hmj1
      · simp [hma0, hmb0, hmj0] at hmod_lt
      · simp [hma0, hmb0, hmj1] at hmod_lt
      · right; rw [hja_div] at hja; simp [hma0, hmj0] at hja; omega
      · simp [hma0, hmb1, hmj1] at hmod_lt
      · left; rw [hjb_div] at hjb; simp [hmb0, hmj0] at hjb; omega
      · simp [hma1, hmb0, hmj1] at hmod_lt
      · simp [hma1, hmb1, hmj0] at hmod_lt
      · simp [hma1, hmb1, hmj1] at hmod_lt

private theorem xor_cancel_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1

private theorem xor_cancel_left {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  have h1 := congrArg (c ^^^ ·) h
  simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h1

/-- **Sprague–Grundy Disjunctive Sum Theorem**:
For paired-vertex-disjoint planar Sprouts positions `p` and `q`,
`HasNimber p gp → HasNimber q gq → HasNimber (p ++ q) (gp ^^^ gq)`. -/
theorem hasNimber_append_disjoint {p q : Pos} {gp gq : Nat}
    (hdisj : DisjointPaired p q) (hp : HasNimber p gp) (hq : HasNimber q gq) :
    HasNimber (p ++ q) (gp ^^^ gq) := by
  suffices ∀ n p q gp gq, totalLives p + totalLives q ≤ n →
      DisjointPaired p q → HasNimber p gp → HasNimber q gq → HasNimber (p ++ q) (gp ^^^ gq) from
    this (totalLives p + totalLives q) p q gp gq (Nat.le_refl _) hdisj hp hq
  intro n
  induction n with
  | zero =>
    intro p q gp gq hle hdisj hp hq
    have hno_p : ∀ p', ¬ RawStep p p' := fun p' h => by have := RawStep_lives_lt h; omega
    have hno_q : ∀ q', ¬ RawStep q q' := fun q' h => by have := RawStep_lives_lt h; omega
    have hgp0 : gp = 0 := hasNimber_unique hp ((hasNimber_iff p 0).mpr ⟨fun _ h => by omega, fun p' h _ => hno_p p' h⟩)
    have hgq0 : gq = 0 := hasNimber_unique hq ((hasNimber_iff q 0).mpr ⟨fun _ h => by omega, fun q' h _ => hno_q q' h⟩)
    subst hgp0; subst hgq0
    rw [Nat.xor_self, hasNimber_iff]
    refine ⟨fun _ h => by omega, fun r hr _ => ?_⟩
    rcases RawStep_append_cases hdisj hr with ⟨p', hp', _, _⟩ | ⟨q', hq', _, _⟩
    · exact hno_p p' hp'
    · exact hno_q q' hq'
  | succ n ih =>
    intro p q gp gq hle hdisj hp hq
    rw [hasNimber_iff]
    refine ⟨?_, ?_⟩
    · intro g' hg'
      rcases xor_lt_cases gp gq g' hg' with hltp | hltq
      · obtain ⟨p', hp', hnp'⟩ := ((hasNimber_iff p gp).mp hp).1 (g' ^^^ gq) hltp
        obtain ⟨p'', hp'', hstep, hdisj'', hbis⟩ := RawStep_lift_left hdisj hp'
        have hnp'' : HasNimber p'' (g' ^^^ gq) := hbis.preserves_hasNimber.mp hnp'
        have hlt : totalLives p'' + totalLives q ≤ n := by have := RawStep_lives_lt hp''; omega
        have hres := ih p'' q (g' ^^^ gq) gq hlt hdisj'' hnp'' hq
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hres
        exact ⟨p'' ++ q, hstep, hres⟩
      · obtain ⟨q', hq', hnq'⟩ := ((hasNimber_iff q gq).mp hq).1 (g' ^^^ gp) hltq
        obtain ⟨q'', hq'', hstep, hdisj'', hbis⟩ := RawStep_lift_right hdisj hq'
        have hnq'' : HasNimber q'' (g' ^^^ gp) := hbis.preserves_hasNimber.mp hnq'
        have hlt : totalLives p + totalLives q'' ≤ n := by have := RawStep_lives_lt hq''; omega
        have hres := ih p q'' gp (g' ^^^ gp) hlt hdisj'' hp hnq''
        rw [Nat.xor_comm g' gp, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hres
        exact ⟨p ++ q'', hstep, hres⟩
    · intro r hr hnr
      rcases RawStep_append_cases hdisj hr with ⟨p', hp', rfl, hdisj'⟩ | ⟨q', hq', rfl, hdisj'⟩
      · obtain ⟨gp', hnp'⟩ := hasNimber_exists p'
        have hlt : totalLives p' + totalLives q ≤ n := by have := RawStep_lives_lt hp'; omega
        have hsum := ih p' q gp' gq hlt hdisj' hnp' hq
        have heq := xor_cancel_right (hasNimber_unique hsum hnr)
        exact ((hasNimber_iff p gp).mp hp).2 p' hp' (heq ▸ hnp')
      · obtain ⟨gq', hnq'⟩ := hasNimber_exists q'
        have hlt : totalLives p + totalLives q' ≤ n := by have := RawStep_lives_lt hq'; omega
        have hsum := ih p q' gp gq' hlt hdisj' hp hnq'
        have heq := xor_cancel_left (hasNimber_unique hsum hnr)
        exact ((hasNimber_iff q gq).mp hq).2 q' hq' (heq ▸ hnq')

/-- **Identical-Land Cancellation**:
The disjunctive sum of two disjoint bisimilar positions has Sprague–Grundy nimber `0`. -/
theorem hasNimber_self_cancel {p q : Pos} (hdisj : DisjointPaired p q) (hbis : PosBisim p q) :
    HasNimber (p ++ q) 0 := by
  obtain ⟨gp, hgp⟩ := hasNimber_exists p
  have hgq : HasNimber q gp := hbis.preserves_hasNimber.mp hgp
  have hsum := hasNimber_append_disjoint hdisj hgp hgq
  simpa [Nat.xor_self] using hsum

/-! #### 5.8 Universal Misère `*-Pair` Cancellation (`misereWin_star_pair`) -/

/-- A pure 1-move land (`*`): has at least one legal move, and every legal move leads to a terminal position. -/
def IsStarLand (s : Pos) : Prop :=
  (∃ q, RawStep s q) ∧ (∀ q, RawStep s q → ∀ r, ¬ RawStep q r)

private theorem posBisim_terminal_append_left {t p : Pos}
    (ht : ∀ q, ¬ RawStep t q) (hdisj : DisjointPaired t p) : PosBisim (t ++ p) p := by
  let R : Pos → Pos → Prop := fun a b =>
    ∃ x y, a = t ++ x ∧ b = y ∧ DisjointPaired t x ∧ PosBisim x y
  refine ⟨R, ⟨?_, ?_⟩, p, p, rfl, rfl, hdisj, PosBisim.refl p⟩
  · rintro a b a' ⟨x, y, rfl, rfl, hdx, hxy⟩ haa'
    rcases RawStep_append_cases hdx haa' with ⟨t', ht', _, _⟩ | ⟨x', hx', rfl, hdx'⟩
    · exact absurd ht' (ht t')
    · obtain ⟨Rxy, ⟨hf, hb⟩, hRxy⟩ := hxy
      obtain ⟨y', hy', hRxy'⟩ := hf x b x' hRxy hx'
      exact ⟨y', hy', x', y', rfl, rfl, hdx', ⟨Rxy, ⟨hf, hb⟩, hRxy'⟩⟩
  · rintro a b b' ⟨x, y, rfl, rfl, hdx, hxy⟩ hbb'
    obtain ⟨Rxy, ⟨hf, hb⟩, hRxy⟩ := hxy
    obtain ⟨x', hx', hRxy'⟩ := hb x b b' hRxy hbb'
    obtain ⟨x'', _, hstep, hdx'', hbis⟩ := RawStep_lift_right hdx hx'
    exact ⟨t ++ x'', hstep, x'', b', rfl, rfl, hdx'',
      PosBisim.trans hbis.symm ⟨Rxy, ⟨hf, hb⟩, hRxy'⟩⟩

/-- **Universal Misère `*-Pair` Cancellation**:
Appending two disjoint pure 1-move lands `s₁` and `s₂` preserves `MisereWin` for any disjoint position `p`. -/
theorem misereWin_star_pair {s₁ s₂ p : Pos}
    (hs₁ : IsStarLand s₁) (hs₂ : IsStarLand s₂)
    (hd12 : DisjointPaired s₁ s₂) (hd1p : DisjointPaired s₁ p) (hd2p : DisjointPaired s₂ p) :
    MisereWin (s₁ ++ s₂ ++ p) ↔ MisereWin p := by
  suffices ∀ n p, totalLives p ≤ n → DisjointPaired s₁ p → DisjointPaired s₂ p →
      (MisereWin (s₁ ++ s₂ ++ p) ↔ MisereWin p) from
    this (totalLives p) p (Nat.le_refl _) hd1p hd2p
  intro n
  induction n with
  | zero =>
    intro p hle hd1p hd2p
    have hno_p : ∀ q, ¬ RawStep p q := fun q h => by have := RawStep_lives_lt h; omega
    have hmp : MisereWin p := (misereWin_iff p).mpr (Or.inl hno_p)
    refine ⟨fun _ => hmp, fun _ => ?_⟩
    rw [misereWin_iff]
    right
    obtain ⟨t₁, ht₁_step⟩ := hs₁.1
    have hd1_rest : DisjointPaired s₁ (s₂ ++ p) := disjointPaired_append_right hd12 hd1p
    obtain ⟨t₁', ht₁'_step, hstep_all, hdt1', _⟩ := RawStep_lift_left hd1_rest ht₁_step
    have ht₁'_term : ∀ r, ¬ RawStep t₁' r := hs₁.2 t₁' ht₁'_step
    refine ⟨t₁' ++ (s₂ ++ p), by simpa [List.append_assoc] using hstep_all, ?_⟩
    have hbis1 : PosBisim (t₁' ++ (s₂ ++ p)) (s₂ ++ p) :=
      posBisim_terminal_append_left ht₁'_term hdt1'
    have hbis2 : PosBisim (s₂ ++ p) s₂ :=
      (posBisim_perm_regions List.perm_append_comm).trans
        (posBisim_terminal_append_left hno_p hd2p.symm)
    have hnot_s2 : ¬ MisereWin s₂ := by
      rw [misereWin_iff]
      rintro (ht | ⟨q, hq, hnq⟩)
      · obtain ⟨t₂, ht₂⟩ := hs₂.1
        exact ht t₂ ht₂
      · exact hnq ((misereWin_iff q).mpr (Or.inl (hs₂.2 q hq)))
    intro hmw
    exact hnot_s2 ((hbis1.trans hbis2).preserves_misereWin.mp hmw)
  | succ n ih =>
    intro p hle hd1p hd2p
    have hd1_rest : DisjointPaired s₁ (s₂ ++ p) := disjointPaired_append_right hd12 hd1p
    have hd12_p : DisjointPaired (s₁ ++ s₂) p := disjointPaired_append_left hd1p hd2p
    constructor
    · intro hmw_all
      exact Classical.byContradiction fun hnot_p => by
        have hall_win_p : ∀ q, RawStep p q → MisereWin q := fun q hq =>
          Classical.byContradiction fun hnq => hnot_p ((misereWin_iff p).mpr (Or.inr ⟨q, hq, hnq⟩))
        rw [misereWin_iff] at hmw_all
        rcases hmw_all with ht_all | ⟨r, hr_step, hnot_r⟩
        · obtain ⟨t₁, ht₁_step⟩ := hs₁.1
          obtain ⟨t₁', _, hstep_all, _, _⟩ := RawStep_lift_left hd1_rest ht₁_step
          exact ht_all (t₁' ++ (s₂ ++ p)) (by simpa [List.append_assoc] using hstep_all)
        · rw [List.append_assoc] at hr_step
          rcases RawStep_append_cases hd1_rest hr_step with ⟨t₁, ht₁_step, rfl, hdt1⟩ | ⟨r2, hr2_step, rfl, hds1_r2⟩
          · have ht₁_term : ∀ u, ¬ RawStep t₁ u := hs₁.2 t₁ ht₁_step
            obtain ⟨t₂, ht₂_step⟩ := hs₂.1
            obtain ⟨t₂', ht₂'_step, hstep2, hdt2'p, _⟩ := RawStep_lift_left hd2p ht₂_step
            have ht₂'_term : ∀ u, ¬ RawStep t₂' u := hs₂.2 t₂' ht₂'_step
            obtain ⟨r2', _, hstep_full, hdt1_r2', hbis_r2⟩ := RawStep_lift_right hdt1 hstep2
            have hbis_a : PosBisim (t₁ ++ r2') r2' := posBisim_terminal_append_left ht₁_term hdt1_r2'
            have hbis_b : PosBisim (t₂' ++ p) p := posBisim_terminal_append_left ht₂'_term hdt2'p
            have hbis_full : PosBisim (t₁ ++ r2') p := (hbis_a.trans hbis_r2.symm).trans hbis_b
            have hnot_full : ¬ MisereWin (t₁ ++ r2') := fun hm => hnot_p (hbis_full.preserves_misereWin.mp hm)
            exact hnot_r ((misereWin_iff _).mpr (Or.inr ⟨t₁ ++ r2', hstep_full, hnot_full⟩))
          · rcases RawStep_append_cases hd2p hr2_step with ⟨t₂, ht₂_step, rfl, hdt2p⟩ | ⟨p', hp'_step, rfl, hd2p'⟩
            · have ht₂_term : ∀ u, ¬ RawStep t₂ u := hs₂.2 t₂ ht₂_step
              obtain ⟨t₁, ht₁_step⟩ := hs₁.1
              obtain ⟨t₁', ht₁'_step, hstep_full, hdt1', _⟩ := RawStep_lift_left hds1_r2 ht₁_step
              have ht₁'_term : ∀ u, ¬ RawStep t₁' u := hs₁.2 t₁' ht₁'_step
              have hbis_a : PosBisim (t₁' ++ (t₂ ++ p)) (t₂ ++ p) :=
                posBisim_terminal_append_left ht₁'_term hdt1'
              have hbis_b : PosBisim (t₂ ++ p) p :=
                posBisim_terminal_append_left ht₂_term hdt2p
              have hnot_full : ¬ MisereWin (t₁' ++ (t₂ ++ p)) :=
                fun hm => hnot_p ((hbis_a.trans hbis_b).preserves_misereWin.mp hm)
              exact hnot_r ((misereWin_iff _).mpr (Or.inr ⟨t₁' ++ (t₂ ++ p), hstep_full, hnot_full⟩))
            · have hlt : totalLives p' ≤ n := by have := RawStep_lives_lt hp'_step; omega
              have hd1p' : DisjointPaired s₁ p' := fun v hv hv' =>
                hds1_r2 v hv (by rw [pairedVerts_append]; exact List.mem_append_right _ hv')
              have hmw_p' : MisereWin p' := hall_win_p p' hp'_step
              have hmw_all' : MisereWin (s₁ ++ s₂ ++ p') := (ih p' hlt hd1p' hd2p').mpr hmw_p'
              rw [List.append_assoc] at hmw_all'
              exact hnot_r hmw_all'
    · intro hmw_p
      rw [misereWin_iff] at hmw_p
      rcases hmw_p with hno_p | ⟨p', hp'_step, hnot_p'⟩
      · rw [misereWin_iff]
        right
        obtain ⟨t₁, ht₁_step⟩ := hs₁.1
        obtain ⟨t₁', ht₁'_step, hstep_all, hdt1', _⟩ := RawStep_lift_left hd1_rest ht₁_step
        have ht₁'_term : ∀ r, ¬ RawStep t₁' r := hs₁.2 t₁' ht₁'_step
        refine ⟨t₁' ++ (s₂ ++ p), by simpa [List.append_assoc] using hstep_all, ?_⟩
        have hbis1 : PosBisim (t₁' ++ (s₂ ++ p)) (s₂ ++ p) :=
          posBisim_terminal_append_left ht₁'_term hdt1'
        have hbis2 : PosBisim (s₂ ++ p) s₂ :=
          (posBisim_perm_regions List.perm_append_comm).trans
            (posBisim_terminal_append_left hno_p hd2p.symm)
        have hnot_s2 : ¬ MisereWin s₂ := by
          rw [misereWin_iff]
          rintro (ht | ⟨q, hq, hnq⟩)
          · obtain ⟨t₂, ht₂⟩ := hs₂.1
            exact ht t₂ ht₂
          · exact hnq ((misereWin_iff q).mpr (Or.inl (hs₂.2 q hq)))
        intro hmw
        exact hnot_s2 ((hbis1.trans hbis2).preserves_misereWin.mp hmw)
      · rw [misereWin_iff]
        right
        obtain ⟨p'', hp''_step, hstep_all, hd12_p'', hbis_p⟩ := RawStep_lift_right hd12_p hp'_step
        have hlt : totalLives p'' ≤ n := by have := RawStep_lives_lt hp''_step; omega
        have hd1p'' : DisjointPaired s₁ p'' := fun v hv hv'' =>
          hd12_p'' v (by rw [pairedVerts_append]; exact List.mem_append_left _ hv) hv''
        have hd2p'' : DisjointPaired s₂ p'' := fun v hv hv'' =>
          hd12_p'' v (by rw [pairedVerts_append]; exact List.mem_append_right _ hv) hv''
        have hnot_p'' : ¬ MisereWin p'' := fun hm => hnot_p' (hbis_p.preserves_misereWin.mpr hm)
        have hnot_all'' : ¬ MisereWin (s₁ ++ s₂ ++ p'') := fun hm =>
          hnot_p'' ((ih p'' hlt hd1p'' hd2p'').mp hm)
        exact ⟨s₁ ++ s₂ ++ p'', hstep_all, hnot_all''⟩

end Sprouts.PlanarSemantics
