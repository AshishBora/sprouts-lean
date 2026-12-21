/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# PSPACE-Completeness of Surface `(k, 1)`-Sprouts & Structural Obstructions

Formally proves four main results on Generalized Surface `(k, 1)`-Sprouts, Standard Capacity-3
Surface Sprouts, and Multiply-Connected Planar "Sea" Faces (zero dependencies, standard Lean 4
axioms only):

1. **Proposition 2.1 & Theorem 2.2 (Exact Game-Tree Isomorphism `SurfaceK1Sprouts (buildTightMap G) ≃ ArcKayles G`):**
   - Defines finite simple graphs `SimpleGraph`, Impartial Arc Kayles (`ArcKaylesStep`),
     orientable combinatorial maps (`OrientMap`), and Surface `(k, 1)`-Sprouts (`SurfaceK1Step`).
   - Constructs the explicit linear-size orientable ribbon graph `buildTightMap G` with
     `|V(M_G)| = |V| + 2|E|` vertices, `|E(M_G)| = 4|E|` edges (`8|E|` darts), uniform spot
     capacity `k = max 3 (Δ(G) + 1)` (`= Δ(G) + 1` for `Δ(G) ≥ 2`), and proves its exact face
     classification (`buildTightMap_valid`, `buildTightMap_face_classification`,
     `buildTightMap_genus_bound`): every edge `e = {u, v}` produces a 6-cycle face containing
     exactly the two live spots `{u, v}`, and every remaining face consists solely of dead
     splitter vertices (`0` live spots).
   - Proves total-life termination (`surfaceK1_totalLives_step`, Proposition 2.1) and an exact
     bisimulation (`buildTightMap_bisimulation`, Theorem 2.2) between Surface `(k, 1)`-Sprouts
     on `buildTightMap G` and Impartial Arc Kayles on `G`, yielding exact preservation of Normal
     outcomes (`surfaceK1_normalOutcome_iff_arcKayles`), Misère outcomes
     (`surfaceK1_misereOutcome_iff_arcKayles`), and Sprague–Grundy nimbers
     (`surfaceK1_hasNimber_iff_arcKayles`).
2. **Theorem 3.1 (Universal Capacity-3 Incidence Cap):**
   - On any compact surface ribbon graph (orientable or non-orientable, via Möbius edge-twist
     flags), every live capacity-3 spot (`deg v ≤ 2`) is incident to at most 2 distinct faces
     (`universal_capacity3_incidence_cap`; at most 1 face when `deg v = 1`,
     `deg1_at_most_one_face`).
3. **Proposition 4.1 (1-Spot Island Sea Collapse) & Theorem 4.2 (Sea-Face Trivial-Partition Escape):**
   - Formalizes multiply-connected planar sea-face transitions (`SeaStep`: island merges and
     arbitrary island-partitioning splits).
   - Proves **Theorem 4.2** (`sea_trivial_partition_escape`): every merge leaves all other
     islands intact in the same face, and every split admits the trivial partition
     `(S = all other islands, S̄ = ∅)` keeping all other islands intact in one sub-face (with
     the complementary sub-face completely dead when the two fuse spots are adjacent degree-2
     live spots).
   - Proves **Proposition 4.1** (`one_spot_island_sea_collapse`): a planar sea face of `m ≥ 1`
     1-spot islands collapses to a deterministic `(m - 1)`-move countdown with exact
     Sprague–Grundy nimber `(m - 1) % 2`.
-/

namespace Sprouts.SurfacePSPACE

/-! ## Section 0: Small Combinatorial Utilities -/

/-- Count elements of `Fin n` satisfying a boolean predicate `p`. -/
def finCount {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

private theorem mem_finRange' {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨i.val, by simp, by simp⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    exact hnd.1 (hf x hd hfx ▸ hx)

private theorem nodup_finRange' (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp [List.finRange]
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      exact Fin.succ_ne_zero x hx
    · exact nodup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) ih

private theorem countP_eq_length_filter' {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    cases hp : p hd <;> simp [hp, ih]

/-- Sum of `f` over `0, 1, ..., n - 1`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

private theorem natSum_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem natSum_add_single {f : Nat → Nat} {n a : Nat} (ha : a < n) (d : Nat) :
    natSum (fun x => if x = a then f x + d else f x) n = natSum f n + d := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [natSum]
    by_cases hka : k = a
    · subst hka
      have hne : ∀ i, i < k → (if i = k then f i + d else f i) = f i := by
        intro i hi; simp [Nat.ne_of_lt hi]
      rw [natSum_congr hne]
      simp [Nat.add_assoc]
    · have ha' : a < k := by omega
      rw [ih ha']
      simp [hka]
      omega

private theorem natSum_sub_single {f : Nat → Nat} {n a : Nat} (ha : a < n) (d : Nat)
    (hge : d ≤ f a) :
    natSum (fun x => if x = a then f x - d else f x) n + d = natSum f n := by
  have h := natSum_add_single (f := fun x => if x = a then f x - d else f x) ha d
  have hcongr :
      natSum (fun x => if x = a then (if x = a then f x - d else f x) + d else
        (if x = a then f x - d else f x)) n = natSum f n := by
    apply natSum_congr
    intro i _
    by_cases hi : i = a
    · subst hi; simp; omega
    · simp [hi]
  rw [← h, hcongr]

/-! ## Section 1: Abstract Impartial Games, Outcomes, Nimbers, and Bisimulation -/

/-- Normal-play outcome of an impartial game (`true` = N-position / first-player win,
`false` = P-position / second-player win). -/
inductive NormalOutcome {α : Type} (Step : α → α → Prop) : α → Bool → Prop where
  | win {s s' : α} : Step s s' → NormalOutcome Step s' false → NormalOutcome Step s true
  | lose {s : α} : (∀ s', Step s s' → NormalOutcome Step s' true) → NormalOutcome Step s false

/-- Misère-play outcome of an impartial game (`true` = first-player win,
`false` = second-player win; terminal states are wins for the player to move). -/
inductive MisereOutcome {α : Type} (Step : α → α → Prop) : α → Bool → Prop where
  | terminal {s : α} : (∀ s', ¬ Step s s') → MisereOutcome Step s true
  | win {s s' : α} : Step s s' → MisereOutcome Step s' false → MisereOutcome Step s true
  | lose {s : α} :
      (∃ s', Step s s') →
      (∀ s', Step s s' → MisereOutcome Step s' true) →
      MisereOutcome Step s false

/-- Sprague–Grundy nimber relation (`HasNimber Step s g` iff `g = mex {g' | s → s'}`),
encoded with non-nested witness functions for zero-dependency kernel acceptance. -/
inductive HasNimber {α : Type} (Step : α → α → Prop) : α → Nat → Prop where
  | mk {s : α} {g : Nat}
      (optG : ∀ s', Step s s' → Nat)
      (hopt : ∀ s' (h : Step s s'), HasNimber Step s' (optG s' h))
      (hne : ∀ s' (h : Step s s'), optG s' h ≠ g)
      (witS : ∀ k, k < g → α)
      (hwitStep : ∀ k (hk : k < g), Step s (witS k hk))
      (hwitG : ∀ k (hk : k < g), HasNimber Step (witS k hk) k) :
      HasNimber Step s g

/-- A strong bisimulation between two impartial game transition systems. -/
structure GameBisim {α β : Type} (StepA : α → α → Prop) (StepB : β → β → Prop)
    (R : α → β → Prop) : Prop where
  forth : ∀ a b a', R a b → StepA a a' → ∃ b', StepB b b' ∧ R a' b'
  back : ∀ a b b', R a b → StepB b b' → ∃ a', StepA a a' ∧ R a' b'

theorem GameBisim.symm {α β : Type} {StepA : α → α → Prop} {StepB : β → β → Prop}
    {R : α → β → Prop} (h : GameBisim StepA StepB R) :
    GameBisim StepB StepA (fun b a => R a b) where
  forth b a b' hab hb := h.back a b b' hab hb
  back b a a' hab ha := h.forth a b a' hab ha

private theorem GameBisim.normalOutcome_mp {α β : Type} {StepA : α → α → Prop}
    {StepB : β → β → Prop} {R : α → β → Prop} (h : GameBisim StepA StepB R)
    {a : α} {w : Bool} (ho : NormalOutcome StepA a w) :
    ∀ {b : β}, R a b → NormalOutcome StepB b w := by
  induction ho with
  | win hstep _ ih =>
    intro b hab
    obtain ⟨b', hbstep, hab'⟩ := h.forth _ _ _ hab hstep
    exact NormalOutcome.win hbstep (ih hab')
  | lose _ ih =>
    intro b hab
    apply NormalOutcome.lose
    intro b' hbstep
    obtain ⟨a', hastep, hab'⟩ := h.back _ _ _ hab hbstep
    exact ih a' hastep hab'

theorem GameBisim.normalOutcome_iff {α β : Type} {StepA : α → α → Prop}
    {StepB : β → β → Prop} {R : α → β → Prop} (h : GameBisim StepA StepB R)
    {a : α} {b : β} (hab : R a b) (w : Bool) :
    NormalOutcome StepA a w ↔ NormalOutcome StepB b w :=
  ⟨fun ha => h.normalOutcome_mp ha hab, fun hb => h.symm.normalOutcome_mp hb hab⟩

private theorem GameBisim.misereOutcome_mp {α β : Type} {StepA : α → α → Prop}
    {StepB : β → β → Prop} {R : α → β → Prop} (h : GameBisim StepA StepB R)
    {a : α} {w : Bool} (ho : MisereOutcome StepA a w) :
    ∀ {b : β}, R a b → MisereOutcome StepB b w := by
  induction ho with
  | terminal hterm =>
    intro b hab
    apply MisereOutcome.terminal
    intro b' hbstep
    obtain ⟨a', hastep, _⟩ := h.back _ _ _ hab hbstep
    exact hterm a' hastep
  | win hstep _ ih =>
    intro b hab
    obtain ⟨b', hbstep, hab'⟩ := h.forth _ _ _ hab hstep
    exact MisereOutcome.win hbstep (ih hab')
  | lose hex _ ih =>
    intro b hab
    obtain ⟨a₀, ha₀⟩ := hex
    obtain ⟨b₀, hb₀, _⟩ := h.forth _ _ _ hab ha₀
    apply MisereOutcome.lose ⟨b₀, hb₀⟩
    intro b' hbstep
    obtain ⟨a', hastep, hab'⟩ := h.back _ _ _ hab hbstep
    exact ih a' hastep hab'

theorem GameBisim.misereOutcome_iff {α β : Type} {StepA : α → α → Prop}
    {StepB : β → β → Prop} {R : α → β → Prop} (h : GameBisim StepA StepB R)
    {a : α} {b : β} (hab : R a b) (w : Bool) :
    MisereOutcome StepA a w ↔ MisereOutcome StepB b w :=
  ⟨fun ha => h.misereOutcome_mp ha hab, fun hb => h.symm.misereOutcome_mp hb hab⟩

private theorem GameBisim.hasNimber_mp {α β : Type} {StepA : α → α → Prop}
    {StepB : β → β → Prop} {R : α → β → Prop} (h : GameBisim StepA StepB R)
    {a : α} {g : Nat} (hg : HasNimber StepA a g) :
    ∀ {b : β}, R a b → HasNimber StepB b g := by
  induction hg with
  | @mk a' g' optG _ hne witS hwitStep _ ih1 ih2 =>
    intro b hab
    let backA : ∀ b', StepB b b' → α := fun b' hb =>
      Classical.choose (h.back a' b b' hab hb)
    have hbackA : ∀ b' (hb : StepB b b'),
        StepA a' (backA b' hb) ∧ R (backA b' hb) b' := fun b' hb =>
      Classical.choose_spec (h.back a' b b' hab hb)
    let forthB : ∀ k, k < g' → β := fun k hk =>
      Classical.choose (h.forth a' b (witS k hk) hab (hwitStep k hk))
    have hforthB : ∀ k (hk : k < g'),
        StepB b (forthB k hk) ∧ R (witS k hk) (forthB k hk) := fun k hk =>
      Classical.choose_spec (h.forth a' b (witS k hk) hab (hwitStep k hk))
    exact HasNimber.mk
      (fun b' hb => optG (backA b' hb) (hbackA b' hb).1)
      (fun b' hb => ih1 (backA b' hb) (hbackA b' hb).1 (hbackA b' hb).2)
      (fun b' hb => hne (backA b' hb) (hbackA b' hb).1)
      forthB
      (fun k hk => (hforthB k hk).1)
      (fun k hk => ih2 k hk (hforthB k hk).2)

theorem GameBisim.hasNimber_iff {α β : Type} {StepA : α → α → Prop}
    {StepB : β → β → Prop} {R : α → β → Prop} (h : GameBisim StepA StepB R)
    {a : α} {b : β} (hab : R a b) (g : Nat) :
    HasNimber StepA a g ↔ HasNimber StepB b g :=
  ⟨fun ha => h.hasNimber_mp ha hab, fun hb => h.symm.hasNimber_mp hb hab⟩

theorem HasNimber.unique {α : Type} {Step : α → α → Prop} {s : α} {g₁ g₂ : Nat}
    (h₁ : HasNimber Step s g₁) (h₂ : HasNimber Step s g₂) : g₁ = g₂ := by
  induction h₁ generalizing g₂ with
  | @mk s' g₁' optG₁ _ hne₁ witS₁ hwitStep₁ _ ih1 ih2 =>
    cases h₂ with
    | mk optG₂ hopt₂ hne₂ witS₂ hwitStep₂ hwitG₂ =>
      by_cases hlt : g₁' < g₂
      · have hstep := hwitStep₂ g₁' hlt
        have heq := ih1 (witS₂ g₁' hlt) hstep (hwitG₂ g₁' hlt)
        exact absurd heq (hne₁ (witS₂ g₁' hlt) hstep)
      · by_cases hgt : g₂ < g₁'
        · have hstep := hwitStep₁ g₂ hgt
          have heq := ih2 g₂ hgt (hopt₂ (witS₁ g₂ hgt) hstep)
          exact absurd heq.symm (hne₂ (witS₁ g₂ hgt) hstep)
        · omega

theorem NormalOutcome.unique {α : Type} {Step : α → α → Prop} {s : α} {w₁ w₂ : Bool}
    (h₁ : NormalOutcome Step s w₁) (h₂ : NormalOutcome Step s w₂) : w₁ = w₂ := by
  induction h₁ generalizing w₂ with
  | win hstep _ ih =>
    cases h₂ with
    | win _ _ => rfl
    | lose hall =>
      have := ih (hall _ hstep)
      contradiction
  | lose _ ih =>
    cases h₂ with
    | lose _ => rfl
    | win hstep hw =>
      have := ih _ hstep hw
      contradiction

/-! ## Section 2: Finite Simple Graphs and Impartial Arc Kayles -/

/-- A finite simple undirected graph on `Fin numVerts` with `numEdges` edges
(no self-loops, no parallel edges). -/
structure SimpleGraph where
  numVerts : Nat
  numEdges : Nat
  u : Fin numEdges → Fin numVerts
  v : Fin numEdges → Fin numVerts
  no_loop : ∀ e, u e ≠ v e
  no_multi : ∀ e₁ e₂,
    ((u e₁ = u e₂ ∧ v e₁ = v e₂) ∨ (u e₁ = v e₂ ∧ v e₁ = u e₂)) → e₁ = e₂

namespace SimpleGraph

/-- Directed arcs of `G`: `(e, false)` is `u e → v e`, `(e, true)` is `v e → u e`. -/
abbrev Arc (G : SimpleGraph) := Fin G.numEdges × Bool

/-- Source vertex of a directed arc. -/
def src (G : SimpleGraph) : Arc G → Fin G.numVerts
  | (e, false) => G.u e
  | (e, true) => G.v e

/-- Target vertex of a directed arc. -/
def tgt (G : SimpleGraph) : Arc G → Fin G.numVerts
  | (e, false) => G.v e
  | (e, true) => G.u e

/-- Reverse a directed arc. -/
def rev {G : SimpleGraph} : Arc G → Arc G
  | (e, b) => (e, !b)

@[simp] theorem rev_rev {G : SimpleGraph} (a : Arc G) : rev (rev a) = a := by
  rcases a with ⟨e, b⟩; cases b <;> rfl

theorem rev_ne {G : SimpleGraph} (a : Arc G) : rev a ≠ a := by
  rcases a with ⟨e, b⟩; cases b <;> simp [rev]

@[simp] theorem src_rev (G : SimpleGraph) (a : Arc G) : G.src (rev a) = G.tgt a := by
  rcases a with ⟨e, b⟩; cases b <;> rfl

@[simp] theorem tgt_rev (G : SimpleGraph) (a : Arc G) : G.tgt (rev a) = G.src a := by
  rcases a with ⟨e, b⟩; cases b <;> rfl

theorem src_ne_tgt (G : SimpleGraph) (a : Arc G) : G.src a ≠ G.tgt a := by
  rcases a with ⟨e, b⟩
  cases b
  · exact G.no_loop e
  · exact Ne.symm (G.no_loop e)

/-- All directed arcs of `G` in canonical order (length `2 * G.numEdges`, duplicate-free). -/
def allArcs (G : SimpleGraph) : List (Arc G) :=
  (List.finRange G.numEdges).flatMap (fun e => [(e, false), (e, true)])

theorem mem_allArcs (G : SimpleGraph) (a : Arc G) : a ∈ G.allArcs := by
  rcases a with ⟨e, b⟩
  unfold allArcs
  rw [List.mem_flatMap]
  refine ⟨e, mem_finRange' e, ?_⟩
  cases b <;> simp

theorem nodup_allArcs (G : SimpleGraph) : G.allArcs.Nodup := by
  unfold allArcs
  have hpair : ∀ e : Fin G.numEdges, ([(e, false), (e, true)] : List (Arc G)).Nodup := by
    intro e; simp
  have hdisj : ∀ e₁ e₂ : Fin G.numEdges, e₁ ≠ e₂ →
      ∀ x, x ∈ ([(e₁, false), (e₁, true)] : List (Arc G)) →
        x ∉ ([(e₂, false), (e₂, true)] : List (Arc G)) := by
    intro e₁ e₂ hne x hx1 hx2
    simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp [hne] at h
  have helper : ∀ L : List (Fin G.numEdges), L.Nodup →
      (L.flatMap (fun e => [(e, false), (e, true)])).Nodup := by
    intro L hnd
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hpair hd, ih hnd.2, ?_⟩
      intro x hx y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨e₂, he₂, hye₂⟩ := hy
      intro hxy
      subst hxy
      have hne : hd ≠ e₂ := fun heq => hnd.1 (heq ▸ he₂)
      exact hdisj hd e₂ hne x hx hye₂
  exact helper (List.finRange G.numEdges) (nodup_finRange' G.numEdges)

theorem length_allArcs (G : SimpleGraph) : G.allArcs.length = 2 * G.numEdges := by
  unfold allArcs
  have hlen : ∀ (L : List (Fin G.numEdges)),
      (L.flatMap (fun e => [(e, false), (e, true)])).length = 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons _ tl ih => simp [ih]; omega
  rw [hlen, List.length_finRange]

/-- Incident arcs leaving vertex `x`, in canonical cyclic order. -/
def arcsOf (G : SimpleGraph) (x : Fin G.numVerts) : List (Arc G) :=
  G.allArcs.filter (fun a => decide (G.src a = x))

theorem mem_arcsOf (G : SimpleGraph) {x : Fin G.numVerts} {a : Arc G} :
    a ∈ G.arcsOf x ↔ G.src a = x := by
  unfold arcsOf
  simp [G.mem_allArcs]

theorem nodup_arcsOf (G : SimpleGraph) (x : Fin G.numVerts) : (G.arcsOf x).Nodup :=
  G.nodup_allArcs.filter _

/-- Degree of vertex `x` in `G`. -/
def deg (G : SimpleGraph) (x : Fin G.numVerts) : Nat :=
  (G.arcsOf x).length

/-- Maximum degree `Δ(G)`. -/
def maxDeg (G : SimpleGraph) : Nat :=
  (List.finRange G.numVerts).foldl (fun acc x => max acc (G.deg x)) 0

private theorem foldl_max_ge (L : List α) (f : α → Nat) (init : Nat) :
    init ≤ L.foldl (fun acc x => max acc (f x)) init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem (L : List α) (f : α → Nat) (init : Nat) {x : α} (hx : x ∈ L) :
    f x ≤ L.foldl (fun acc y => max acc (f y)) init := by
  induction L generalizing init with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge tl f _)
    · exact ih _ htl

theorem deg_le_maxDeg (G : SimpleGraph) (x : Fin G.numVerts) : G.deg x ≤ G.maxDeg :=
  foldl_max_mem (List.finRange G.numVerts) G.deg 0 (mem_finRange' x)

/-! ### Canonical Cyclic Rotation on `arcsOf` -/

private theorem idxOf_lt_length {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a : α}
    (ha : a ∈ L) : L.idxOf a < L.length :=
  List.idxOf_lt_length_iff.mpr ha

private theorem getElem_idxOf_eq {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a : α}
    (ha : a ∈ L) : L[L.idxOf a]'(idxOf_lt_length ha) = a := by
  induction L with
  | nil => simp at ha
  | cons hd tl ih =>
    by_cases h : hd == a
    · have heq : hd = a := beq_iff_eq.mp h
      subst heq
      simp [List.idxOf_cons_self]
    · have hmem : a ∈ tl := by
        rw [List.mem_cons] at ha
        rcases ha with rfl | htl
        · simp at h
        · exact htl
      have hne : (hd == a) = false := by
        cases hb : (hd == a) with
        | false => rfl
        | true => exact absurd hb h
      simp only [List.idxOf_cons, hne, cond_false, List.getElem_cons_succ]
      exact ih hmem

private theorem idxOf_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) {k : Nat} (hk : k < L.length) : L.idxOf (L[k]'hk) = k := by
  induction L generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp [List.idxOf_cons_self]
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      have hne : (hd == tl[k']) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem hk')
      simp [List.idxOf_cons, hne, ih hnd.2 hk']

/-- Next element in a cyclic list `L` after `a`. -/
def cycleNext {α : Type} [BEq α] (L : List α) (a : α) : α :=
  if h : 0 < L.length then
    L[(L.idxOf a + 1) % L.length]'(Nat.mod_lt _ h)
  else a

/-- Previous element in a cyclic list `L` before `a`. -/
def cyclePrev {α : Type} [BEq α] (L : List α) (a : α) : α :=
  if h : 0 < L.length then
    L[(L.idxOf a + (L.length - 1)) % L.length]'(Nat.mod_lt _ h)
  else a

private theorem cycleNext_mem {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a : α}
    (ha : a ∈ L) : cycleNext L a ∈ L := by
  have hpos : 0 < L.length := List.length_pos_of_mem ha
  simp [cycleNext, hpos]

private theorem cyclePrev_mem {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a : α}
    (ha : a ∈ L) : cyclePrev L a ∈ L := by
  have hpos : 0 < L.length := List.length_pos_of_mem ha
  simp [cyclePrev, hpos]

private theorem mod_succ_pred {i n : Nat} (hi : i < n) :
    ((i + 1) % n + (n - 1)) % n = i := by
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  by_cases hlast : i + 1 = n
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : i + 1 + (n - 1) = i + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem mod_pred_succ {i n : Nat} (hi : i < n) :
    ((i + (n - 1)) % n + 1) % n = i := by
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  cases i with
  | zero =>
    have hlt : n - 1 < n := by omega
    have h1 : (0 + (n - 1)) % n = n - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  | succ i' =>
    have h1 : (i' + 1 + (n - 1)) % n = i' := by
      have heq : i' + 1 + (n - 1) = i' + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mod_eq_of_lt hi]

private theorem cyclePrev_cycleNext {α : Type} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) {a : α} (ha : a ∈ L) : cyclePrev L (cycleNext L a) = a := by
  have hpos : 0 < L.length := List.length_pos_of_mem ha
  have hlt : L.idxOf a < L.length := idxOf_lt_length ha
  simp only [cycleNext, cyclePrev, hpos, ↓reduceDIte]
  have hidx1 : L.idxOf (L[(L.idxOf a + 1) % L.length]'(Nat.mod_lt _ hpos)) =
      (L.idxOf a + 1) % L.length :=
    idxOf_getElem_of_nodup hnd (Nat.mod_lt _ hpos)
  have hidx : (L.idxOf (L[(L.idxOf a + 1) % L.length]'(Nat.mod_lt _ hpos)) + (L.length - 1)) %
      L.length = L.idxOf a := by
    rw [hidx1]; exact mod_succ_pred hlt
  have hget : L[(L.idxOf (L[(L.idxOf a + 1) % L.length]'(Nat.mod_lt _ hpos)) + (L.length - 1)) %
      L.length]'(Nat.mod_lt _ hpos) = L[L.idxOf a]'hlt := by
    congr 1
  rw [hget]
  exact getElem_idxOf_eq ha

private theorem cycleNext_cyclePrev {α : Type} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) {a : α} (ha : a ∈ L) : cycleNext L (cyclePrev L a) = a := by
  have hpos : 0 < L.length := List.length_pos_of_mem ha
  have hlt : L.idxOf a < L.length := idxOf_lt_length ha
  simp only [cycleNext, cyclePrev, hpos, ↓reduceDIte]
  have hidx1 : L.idxOf (L[(L.idxOf a + (L.length - 1)) % L.length]'(Nat.mod_lt _ hpos)) =
      (L.idxOf a + (L.length - 1)) % L.length :=
    idxOf_getElem_of_nodup hnd (Nat.mod_lt _ hpos)
  have hidx : (L.idxOf (L[(L.idxOf a + (L.length - 1)) % L.length]'(Nat.mod_lt _ hpos)) + 1) %
      L.length = L.idxOf a := by
    rw [hidx1]; exact mod_pred_succ hlt
  have hget : L[(L.idxOf (L[(L.idxOf a + (L.length - 1)) % L.length]'(Nat.mod_lt _ hpos)) + 1) %
      L.length]'(Nat.mod_lt _ hpos) = L[L.idxOf a]'hlt := by
    congr 1
  rw [hget]
  exact getElem_idxOf_eq ha

/-- Next arc in CCW cyclic order around `G.src a`. -/
def nextArc (G : SimpleGraph) (a : Arc G) : Arc G :=
  cycleNext (G.arcsOf (G.src a)) a

/-- Previous arc in CCW cyclic order around `G.src a`. -/
def prevArc (G : SimpleGraph) (a : Arc G) : Arc G :=
  cyclePrev (G.arcsOf (G.src a)) a

@[simp] theorem src_nextArc (G : SimpleGraph) (a : Arc G) : G.src (G.nextArc a) = G.src a :=
  (G.mem_arcsOf).mp (cycleNext_mem ((G.mem_arcsOf).mpr rfl))

@[simp] theorem src_prevArc (G : SimpleGraph) (a : Arc G) : G.src (G.prevArc a) = G.src a :=
  (G.mem_arcsOf).mp (cyclePrev_mem ((G.mem_arcsOf).mpr rfl))

@[simp] theorem prevArc_nextArc (G : SimpleGraph) (a : Arc G) : G.prevArc (G.nextArc a) = a := by
  unfold prevArc
  rw [G.src_nextArc a]
  exact cyclePrev_cycleNext (G.nodup_arcsOf _) ((G.mem_arcsOf).mpr rfl)

@[simp] theorem nextArc_prevArc (G : SimpleGraph) (a : Arc G) : G.nextArc (G.prevArc a) = a := by
  unfold nextArc
  rw [G.src_prevArc a]
  exact cycleNext_cyclePrev (G.nodup_arcsOf _) ((G.mem_arcsOf).mpr rfl)

theorem nextArc_inj (G : SimpleGraph) {a₁ a₂ : Arc G} (h : G.nextArc a₁ = G.nextArc a₂) :
    a₁ = a₂ := by
  have := congrArg G.prevArc h
  simpa using this

theorem prevArc_inj (G : SimpleGraph) {a₁ a₂ : Arc G} (h : G.prevArc a₁ = G.prevArc a₂) :
    a₁ = a₂ := by
  have := congrArg G.nextArc h
  simpa using this

end SimpleGraph

/-- **Impartial Arc Kayles** transition relation on a simple graph `G`:
a position is the boolean mask `alive : Fin G.numVerts → Bool` of remaining vertices;
a legal move selects an edge `e` whose endpoints `u e` and `v e` are both alive, and
deletes both endpoints (`alive' x = alive x && x ≠ u e && x ≠ v e`). -/
inductive ArcKaylesStep (G : SimpleGraph) :
    (Fin G.numVerts → Bool) → (Fin G.numVerts → Bool) → Prop where
  | play {alive : Fin G.numVerts → Bool} (e : Fin G.numEdges) :
      alive (G.u e) = true →
      alive (G.v e) = true →
      ArcKaylesStep G alive (fun x => alive x && decide (x ≠ G.u e) && decide (x ≠ G.v e))

/-! ## Section 3: Orientable Combinatorial Maps & Tight Ribbon-Graph Construction `buildTightMap` -/

/-- A finite orientable combinatorial map (cellularly embedded ribbon graph) with uniform
capacity `cap` and initial per-vertex lives `lives`. -/
structure OrientMap where
  V : Type
  D : Type
  vert : D → V
  /-- Fixed-point-free dart involution pairing the two half-edges of each edge. -/
  alpha : D → D
  alpha_inv : ∀ d, alpha (alpha d) = d
  alpha_ne : ∀ d, alpha d ≠ d
  /-- CCW cyclic rotation around each vertex, with explicit inverse `sigmaInv`. -/
  sigma : D → D
  sigmaInv : D → D
  sigma_vert : ∀ d, vert (sigma d) = vert d
  sigmaInv_sigma : ∀ d, sigmaInv (sigma d) = d
  sigma_sigmaInv : ∀ d, sigma (sigmaInv d) = d
  /-- Uniform spot capacity `k`. -/
  cap : Nat
  /-- Initial remaining lives of each vertex. -/
  lives : V → Nat

namespace OrientMap

/-- Face traversal permutation `φ(d) = σ⁻¹(α(d))`: following dart `d` across its edge
and turning right (prev-CCW) around the target vertex. -/
def phi (M : OrientMap) (d : M.D) : M.D :=
  M.sigmaInv (M.alpha d)

/-- `n`-fold iterate of `phi`. -/
def phiPow (M : OrientMap) : Nat → M.D → M.D
  | 0, d => d
  | n + 1, d => M.phi (M.phiPow n d)

/-- Two darts lie on the same face orbit of `φ`. -/
def SameFace (M : OrientMap) (d₁ d₂ : M.D) : Prop :=
  ∃ n : Nat, M.phiPow n d₁ = d₂

end OrientMap

/-- Vertices of the tight map `buildTightMap G`: `|V| + 2|E|` vertices. -/
inductive TightVert (G : SimpleGraph) where
  | live : Fin G.numVerts → TightVert G
  | split : G.Arc → TightVert G
  deriving DecidableEq

/-- Darts of the tight map `buildTightMap G`: `8|E|` darts (`4|E|` edges). -/
inductive TightDart (G : SimpleGraph) where
  | spokeOut : G.Arc → TightDart G
  | spokeIn : G.Arc → TightDart G
  | wallOut : G.Arc → TightDart G
  | wallIn : G.Arc → TightDart G
  deriving DecidableEq

/-- Vertex incidence map for `buildTightMap G`. -/
def tightVertOf (G : SimpleGraph) : TightDart G → TightVert G
  | .spokeOut a => .live (G.src a)
  | .spokeIn a => .split a
  | .wallOut a => .split a
  | .wallIn a => .split a

/-- Edge-reversal involution `α` for `buildTightMap G`. -/
def tightAlpha (G : SimpleGraph) : TightDart G → TightDart G
  | .spokeOut a => .spokeIn a
  | .spokeIn a => .spokeOut a
  | .wallOut a => .wallIn (G.nextArc (SimpleGraph.rev a))
  | .wallIn a => .wallOut (SimpleGraph.rev (G.prevArc a))

/-- CCW rotation `σ` for `buildTightMap G`. -/
def tightSigma (G : SimpleGraph) : TightDart G → TightDart G
  | .spokeOut a => .spokeOut (G.nextArc a)
  | .wallOut a => .spokeIn a
  | .spokeIn a => .wallIn a
  | .wallIn a => .wallOut a

/-- Inverse CCW rotation `σ⁻¹` for `buildTightMap G`. -/
def tightSigmaInv (G : SimpleGraph) : TightDart G → TightDart G
  | .spokeOut a => .spokeOut (G.prevArc a)
  | .wallOut a => .wallIn a
  | .spokeIn a => .wallOut a
  | .wallIn a => .spokeIn a

/-- **Explicit linear-size orientable combinatorial map `buildTightMap G`** from Section 2.3:
- `|V(M_G)| = |V| + 2|E|` vertices (`live u` with `ℓ = 1`, `split a` with `ℓ = 0`),
- `|E(M_G)| = 4|E|` edges (`8|E|` darts),
- Uniform capacity `k = max 3 (Δ(G) + 1)` (`= Δ(G) + 1` for `Δ(G) ≥ 2`). -/
def buildTightMap (G : SimpleGraph) : OrientMap where
  V := TightVert G
  D := TightDart G
  vert := tightVertOf G
  alpha := tightAlpha G
  alpha_inv := by
    intro d
    cases d with
    | spokeOut a => rfl
    | spokeIn a => rfl
    | wallOut a => simp [tightAlpha]
    | wallIn a => simp [tightAlpha]
  alpha_ne := by
    intro d
    cases d <;> simp [tightAlpha]
  sigma := tightSigma G
  sigmaInv := tightSigmaInv G
  sigma_vert := by
    intro d
    cases d with
    | spokeOut a => simp [tightSigma, tightVertOf]
    | spokeIn a => rfl
    | wallOut a => rfl
    | wallIn a => rfl
  sigmaInv_sigma := by
    intro d
    cases d <;> simp [tightSigma, tightSigmaInv]
  sigma_sigmaInv := by
    intro d
    cases d <;> simp [tightSigma, tightSigmaInv]
  cap := max 3 (G.maxDeg + 1)
  lives := fun v => match v with | .live _ => 1 | .split _ => 0

/-- Exact list of all vertices of `buildTightMap G`. -/
def tightAllVerts (G : SimpleGraph) : List (TightVert G) :=
  (List.finRange G.numVerts).map TightVert.live ++ G.allArcs.map TightVert.split

/-- Exact list of all darts of `buildTightMap G`. -/
def tightAllDarts (G : SimpleGraph) : List (TightDart G) :=
  G.allArcs.map TightDart.spokeOut ++
  G.allArcs.map TightDart.spokeIn ++
  G.allArcs.map TightDart.wallOut ++
  G.allArcs.map TightDart.wallIn

/-- Vertex degree in `buildTightMap G` (count of incident darts in `tightAllDarts G`). -/
def tightDeg (G : SimpleGraph) (v : TightVert G) : Nat :=
  (tightAllDarts G).countP (fun d => decide (tightVertOf G d = v))

theorem tightAllVerts_length (G : SimpleGraph) :
    (tightAllVerts G).length = G.numVerts + 2 * G.numEdges := by
  simp [tightAllVerts, G.length_allArcs]

theorem tightAllVerts_complete (G : SimpleGraph) (v : TightVert G) :
    v ∈ tightAllVerts G := by
  unfold tightAllVerts
  cases v with
  | live u =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨u, mem_finRange' u, rfl⟩)
  | split a =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a, G.mem_allArcs a, rfl⟩)

theorem tightAllDarts_length (G : SimpleGraph) :
    (tightAllDarts G).length = 8 * G.numEdges := by
  simp [tightAllDarts, G.length_allArcs]
  omega

theorem tightAllDarts_complete (G : SimpleGraph) (d : TightDart G) :
    d ∈ tightAllDarts G := by
  unfold tightAllDarts
  cases d with
  | spokeOut a =>
    simp [G.mem_allArcs]
  | spokeIn a =>
    simp [G.mem_allArcs]
  | wallOut a =>
    simp [G.mem_allArcs]
  | wallIn a =>
    simp [G.mem_allArcs]

private theorem countP_map_eq_zero {α β : Type} (L : List α) (f : α → β) (p : β → Bool)
    (h : ∀ x, p (f x) = false) : (L.map f).countP p = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp [h hd, ih]

private theorem countP_eq_one_of_nodup_mem {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {a : α} (ha : a ∈ L) :
    L.countP (fun x => decide (x = a)) = 1 := by
  induction L with
  | nil => simp at ha
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at ha
    rcases ha with rfl | htl
    · have hzero : tl.countP (fun x => decide (x = a)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [decide_eq_true_eq]
        intro heq
        exact hnd.1 (heq ▸ hx)
      simp [hzero]
    · have hne : hd ≠ a := fun heq => hnd.1 (heq ▸ htl)
      simp [hne, ih hnd.2 htl]

theorem tightDeg_live (G : SimpleGraph) (u : Fin G.numVerts) :
    tightDeg G (.live u) = G.deg u := by
  unfold tightDeg tightAllDarts SimpleGraph.deg SimpleGraph.arcsOf
  simp only [List.countP_append]
  have h1 : (G.allArcs.map TightDart.spokeOut).countP
      (fun d => decide (tightVertOf G d = TightVert.live u)) =
      (G.allArcs.filter (fun a => decide (G.src a = u))).length := by
    rw [List.countP_map, countP_eq_length_filter']
    have hf : ((fun d => decide (tightVertOf G d = TightVert.live u)) ∘ TightDart.spokeOut) =
        (fun a => decide (G.src a = u)) := by
      funext a; simp [tightVertOf]
    rw [hf]
  have h2 : (G.allArcs.map TightDart.spokeIn).countP
      (fun d => decide (tightVertOf G d = TightVert.live u)) = 0 :=
    countP_map_eq_zero _ _ _ (fun _ => by simp [tightVertOf])
  have h3 : (G.allArcs.map TightDart.wallOut).countP
      (fun d => decide (tightVertOf G d = TightVert.live u)) = 0 :=
    countP_map_eq_zero _ _ _ (fun _ => by simp [tightVertOf])
  have h4 : (G.allArcs.map TightDart.wallIn).countP
      (fun d => decide (tightVertOf G d = TightVert.live u)) = 0 :=
    countP_map_eq_zero _ _ _ (fun _ => by simp [tightVertOf])
  rw [h1, h2, h3, h4]
  omega

theorem tightDeg_split (G : SimpleGraph) (a : G.Arc) :
    tightDeg G (.split a) = 3 := by
  unfold tightDeg tightAllDarts
  simp only [List.countP_append]
  have h1 : (G.allArcs.map TightDart.spokeOut).countP
      (fun d => decide (tightVertOf G d = TightVert.split a)) = 0 :=
    countP_map_eq_zero _ _ _ (fun _ => by simp [tightVertOf])
  have h2 : (G.allArcs.map TightDart.spokeIn).countP
      (fun d => decide (tightVertOf G d = TightVert.split a)) = 1 := by
    rw [List.countP_map]
    have hf : ((fun d => decide (tightVertOf G d = TightVert.split a)) ∘ TightDart.spokeIn) =
        (fun x => decide (x = a)) := by
      funext x; simp [tightVertOf]
    rw [hf]
    exact countP_eq_one_of_nodup_mem G.nodup_allArcs (G.mem_allArcs a)
  have h3 : (G.allArcs.map TightDart.wallOut).countP
      (fun d => decide (tightVertOf G d = TightVert.split a)) = 1 := by
    rw [List.countP_map]
    have hf : ((fun d => decide (tightVertOf G d = TightVert.split a)) ∘ TightDart.wallOut) =
        (fun x => decide (x = a)) := by
      funext x; simp [tightVertOf]
    rw [hf]
    exact countP_eq_one_of_nodup_mem G.nodup_allArcs (G.mem_allArcs a)
  have h4 : (G.allArcs.map TightDart.wallIn).countP
      (fun d => decide (tightVertOf G d = TightVert.split a)) = 1 := by
    rw [List.countP_map]
    have hf : ((fun d => decide (tightVertOf G d = TightVert.split a)) ∘ TightDart.wallIn) =
        (fun x => decide (x = a)) := by
      funext x; simp [tightVertOf]
    rw [hf]
    exact countP_eq_one_of_nodup_mem G.nodup_allArcs (G.mem_allArcs a)
  rw [h1, h2, h3, h4]

/-- **Validity & Capacity Bound of `buildTightMap G`:**
- Vertex count `|V| + 2|E|`, dart count `8|E|` (`4|E|` edges),
- Every vertex satisfies `deg(v) + lives(v) ≤ cap = max 3 (Δ(G) + 1)`,
- When `Δ(G) ≥ 2`, `cap = Δ(G) + 1`. -/
theorem buildTightMap_valid (G : SimpleGraph) :
    (tightAllVerts G).length = G.numVerts + 2 * G.numEdges ∧
    (tightAllDarts G).length = 8 * G.numEdges ∧
    (∀ v : TightVert G, tightDeg G v + (buildTightMap G).lives v ≤ (buildTightMap G).cap) ∧
    (G.maxDeg ≥ 2 → (buildTightMap G).cap = G.maxDeg + 1) := by
  refine ⟨tightAllVerts_length G, tightAllDarts_length G, ?_, ?_⟩
  · intro v
    cases v with
    | live u =>
      rw [tightDeg_live]
      have hle := G.deg_le_maxDeg u
      simp [buildTightMap]
      omega
    | split a =>
      rw [tightDeg_split]
      simp [buildTightMap]
      exact Nat.le_max_left _ _
  · intro hΔ
    simp [buildTightMap]
    omega

/-! ### Exact Face Classification of `buildTightMap G` -/

@[simp] theorem tightPhi_spokeOut (G : SimpleGraph) (a : G.Arc) :
    (buildTightMap G).phi (.spokeOut a) = .wallOut a := rfl

@[simp] theorem tightPhi_wallOut (G : SimpleGraph) (a : G.Arc) :
    (buildTightMap G).phi (.wallOut a) = .spokeIn (G.nextArc (SimpleGraph.rev a)) := rfl

@[simp] theorem tightPhi_spokeIn (G : SimpleGraph) (a : G.Arc) :
    (buildTightMap G).phi (.spokeIn a) = .spokeOut (G.prevArc a) := rfl

@[simp] theorem tightPhi_wallIn (G : SimpleGraph) (a : G.Arc) :
    (buildTightMap G).phi (.wallIn a) = .wallIn (SimpleGraph.rev (G.prevArc a)) := rfl

/-- Exact 6-cycle of darts for the edge-face `F_e` corresponding to undirected edge `e`. -/
def edgeFaceDarts (G : SimpleGraph) (e : Fin G.numEdges) : List (TightDart G) :=
  [ .spokeOut (e, false),
    .wallOut (e, false),
    .spokeIn (G.nextArc (e, true)),
    .spokeOut (e, true),
    .wallOut (e, true),
    .spokeIn (G.nextArc (e, false)) ]

/-- Exact 6-cycle of `phi` on `edgeFaceDarts G e`: returns to `spokeOut (e, false)` in 6 steps. -/
theorem buildTightMap_edgeFace_six_cycle (G : SimpleGraph) (e : Fin G.numEdges) :
    (buildTightMap G).phiPow 0 (.spokeOut (e, false)) = .spokeOut (e, false) ∧
    (buildTightMap G).phiPow 1 (.spokeOut (e, false)) = .wallOut (e, false) ∧
    (buildTightMap G).phiPow 2 (.spokeOut (e, false)) = .spokeIn (G.nextArc (e, true)) ∧
    (buildTightMap G).phiPow 3 (.spokeOut (e, false)) = .spokeOut (e, true) ∧
    (buildTightMap G).phiPow 4 (.spokeOut (e, false)) = .wallOut (e, true) ∧
    (buildTightMap G).phiPow 5 (.spokeOut (e, false)) = .spokeIn (G.nextArc (e, false)) ∧
    (buildTightMap G).phiPow 6 (.spokeOut (e, false)) = .spokeOut (e, false) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [OrientMap.phiPow, SimpleGraph.rev]
  · simp [OrientMap.phiPow, SimpleGraph.rev]
  · simp [OrientMap.phiPow, SimpleGraph.rev]
  · simp [OrientMap.phiPow, SimpleGraph.rev]

/-- Every `wallIn` dart remains a `wallIn` dart under all iterates of `phi`,
so its entire face orbit visits **zero** live vertices. -/
theorem buildTightMap_wallIn_dead (G : SimpleGraph) (a : G.Arc) (n : Nat) :
    ∃ a', (buildTightMap G).phiPow n (.wallIn a) = .wallIn a' ∧
      (buildTightMap G).lives ((buildTightMap G).vert ((buildTightMap G).phiPow n (.wallIn a))) = 0 := by
  induction n with
  | zero =>
    exact ⟨a, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a', hpow, _⟩ := ih
    have hnext : (buildTightMap G).phiPow (k + 1) (.wallIn a) =
        .wallIn (SimpleGraph.rev (G.prevArc a')) := by
      rw [OrientMap.phiPow, hpow]; rfl
    refine ⟨SimpleGraph.rev (G.prevArc a'), hnext, ?_⟩
    rw [hnext]; rfl

/-- **Exact Face Classification of `buildTightMap G`:**
Every dart `d` of `buildTightMap G` belongs to either:
1. **Type 1 (Edge Face `F_e`):** the 6-cycle of a unique edge `e : Fin G.numEdges`, whose live
   vertices are **exactly** `{live (G.u e), live (G.v e)}` (2 distinct live spots), or
2. **Type 2 (Purely Dead Outer Face):** a `wallIn` orbit whose every dart lies on a dead
   splitter vertex (`lives = 0`, 0 live spots). -/
theorem buildTightMap_face_classification (G : SimpleGraph) (d : TightDart G) :
    (∃ e : Fin G.numEdges,
      d ∈ edgeFaceDarts G e ∧
      (buildTightMap G).SameFace (.spokeOut (e, false)) d ∧
      ((edgeFaceDarts G e).map (buildTightMap G).vert).filter
        (fun v => decide ((buildTightMap G).lives v > 0)) =
        [.live (G.u e), .live (G.v e)]) ∨
    (∃ a : G.Arc, d = .wallIn a ∧
      ∀ n, (buildTightMap G).lives ((buildTightMap G).vert ((buildTightMap G).phiPow n d)) = 0) := by
  have hlive : ∀ e : Fin G.numEdges,
      ((edgeFaceDarts G e).map (buildTightMap G).vert).filter
        (fun v => decide ((buildTightMap G).lives v > 0)) =
        [.live (G.u e), .live (G.v e)] := by
    intro e
    simp [edgeFaceDarts, buildTightMap, tightVertOf, SimpleGraph.src]
  cases d with
  | spokeOut a =>
    rcases a with ⟨e, b⟩
    left
    refine ⟨e, ?_, ?_, hlive e⟩
    · cases b <;> simp [edgeFaceDarts]
    · cases b
      · exact ⟨0, rfl⟩
      · exact ⟨3, (buildTightMap_edgeFace_six_cycle G e).2.2.2.1⟩
  | wallOut a =>
    rcases a with ⟨e, b⟩
    left
    refine ⟨e, ?_, ?_, hlive e⟩
    · cases b <;> simp [edgeFaceDarts]
    · cases b
      · exact ⟨1, rfl⟩
      · exact ⟨4, (buildTightMap_edgeFace_six_cycle G e).2.2.2.2.1⟩
  | spokeIn a =>
    let a' := G.prevArc a
    rcases h : a' with ⟨e, b⟩
    have ha : a = G.nextArc (e, b) := by
      have := congrArg G.nextArc h
      simpa [a'] using this
    subst ha
    left
    refine ⟨e, ?_, ?_, hlive e⟩
    · cases b <;> simp [edgeFaceDarts]
    · cases b
      · exact ⟨5, (buildTightMap_edgeFace_six_cycle G e).2.2.2.2.2.1⟩
      · exact ⟨2, (buildTightMap_edgeFace_six_cycle G e).2.2.1⟩
  | wallIn a =>
    right
    exact ⟨a, rfl, fun n => (buildTightMap_wallIn_dead G a n).choose_spec.2⟩

/-- **Euler Genus Bound (Section 2.3 item 5):**
With `V = |V| + 2|E|`, `E = 4|E|`, and `F ≥ |E| + 1` (the `|E|` edge-faces plus at least `1`
dead outer face), the orientable genus `g` determined by `2 - 2g = V - E + F` satisfies
`2 * g + |V| ≤ 2 * |E| + 1` (i.e. `g ≤ (2|E| - |V| + 1) / 2`). -/
theorem buildTightMap_genus_bound (numV numE numF g : Nat)
    (hF : numF ≥ numE + 1)
    (heuler : (2 : Int) - 2 * g = (numV + 2 * numE : Int) - 4 * numE + numF) :
    2 * g + numV ≤ 2 * numE + 1 := by
  omega

/-! ## Section 4: Surface `(k, 1)`-Sprouts Dynamics & Theorem 2.2 (Exact Bisimulation) -/

/-- A Surface `(k, 1)`-Sprouts position on a cellularly embedded orientable map:
`faces` lists the boundary vertex cycles of all disk faces, `lives` records each vertex's
remaining lives, and `nextVert` is the next unused vertex identifier. -/
structure SurfaceK1State where
  faces : List (List Nat)
  lives : Nat → Nat
  nextVert : Nat

/-- Legal endpoint condition for connecting `u` and `v` in Surface `(k, 1)`-Sprouts:
either `u ≠ v` with both having `≥ 1` life, or `u = v` with `≥ 2` lives. -/
def CanConnect (lives : Nat → Nat) (u v : Nat) : Prop :=
  (u ≠ v ∧ lives u ≥ 1 ∧ lives v ≥ 1) ∨ (u = v ∧ lives u ≥ 2)

/-- Updated life function after connecting `u` to `v` and creating fresh spot `w` with `ℓ(w) = 1`. -/
def decLives (lives : Nat → Nat) (u v w : Nat) : Nat → Nat :=
  fun x =>
    if x = w then 1
    else if x = u ∧ x = v then lives x - 2
    else if x = u ∨ x = v then lives x - 1
    else lives x

/-- First sub-face created by splitting disk face `F` along the chord from corner `i` to corner `j`. -/
def splitFace1 (F : List Nat) (i j w : Nat) : List Nat :=
  w :: (F.drop i).take (j - i + 1)

/-- Second sub-face created by splitting disk face `F` along the chord from corner `i` to corner `j`. -/
def splitFace2 (F : List Nat) (i j w : Nat) : List Nat :=
  w :: (F.drop j ++ F.take (i + 1))

/-- Exact Surface `(k, 1)`-Sprouts move relation: pick a face `F` at index `fi` and two
corners `i ≤ j` on `F` whose endpoints satisfy `CanConnect`, decrement their lives, create
fresh spot `w = s.nextVert` with `1` life, and split `F` into `splitFace1` and `splitFace2`. -/
inductive SurfaceK1Step : SurfaceK1State → SurfaceK1State → Prop where
  | move (s : SurfaceK1State) (fi : Nat) (hfi : fi < s.faces.length)
      (i j : Nat) (hi : i < (s.faces[fi]'hfi).length) (hj : j < (s.faces[fi]'hfi).length)
      (hij : i ≤ j) :
      CanConnect s.lives ((s.faces[fi]'hfi)[i]'hi) ((s.faces[fi]'hfi)[j]'hj) →
      SurfaceK1Step s
        { faces := splitFace1 (s.faces[fi]'hfi) i j s.nextVert ::
                   splitFace2 (s.faces[fi]'hfi) i j s.nextVert ::
                   s.faces.eraseIdx fi
          lives := decLives s.lives ((s.faces[fi]'hfi)[i]'hi) ((s.faces[fi]'hfi)[j]'hj) s.nextVert
          nextVert := s.nextVert + 1 }

/-- Total remaining lives across all existing vertices `< s.nextVert`. -/
def totalLives (s : SurfaceK1State) : Nat :=
  natSum s.lives s.nextVert

/-- **Proposition 2.1 (Total-Life Strict Descent / PSPACE Termination Bound):**
Every legal Surface `(k, 1)`-Sprouts move strictly decreases `totalLives` by exactly `1`
(whenever all existing face vertices have IDs `< nextVert`). -/
theorem surfaceK1_totalLives_step {s s' : SurfaceK1State}
    (hbound : ∀ F ∈ s.faces, ∀ x ∈ F, x < s.nextVert)
    (hstep : SurfaceK1Step s s') :
    totalLives s' + 1 = totalLives s := by
  cases hstep with
  | move fi hfi i j hi hj _ hcan =>
    let F := s.faces[fi]'hfi
    let u := F[i]'hi
    let v := F[j]'hj
    change CanConnect s.lives u v at hcan
    have hu : u < s.nextVert := hbound F (List.getElem_mem hfi) u (List.getElem_mem hi)
    have hv : v < s.nextVert := hbound F (List.getElem_mem hfi) v (List.getElem_mem hj)
    unfold totalLives
    simp only [natSum, decLives, ↓reduceIte]
    rcases hcan with ⟨hne, hlu, hlv⟩ | ⟨heq, hlu2⟩
    · have hcongr :
          natSum (fun x =>
            if x = s.nextVert then 1
            else if x = u ∧ x = v then s.lives x - 2
            else if x = u ∨ x = v then s.lives x - 1
            else s.lives x) s.nextVert =
          natSum (fun x =>
            if x = v then (if x = u then s.lives x - 1 else s.lives x) - 1
            else (if x = u then s.lives x - 1 else s.lives x)) s.nextVert := by
        apply natSum_congr
        intro x hx
        have hxw : x ≠ s.nextVert := Nat.ne_of_lt hx
        by_cases hxu : x = u
        · subst hxu
          simp [hxw, hne]
        · by_cases hxv : x = v
          · subst hxv
            simp [hxw, Ne.symm hne]
          · simp [hxw, hxu, hxv]
      change natSum (fun x =>
            if x = s.nextVert then 1
            else if x = u ∧ x = v then s.lives x - 2
            else if x = u ∨ x = v then s.lives x - 1
            else s.lives x) s.nextVert + 1 + 1 = natSum s.lives s.nextVert
      rw [hcongr]
      have h1 := natSum_sub_single (f := fun x => if x = u then s.lives x - 1 else s.lives x)
        hv 1 (by simp [Ne.symm hne, hlv])
      have h2 := natSum_sub_single (f := s.lives) hu 1 hlu
      rw [← h2, ← h1]
    · have hcongr :
          natSum (fun x =>
            if x = s.nextVert then 1
            else if x = u ∧ x = v then s.lives x - 2
            else if x = u ∨ x = v then s.lives x - 1
            else s.lives x) s.nextVert =
          natSum (fun x => if x = u then s.lives x - 2 else s.lives x) s.nextVert := by
        apply natSum_congr
        intro x hx
        have hxw : x ≠ s.nextVert := Nat.ne_of_lt hx
        by_cases hxu : x = u
        · subst hxu; simp [hxw, ← heq]
        · simp [hxw, hxu, ← heq]
      change natSum (fun x =>
            if x = s.nextVert then 1
            else if x = u ∧ x = v then s.lives x - 2
            else if x = u ∨ x = v then s.lives x - 1
            else s.lives x) s.nextVert + 1 + 1 = natSum s.lives s.nextVert
      rw [hcongr]
      have h1 := natSum_sub_single (f := s.lives) hu 2 hlu2
      omega

/-! ### Encoding `buildTightMap G` as a `SurfaceK1State` -/

/-- Canonical integer vertex ID for each vertex of `buildTightMap G`:
live vertex `u` gets `u.val < G.numVerts`, splitter vertex `split (e, b)` gets
`G.numVerts + 2 * e.val + (if b then 1 else 0)`. -/
def tightVertId (G : SimpleGraph) : TightVert G → Nat
  | .live u => u.val
  | .split (e, false) => G.numVerts + 2 * e.val
  | .split (e, true) => G.numVerts + 2 * e.val + 1

theorem tightVertId_lt (G : SimpleGraph) (v : TightVert G) :
    tightVertId G v < G.numVerts + 2 * G.numEdges := by
  cases v with
  | live u =>
    simp [tightVertId]; omega
  | split a =>
    rcases a with ⟨e, b⟩
    cases b <;> simp [tightVertId] <;> omega

theorem tightVertId_split_ge (G : SimpleGraph) (a : G.Arc) :
    G.numVerts ≤ tightVertId G (.split a) := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [tightVertId] <;> omega

/-- Vertex-ID boundary cycle of edge-face `F_e` in `buildTightMap G`. -/
def edgeFaceIds (G : SimpleGraph) (e : Fin G.numEdges) : List Nat :=
  (edgeFaceDarts G e).map (fun d => tightVertId G ((buildTightMap G).vert d))

/-- Initial `SurfaceK1State` obtained from `buildTightMap G` (its `|E|` edge-face 6-cycles
plus any list `deadFaces` of Type-2 dead outer faces whose vertices are all dead splitters
`≥ G.numVerts` and `< G.numVerts + 2 * G.numEdges`). -/
def initSurfaceK1State (G : SimpleGraph) (deadFaces : List (List Nat) := []) : SurfaceK1State where
  faces := (List.finRange G.numEdges).map (edgeFaceIds G) ++ deadFaces
  lives := fun x => if x < G.numVerts then 1 else 0
  nextVert := G.numVerts + 2 * G.numEdges

/-! ### Exact Bisimulation Invariant `MatchesArcKayles` -/

/-- A face `F` is *inert* under `lives` if every vertex in `F` has `lives ≤ 1` and at most
one distinct vertex in `F` has `lives > 0` (so `F` admits zero legal moves). -/
def InertFace (lives : Nat → Nat) (F : List Nat) : Prop :=
  (∀ x ∈ F, lives x ≤ 1) ∧
  ∀ x y, x ∈ F → y ∈ F → lives x > 0 → lives y > 0 → x = y

/-- A face `F` is the *live edge face* for edge `e` under `lives` if:
- `lives (G.u e) = 1` and `lives (G.v e) = 1`,
- every vertex in `F` has `lives ≤ 1`,
- both `(G.u e).val` and `(G.v e).val` lie on `F`,
- every vertex `x ∈ F` with `lives x > 0` is either `(G.u e).val` or `(G.v e).val`. -/
def LiveEdgeFace (G : SimpleGraph) (lives : Nat → Nat) (e : Fin G.numEdges) (F : List Nat) : Prop :=
  lives (G.u e).val = 1 ∧
  lives (G.v e).val = 1 ∧
  (∀ x ∈ F, lives x ≤ 1) ∧
  (G.u e).val ∈ F ∧
  (G.v e).val ∈ F ∧
  ∀ x ∈ F, lives x > 0 → x = (G.u e).val ∨ x = (G.v e).val

/-- Bisimulation relation linking a `SurfaceK1State` reachable from `buildTightMap G`
with an Impartial Arc Kayles position `alive : Fin G.numVerts → Bool`. -/
structure MatchesArcKayles (G : SimpleGraph) (s : SurfaceK1State)
    (alive : Fin G.numVerts → Bool) : Prop where
  nextVert_ge : G.numVerts ≤ s.nextVert
  faces_bound : ∀ F ∈ s.faces, ∀ x ∈ F, x < s.nextVert
  lives_orig : ∀ u : Fin G.numVerts, s.lives u.val = if alive u then 1 else 0
  lives_le_one : ∀ x, s.lives x ≤ 1
  face_class : ∀ F ∈ s.faces,
    InertFace s.lives F ∨
    ∃ e : Fin G.numEdges, alive (G.u e) = true ∧ alive (G.v e) = true ∧
      LiveEdgeFace G s.lives e F
  edge_present : ∀ e : Fin G.numEdges,
    alive (G.u e) = true → alive (G.v e) = true →
    ∃ F ∈ s.faces, LiveEdgeFace G s.lives e F

private theorem mem_splitFace1 {F : List Nat} {i j w x : Nat}
    (hx : x ∈ splitFace1 F i j w) : x = w ∨ x ∈ F := by
  simp only [splitFace1, List.mem_cons] at hx
  rcases hx with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))

private theorem mem_splitFace2 {F : List Nat} {i j w x : Nat}
    (hx : x ∈ splitFace2 F i j w) : x = w ∨ x ∈ F := by
  simp only [splitFace2, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_drop h1)
  · exact Or.inr (List.mem_of_mem_take h2)

private theorem inertFace_no_move {lives : Nat → Nat} {F : List Nat}
    (hin : InertFace lives F) {i j : Nat} (hi : i < F.length) (hj : j < F.length)
    (hcan : CanConnect lives (F[i]'hi) (F[j]'hj)) : False := by
  rcases hcan with ⟨hne, hli, hlj⟩ | ⟨_, hli2⟩
  · exact hne (hin.2 _ _ (List.getElem_mem hi) (List.getElem_mem hj) (by omega) (by omega))
  · have hle := hin.1 (F[i]'hi) (List.getElem_mem hi)
    omega

private theorem decLives_le_one {lives : Nat → Nat} (hle : ∀ x, lives x ≤ 1) (u v w x : Nat) :
    decLives lives u v w x ≤ 1 := by
  unfold decLives
  split
  · omega
  · split
    · have := hle x; omega
    · split
      · have := hle x; omega
      · exact hle x

private theorem decLives_eq_zero_left {lives : Nat → Nat} (hle : ∀ x, lives x ≤ 1)
    {u v w : Nat} (huw : u ≠ w) : decLives lives u v w u = 0 := by
  have h := hle u
  simp only [decLives, huw, ↓reduceIte]
  split
  · omega
  · split
    · omega
    · simp at *

private theorem decLives_eq_zero_right {lives : Nat → Nat} (hle : ∀ x, lives x ≤ 1)
    {u v w : Nat} (hvw : v ≠ w) : decLives lives u v w v = 0 := by
  have h := hle v
  simp only [decLives, hvw, ↓reduceIte]
  split
  · omega
  · split
    · omega
    · simp at *

private theorem decLives_other {lives : Nat → Nat} {u v w x : Nat}
    (hxw : x ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) :
    decLives lives u v w x = lives x := by
  simp [decLives, hxw, hxu, hxv]

private theorem splitFace_inert_after_kill {lives : Nat → Nat} {F : List Nat}
    {u v w : Nat} (hle : ∀ x, lives x ≤ 1) (hw_fresh : ∀ x ∈ F, x ≠ w)
    (honly : ∀ x ∈ F, lives x > 0 → x = u ∨ x = v)
    (G' : List Nat) (hmem : ∀ x ∈ G', x = w ∨ x ∈ F) :
    InertFace (decLives lives u v w) G' := by
  refine ⟨fun x _ => decLives_le_one hle u v w x, ?_⟩
  have h_eq_w : ∀ x ∈ G', decLives lives u v w x > 0 → x = w := by
    intro x hx hp
    rcases hmem x hx with rfl | hxF
    · rfl
    · exfalso
      have hxw : x ≠ w := hw_fresh x hxF
      by_cases hxu : x = u
      · subst hxu; have := decLives_eq_zero_left (v := v) hle hxw; omega
      · by_cases hxv : x = v
        · subst hxv; have := decLives_eq_zero_right (u := u) hle hxw; omega
        · rw [decLives_other hxw hxu hxv] at hp
          rcases honly x hxF hp with rfl | rfl
          · exact hxu rfl
          · exact hxv rfl
  intro x y hx hy hpx hpy
  rw [h_eq_w x hx hpx, h_eq_w y hy hpy]

/-- Auxiliary: preserved `MatchesArcKayles` after playing edge `e` in face `fi`. -/
private theorem matches_after_edge_move {G : SimpleGraph} {s : SurfaceK1State}
    {alive : Fin G.numVerts → Bool} (hm : MatchesArcKayles G s alive)
    {fi : Nat} (hfi : fi < s.faces.length) {i j : Nat}
    (hi : i < (s.faces[fi]'hfi).length) (hj : j < (s.faces[fi]'hfi).length)
    {e : Fin G.numEdges}
    (hfe : LiveEdgeFace G s.lives e (s.faces[fi]'hfi))
    (huv : ((s.faces[fi]'hfi)[i]'hi = (G.u e).val ∧ (s.faces[fi]'hfi)[j]'hj = (G.v e).val) ∨
           ((s.faces[fi]'hfi)[i]'hi = (G.v e).val ∧ (s.faces[fi]'hfi)[j]'hj = (G.u e).val)) :
    MatchesArcKayles G
      { faces := splitFace1 (s.faces[fi]'hfi) i j s.nextVert ::
                 splitFace2 (s.faces[fi]'hfi) i j s.nextVert ::
                 s.faces.eraseIdx fi
        lives := decLives s.lives ((s.faces[fi]'hfi)[i]'hi) ((s.faces[fi]'hfi)[j]'hj) s.nextVert
        nextVert := s.nextVert + 1 }
      (fun x => alive x && decide (x ≠ G.u e) && decide (x ≠ G.v e)) := by
  let F := s.faces[fi]'hfi
  let u := F[i]'hi
  let v := F[j]'hj
  let w := s.nextVert
  let lives' := decLives s.lives u v w
  let alive' := fun x : Fin G.numVerts => alive x && decide (x ≠ G.u e) && decide (x ≠ G.v e)
  change LiveEdgeFace G s.lives e F at hfe
  change MatchesArcKayles G
    { faces := splitFace1 F i j w :: splitFace2 F i j w :: s.faces.eraseIdx fi
      lives := lives'
      nextVert := w + 1 } alive'
  have huv_set : ∀ x, (x = u ∨ x = v) ↔ (x = (G.u e).val ∨ x = (G.v e).val) := by
    intro x
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [F, u, v, h1, h2]
    · simp [F, u, v, h1, h2, Or.comm]
  have hlives'_orig : ∀ x : Fin G.numVerts, lives' x.val = if alive' x then 1 else 0 := by
    intro x
    have hxw : x.val ≠ w := Nat.ne_of_lt (Nat.lt_of_lt_of_le x.isLt hm.nextVert_ge)
    by_cases hxu : x = G.u e
    · subst hxu
      have hmem : (G.u e).val = u ∨ (G.u e).val = v := (huv_set _).mpr (Or.inl rfl)
      rcases hmem with h1 | h1
      · simp only [alive', ne_eq, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [h1]; exact decLives_eq_zero_left hm.lives_le_one (h1 ▸ hxw)
      · simp only [alive', ne_eq, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [h1]; exact decLives_eq_zero_right hm.lives_le_one (h1 ▸ hxw)
    · by_cases hxv : x = G.v e
      · subst hxv
        have hmem : (G.v e).val = u ∨ (G.v e).val = v := (huv_set _).mpr (Or.inr rfl)
        rcases hmem with h1 | h1
        · simp only [alive', ne_eq, not_true_eq_false, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [h1]; exact decLives_eq_zero_left hm.lives_le_one (h1 ▸ hxw)
        · simp only [alive', ne_eq, not_true_eq_false, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [h1]; exact decLives_eq_zero_right hm.lives_le_one (h1 ▸ hxw)
      · have hne_uv : ¬ (x.val = u ∨ x.val = v) := by
          rw [huv_set]
          rintro (h1 | h1)
          · exact hxu (Fin.ext h1)
          · exact hxv (Fin.ext h1)
        have h1 : x.val ≠ u := fun h => hne_uv (Or.inl h)
        have h2 : x.val ≠ v := fun h => hne_uv (Or.inr h)
        rw [show lives' x.val = s.lives x.val from decLives_other hxw h1 h2, hm.lives_orig x]
        simp [alive', hxu, hxv]
  have hlives'_le : ∀ x, lives' x ≤ 1 := decLives_le_one hm.lives_le_one u v w
  have hF_fresh : ∀ x ∈ F, x ≠ w := fun x hx =>
    Nat.ne_of_lt (hm.faces_bound F (List.getElem_mem hfi) x hx)
  have hF_only : ∀ x ∈ F, s.lives x > 0 → x = u ∨ x = v := fun x hx hp =>
    (huv_set x).mpr (hfe.2.2.2.2.2 x hx hp)
  have hSF1_inert : InertFace lives' (splitFace1 F i j w) :=
    splitFace_inert_after_kill hm.lives_le_one hF_fresh hF_only _ (fun _ => mem_splitFace1)
  have hSF2_inert : InertFace lives' (splitFace2 F i j w) :=
    splitFace_inert_after_kill hm.lives_le_one hF_fresh hF_only _ (fun _ => mem_splitFace2)
  have hlives'_mono : ∀ x, x < w → lives' x ≤ s.lives x := by
    intro x hx
    have hxw : x ≠ w := Nat.ne_of_lt hx
    simp only [lives', decLives, hxw, ↓reduceIte]
    split
    · omega
    · split <;> omega
  refine ⟨by have := hm.nextVert_ge; dsimp; omega, ?_, hlives'_orig, hlives'_le, ?_, ?_⟩
  · intro F' hF' x hx
    dsimp only at hF' ⊢
    simp only [List.mem_cons] at hF'
    rcases hF' with rfl | rfl | hmem
    · rcases mem_splitFace1 hx with rfl | hxF
      · omega
      · exact Nat.lt_succ_of_lt (hm.faces_bound F (List.getElem_mem hfi) x hxF)
    · rcases mem_splitFace2 hx with rfl | hxF
      · omega
      · exact Nat.lt_succ_of_lt (hm.faces_bound F (List.getElem_mem hfi) x hxF)
    · exact Nat.lt_succ_of_lt (hm.faces_bound F' (List.mem_of_mem_eraseIdx hmem) x hx)
  · intro F' hF'
    dsimp only at hF' ⊢
    simp only [List.mem_cons] at hF'
    rcases hF' with rfl | rfl | hmem
    · exact Or.inl hSF1_inert
    · exact Or.inl hSF2_inert
    · have hF'_old : F' ∈ s.faces := List.mem_of_mem_eraseIdx hmem
      rcases hm.face_class F' hF'_old with hin | ⟨e', hue', hve', hle'⟩
      · left
        refine ⟨fun x _ => hlives'_le x, ?_⟩
        intro x y hx hy hpx hpy
        have hpx' : s.lives x > 0 := by
          have := hlives'_mono x (hm.faces_bound F' hF'_old x hx); omega
        have hpy' : s.lives y > 0 := by
          have := hlives'_mono y (hm.faces_bound F' hF'_old y hy); omega
        exact hin.2 x y hx hy hpx' hpy'
      · by_cases hboth : alive' (G.u e') = true ∧ alive' (G.v e') = true
        · right
          refine ⟨e', hboth.1, hboth.2, ?_, ?_, fun x _ => hlives'_le x, hle'.2.2.2.1, hle'.2.2.2.2.1, ?_⟩
          · rw [hlives'_orig (G.u e'), hboth.1]; rfl
          · rw [hlives'_orig (G.v e'), hboth.2]; rfl
          · intro x hx hp
            have hp_old : s.lives x > 0 := by
              have := hlives'_mono x (hm.faces_bound F' hF'_old x hx); omega
            exact hle'.2.2.2.2.2 x hx hp_old
        · left
          refine ⟨fun x _ => hlives'_le x, ?_⟩
          intro x y hx hy hpx hpy
          have hpx_old : s.lives x > 0 := by
            have := hlives'_mono x (hm.faces_bound F' hF'_old x hx); omega
          have hpy_old : s.lives y > 0 := by
            have := hlives'_mono y (hm.faces_bound F' hF'_old y hy); omega
          have hxu_or_v := hle'.2.2.2.2.2 x hx hpx_old
          have hyu_or_v := hle'.2.2.2.2.2 y hy hpy_old
          by_cases hu_alive : alive' (G.u e') = true
          · have hv_dead : alive' (G.v e') = false := by
              cases h : alive' (G.v e') with
              | false => rfl
              | true => exact absurd ⟨hu_alive, h⟩ hboth
            have hlv0 : lives' (G.v e').val = 0 := by
              rw [hlives'_orig (G.v e'), hv_dead]; rfl
            rcases hxu_or_v with rfl | rfl
            · rcases hyu_or_v with rfl | rfl
              · rfl
              · omega
            · omega
          · have hu_dead : alive' (G.u e') = false := by
              cases h : alive' (G.u e') with
              | false => rfl
              | true => exact absurd h hu_alive
            have hlu0 : lives' (G.u e').val = 0 := by
              rw [hlives'_orig (G.u e'), hu_dead]; rfl
            rcases hxu_or_v with rfl | rfl
            · omega
            · rcases hyu_or_v with rfl | rfl
              · omega
              · rfl
  · intro e' hue' hve'
    dsimp only at hue' hve' ⊢
    have hne_u1 : G.u e' ≠ G.u e := by simp only [alive', Bool.and_eq_true, decide_eq_true_eq] at hue'; exact hue'.1.2
    have hne_u2 : G.u e' ≠ G.v e := by simp only [alive', Bool.and_eq_true, decide_eq_true_eq] at hue'; exact hue'.2
    have hne_v1 : G.v e' ≠ G.u e := by simp only [alive', Bool.and_eq_true, decide_eq_true_eq] at hve'; exact hve'.1.2
    have hne_v2 : G.v e' ≠ G.v e := by simp only [alive', Bool.and_eq_true, decide_eq_true_eq] at hve'; exact hve'.2
    have hue'_old : alive (G.u e') = true := by simp only [alive', Bool.and_eq_true, decide_eq_true_eq] at hue'; exact hue'.1.1
    have hve'_old : alive (G.v e') = true := by simp only [alive', Bool.and_eq_true, decide_eq_true_eq] at hve'; exact hve'.1.1
    obtain ⟨F', hF'_mem, hF'_edge⟩ := hm.edge_present e' hue'_old hve'_old
    obtain ⟨k, hk, hFk⟩ := List.mem_iff_getElem.mp hF'_mem
    have hkne : k ≠ fi := by
      intro heq
      subst heq
      have hu_in_F : (G.u e').val ∈ F := by
        change (G.u e').val ∈ s.faces[k]'hk
        rw [hFk]; exact hF'_edge.2.2.2.1
      have hu_pos : s.lives (G.u e').val > 0 := by rw [hF'_edge.1]; omega
      rcases hfe.2.2.2.2.2 _ hu_in_F hu_pos with h1 | h1
      · exact hne_u1 (Fin.ext h1)
      · exact hne_u2 (Fin.ext h1)
    have hF'_in_erase : F' ∈ s.faces.eraseIdx fi := by
      rw [← hFk]
      by_cases hlt : k < fi
      · have hlt' : k < (s.faces.eraseIdx fi).length := by
          rw [List.length_eraseIdx_of_lt hfi]; omega
        rw [← List.getElem_eraseIdx_of_lt hlt' hlt]
        exact List.getElem_mem hlt'
      · have hlt' : k - 1 < (s.faces.eraseIdx fi).length := by
          rw [List.length_eraseIdx_of_lt hfi]; omega
        have heq : (s.faces.eraseIdx fi)[k - 1]'hlt' = s.faces[k]'hk := by
          rw [List.getElem_eraseIdx_of_ge hlt' (by omega)]
          congr 1; omega
        rw [← heq]
        exact List.getElem_mem hlt'
    refine ⟨F', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hF'_in_erase), ?_⟩
    refine ⟨?_, ?_, fun x _ => hlives'_le x, hF'_edge.2.2.2.1, hF'_edge.2.2.2.2.1, ?_⟩
    · rw [hlives'_orig (G.u e'), hue']; rfl
    · rw [hlives'_orig (G.v e'), hve']; rfl
    · intro x hx hp
      have hp_old : s.lives x > 0 := by
        have := hlives'_mono x (hm.faces_bound F' hF'_mem x hx); omega
      exact hF'_edge.2.2.2.2.2 x hx hp_old

/-- **Theorem 2.2 (Exact Bisimulation `SurfaceK1Sprouts (buildTightMap G) ≃ ArcKayles G`):**
`MatchesArcKayles G` is a strong bisimulation between `SurfaceK1Step` and `ArcKaylesStep G`. -/
theorem buildTightMap_bisimulation (G : SimpleGraph) :
    GameBisim SurfaceK1Step (ArcKaylesStep G) (MatchesArcKayles G) where
  forth s alive s' hm hstep := by
    cases hstep with
    | move fi hfi i j hi hj _ hcan =>
      let F := s.faces[fi]'hfi
      change CanConnect s.lives (F[i]'hi) (F[j]'hj) at hcan
      rcases hm.face_class F (List.getElem_mem hfi) with hin | ⟨e, hue, hve, hfe⟩
      · exact absurd hcan (inertFace_no_move hin hi hj)
      · rcases hcan with ⟨hne, hlu, hlv⟩ | ⟨_, hlu2⟩
        · have hu_in : F[i]'hi = (G.u e).val ∨ F[i]'hi = (G.v e).val :=
            hfe.2.2.2.2.2 _ (List.getElem_mem hi) (by omega)
          have hv_in : F[j]'hj = (G.u e).val ∨ F[j]'hj = (G.v e).val :=
            hfe.2.2.2.2.2 _ (List.getElem_mem hj) (by omega)
          have huv : (F[i]'hi = (G.u e).val ∧ F[j]'hj = (G.v e).val) ∨
                     (F[i]'hi = (G.v e).val ∧ F[j]'hj = (G.u e).val) := by
            rcases hu_in with h1 | h1 <;> rcases hv_in with h2 | h2
            · exact absurd (h1.trans h2.symm) hne
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) hne
          exact ⟨_, ArcKaylesStep.play e hue hve,
            matches_after_edge_move hm hfi hi hj hfe huv⟩
        · have hle := hm.lives_le_one (F[i]'hi)
          omega
  back s alive alive' hm hstep := by
    cases hstep with
    | play e hue hve =>
      obtain ⟨F, hF_mem, hfe⟩ := hm.edge_present e hue hve
      obtain ⟨fi, hfi, hF_eq⟩ := List.mem_iff_getElem.mp hF_mem
      have hfe' : LiveEdgeFace G s.lives e (s.faces[fi]'hfi) := hF_eq ▸ hfe
      obtain ⟨iu, hiu, hFiu⟩ := List.mem_iff_getElem.mp hfe'.2.2.2.1
      obtain ⟨iv, hiv, hFiv⟩ := List.mem_iff_getElem.mp hfe'.2.2.2.2.1
      have hne_uv : (G.u e).val ≠ (G.v e).val := fun h => G.no_loop e (Fin.ext h)
      by_cases hle_ij : iu ≤ iv
      · have hcan : CanConnect s.lives ((s.faces[fi]'hfi)[iu]'hiu) ((s.faces[fi]'hfi)[iv]'hiv) := by
          left
          rw [hFiu, hFiv]
          exact ⟨hne_uv, by rw [hfe'.1]; omega, by rw [hfe'.2.1]; omega⟩
        exact ⟨_, SurfaceK1Step.move s fi hfi iu iv hiu hiv hle_ij hcan,
          matches_after_edge_move hm hfi hiu hiv hfe' (Or.inl ⟨hFiu, hFiv⟩)⟩
      · have hle_ji : iv ≤ iu := by omega
        have hcan : CanConnect s.lives ((s.faces[fi]'hfi)[iv]'hiv) ((s.faces[fi]'hfi)[iu]'hiu) := by
          left
          rw [hFiv, hFiu]
          exact ⟨Ne.symm hne_uv, by rw [hfe'.2.1]; omega, by rw [hfe'.1]; omega⟩
        exact ⟨_, SurfaceK1Step.move s fi hfi iv iu hiv hiu hle_ji hcan,
          matches_after_edge_move hm hfi hiv hiu hfe' (Or.inr ⟨hFiv, hFiu⟩)⟩

/-- Initial state `initSurfaceK1State G deadFaces` matches the initial Arc Kayles state
`fun _ => true` whenever every vertex in `deadFaces` is a dead splitter vertex
(`G.numVerts ≤ x < G.numVerts + 2 * G.numEdges`), as guaranteed by `buildTightMap_wallIn_dead`. -/
theorem initSurfaceK1State_matches (G : SimpleGraph) (deadFaces : List (List Nat))
    (hdead : ∀ F ∈ deadFaces, ∀ x ∈ F, G.numVerts ≤ x ∧ x < G.numVerts + 2 * G.numEdges) :
    MatchesArcKayles G (initSurfaceK1State G deadFaces) (fun _ => true) := by
  have hedge_bound : ∀ e : Fin G.numEdges, ∀ x ∈ edgeFaceIds G e,
      x < G.numVerts + 2 * G.numEdges := by
    intro e x hx
    unfold edgeFaceIds at hx
    rw [List.mem_map] at hx
    obtain ⟨d, _, rfl⟩ := hx
    exact tightVertId_lt G _
  have hedge_live : ∀ e : Fin G.numEdges,
      LiveEdgeFace G (initSurfaceK1State G deadFaces).lives e (edgeFaceIds G e) := by
    intro e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initSurfaceK1State]
    · simp [initSurfaceK1State]
    · intro x _; simp only [initSurfaceK1State]; split <;> omega
    · simp [edgeFaceIds, edgeFaceDarts, buildTightMap, tightVertOf, tightVertId, SimpleGraph.src]
    · simp [edgeFaceIds, edgeFaceDarts, buildTightMap, tightVertOf, tightVertId, SimpleGraph.src]
    · intro x hx hp
      simp only [edgeFaceIds, edgeFaceDarts, buildTightMap, tightVertOf, SimpleGraph.src,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [initSurfaceK1State] at hp
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; have := tightVertId_split_ge G (e, false); split at hp <;> omega
      · exfalso; have := tightVertId_split_ge G (G.nextArc (e, true)); split at hp <;> omega
      · exact Or.inr rfl
      · exfalso; have := tightVertId_split_ge G (e, true); split at hp <;> omega
      · exfalso; have := tightVertId_split_ge G (G.nextArc (e, false)); split at hp <;> omega
  refine ⟨by simp [initSurfaceK1State], ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF x hx
    simp only [initSurfaceK1State, List.mem_append, List.mem_map] at hF
    rcases hF with ⟨e, _, rfl⟩ | hFdead
    · exact hedge_bound e x hx
    · exact (hdead F hFdead x hx).2
  · intro u
    simp [initSurfaceK1State]
  · intro x
    simp only [initSurfaceK1State]
    split <;> omega
  · intro F hF
    simp only [initSurfaceK1State, List.mem_append, List.mem_map] at hF
    rcases hF with ⟨e, _, rfl⟩ | hFdead
    · exact Or.inr ⟨e, rfl, rfl, hedge_live e⟩
    · left
      refine ⟨fun x _ => by simp only [initSurfaceK1State]; split <;> omega, ?_⟩
      intro x y hx _ hpx _
      exfalso
      have hge := (hdead F hFdead x hx).1
      simp only [initSurfaceK1State] at hpx
      split at hpx <;> omega
  · intro e _ _
    refine ⟨edgeFaceIds G e, ?_, hedge_live e⟩
    simp only [initSurfaceK1State, List.mem_append, List.mem_map]
    exact Or.inl ⟨e, mem_finRange' e, rfl⟩

/-- **Theorem 2.2 (Normal-Play Outcome Equivalence):**
Player 1 has a Normal-play winning strategy in Surface `(k, 1)`-Sprouts on `buildTightMap G`
iff Player 1 has a winning strategy in Impartial Arc Kayles on `G`. -/
theorem surfaceK1_normalOutcome_iff_arcKayles (G : SimpleGraph) (deadFaces : List (List Nat))
    (hdead : ∀ F ∈ deadFaces, ∀ x ∈ F, G.numVerts ≤ x ∧ x < G.numVerts + 2 * G.numEdges)
    (w : Bool) :
    NormalOutcome SurfaceK1Step (initSurfaceK1State G deadFaces) w ↔
    NormalOutcome (ArcKaylesStep G) (fun _ => true) w :=
  (buildTightMap_bisimulation G).normalOutcome_iff (initSurfaceK1State_matches G deadFaces hdead) w

/-- **Theorem 2.2 (Misère-Play Outcome Equivalence):**
Player 1 has a Misère-play winning strategy in Surface `(k, 1)`-Sprouts on `buildTightMap G`
iff Player 1 has a Misère-play winning strategy in Impartial Arc Kayles on `G`. -/
theorem surfaceK1_misereOutcome_iff_arcKayles (G : SimpleGraph) (deadFaces : List (List Nat))
    (hdead : ∀ F ∈ deadFaces, ∀ x ∈ F, G.numVerts ≤ x ∧ x < G.numVerts + 2 * G.numEdges)
    (w : Bool) :
    MisereOutcome SurfaceK1Step (initSurfaceK1State G deadFaces) w ↔
    MisereOutcome (ArcKaylesStep G) (fun _ => true) w :=
  (buildTightMap_bisimulation G).misereOutcome_iff (initSurfaceK1State_matches G deadFaces hdead) w

/-- **Theorem 2.2 (Exact Sprague–Grundy Nimber Equivalence):**
Surface `(k, 1)`-Sprouts on `buildTightMap G` has exact Sprague–Grundy nimber `g` iff
Impartial Arc Kayles on `G` has nimber `g`. -/
theorem surfaceK1_hasNimber_iff_arcKayles (G : SimpleGraph) (deadFaces : List (List Nat))
    (hdead : ∀ F ∈ deadFaces, ∀ x ∈ F, G.numVerts ≤ x ∧ x < G.numVerts + 2 * G.numEdges)
    (g : Nat) :
    HasNimber SurfaceK1Step (initSurfaceK1State G deadFaces) g ↔
    HasNimber (ArcKaylesStep G) (fun _ => true) g :=
  (buildTightMap_bisimulation G).hasNimber_iff (initSurfaceK1State_matches G deadFaces hdead) g

/-! ## Section 5: Theorem 3.1 (Universal Capacity-3 Incidence Cap) -/

/-- A general compact surface ribbon graph (orientable or non-orientable via Möbius edge-twist
flags `twist`), allowing arbitrary vertex degrees `0, 1, 2, 3, ...`. -/
structure SurfaceRibbonGraph where
  numVerts : Nat
  numHalfEdges : Nat
  edge : Fin numHalfEdges → Fin numHalfEdges
  edge_inv : ∀ h, edge (edge h) = h
  edge_ne : ∀ h, edge h ≠ h
  vert : Fin numHalfEdges → Fin numVerts
  next : Fin numHalfEdges → Fin numHalfEdges
  next_vert : ∀ h, vert (next h) = vert h
  next_inj : ∀ h₁ h₂, next h₁ = next h₂ → h₁ = h₂
  twist : Fin numHalfEdges → Bool
  twist_edge : ∀ h, twist (edge h) = twist h

namespace SurfaceRibbonGraph

/-- Degree of vertex `v` (number of incident half-edges). -/
def deg (M : SurfaceRibbonGraph) (v : Fin M.numVerts) : Nat :=
  finCount (fun h => decide (M.vert h = v))

/-- Face equivalence on half-edge sides `(h, b)` (`b = false` left side, `b = true` right side),
generated by local vertex corners `(h, true) ~ (next h, false)` and edge traversals
`(h, b) ~ (edge h, if twist h then b else !b)` (supporting both orientable and non-orientable
compact surfaces). -/
inductive FaceEquiv (M : SurfaceRibbonGraph) :
    (Fin M.numHalfEdges × Bool) → (Fin M.numHalfEdges × Bool) → Prop where
  | refl (c) : FaceEquiv M c c
  | symm {c₁ c₂} : FaceEquiv M c₁ c₂ → FaceEquiv M c₂ c₁
  | trans {c₁ c₂ c₃} : FaceEquiv M c₁ c₂ → FaceEquiv M c₂ c₃ → FaceEquiv M c₁ c₃
  | corner (h) : FaceEquiv M (h, true) (M.next h, false)
  | traverse (h) (b) : FaceEquiv M (h, b) (M.edge h, if M.twist h then b else !b)

private theorem countP_ge_of_distinct {α : Type} {L : List α} {p : α → Bool}
    {a b c : α} (hnd : L.Nodup)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ L.countP p := by
  have h1 : a ∈ L.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have h2 : b ∈ L.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  have h3 : c ∈ L.filter p := List.mem_filter.mpr ⟨hc, hpc⟩
  have hndF : (L.filter p).Nodup := hnd.filter p
  rw [countP_eq_length_filter']
  have hlen3 : ∀ {M : List α}, M.Nodup → a ∈ M → b ∈ M → c ∈ M →
      a ≠ b → a ≠ c → b ≠ c → 3 ≤ M.length := by
    intro M _ haM hbM hcM hab' hac' hbc'
    cases M with
    | nil => simp at haM
    | cons x₁ M₁ =>
      cases M₁ with
      | nil =>
        simp at haM hbM
        exact absurd (haM.trans hbM.symm) hab'
      | cons x₂ M₂ =>
        cases M₂ with
        | nil =>
          simp at haM hbM hcM
          rcases haM with rfl | rfl <;> rcases hbM with rfl | rfl <;> rcases hcM with rfl | rfl
          all_goals first | exact absurd rfl hab' | exact absurd rfl hac' | exact absurd rfl hbc'
        | cons x₃ M₃ =>
          simp
  exact hlen3 hndF h1 h2 h3 hab hac hbc

private theorem countP_ge_two_of_distinct {α : Type} {L : List α} {p : α → Bool}
    {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hpa : p a = true) (hpb : p b = true) (hab : a ≠ b) :
    2 ≤ L.countP p := by
  have h1 : a ∈ L.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have h2 : b ∈ L.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  rw [countP_eq_length_filter']
  cases hf : L.filter p with
  | nil => rw [hf] at h1; simp at h1
  | cons x₁ M₁ =>
    cases M₁ with
    | nil =>
      rw [hf] at h1 h2; simp at h1 h2
      exact absurd (h1.trans h2.symm) hab
    | cons x₂ M₂ => simp

/-- Every half-edge side `(h, b)` at a degree-1 vertex `v` belongs to a single face. -/
theorem deg1_at_most_one_face (M : SurfaceRibbonGraph) (v : Fin M.numVerts)
    (hdeg : M.deg v = 1)
    {h₁ h₂ : Fin M.numHalfEdges} {b₁ b₂ : Bool}
    (hv₁ : M.vert h₁ = v) (hv₂ : M.vert h₂ = v) :
    M.FaceEquiv (h₁, b₁) (h₂, b₂) := by
  have heq : ∀ h', M.vert h' = v → h' = h₁ := by
    intro h' hv'
    by_cases hne : h' = h₁
    · exact hne
    · exfalso
      have h2 : 2 ≤ M.deg v := countP_ge_two_of_distinct
        (mem_finRange' h') (mem_finRange' h₁)
        (by simp [hv']) (by simp [hv₁]) hne
      omega
  rcases (heq h₂ hv₂).symm with rfl
  have hnext : M.next h₁ = h₁ := heq (M.next h₁) (by rw [M.next_vert, hv₁])
  have htf : M.FaceEquiv (h₁, true) (h₁, false) := by
    have := FaceEquiv.corner (M := M) h₁
    rwa [hnext] at this
  cases b₁ <;> cases b₂
  · exact FaceEquiv.refl _
  · exact FaceEquiv.symm htf
  · exact htf
  · exact FaceEquiv.refl _

/-- Every half-edge side `(h, b)` at a degree-2 vertex `v` belongs to at most 2 distinct faces:
among any 3 incident corners `(h₁, b₁), (h₂, b₂), (h₃, b₃)` at `v`, at least two are
`FaceEquiv`. -/
theorem deg2_at_most_two_faces (M : SurfaceRibbonGraph) (v : Fin M.numVerts)
    (hdeg : M.deg v ≤ 2)
    (c₁ c₂ c₃ : Fin M.numHalfEdges × Bool)
    (hv₁ : M.vert c₁.1 = v) (hv₂ : M.vert c₂.1 = v) (hv₃ : M.vert c₃.1 = v) :
    M.FaceEquiv c₁ c₂ ∨ M.FaceEquiv c₁ c₃ ∨ M.FaceEquiv c₂ c₃ := by
  have to_false : ∀ c : Fin M.numHalfEdges × Bool, M.vert c.1 = v →
      ∃ h', M.vert h' = v ∧ M.FaceEquiv c (h', false) := by
    intro ⟨h, b⟩ hv
    cases b
    · exact ⟨h, hv, FaceEquiv.refl _⟩
    · exact ⟨M.next h, by rw [M.next_vert, hv], FaceEquiv.corner h⟩
  obtain ⟨h₁, hhv₁, heq₁⟩ := to_false c₁ hv₁
  obtain ⟨h₂, hhv₂, heq₂⟩ := to_false c₂ hv₂
  obtain ⟨h₃, hhv₃, heq₃⟩ := to_false c₃ hv₃
  by_cases h12 : h₁ = h₂
  · subst h12
    exact Or.inl (FaceEquiv.trans heq₁ (FaceEquiv.symm heq₂))
  · by_cases h13 : h₁ = h₃
    · subst h13
      exact Or.inr (Or.inl (FaceEquiv.trans heq₁ (FaceEquiv.symm heq₃)))
    · by_cases h23 : h₂ = h₃
      · subst h23
        exact Or.inr (Or.inr (FaceEquiv.trans heq₂ (FaceEquiv.symm heq₃)))
      · exfalso
        have h3 : 3 ≤ M.deg v := countP_ge_of_distinct (nodup_finRange' M.numHalfEdges)
          (mem_finRange' h₁) (mem_finRange' h₂) (mem_finRange' h₃)
          (by simp [hhv₁]) (by simp [hhv₂]) (by simp [hhv₃]) h12 h13 h23
        omega

/-- **Theorem 3.1 (Universal Capacity-3 Incidence Cap):**
On any compact surface ribbon graph `M` (orientable or non-orientable), for every live
capacity-3 spot `v` (`deg v ≤ 2`, i.e., `lives v = 3 - deg v ≥ 1`):
- If `deg v = 0`, `v` is an isolated spot inside a single face (0 incident half-edges).
- If `deg v = 1`, all incident half-edge corners lie on the same face (at most 1 face).
- If `deg v ≤ 2`, no 3 incident half-edge corners can lie on 3 pairwise distinct faces
  (at most 2 faces). -/
theorem universal_capacity3_incidence_cap (M : SurfaceRibbonGraph) (v : Fin M.numVerts)
    (hlive : M.deg v ≤ 2) :
    (M.deg v = 0 → ∀ h, M.vert h ≠ v) ∧
    (M.deg v = 1 → ∀ c₁ c₂, M.vert c₁.1 = v → M.vert c₂.1 = v → M.FaceEquiv c₁ c₂) ∧
    (∀ c₁ c₂ c₃, M.vert c₁.1 = v → M.vert c₂.1 = v → M.vert c₃.1 = v →
      M.FaceEquiv c₁ c₂ ∨ M.FaceEquiv c₁ c₃ ∨ M.FaceEquiv c₂ c₃) := by
  refine ⟨?_, ?_, fun c₁ c₂ c₃ h₁ h₂ h₃ => M.deg2_at_most_two_faces v hlive c₁ c₂ c₃ h₁ h₂ h₃⟩
  · intro h0 h hv
    have hpos : 0 < M.deg v := by
      unfold deg finCount
      rw [List.countP_pos_iff]
      exact ⟨h, mem_finRange' h, by simp [hv]⟩
    omega
  · intro h1 c₁ c₂ hv₁ hv₂
    exact M.deg1_at_most_one_face v h1 hv₁ hv₂

end SurfaceRibbonGraph

/-! ## Section 6: Multiply-Connected Planar "Sea" Faces (Theorem 4.2 & Proposition 4.1) -/

/-- A boundary component (island) of a multiply-connected planar face, represented as a cyclic
list of spot IDs. -/
abbrev Island := List Nat

/-- A multiply-connected planar face, represented as a list of its boundary islands. -/
abbrev SeaFace := List Island

/-- A multiply-connected planar Sprouts position: a list of planar faces (each a list of
islands), per-spot remaining lives, and the next fresh spot ID. -/
structure SeaPos where
  faces : List SeaFace
  lives : Nat → Nat
  nextSpot : Nat

/-- Merge two distinct islands `B₁` (at spot index `i`) and `B₂` (at spot index `j`) along a
bridge carrying fresh spot `w` (which appears twice on the merged boundary). -/
def mergeIslands (B₁ B₂ : Island) (i j w : Nat) : Island :=
  w :: (B₁.drop i ++ B₁.take (i + 1)) ++ (w :: (B₂.drop j ++ B₂.take (j + 1)))

/-- Partition a list of islands `others` into `(S₁, S₂)` according to a boolean predicate
`mask : Nat → Bool` on indices. -/
def partitionIslands (others : List Island) (mask : Nat → Bool) : List Island × List Island :=
  let indexed := others.zipIdx
  ( (indexed.filter (fun p => mask p.2)).map Prod.fst,
    (indexed.filter (fun p => !mask p.2)).map Prod.fst )

/-- Remove two distinct indices `a` and `b` from a list of islands. -/
def eraseTwoIslands (F : SeaFace) (a b : Nat) : SeaFace :=
  if a < b then (F.eraseIdx b).eraseIdx a
  else (F.eraseIdx a).eraseIdx b

/-- Exact multiply-connected planar Sea-face transition relation (`SeaStep`):
1. **Merge (`SeaStep.merge`):** connect two live spots on two **distinct** islands `B_a, B_b`
   (`a ≠ b`) of a face `F`, merging `B_a` and `B_b` into a single island and leaving all other
   islands intact in `F`.
2. **Split (`SeaStep.split`):** connect two live spots on the **same** island `B_a` of a face
   `F` (at positions `i ≤ j`), splitting `B_a` into `splitFace1` and `splitFace2` and
   partitioning the remaining islands `F.eraseIdx a` arbitrarily into `(S₁, S₂)` via `mask`. -/
inductive SeaStep : SeaPos → SeaPos → Prop where
  | merge (s : SeaPos) (fi : Nat) (hfi : fi < s.faces.length)
      (a b : Nat) (ha : a < (s.faces[fi]'hfi).length) (hb : b < (s.faces[fi]'hfi).length)
      (hab : a ≠ b)
      (i : Nat) (hi : i < ((s.faces[fi]'hfi)[a]'ha).length)
      (j : Nat) (hj : j < ((s.faces[fi]'hfi)[b]'hb).length) :
      CanConnect s.lives (((s.faces[fi]'hfi)[a]'ha)[i]'hi) (((s.faces[fi]'hfi)[b]'hb)[j]'hj) →
      SeaStep s
        { faces := (mergeIslands ((s.faces[fi]'hfi)[a]'ha) ((s.faces[fi]'hfi)[b]'hb) i j s.nextSpot ::
                    eraseTwoIslands (s.faces[fi]'hfi) a b) ::
                   s.faces.eraseIdx fi
          lives := decLives s.lives (((s.faces[fi]'hfi)[a]'ha)[i]'hi)
                     (((s.faces[fi]'hfi)[b]'hb)[j]'hj) s.nextSpot
          nextSpot := s.nextSpot + 1 }
  | split (s : SeaPos) (fi : Nat) (hfi : fi < s.faces.length)
      (a : Nat) (ha : a < (s.faces[fi]'hfi).length)
      (i j : Nat) (hi : i < ((s.faces[fi]'hfi)[a]'ha).length)
      (hj : j < ((s.faces[fi]'hfi)[a]'ha).length) (hij : i ≤ j)
      (mask : Nat → Bool) :
      CanConnect s.lives (((s.faces[fi]'hfi)[a]'ha)[i]'hi) (((s.faces[fi]'hfi)[a]'ha)[j]'hj) →
      SeaStep s
        { faces := (splitFace1 ((s.faces[fi]'hfi)[a]'ha) i j s.nextSpot ::
                    (partitionIslands ((s.faces[fi]'hfi).eraseIdx a) mask).1) ::
                   (splitFace2 ((s.faces[fi]'hfi)[a]'ha) i j s.nextSpot ::
                    (partitionIslands ((s.faces[fi]'hfi).eraseIdx a) mask).2) ::
                   s.faces.eraseIdx fi
          lives := decLives s.lives (((s.faces[fi]'hfi)[a]'ha)[i]'hi)
                     (((s.faces[fi]'hfi)[a]'ha)[j]'hj) s.nextSpot
          nextSpot := s.nextSpot + 1 }

private theorem filter_const_true {α : Type} (L : List α) :
    L.filter (fun _ => true) = L := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp [ih]

private theorem partitionIslands_all_true (others : List Island) :
    partitionIslands others (fun _ => true) = (others, []) := by
  unfold partitionIslands
  have h1 : (others.zipIdx.filter (fun _ => true)).map Prod.fst = others := by
    rw [filter_const_true]
    have hzip : ∀ (L : List Island) (k : Nat), (L.zipIdx k).map Prod.fst = L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons hd tl ih => intro k; simp [List.zipIdx_cons, ih]
    exact hzip others 0
  have h2 : (others.zipIdx.filter (fun _ => false)).map Prod.fst = [] := by
    simp
  exact Prod.ext h1 h2

private theorem eraseTwoIslands_mem_of_ne {F : SeaFace} {a b c : Nat}
    (ha : a < F.length) (hb : b < F.length) (hab : a ≠ b) (hc : c < F.length)
    (hca : c ≠ a) (hcb : c ≠ b) :
    F[c]'hc ∈ eraseTwoIslands F a b := by
  have helper : ∀ (L : List Island) (p q : Nat) (hp : p < L.length) (hq : q < L.length),
      p ≠ q → L[p]'hp ∈ L.eraseIdx q := by
    intro L p q hp hq hpq
    by_cases hlt : p < q
    · have hlt' : p < (L.eraseIdx q).length := by rw [List.length_eraseIdx_of_lt hq]; omega
      rw [← List.getElem_eraseIdx_of_lt hlt' hlt]
      exact List.getElem_mem hlt'
    · have hlt' : p - 1 < (L.eraseIdx q).length := by rw [List.length_eraseIdx_of_lt hq]; omega
      have heq : (L.eraseIdx q)[p - 1]'hlt' = L[p]'hp := by
        rw [List.getElem_eraseIdx_of_ge hlt' (by omega)]
        congr 1; omega
      rw [← heq]
      exact List.getElem_mem hlt'
  unfold eraseTwoIslands
  split
  · rename_i hab_lt
    have ha' : a < (F.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hb]; omega
    by_cases hcb_lt : c < b
    · have hc' : c < (F.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hb]; omega
      have heq : (F.eraseIdx b)[c]'hc' = F[c]'hc := List.getElem_eraseIdx_of_lt hc' hcb_lt
      rw [← heq]
      exact helper (F.eraseIdx b) c a hc' ha' hca
    · have hc' : c - 1 < (F.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hb]; omega
      have heq : (F.eraseIdx b)[c - 1]'hc' = F[c]'hc := by
        rw [List.getElem_eraseIdx_of_ge hc' (by omega)]; congr 1; omega
      rw [← heq]
      exact helper (F.eraseIdx b) (c - 1) a hc' ha' (by omega)
  · rename_i hab_nlt
    have hba_lt : b < a := by omega
    have hb' : b < (F.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt ha]; omega
    by_cases hca_lt : c < a
    · have hc' : c < (F.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt ha]; omega
      have heq : (F.eraseIdx a)[c]'hc' = F[c]'hc := List.getElem_eraseIdx_of_lt hc' hca_lt
      rw [← heq]
      exact helper (F.eraseIdx a) c b hc' hb' hcb
    · have hc' : c - 1 < (F.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt ha]; omega
      have heq : (F.eraseIdx a)[c - 1]'hc' = F[c]'hc := by
        rw [List.getElem_eraseIdx_of_ge hc' (by omega)]; congr 1; omega
      rw [← heq]
      exact helper (F.eraseIdx a) (c - 1) b hc' hb' (by omega)

/-- **Theorem 4.2 (Sea-Face Trivial-Partition Escape):**
Let `s` be any multiply-connected planar Sprouts position with face `F = s.faces[fi]`:
1. **(Merge Escape):** Connecting two live spots `u ∈ F[a]` and `v ∈ F[b]` on distinct islands
   (`a ≠ b`) is a legal `SeaStep` leaving every other island `F[c]` (`c ≠ a, b`) completely
   untouched in the same face.
2. **(Split Trivial-Partition Escape):** Connecting two live spots `u = F[a][i]` and
   `v = F[a][j]` (`i ≤ j`) on the same island `F[a]` always admits the **trivial partition**
   `(S₁ = F.eraseIdx a, S₂ = [])`, producing a legal `SeaStep` where `F₁` contains every other
   island `F[c]` (`c ≠ a`) untouched and `F₂ = [splitFace2 (F[a]) i j w]` contains zero other
   islands.
3. **(Adjacent Fuse Dead Sub-Face):** Moreover, if `u` and `v` are adjacent (`j = i + 1`)
   distinct degree-2 live spots (`lives u = 1`, `lives v = 1`, `u ≠ v`) and `w = s.nextSpot`
   is fresh (`w ≠ u, w ≠ v`), then the split arc `splitFace1 (F[a]) i (i + 1) w = [w, u, v]`
   is completely **inert** (has only 1 live spot `w` with `lives' w = 1`, admitting 0 moves). -/
theorem sea_trivial_partition_escape (s : SeaPos) (fi : Nat) (hfi : fi < s.faces.length) :
    let F := s.faces[fi]'hfi
    (∀ (a b : Nat) (ha : a < F.length) (hb : b < F.length), a ≠ b →
       ∀ (i : Nat) (hi : i < (F[a]'ha).length) (j : Nat) (hj : j < (F[b]'hb).length),
       CanConnect s.lives ((F[a]'ha)[i]'hi) ((F[b]'hb)[j]'hj) →
       ∃ s', SeaStep s s' ∧
         ∃ F' ∈ s'.faces, ∀ (c : Nat) (hc : c < F.length), c ≠ a → c ≠ b → F[c]'hc ∈ F') ∧
    (∀ (a : Nat) (ha : a < F.length)
       (i j : Nat) (hi : i < (F[a]'ha).length) (hj : j < (F[a]'ha).length), i ≤ j →
       CanConnect s.lives ((F[a]'ha)[i]'hi) ((F[a]'ha)[j]'hj) →
       ∃ s', SeaStep s s' ∧
         s'.faces =
           (splitFace1 (F[a]'ha) i j s.nextSpot :: F.eraseIdx a) ::
           [splitFace2 (F[a]'ha) i j s.nextSpot] ::
           s.faces.eraseIdx fi) ∧
    (∀ (a : Nat) (ha : a < F.length)
       (i : Nat) (hi : i < (F[a]'ha).length) (hj : i + 1 < (F[a]'ha).length),
       let u := (F[a]'ha)[i]'hi
       let v := (F[a]'ha)[i + 1]'hj
       u ≠ v → s.lives u = 1 → s.lives v = 1 → u ≠ s.nextSpot → v ≠ s.nextSpot →
       InertFace (decLives s.lives u v s.nextSpot)
         (splitFace1 (F[a]'ha) i (i + 1) s.nextSpot)) := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb hab i hi j hj hcan
    refine ⟨_, SeaStep.merge s fi hfi a b ha hb hab i hi j hj hcan,
      mergeIslands (F[a]'ha) (F[b]'hb) i j s.nextSpot :: eraseTwoIslands F a b,
      List.mem_cons_self, ?_⟩
    intro c hc hca hcb
    exact List.mem_cons_of_mem _ (eraseTwoIslands_mem_of_ne ha hb hab hc hca hcb)
  · intro a ha i j hi hj hij hcan
    refine ⟨_, SeaStep.split s fi hfi a ha i j hi hj hij (fun _ => true) hcan, ?_⟩
    simp [F, partitionIslands_all_true]
  · intro a ha i hi hj u v huv hlu hlv huw hvw
    have hslice : ((F[a]'ha).drop i).take (i + 1 - i + 1) = [u, v] := by
      have h1 : i + 1 - i + 1 = 2 := by omega
      rw [h1]
      have hdrop : (F[a]'ha).drop i = u :: v :: (F[a]'ha).drop (i + 2) := by
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
      rw [hdrop]
      rfl
    have hsf : splitFace1 (F[a]'ha) i (i + 1) s.nextSpot = [s.nextSpot, u, v] := by
      unfold splitFace1
      rw [hslice]
    rw [hsf]
    have hlu0 : decLives s.lives u v s.nextSpot u = 0 := by
      simp [decLives, huw, huv, hlu]
    have hlv0 : decLives s.lives u v s.nextSpot v = 0 := by
      simp [decLives, hvw, Ne.symm huv, hlv]
    have hlw1 : decLives s.lives u v s.nextSpot s.nextSpot = 1 := by
      simp [decLives]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · intro x y hx hy hpx hpy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | rfl | omega

/-! ### Proposition 4.1: 1-Spot Island Sea Collapse -/

/-- An island `B` carries a single degree-2 live spot `u` under `lives` if `u ∈ B`,
`lives u = 1`, and every live spot on `B` equals `u` (allowing `u` to appear multiple times,
e.g. `(w, w)` after a bridge merge). -/
def OneLiveSpotIsland (lives : Nat → Nat) (B : Island) (u : Nat) : Prop :=
  u ∈ B ∧ lives u = 1 ∧ ∀ x ∈ B, lives x > 0 → x = u

/-- A single-face `m`-island 1-spot Sea state: `s.faces = [F]` with `F.length = m`, every spot
in `F` has ID `< s.nextSpot`, every island `F[a]` carries a single live spot `spotOf a` with
`lives = 1`, and distinct islands carry distinct live spots. -/
structure IsOneSpotSea (m : Nat) (s : SeaPos) : Prop where
  single_face : ∃ (F : SeaFace) (hlen : F.length = m), s.faces = [F] ∧
    (∀ B ∈ F, ∀ x ∈ B, x < s.nextSpot) ∧
    (∃ spotOf : Fin m → Nat,
      (∀ a : Fin m, OneLiveSpotIsland s.lives (F[a.val]'(hlen ▸ a.isLt)) (spotOf a)) ∧
      (∀ a b : Fin m, spotOf a = spotOf b → a = b))

private theorem mem_mergeIslands {B₁ B₂ : Island} {i j w x : Nat}
    (hx : x ∈ mergeIslands B₁ B₂ i j w) : x = w ∨ x ∈ B₁ ∨ x ∈ B₂ := by
  simp only [mergeIslands, List.mem_cons, List.mem_append] at hx
  rcases hx with (rfl | h1 | h2) | (rfl | h3 | h4)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (List.mem_of_mem_drop h1))
  · exact Or.inr (Or.inl (List.mem_of_mem_take h2))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (List.mem_of_mem_drop h3))
  · exact Or.inr (Or.inr (List.mem_of_mem_take h4))

private theorem eraseTwoIslands_length {F : SeaFace} {a b : Nat}
    (ha : a < F.length) (hb : b < F.length) (hab : a ≠ b) :
    (eraseTwoIslands F a b).length = F.length - 2 := by
  unfold eraseTwoIslands
  split
  · rename_i hlt
    have ha' : a < (F.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hb]; omega
    rw [List.length_eraseIdx_of_lt ha', List.length_eraseIdx_of_lt hb]
    omega
  · rename_i hnlt
    have hba : b < a := by omega
    have hb' : b < (F.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt ha]; omega
    rw [List.length_eraseIdx_of_lt hb', List.length_eraseIdx_of_lt ha]
    omega

private def uneraseIdx (q k : Nat) : Nat :=
  if k < q then k else k + 1

private theorem uneraseIdx_ne (q k : Nat) : uneraseIdx q k ≠ q := by
  unfold uneraseIdx; split <;> omega

private theorem uneraseIdx_inj (q : Nat) {k₁ k₂ : Nat} (h : uneraseIdx q k₁ = uneraseIdx q k₂) :
    k₁ = k₂ := by
  unfold uneraseIdx at h
  split at h <;> split at h <;> omega

private theorem getElem_eraseIdx_unerase {L : List Island} {q k : Nat}
    (hq : q < L.length) (hk : k < (L.eraseIdx q).length) :
    (L.eraseIdx q)[k]'hk = L[uneraseIdx q k]'(by
      rw [List.length_eraseIdx_of_lt hq] at hk; unfold uneraseIdx; split <;> omega) := by
  unfold uneraseIdx
  split
  · rename_i hlt; exact List.getElem_eraseIdx_of_lt hk hlt
  · rename_i hnlt; exact List.getElem_eraseIdx_of_ge hk (by omega)

private def uneraseTwo (a b k : Nat) : Nat :=
  if a < b then uneraseIdx b (uneraseIdx a k)
  else uneraseIdx a (uneraseIdx b k)

private theorem uneraseTwo_spec {F : SeaFace} {a b k : Nat}
    (ha : a < F.length) (hb : b < F.length) (hab : a ≠ b)
    (hk : k < (eraseTwoIslands F a b).length) :
    let c := uneraseTwo a b k
    ∃ hc : c < F.length, c ≠ a ∧ c ≠ b ∧ (eraseTwoIslands F a b)[k]'hk = F[c]'hc := by
  by_cases hlt : a < b
  · have hEr : eraseTwoIslands F a b = (F.eraseIdx b).eraseIdx a := by
      simp [eraseTwoIslands, hlt]
    have hUn : uneraseTwo a b k = uneraseIdx b (uneraseIdx a k) := by
      simp [uneraseTwo, hlt]
    have hk' : k < ((F.eraseIdx b).eraseIdx a).length := hEr ▸ hk
    have ha' : a < (F.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hb]; omega
    have h1 := getElem_eraseIdx_unerase ha' hk'
    have hr1 : uneraseIdx a k < (F.eraseIdx b).length := by
      rw [List.length_eraseIdx_of_lt ha'] at hk'; unfold uneraseIdx; split <;> omega
    have h2 := getElem_eraseIdx_unerase hb hr1
    have hc : uneraseTwo a b k < F.length := by
      rw [List.length_eraseIdx_of_lt hb] at hr1
      rw [hUn]
      have hle : uneraseIdx b (uneraseIdx a k) ≤ uneraseIdx a k + 1 := by
        have : ∀ q x, uneraseIdx q x ≤ x + 1 := fun q x => by unfold uneraseIdx; split <;> omega
        exact this b (uneraseIdx a k)
      omega
    refine ⟨hc, ?_, ?_, ?_⟩
    · rw [hUn]; unfold uneraseIdx
      by_cases h1 : k < a
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k < b <;> simp only [h2, ↓reduceIte] <;> omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k + 1 < b <;> simp only [h2, ↓reduceIte] <;> omega
    · rw [hUn]; exact uneraseIdx_ne b _
    · have hget : (eraseTwoIslands F a b)[k]'hk = ((F.eraseIdx b).eraseIdx a)[k]'hk' := by
        simp only [eraseTwoIslands, hlt, ↓reduceIte]
      rw [hget, h1, h2]
      congr 1
      exact hUn.symm
  · have hba : b < a := by omega
    have hEr : eraseTwoIslands F a b = (F.eraseIdx a).eraseIdx b := by
      simp [eraseTwoIslands, hlt]
    have hUn : uneraseTwo a b k = uneraseIdx a (uneraseIdx b k) := by
      simp [uneraseTwo, hlt]
    have hk' : k < ((F.eraseIdx a).eraseIdx b).length := hEr ▸ hk
    have hb' : b < (F.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt ha]; omega
    have h1 := getElem_eraseIdx_unerase hb' hk'
    have hr1 : uneraseIdx b k < (F.eraseIdx a).length := by
      rw [List.length_eraseIdx_of_lt hb'] at hk'; unfold uneraseIdx; split <;> omega
    have h2 := getElem_eraseIdx_unerase ha hr1
    have hc : uneraseTwo a b k < F.length := by
      rw [List.length_eraseIdx_of_lt ha] at hr1
      rw [hUn]
      have hle : uneraseIdx a (uneraseIdx b k) ≤ uneraseIdx b k + 1 := by
        have : ∀ q x, uneraseIdx q x ≤ x + 1 := fun q x => by unfold uneraseIdx; split <;> omega
        exact this a (uneraseIdx b k)
      omega
    refine ⟨hc, ?_, ?_, ?_⟩
    · rw [hUn]; exact uneraseIdx_ne a _
    · rw [hUn]; unfold uneraseIdx
      by_cases h1 : k < b
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k < a <;> simp only [h2, ↓reduceIte] <;> omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k + 1 < a <;> simp only [h2, ↓reduceIte] <;> omega
    · have hget : (eraseTwoIslands F a b)[k]'hk = ((F.eraseIdx a).eraseIdx b)[k]'hk' := by
        simp only [eraseTwoIslands, hlt, ↓reduceIte]
      rw [hget, h1, h2]
      congr 1
      exact hUn.symm

private theorem uneraseTwo_inj (a b : Nat) {k₁ k₂ : Nat} (h : uneraseTwo a b k₁ = uneraseTwo a b k₂) :
    k₁ = k₂ := by
  unfold uneraseTwo at h
  split at h
  · exact uneraseIdx_inj a (uneraseIdx_inj b h)
  · exact uneraseIdx_inj b (uneraseIdx_inj a h)

/-- Every legal move from an `m`-island 1-spot Sea state (`m ≥ 2`) leads to an `(m - 1)`-island
1-spot Sea state; when `m = 1`, no legal move exists. -/
theorem oneSpotSea_step_reduces {m : Nat} {s s' : SeaPos}
    (hm : m ≥ 1) (hs : IsOneSpotSea m s) (hstep : SeaStep s s') :
    m ≥ 2 ∧ IsOneSpotSea (m - 1) s' := by
  obtain ⟨F, hlen, hfaces, hbound, spotOf, hspot, hinj⟩ := hs.single_face
  cases hstep with
  | split fi hfi a ha i j hi hj _ mask hcan =>
    exfalso
    have hfi0 : fi = 0 := by rw [hfaces] at hfi; simp at hfi; omega
    subst hfi0
    have hF_eq : s.faces[0]'hfi = F := by simp [hfaces]
    have haF : a < m := by rw [hF_eq, hlen] at ha; exact ha
    have hBa : (s.faces[0]'hfi)[a]'ha = F[a]'(hlen ▸ haF) := by simp [hfaces]
    have h1s := hspot ⟨a, haF⟩
    let u := ((s.faces[0]'hfi)[a]'ha)[i]'hi
    let v := ((s.faces[0]'hfi)[a]'ha)[j]'hj
    change CanConnect s.lives u v at hcan
    have hu_mem : u ∈ F[a]'(hlen ▸ haF) := hBa ▸ List.getElem_mem hi
    have hv_mem : v ∈ F[a]'(hlen ▸ haF) := hBa ▸ List.getElem_mem hj
    rcases hcan with ⟨hne, hlu, hlv⟩ | ⟨_, hlu2⟩
    · have hu_eq := h1s.2.2 u hu_mem (by omega)
      have hv_eq := h1s.2.2 v hv_mem (by omega)
      exact hne (hu_eq.trans hv_eq.symm)
    · have hu_eq := h1s.2.2 u hu_mem (by omega)
      have := h1s.2.1
      rw [hu_eq] at hlu2; omega
  | merge fi hfi a b ha hb hab i hi j hj hcan =>
    have hfi0 : fi = 0 := by rw [hfaces] at hfi; simp at hfi; omega
    subst hfi0
    have haF : a < F.length := by simpa [hfaces] using ha
    have hbF : b < F.length := by simpa [hfaces] using hb
    have hm2 : m ≥ 2 := by omega
    refine ⟨hm2, ?_⟩
    have ha_m : a < m := by omega
    have hb_m : b < m := by omega
    have hBa : (s.faces[0]'hfi)[a]'ha = F[a]'haF := by simp [hfaces]
    have hBb : (s.faces[0]'hfi)[b]'hb = F[b]'hbF := by simp [hfaces]
    let u := ((s.faces[0]'hfi)[a]'ha)[i]'hi
    let v := ((s.faces[0]'hfi)[b]'hb)[j]'hj
    change CanConnect s.lives u v at hcan
    have hu_mem : u ∈ F[a]'haF := hBa ▸ List.getElem_mem hi
    have hv_mem : v ∈ F[b]'hbF := hBb ▸ List.getElem_mem hj
    have h1a := hspot ⟨a, ha_m⟩
    have h1b := hspot ⟨b, hb_m⟩
    have hlu_pos : s.lives u > 0 := by rcases hcan with ⟨_, h1, _⟩ | ⟨_, h1⟩ <;> omega
    have hlv_pos : s.lives v > 0 := by
      rcases hcan with ⟨_, _, h2⟩ | ⟨heq, h1⟩
      · omega
      · rw [← heq]; omega
    have hu_eq : u = spotOf ⟨a, ha_m⟩ := h1a.2.2 u hu_mem hlu_pos
    have hv_eq : v = spotOf ⟨b, hb_m⟩ := h1b.2.2 v hv_mem hlv_pos
    have huv_ne : u ≠ v := by
      intro heq
      have := hinj ⟨a, ha_m⟩ ⟨b, hb_m⟩ (hu_eq.symm.trans (heq.trans hv_eq))
      exact hab (congrArg Fin.val this)
    let F' := mergeIslands (F[a]'haF) (F[b]'hbF) i j s.nextSpot :: eraseTwoIslands F a b
    have hF'_len : F'.length = m - 1 := by
      simp only [F', List.length_cons, eraseTwoIslands_length haF hbF hab, hlen]
      omega
    have hu_lt : u < s.nextSpot := hbound (F[a]'haF) (List.getElem_mem haF) u hu_mem
    have hv_lt : v < s.nextSpot := hbound (F[b]'hbF) (List.getElem_mem hbF) v hv_mem
    have huw : u ≠ s.nextSpot := Nat.ne_of_lt hu_lt
    have hvw : v ≠ s.nextSpot := Nat.ne_of_lt hv_lt
    have hlu0 : decLives s.lives u v s.nextSpot u = 0 := by
      unfold decLives; simp [huw, huv_ne]; rw [hu_eq, h1a.2.1]
    have hlv0 : decLives s.lives u v s.nextSpot v = 0 := by
      unfold decLives; simp [hvw, Ne.symm huv_ne]; rw [hv_eq, h1b.2.1]
    change IsOneSpotSea (m - 1)
      { faces := (mergeIslands ((s.faces[0]'hfi)[a]'ha) ((s.faces[0]'hfi)[b]'hb) i j s.nextSpot ::
                  eraseTwoIslands (s.faces[0]'hfi) a b) :: s.faces.eraseIdx 0
        lives := decLives s.lives u v s.nextSpot
        nextSpot := s.nextSpot + 1 }
    constructor
    refine ⟨F', hF'_len, ?_, ?_, ?_⟩
    · simp [F', hfaces]
    · intro B hB x hx
      simp only [F', List.mem_cons] at hB
      rcases hB with rfl | hBerase
      · rcases mem_mergeIslands hx with rfl | hx1 | hx2
        · dsimp; omega
        · exact Nat.lt_succ_of_lt (hbound _ (List.getElem_mem haF) x hx1)
        · exact Nat.lt_succ_of_lt (hbound _ (List.getElem_mem hbF) x hx2)
      · obtain ⟨k, hk, hBk⟩ := List.mem_iff_getElem.mp hBerase
        obtain ⟨hc, _, _, heq⟩ := uneraseTwo_spec haF hbF hab hk
        rw [← hBk, heq] at hx
        exact Nat.lt_succ_of_lt (hbound _ (List.getElem_mem hc) x hx)
    · let spotOf' : Fin (m - 1) → Nat := fun idx =>
        if h0 : idx.val = 0 then s.nextSpot
        else spotOf ⟨uneraseTwo a b (idx.val - 1), by
          have hk : idx.val - 1 < (eraseTwoIslands F a b).length := by
            rw [eraseTwoIslands_length haF hbF hab, hlen]; omega
          have ⟨hc, _, _, _⟩ := uneraseTwo_spec haF hbF hab hk
          omega⟩
      refine ⟨spotOf', ?_, ?_⟩
      · intro idx
        by_cases h0 : idx.val = 0
        · simp only [spotOf', h0, ↓reduceDIte]
          simp only [F', List.getElem_cons_zero]
          refine ⟨List.mem_cons_self, by simp [decLives], ?_⟩
          intro x hx hp
          rcases mem_mergeIslands hx with rfl | hx1 | hx2
          · rfl
          · exfalso
            have hxw : x ≠ s.nextSpot := Nat.ne_of_lt (hbound _ (List.getElem_mem haF) x hx1)
            by_cases hxu : x = u
            · subst hxu; omega
            · by_cases hxv : x = v
              · subst hxv; omega
              · rw [decLives_other hxw hxu hxv] at hp
                exact hxu ((h1a.2.2 x hx1 hp).trans hu_eq.symm)
          · exfalso
            have hxw : x ≠ s.nextSpot := Nat.ne_of_lt (hbound _ (List.getElem_mem hbF) x hx2)
            by_cases hxu : x = u
            · subst hxu; omega
            · by_cases hxv : x = v
              · subst hxv; omega
              · rw [decLives_other hxw hxu hxv] at hp
                exact hxv ((h1b.2.2 x hx2 hp).trans hv_eq.symm)
        · simp only [spotOf', h0, ↓reduceDIte]
          have hk : idx.val - 1 < (eraseTwoIslands F a b).length := by
            rw [eraseTwoIslands_length haF hbF hab, hlen]; omega
          obtain ⟨hc, hca, hcb, heq⟩ := uneraseTwo_spec haF hbF hab hk
          have hF'k : F'[idx.val]'(by rw [hF'_len]; exact idx.isLt) =
              F[uneraseTwo a b (idx.val - 1)]'hc := by
            have hidx_succ : idx.val = (idx.val - 1) + 1 := by omega
            simp only [F']
            conv => lhs; arg 2; rw [hidx_succ]
            rw [List.getElem_cons_succ]
            exact heq
          rw [hF'k]
          have h1c := hspot ⟨uneraseTwo a b (idx.val - 1), by omega⟩
          have hsc_ne_u : spotOf ⟨uneraseTwo a b (idx.val - 1), by omega⟩ ≠ u := by
            rw [hu_eq]; intro h; exact hca (congrArg Fin.val (hinj _ _ h))
          have hsc_ne_v : spotOf ⟨uneraseTwo a b (idx.val - 1), by omega⟩ ≠ v := by
            rw [hv_eq]; intro h; exact hcb (congrArg Fin.val (hinj _ _ h))
          have hsc_lt : spotOf ⟨uneraseTwo a b (idx.val - 1), by omega⟩ < s.nextSpot :=
            hbound _ (List.getElem_mem hc) _ h1c.1
          have hsc_ne_w : spotOf ⟨uneraseTwo a b (idx.val - 1), by omega⟩ ≠ s.nextSpot :=
            Nat.ne_of_lt hsc_lt
          refine ⟨h1c.1, ?_, ?_⟩
          · rw [decLives_other hsc_ne_w hsc_ne_u hsc_ne_v]; exact h1c.2.1
          · intro x hx hp
            have hxw : x ≠ s.nextSpot := Nat.ne_of_lt (hbound _ (List.getElem_mem hc) x hx)
            by_cases hxu : x = u
            · subst hxu; omega
            · by_cases hxv : x = v
              · subst hxv; omega
              · rw [decLives_other hxw hxu hxv] at hp
                exact h1c.2.2 x hx hp
      · intro idx₁ idx₂ heq_sp
        by_cases h1 : idx₁.val = 0 <;> by_cases h2 : idx₂.val = 0
        · exact Fin.ext (by omega)
        · exfalso
          simp only [spotOf', h1, h2, ↓reduceDIte] at heq_sp
          have hk2 : idx₂.val - 1 < (eraseTwoIslands F a b).length := by
            rw [eraseTwoIslands_length haF hbF hab, hlen]; omega
          obtain ⟨hc2, _, _, _⟩ := uneraseTwo_spec haF hbF hab hk2
          have hlt2 := hbound _ (List.getElem_mem hc2) _ (hspot ⟨uneraseTwo a b (idx₂.val - 1), by omega⟩).1
          omega
        · exfalso
          simp only [spotOf', h1, h2, ↓reduceDIte] at heq_sp
          have hk1 : idx₁.val - 1 < (eraseTwoIslands F a b).length := by
            rw [eraseTwoIslands_length haF hbF hab, hlen]; omega
          obtain ⟨hc1, _, _, _⟩ := uneraseTwo_spec haF hbF hab hk1
          have hlt1 := hbound _ (List.getElem_mem hc1) _ (hspot ⟨uneraseTwo a b (idx₁.val - 1), by omega⟩).1
          omega
        · simp only [spotOf', h1, h2, ↓reduceDIte] at heq_sp
          have hfin := hinj _ _ heq_sp
          have hun := congrArg Fin.val hfin
          have hk_eq := uneraseTwo_inj a b hun
          exact Fin.ext (by omega)

/-- Every `m`-island 1-spot Sea state with `m ≥ 2` admits at least one legal merge move. -/
theorem oneSpotSea_has_move {m : Nat} {s : SeaPos} (hm : m ≥ 2) (hs : IsOneSpotSea m s) :
    ∃ s' : SeaPos, SeaStep s s' := by
  obtain ⟨F, hlen, hfaces, _, spotOf, hspot, hinj⟩ := hs.single_face
  have hfi : 0 < s.faces.length := by rw [hfaces]; simp
  have hF0 : s.faces[0]'hfi = F := by simp [hfaces]
  have ha : 0 < (s.faces[0]'hfi).length := by rw [hF0, hlen]; omega
  have hb : 1 < (s.faces[0]'hfi).length := by rw [hF0, hlen]; omega
  have h10 := hspot ⟨0, by omega⟩
  have h11 := hspot ⟨1, by omega⟩
  obtain ⟨i, hi, hFi⟩ := List.mem_iff_getElem.mp h10.1
  obtain ⟨j, hj, hFj⟩ := List.mem_iff_getElem.mp h11.1
  have hi' : i < ((s.faces[0]'hfi)[0]'ha).length := by simpa [hF0] using hi
  have hj' : j < ((s.faces[0]'hfi)[1]'hb).length := by simpa [hF0] using hj
  have hne : spotOf ⟨0, by omega⟩ ≠ spotOf ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val (hinj _ _ h); simp at this
  have hcan : CanConnect s.lives (((s.faces[0]'hfi)[0]'ha)[i]'hi')
      (((s.faces[0]'hfi)[1]'hb)[j]'hj') := by
    left
    have heqi : ((s.faces[0]'hfi)[0]'ha)[i]'hi' = spotOf ⟨0, by omega⟩ := by
      simpa [hF0] using hFi
    have heqj : ((s.faces[0]'hfi)[1]'hb)[j]'hj' = spotOf ⟨1, by omega⟩ := by
      simpa [hF0] using hFj
    rw [heqi, heqj]
    have h0 := h10.2.1
    have h1 := h11.2.1
    exact ⟨hne, by omega, by omega⟩
  exact ⟨_, SeaStep.merge s 0 hfi 0 1 ha hb (by omega) i hi' j hj' hcan⟩

/-- **Proposition 4.1 (1-Spot Island Sea Collapse):**
A planar multiply-connected sea face of `m ≥ 1` 1-spot islands has exact Sprague–Grundy nimber
`((m - 1) % 2)` (equivalently: Normal-play N-position iff `m` is even, P-position iff `m` is odd). -/
theorem one_spot_island_sea_collapse :
    ∀ m : Nat, m ≥ 1 → ∀ s : SeaPos, IsOneSpotSea m s →
      HasNimber SeaStep s ((m - 1) % 2) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ s hs
    cases k with
    | zero =>
      exact HasNimber.mk
        (fun _ _ => 0)
        (fun s' hstep => False.elim (by
          have ⟨hge2, _⟩ := oneSpotSea_step_reduces (by omega) hs hstep; omega))
        (fun s' hstep => False.elim (by
          have ⟨hge2, _⟩ := oneSpotSea_step_reduces (by omega) hs hstep; omega))
        (fun _ hk => False.elim (by omega))
        (fun _ hk => False.elim (by omega))
        (fun _ hk => False.elim (by omega))
    | succ k' =>
      have hex := oneSpotSea_has_move (m := k' + 2) (by omega) hs
      exact HasNimber.mk
        (fun _ _ => k' % 2)
        (fun s' hstep => ih (by omega) s' (oneSpotSea_step_reduces (by omega) hs hstep).2)
        (fun _ _ => by change k' % 2 ≠ (k' + 1) % 2; omega)
        (fun _ _ => Classical.choose hex)
        (fun _ _ => Classical.choose_spec hex)
        (fun r hr => by
          have hr' : r < (k' + 1) % 2 := hr
          have hr0 : r = 0 := by omega
          have hpar : k' % 2 = 0 := by omega
          subst hr0
          simpa [hpar] using ih (by omega) (Classical.choose hex)
            (oneSpotSea_step_reduces (by omega) hs (Classical.choose_spec hex)).2)

end Sprouts.SurfacePSPACE
