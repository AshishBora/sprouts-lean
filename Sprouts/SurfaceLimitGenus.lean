/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Surface Sprouts: Isolated 4-Life Invariance & Explicit Limit Genus Bounds (Theorems 2, 3, and 4)

Formalizes Lemoine & Viennot's (`arXiv:0812.0081`) exact surface transition system on compact
surfaces (`T^g` orientable of genus `g ≥ 0`, `P^c` non-orientable of crosscap genus `c ≥ 1`)
and proves:

- **Theorem 2 (`isolated_four_universal_invariance`):** Every isolated region with `L ≤ 4` lives
  has the exact same canonical game tree (`GameEquiv`) across all compact surfaces `T^g` and `P^c`.
- **Theorem 3 (`orientable_limit_genus_general`, `orientable_limit_genus_isolated`,
  `start_orientable_limit_genus`):** Explicit orientable limit genus bounds resolving LV08 §7:
  - General multi-region: `g(R) ≤ max 0 (L - 3)` (`T^g ≡ T^{g+1}` for all `g ≥ L - 3`).
  - Isolated single-region: `g(R) ≤ max 0 (L - 4)` (`T^g ≡ T^{g+1}` for all `g ≥ L - 4`).
  - Starting position `Start_p`: `g(Start_p) ≤ 3p - 4` for `p ≥ 2` (and `g(Start_1) = 0`).
- **Theorem 4 (`nonorientable_limit_genus_general`, `nonorientable_limit_genus_isolated`,
  `start_nonorientable_limit_genus`):** Explicit non-orientable limit genus bounds (`P^c ≡ P^{c+2}`):
  - General multi-region: `c(R) = 1` for `L ≤ 4`, `c(R) ≤ 2L - 6` for `L ≥ 5` (hence `c(R) ≤ 2L - 4`
    for all `L ≥ 4`).
  - Isolated single-region: `c(R) ≤ 2L - 7` for `L ≥ 4`.
  - Starting position `Start_p`: `c(Start_p) ≤ 6p - 7` for `p ≥ 2` (and `c(Start_1) = 1`).
-/

namespace Sprouts.SurfaceLimitGenus

/-- Compact boundaryless connected surface: orientable `T^g` (`g ≥ 0`, `T^0 = S²`) or
non-orientable `P^c` (`c ≥ 1`, `P^1 = ℝP²`, `P^2 = K`). -/
inductive Surface where
  | orient (g : Nat)
  | nonOrient (c : Nat)
  deriving DecidableEq, Repr

/-- Validity predicate: `T^g` is valid for all `g : Nat`, `P^c` is valid for `c ≥ 1`. -/
def Surface.valid : Surface → Prop
  | .orient _ => True
  | .nonOrient c => c ≥ 1

/-- Whether a surface is non-orientable. -/
def Surface.isNonOrient : Surface → Bool
  | .orient _ => false
  | .nonOrient _ => true

/-- A region carries a compact surface and a boundary-topology descriptor `τ`. -/
structure Region (Topo : Type) where
  surf : Surface
  topo : Topo
  deriving DecidableEq, Repr

/-- A Surface Sprouts position is a finite list of regions. -/
abbrev Position (Topo : Type) := List (Region Topo)

/-- Replace the surface of the `i`-th region in `P` with `s`. -/
def setSurf {Topo : Type} (P : Position Topo) (i : Nat) (s : Surface) : Position Topo :=
  match P, i with
  | [], _ => []
  | r :: rs, 0 => { r with surf := s } :: rs
  | r :: rs, i + 1 => r :: setSurf rs i s

theorem setSurf_length {Topo : Type} (P : Position Topo) (i : Nat) (s : Surface) :
    (setSurf P i s).length = P.length := by
  induction P generalizing i with
  | nil => rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setSurf, ih]

theorem setSurf_setSurf {Topo : Type} (P : Position Topo) (i : Nat) (s1 s2 : Surface) :
    setSurf (setSurf P i s1) i s2 = setSurf P i s2 := by
  induction P generalizing i with
  | nil => rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setSurf, ih]

theorem getElem_setSurf_topo {Topo : Type} (P : Position Topo) (i j : Nat)
    (hj : j < P.length) (s : Surface) :
    ((setSurf P i s)[j]'(by rw [setSurf_length]; exact hj)).topo = (P[j]).topo := by
  induction P generalizing i j with
  | nil => simp at hj
  | cons r rs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [List.length_cons] at hj
        exact ih m k (by omega)

/-- Lemoine–Viennot Surface Sprouts Transition System parameterized by the pure boundary-topology
layer `Topo` (keeping all surface transformations 100% explicit and concrete). -/
structure LVSystem where
  /-- Boundary configuration of a single region (without its surface). -/
  Topo : Type
  /-- Live count of a region's boundary configuration. -/
  regLives : Topo → Nat
  /-- Total live count of a position (counting shared 1-life vertices once), invariant under
  surface changes. -/
  posLives : Position Topo → Nat
  posLives_setSurf : ∀ P i s, posLives (setSurf P i s) = posLives P
  /-- For a single isolated region, `posLives [(s, t)] = regLives t`. -/
  posLives_singleton : ∀ s t, posLives [⟨s, t⟩] = regLives t
  /-- Every region's live count is at most the position's total lives. -/
  regLives_le_posLives : ∀ P i (h : i < P.length), regLives (P[i]).topo ≤ posLives P
  /-- External move effect on the rest of the position (when a move is played in region `i`,
  other regions may lose a shared 1-life vertex that died, without changing their surfaces). -/
  ExtUpdate : Position Topo → Position Topo → Prop
  extUpdate_len : ∀ {O O'}, ExtUpdate O O' → O'.length = O.length
  extUpdate_surf : ∀ {O O'} (h : ExtUpdate O O') (j : Nat) (hj : j < O.length),
    (O'[j]'(by rw [extUpdate_len h]; exact hj)).surf = (O[j]).surf
  extUpdate_lives_le : ∀ {O O'} (h : ExtUpdate O O') (j : Nat) (hj : j < O.length),
    regLives (O'[j]'(by rw [extUpdate_len h]; exact hj)).topo ≤ regLives (O[j]).topo
  extUpdate_nil : ∀ {O'}, ExtUpdate [] O' → O' = []
  /-- Kind I topological move (linking two distinct boundaries of `t`, optionally reversing the
  second boundary when `nonOri = true`). -/
  KindITopo : (nonOri : Bool) → Topo → Topo → Position Topo → Position Topo → Prop
  kindI_mono : ∀ {t t' O O'}, KindITopo false t t' O O' → KindITopo true t t' O O'
  kindI_lives : ∀ {nonOri t t' O O'}, KindITopo nonOri t t' O O' →
    regLives t ≥ 2 ∧ regLives t' + 1 = regLives t ∧ ExtUpdate O O'
  kindI_posLives : ∀ {nonOri s t t' O O' i P},
    P = O.take i ++ [⟨s, t⟩] ++ O.drop i →
    KindITopo nonOri t t' O O' →
    posLives (O'.take i ++ [⟨s, t'⟩] ++ O'.drop i) + 1 = posLives P
  kindI_setSurf : ∀ {nonOri t t' O O'}, KindITopo nonOri t t' O O' →
    ∀ k s, KindITopo nonOri t t' (setSurf O k s) (setSurf O' k s)
  /-- Kind II.A topological move (separating loop splitting `t` into `(t1, t2)`; `or1` / `or2`
  indicate whether orientation choices were applied when entering an orientable surface from a
  non-orientable surface). -/
  KindIIATopo : (or1 or2 : Bool) → Topo → Topo → Topo → Position Topo → Position Topo → Prop
  kindIIA_lives : ∀ {or1 or2 t t1 t2 O O'}, KindIIATopo or1 or2 t t1 t2 O O' →
    regLives t ≥ 2 ∧
    regLives t1 + 1 ≤ regLives t ∧
    regLives t2 + 1 ≤ regLives t ∧
    regLives t1 + regLives t2 ≤ regLives t + 2 ∧
    ExtUpdate O O'
  kindIIA_posLives : ∀ {or1 or2 s s1 s2 t t1 t2 O O' i P},
    P = O.take i ++ [⟨s, t⟩] ++ O.drop i →
    KindIIATopo or1 or2 t t1 t2 O O' →
    posLives (O'.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O'.drop i) + 1 = posLives P
  kindIIA_setSurf : ∀ {or1 or2 t t1 t2 O O'}, KindIIATopo or1 or2 t t1 t2 O O' →
    ∀ k s, KindIIATopo or1 or2 t t1 t2 (setSurf O k s) (setSurf O' k s)
  /-- In a separating move from an isolated 3-life region, one child has 2 lives and the other
  has `≤ 1` life (dead). -/
  kindIIA_iso_dead : ∀ {or1 or2 t t1 t2},
    KindIIATopo or1 or2 t t1 t2 [] [] →
    regLives t = 3 → (regLives t1 = 2 ∧ regLives t2 ≤ 1) ∨ (regLives t2 = 2 ∧ regLives t1 ≤ 1)
  /-- Kind II.B.1 topological move (non-separating two-sided loop; `rev2 = true` for II.B.1.(c)
  which reverses the second new boundary and chooses orientations). -/
  KindIIB1Topo : (rev2 : Bool) → Topo → Topo → Position Topo → Position Topo → Prop
  kindIIB1_lives : ∀ {rev2 t t' O O'}, KindIIB1Topo rev2 t t' O O' →
    regLives t ≥ 2 ∧ regLives t' + 1 = regLives t ∧ ExtUpdate O O'
  kindIIB1_posLives : ∀ {rev2 s s' t t' O O' i P},
    P = O.take i ++ [⟨s, t⟩] ++ O.drop i →
    KindIIB1Topo rev2 t t' O O' →
    posLives (O'.take i ++ [⟨s', t'⟩] ++ O'.drop i) + 1 = posLives P
  kindIIB1_setSurf : ∀ {rev2 t t' O O'}, KindIIB1Topo rev2 t t' O O' →
    ∀ k s, KindIIB1Topo rev2 t t' (setSurf O k s) (setSurf O' k s)
  /-- Kind II.B.2 topological move (non-separating one-sided loop; `toOri = true` for II.B.2.(b)
  which chooses orientations on other boundaries). -/
  KindIIB2Topo : (toOri : Bool) → Topo → Topo → Position Topo → Position Topo → Prop
  kindIIB2_lives : ∀ {toOri t t' O O'}, KindIIB2Topo toOri t t' O O' →
    regLives t ≥ 2 ∧ regLives t' + 1 = regLives t ∧ ExtUpdate O O'
  kindIIB2_posLives : ∀ {toOri s s' t t' O O' i P},
    P = O.take i ++ [⟨s, t⟩] ++ O.drop i →
    KindIIB2Topo toOri t t' O O' →
    posLives (O'.take i ++ [⟨s', t'⟩] ++ O'.drop i) + 1 = posLives P
  kindIIB2_setSurf : ∀ {toOri t t' O O'}, KindIIB2Topo toOri t t' O O' →
    ∀ k s, KindIIB2Topo toOri t t' (setSurf O k s) (setSurf O' k s)
  /-- Standard Sprouts starting configuration `Start_p`: `p` isolated 3-life spots (`3p` lives). -/
  startTopo : Nat → Topo
  startTopo_lives : ∀ p, regLives (startTopo p) = 3 * p

namespace LVSystem

variable (S : LVSystem)

/-- **Exact Lemoine–Viennot Surface Sprouts Transition Relation `Step P P'`**
encoding all 10 surface-transition cases (Kind I, II.A.(a), II.A.(b), II.A.(c) L/R,
II.B.1.(a), II.B.1.(b), II.B.1.(c), II.B.2.(a), II.B.2.(b)). -/
inductive Step : Position S.Topo → Position S.Topo → Prop where
  /-- Kind I: link two distinct boundaries in region `i` (surface `s` unchanged). -/
  | kindI {O O' : Position S.Topo} {i : Nat} {s : Surface} {t t' : S.Topo}
      (hi : i ≤ O.length) (hs : s.valid)
      (h : S.KindITopo s.isNonOrient t t' O O') :
      Step (O.take i ++ [⟨s, t⟩] ++ O.drop i) (O'.take i ++ [⟨s, t'⟩] ++ O'.drop i)
  /-- Kind II.A.(a): separating loop on `T^g` splitting into `T^k + T^(g - k)` (`0 ≤ k ≤ g`). -/
  | kindIIA_orient {O O' : Position S.Topo} {i g k : Nat} {t t1 t2 : S.Topo}
      (hi : i ≤ O.length) (hk : k ≤ g)
      (h : S.KindIIATopo false false t t1 t2 O O') :
      Step (O.take i ++ [⟨.orient g, t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.orient k, t1⟩, ⟨.orient (g - k), t2⟩] ++ O'.drop i)
  /-- Kind II.A.(b): separating loop on `P^c` splitting into `P^k + P^(c - k)` (`1 ≤ k < c`). -/
  | kindIIA_nonOrient {O O' : Position S.Topo} {i c k : Nat} {t t1 t2 : S.Topo}
      (hi : i ≤ O.length) (hk1 : 1 ≤ k) (hk2 : k < c)
      (h : S.KindIIATopo false false t t1 t2 O O') :
      Step (O.take i ++ [⟨.nonOrient c, t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] ++ O'.drop i)
  /-- Kind II.A.(c) left: `P^c → T^k + P^(c - 2k)` (`2k < c`), with orientation choices on `t1`. -/
  | kindIIA_mixed_L {O O' : Position S.Topo} {i c k : Nat} {t t1 t2 : S.Topo}
      (hi : i ≤ O.length) (hk : 2 * k < c)
      (h : S.KindIIATopo true false t t1 t2 O O') :
      Step (O.take i ++ [⟨.nonOrient c, t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.orient k, t1⟩, ⟨.nonOrient (c - 2 * k), t2⟩] ++ O'.drop i)
  /-- Kind II.A.(c) right: `P^c → P^(c - 2k) + T^k` (`2k < c`), with orientation choices on `t2`. -/
  | kindIIA_mixed_R {O O' : Position S.Topo} {i c k : Nat} {t t1 t2 : S.Topo}
      (hi : i ≤ O.length) (hk : 2 * k < c)
      (h : S.KindIIATopo false true t t1 t2 O O') :
      Step (O.take i ++ [⟨.nonOrient c, t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.nonOrient (c - 2 * k), t1⟩, ⟨.orient k, t2⟩] ++ O'.drop i)
  /-- Kind II.B.1.(a): non-separating two-sided loop `T^(g+1) → T^g`. -/
  | kindIIB1_orient {O O' : Position S.Topo} {i g : Nat} {t t' : S.Topo}
      (hi : i ≤ O.length)
      (h : S.KindIIB1Topo false t t' O O') :
      Step (O.take i ++ [⟨.orient (g + 1), t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.orient g, t'⟩] ++ O'.drop i)
  /-- Kind II.B.1.(b): non-separating two-sided loop `P^(c+2) → P^c` (`c ≥ 1`). -/
  | kindIIB1_nonOrient {O O' : Position S.Topo} {i c : Nat} {t t' : S.Topo}
      (hi : i ≤ O.length) (hc : c ≥ 1)
      (h : S.KindIIB1Topo false t t' O O') :
      Step (O.take i ++ [⟨.nonOrient (c + 2), t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.nonOrient c, t'⟩] ++ O'.drop i)
  /-- Kind II.B.1.(c): non-separating two-sided loop `P^(2g+2) → T^g` (even `c ≥ 2`). -/
  | kindIIB1_toOrient {O O' : Position S.Topo} {i g : Nat} {t t' : S.Topo}
      (hi : i ≤ O.length)
      (h : S.KindIIB1Topo true t t' O O') :
      Step (O.take i ++ [⟨.nonOrient (2 * g + 2), t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.orient g, t'⟩] ++ O'.drop i)
  /-- Kind II.B.2.(a): non-separating one-sided loop `P^(c+1) → P^c` (`c ≥ 1`). -/
  | kindIIB2_nonOrient {O O' : Position S.Topo} {i c : Nat} {t t' : S.Topo}
      (hi : i ≤ O.length) (hc : c ≥ 1)
      (h : S.KindIIB2Topo false t t' O O') :
      Step (O.take i ++ [⟨.nonOrient (c + 1), t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.nonOrient c, t'⟩] ++ O'.drop i)
  /-- Kind II.B.2.(b): non-separating one-sided loop `P^(2g+1) → T^g` (odd `c ≥ 1`). -/
  | kindIIB2_toOrient {O O' : Position S.Topo} {i g : Nat} {t t' : S.Topo}
      (hi : i ≤ O.length)
      (h : S.KindIIB2Topo true t t' O O') :
      Step (O.take i ++ [⟨.nonOrient (2 * g + 1), t⟩] ++ O.drop i)
           (O'.take i ++ [⟨.orient g, t'⟩] ++ O'.drop i)

/-- Every legal move strictly decreases `posLives` by 1. -/
theorem step_posLives {P P' : Position S.Topo} (h : S.Step P P') :
    S.posLives P' + 1 = S.posLives P := by
  cases h with
  | kindI _ _ hm => exact S.kindI_posLives rfl hm
  | kindIIA_orient _ _ hm => exact S.kindIIA_posLives rfl hm
  | kindIIA_nonOrient _ _ _ hm => exact S.kindIIA_posLives rfl hm
  | kindIIA_mixed_L _ _ hm => exact S.kindIIA_posLives rfl hm
  | kindIIA_mixed_R _ _ hm => exact S.kindIIA_posLives rfl hm
  | kindIIB1_orient _ hm => exact S.kindIIB1_posLives rfl hm
  | kindIIB1_nonOrient _ _ hm => exact S.kindIIB1_posLives rfl hm
  | kindIIB1_toOrient _ hm => exact S.kindIIB1_posLives rfl hm
  | kindIIB2_nonOrient _ _ hm => exact S.kindIIB2_posLives rfl hm
  | kindIIB2_toOrient _ hm => exact S.kindIIB2_posLives rfl hm

theorem step_posLives_lt {P P' : Position S.Topo} (h : S.Step P P') :
    S.posLives P' < S.posLives P := by
  have := S.step_posLives h; omega

/-- No move is possible from any position with `posLives P ≤ 1`. -/
theorem no_step_of_posLives_le_one {P P' : Position S.Topo}
    (h1 : S.posLives P ≤ 1) (hstep : S.Step P P') : False := by
  have hget : ∀ (O : Position S.Topo) (i : Nat) (r : Region S.Topo) (hi : i ≤ O.length),
      ((O.take i ++ [r] ++ O.drop i)[i]'(by
        simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]
        omega)) = r := by
    intro O i r hi
    induction O generalizing i with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    | cons x xs ih =>
      cases i with
      | zero => simp
      | succ k =>
        simp only [List.length_cons] at hi
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          List.getElem_cons_succ]
        exact ih k (by omega)
  have hge2 : ∀ (O : Position S.Topo) (i : Nat) (s : Surface) (t : S.Topo),
      i ≤ O.length → S.regLives t ≥ 2 → S.posLives (O.take i ++ [⟨s, t⟩] ++ O.drop i) ≥ 2 := by
    intro O i s t hi ht
    have hle := S.regLives_le_posLives (O.take i ++ [⟨s, t⟩] ++ O.drop i) i
      (by simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega)
    rw [hget O i ⟨s, t⟩ hi] at hle
    dsimp only at hle
    omega
  cases hstep with
  | @kindI O _ i s t _ hi _ hm => have := hge2 O i s t hi (S.kindI_lives hm).1; omega
  | @kindIIA_orient O _ i g _ t _ _ hi _ hm => have := hge2 O i (.orient g) t hi (S.kindIIA_lives hm).1; omega
  | @kindIIA_nonOrient O _ i c _ t _ _ hi _ _ hm => have := hge2 O i (.nonOrient c) t hi (S.kindIIA_lives hm).1; omega
  | @kindIIA_mixed_L O _ i c _ t _ _ hi _ hm => have := hge2 O i (.nonOrient c) t hi (S.kindIIA_lives hm).1; omega
  | @kindIIA_mixed_R O _ i c _ t _ _ hi _ hm => have := hge2 O i (.nonOrient c) t hi (S.kindIIA_lives hm).1; omega
  | @kindIIB1_orient O _ i g t _ hi hm => have := hge2 O i (.orient (g + 1)) t hi (S.kindIIB1_lives hm).1; omega
  | @kindIIB1_nonOrient O _ i c t _ hi _ hm => have := hge2 O i (.nonOrient (c + 2)) t hi (S.kindIIB1_lives hm).1; omega
  | @kindIIB1_toOrient O _ i g t _ hi hm => have := hge2 O i (.nonOrient (2 * g + 2)) t hi (S.kindIIB1_lives hm).1; omega
  | @kindIIB2_nonOrient O _ i c t _ hi _ hm => have := hge2 O i (.nonOrient (c + 1)) t hi (S.kindIIB2_lives hm).1; omega
  | @kindIIB2_toOrient O _ i g t _ hi hm => have := hge2 O i (.nonOrient (2 * g + 1)) t hi (S.kindIIB2_lives hm).1; omega

/-- A relation `R` on positions is a bisimulation if every move from one side is matched by a
move from the other side staying in `R`. -/
def IsBisim (R : Position S.Topo → Position S.Topo → Prop) : Prop :=
  ∀ P Q, R P Q →
    (∀ P', S.Step P P' → ∃ Q', S.Step Q Q' ∧ R P' Q') ∧
    (∀ Q', S.Step Q Q' → ∃ P', S.Step P P' ∧ R P' Q')

/-- **Canonical Game Tree Equivalence (Bisimilarity):**
Two positions have the exact same canonical game tree iff they are related by a bisimulation.
Since `Step` is well-founded (`posLives` strictly decreases by 1 per move), bisimilarity is the
unique fixed point characterizing identical canonical game trees. -/
def GameEquiv (P Q : Position S.Topo) : Prop :=
  ∃ R, S.IsBisim R ∧ R P Q

theorem GameEquiv_iff (P Q : Position S.Topo) :
    S.GameEquiv P Q ↔
      (∀ P', S.Step P P' → ∃ Q', S.Step Q Q' ∧ S.GameEquiv P' Q') ∧
      (∀ Q', S.Step Q Q' → ∃ P', S.Step P P' ∧ S.GameEquiv P' Q') := by
  constructor
  · rintro ⟨R, hR, hPQ⟩
    have ⟨hf, hb⟩ := hR P Q hPQ
    exact ⟨fun P' hP => let ⟨Q', hQ, h'⟩ := hf P' hP; ⟨Q', hQ, R, hR, h'⟩,
           fun Q' hQ => let ⟨P', hP, h'⟩ := hb Q' hQ; ⟨P', hP, R, hR, h'⟩⟩
  · intro ⟨hf, hb⟩
    refine ⟨fun X Y => (X = P ∧ Y = Q) ∨ S.GameEquiv X Y, ?_, Or.inl ⟨rfl, rfl⟩⟩
    intro X Y hXY
    rcases hXY with ⟨rfl, rfl⟩ | ⟨R, hR, hRXY⟩
    · exact ⟨fun P' hP => let ⟨Q', hQ, heq⟩ := hf P' hP; ⟨Q', hQ, Or.inr heq⟩,
             fun Q' hQ => let ⟨P', hP, heq⟩ := hb Q' hQ; ⟨P', hP, Or.inr heq⟩⟩
    · have ⟨hf', hb'⟩ := hR X Y hRXY
      exact ⟨fun X' hX => let ⟨Y', hY, h'⟩ := hf' X' hX; ⟨Y', hY, Or.inr ⟨R, hR, h'⟩⟩,
             fun Y' hY => let ⟨X', hX, h'⟩ := hb' Y' hY; ⟨X', hX, Or.inr ⟨R, hR, h'⟩⟩⟩

private theorem strong_ind {motive : Nat → Prop}
    (step : ∀ n, (∀ m, m < n → motive m) → motive n) : ∀ n, motive n :=
  fun n => Nat.strongRecOn n step

theorem GameEquiv_refl (P : Position S.Topo) : S.GameEquiv P P :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun P' hP => ⟨P', hP, rfl⟩, fun Q' hQ => ⟨Q', hQ, rfl⟩⟩, rfl⟩

theorem GameEquiv_symm {P Q : Position S.Topo} (h : S.GameEquiv P Q) : S.GameEquiv Q P := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨fun X Y => R Y X, fun X Y hYX => (hR Y X hYX).symm, hPQ⟩

theorem GameEquiv_trans {P Q R : Position S.Topo}
    (h1 : S.GameEquiv P Q) (h2 : S.GameEquiv Q R) : S.GameEquiv P R := by
  rcases h1 with ⟨R1, hR1, h1'⟩
  rcases h2 with ⟨R2, hR2, h2'⟩
  refine ⟨fun X Z => ∃ Y, R1 X Y ∧ R2 Y Z, ?_, Q, h1', h2'⟩
  intro X Z ⟨Y, hXY, hYZ⟩
  have ⟨f1, b1⟩ := hR1 X Y hXY
  have ⟨f2, b2⟩ := hR2 Y Z hYZ
  exact ⟨fun X' hX => let ⟨Y', hY, h1''⟩ := f1 X' hX; let ⟨Z', hZ, h2''⟩ := f2 Y' hY; ⟨Z', hZ, Y', h1'', h2''⟩,
         fun Z' hZ => let ⟨Y', hY, h2''⟩ := b2 Z' hZ; let ⟨X', hX, h1''⟩ := b1 Y' hY; ⟨X', hX, Y', h1'', h2''⟩⟩

end LVSystem

/-! ### Local Surface-Invariance Properties of Lemoine–Viennot -/

/-- A `SurfaceSproutsModel` extends `LVSystem` with the local properties of Sprouts regions
established in Lemoine & Viennot (2008):
1. LV08 Prop. 2 (`three_life_invariant`): any region with `≤ 3` lives is surface-invariant.
2. Dead-region inertness (`dead_region_drop_L/R`): a `≤ 1`-life region in an isolated split drops.
3. Orientation-choice irrelevance at `≤ 3` lives (`kindIIA_match_mixed_L/R`, `kindIIA_from_mixed_L/R`).
4. Non-orientable 4-life period-2 invariance (`four_life_nonOrient_period2`).
5. Isolated `≥ 2`-life playability (`iso_ge2_has_move`) and isolated 4-life planar `T₂`-reachability
   (`iso_four_planar_has_three`). -/
structure SurfaceSproutsModel extends LVSystem where
  three_life_invariant : ∀ (P : Position Topo) (i : Nat) (hi : i < P.length)
      (s1 s2 : Surface), s1.valid → s2.valid →
      regLives (P[i]).topo ≤ 3 →
      toLVSystem.GameEquiv (setSurf P i s1) (setSurf P i s2)
  dead_region_drop_R : ∀ (s1 s2 : Surface) (t1 t2 : Topo),
      s1.valid → s2.valid → regLives t2 ≤ 1 →
      toLVSystem.GameEquiv [⟨s1, t1⟩, ⟨s2, t2⟩] [⟨s1, t1⟩]
  dead_region_drop_L : ∀ (s1 s2 : Surface) (t1 t2 : Topo),
      s1.valid → s2.valid → regLives t1 ≤ 1 →
      toLVSystem.GameEquiv [⟨s1, t1⟩, ⟨s2, t2⟩] [⟨s2, t2⟩]
  kindIIA_match_mixed_R : ∀ {O O' : Position Topo} {i : Nat} {s1 s2 : Surface} {t t1 t2 : Topo},
      i ≤ O.length → s1.valid → s2.valid →
      KindIIATopo false false t t1 t2 O O' → regLives t2 ≤ 3 →
      ∃ t1' t2' O'', KindIIATopo false true t t1' t2' O O'' ∧
        toLVSystem.GameEquiv
          (O'.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O'.drop i)
          (O''.take i ++ [⟨s1, t1'⟩, ⟨s2, t2'⟩] ++ O''.drop i)
  kindIIA_match_mixed_L : ∀ {O O' : Position Topo} {i : Nat} {s1 s2 : Surface} {t t1 t2 : Topo},
      i ≤ O.length → s1.valid → s2.valid →
      KindIIATopo false false t t1 t2 O O' → regLives t1 ≤ 3 →
      ∃ t1' t2' O'', KindIIATopo true false t t1' t2' O O'' ∧
        toLVSystem.GameEquiv
          (O'.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O'.drop i)
          (O''.take i ++ [⟨s1, t1'⟩, ⟨s2, t2'⟩] ++ O''.drop i)
  kindIIA_from_mixed_L : ∀ {O O' : Position Topo} {i : Nat} {s1 s2 : Surface} {t t1 t2 : Topo},
      i ≤ O.length → s1.valid → s2.valid →
      KindIIATopo true false t t1 t2 O O' → regLives t ≤ 4 →
      ∃ t1' t2' O'', KindIIATopo false false t t1' t2' O O'' ∧
        toLVSystem.GameEquiv
          (O'.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O'.drop i)
          (O''.take i ++ [⟨s1, t1'⟩, ⟨s2, t2'⟩] ++ O''.drop i)
  kindIIA_from_mixed_R : ∀ {O O' : Position Topo} {i : Nat} {s1 s2 : Surface} {t t1 t2 : Topo},
      i ≤ O.length → s1.valid → s2.valid →
      KindIIATopo false true t t1 t2 O O' → regLives t ≤ 4 →
      ∃ t1' t2' O'', KindIIATopo false false t t1' t2' O O'' ∧
        toLVSystem.GameEquiv
          (O'.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O'.drop i)
          (O''.take i ++ [⟨s1, t1'⟩, ⟨s2, t2'⟩] ++ O''.drop i)
  four_life_nonOrient_period2 : ∀ (P : Position Topo) (i : Nat) (hi : i < P.length) (c : Nat),
      c ≥ 1 → regLives (P[i]).topo ≤ 4 →
      toLVSystem.GameEquiv (setSurf P i (.nonOrient c)) (setSurf P i (.nonOrient (c + 2)))
  iso_ge2_has_move : ∀ (s : Surface) (t : Topo), s.valid → regLives t ≥ 2 →
      ∃ Q, toLVSystem.Step [⟨s, t⟩] Q
  iso_four_planar_has_three : ∀ (t : Topo), regLives t = 4 →
      ∃ Q, toLVSystem.Step [⟨.orient 0, t⟩] Q ∧
        ∃ (s' : Surface) (t' : Topo), s'.valid ∧ regLives t' = 3 ∧
          toLVSystem.GameEquiv Q [⟨s', t'⟩]

namespace SurfaceSproutsModel

variable (M : SurfaceSproutsModel)

local notation "GE" => M.toLVSystem.GameEquiv
local notation "St" => M.toLVSystem.Step

/-! ### List decomposition helpers -/

private theorem getElem_decomp_at {Topo : Type} (O : Position Topo) {i : Nat} (hi : i ≤ O.length)
    (r : Region Topo) :
    ((O.take i ++ [r] ++ O.drop i)[i]'(by simp [List.length_take]; omega)) = r := by
  induction O generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
        List.getElem_cons_succ]
      exact ih (by omega)

private theorem getElem_decomp_two_L {Topo : Type} (O : Position Topo) {i : Nat}
    (hi : i ≤ O.length) (r1 r2 : Region Topo) :
    ((O.take i ++ [r1, r2] ++ O.drop i)[i]'(by simp [List.length_take]; omega)) = r1 := by
  induction O generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
        List.getElem_cons_succ]
      exact ih (by omega)

private theorem getElem_decomp_two_R {Topo : Type} (O : Position Topo) {i : Nat}
    (hi : i ≤ O.length) (r1 r2 : Region Topo) :
    ((O.take i ++ [r1, r2] ++ O.drop i)[i + 1]'(by simp [List.length_take]; omega)) = r2 := by
  induction O generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
        List.getElem_cons_succ]
      exact ih (by omega)

private theorem setSurf_decomp_at {Topo : Type} (O : Position Topo) {i : Nat} (hi : i ≤ O.length)
    (s s' : Surface) (t : Topo) :
    setSurf (O.take i ++ [⟨s, t⟩] ++ O.drop i) i s' =
      O.take i ++ [⟨s', t⟩] ++ O.drop i := by
  induction O generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, setSurf]
      congr 1
      exact ih (by omega)

private theorem setSurf_decomp_two_L {Topo : Type} (O : Position Topo) {i : Nat}
    (hi : i ≤ O.length) (s1 s1' s2 : Surface) (t1 t2 : Topo) :
    setSurf (O.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O.drop i) i s1' =
      O.take i ++ [⟨s1', t1⟩, ⟨s2, t2⟩] ++ O.drop i := by
  induction O generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, setSurf]
      congr 1
      exact ih (by omega)

private theorem setSurf_decomp_two_R {Topo : Type} (O : Position Topo) {i : Nat}
    (hi : i ≤ O.length) (s1 s2 s2' : Surface) (t1 t2 : Topo) :
    setSurf (O.take i ++ [⟨s1, t1⟩, ⟨s2, t2⟩] ++ O.drop i) (i + 1) s2' =
      O.take i ++ [⟨s1, t1⟩, ⟨s2', t2⟩] ++ O.drop i := by
  induction O generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, setSurf]
      congr 1
      exact ih (by omega)

private theorem setSurf_take_eq {Topo : Type} (O : Position Topo) (i k : Nat) (s : Surface) :
    (setSurf O k s).take i = if k < i then setSurf (O.take i) k s else O.take i := by
  induction O generalizing i k with
  | nil => simp [setSurf]
  | cons r rs ih =>
    cases i with
    | zero => simp
    | succ m =>
      cases k with
      | zero => simp [setSurf]
      | succ l =>
        simp only [setSurf, List.take_succ_cons, ih m l]
        by_cases hlm : l < m
        · have : l + 1 < m + 1 := by omega
          simp [hlm, this]
        · have : ¬(l + 1 < m + 1) := by omega
          simp [hlm, this]

private theorem setSurf_drop_eq {Topo : Type} (O : Position Topo) (i k : Nat) (s : Surface) :
    (setSurf O k s).drop i = if k < i then O.drop i else setSurf (O.drop i) (k - i) s := by
  induction O generalizing i k with
  | nil => simp [setSurf]
  | cons r rs ih =>
    cases i with
    | zero => simp
    | succ m =>
      cases k with
      | zero => simp [setSurf]
      | succ l =>
        simp only [setSurf, List.drop_succ_cons, ih m l]
        by_cases hlm : l < m
        · have : l + 1 < m + 1 := by omega
          simp [hlm, this]
        · have : ¬(l + 1 < m + 1) := by omega
          have hsub : l + 1 - (m + 1) = l - m := by omega
          simp [hlm, this, hsub]

private theorem setSurf_append_left {Topo : Type} (A B : Position Topo) (j : Nat) (s : Surface)
    (hj : j < A.length) :
    setSurf (A ++ B) j s = setSurf A j s ++ B := by
  induction A generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hj
      simp only [List.cons_append, setSurf]
      congr 1
      exact ih k (by omega)

private theorem setSurf_append_right {Topo : Type} (A B : Position Topo) (j : Nat) (s : Surface)
    (hj : A.length ≤ j) :
    setSurf (A ++ B) j s = A ++ setSurf B (j - A.length) s := by
  induction A generalizing j with
  | nil => simp
  | cons a as ih =>
    cases j with
    | zero => simp at hj
    | succ k =>
      simp only [List.length_cons] at hj ⊢
      simp only [List.cons_append, setSurf]
      congr 1
      have hsub : k + 1 - (as.length + 1) = k - as.length := by omega
      rw [hsub]
      exact ih k (by omega)

private theorem setSurf_decomp_other {Topo : Type} (O : Position Topo) (rep : Position Topo)
    {i j : Nat} (hi : i ≤ O.length) (hne : j ≠ i) (s : Surface) :
    let k := if j < i then j else j - 1
    let j' := if j < i then j else j + rep.length - 1
    (rep.length ≥ 1) →
    setSurf (O.take i ++ rep ++ O.drop i) j' s =
      (setSurf O k s).take i ++ rep ++ (setSurf O k s).drop i := by
  intro k j' hrep
  by_cases hji : j < i
  · have hk : k = j := if_pos hji
    have hj' : j' = j := if_pos hji
    rw [hk, hj', List.append_assoc,
      setSurf_append_left (O.take i) (rep ++ O.drop i) j s (by simp [List.length_take]; omega),
      ← List.append_assoc, setSurf_take_eq, setSurf_drop_eq, if_pos hji, if_pos hji]
  · have hij : i < j := by omega
    have hk : k = j - 1 := if_neg hji
    have hj' : j' = j + rep.length - 1 := if_neg hji
    have hnot : ¬(j - 1 < i) := by omega
    have hlen : (O.take i ++ rep).length = i + rep.length := by simp [List.length_take]; omega
    rw [hk, hj',
      setSurf_append_right (O.take i ++ rep) (O.drop i) (j + rep.length - 1) s (by omega),
      hlen, setSurf_take_eq, setSurf_drop_eq, if_neg hnot, if_neg hnot]
    have hsub : j + rep.length - 1 - (i + rep.length) = j - 1 - i := by omega
    rw [hsub]

private theorem getElem_decomp_other {Topo : Type} (O : Position Topo) (rep : Position Topo)
    {i j : Nat} (hi : i ≤ O.length) (hj : j < O.length + 1) (hne : j ≠ i)
    (hrep : rep.length ≥ 1) :
    let k := if j < i then j else j - 1
    let j' := if j < i then j else j + rep.length - 1
    (O.take i ++ rep ++ O.drop i)[j']'(by
      simp only [List.length_append, List.length_take, List.length_drop, j']; split <;> omega) =
      O[k]'(by simp only [k]; split <;> omega) := by
  intro k j'
  by_cases hji : j < i
  · have hk : k = j := if_pos hji
    have hj' : j' = j := if_pos hji
    simp only [hk, hj', List.append_assoc]
    rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
  · have hij : i < j := by omega
    have hk : k = j - 1 := if_neg hji
    have hj' : j' = j + rep.length - 1 := if_neg hji
    have hlen : (O.take i ++ rep).length = i + rep.length := by simp [List.length_take]; omega
    simp only [hk, hj']
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1
    omega

/-- External-move matching lemma: if a move `St P P'` occurs in region `i ≠ j` of `P`,
and swapping region `j`'s surface in `P'` (whose `regLives` did not increase) preserves `GameEquiv`,
then `St (setSurf P j s2) Q'` holds with `GE P' Q'`. -/
private theorem setSurf_eq_self_of_surf_eq {Topo : Type} (P : Position Topo) {j : Nat}
    (hj : j < P.length) {s : Surface} (hs : (P[j]).surf = s) :
    setSurf P j s = P := by
  induction P generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hs
      simp [setSurf, ← hs]
    | succ k =>
      simp only [List.length_cons] at hj
      simp only [List.getElem_cons_succ] at hs
      simp [setSurf, ih (by omega) hs]

private theorem getElem_setSurf_self_surf {Topo : Type} (P : Position Topo) {j : Nat}
    (hj : j < P.length) (s : Surface) :
    ((setSurf P j s)[j]'(by rw [setSurf_length]; exact hj)).surf = s := by
  induction P generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero => rfl
    | succ k => simp only [List.length_cons] at hj; exact ih (by omega)

/-- Standalone external-step matcher shared by both orientable and non-orientable dispatchers. -/
private theorem ext_step_match
    {P P' O O' rep : Position M.Topo} {i j : Nat} {s1 s2 s_act : Surface} {t_act : M.Topo}
    (hj : j < P.length) (hi : i ≤ O.length) (hne : j ≠ i) (hrep : rep.length ≥ 1)
    (hpos_lt : M.posLives P' < M.posLives P)
    (heq1 : setSurf P j s1 = O.take i ++ [⟨s_act, t_act⟩] ++ O.drop i)
    (heq2 : P' = O'.take i ++ rep ++ O'.drop i)
    (hExt : M.ExtUpdate O O')
    (hIH : ∀ (Q' : Position M.Topo) (j' : Nat) (hj' : j' < Q'.length),
      M.posLives Q' < M.posLives P →
      M.regLives (Q'[j']).topo ≤ M.regLives (P[j]).topo →
      GE (setSurf Q' j' s1) (setSurf Q' j' s2))
    (hStep2 : St ((setSurf O (if j < i then j else j - 1) s2).take i ++ [⟨s_act, t_act⟩] ++
                   (setSurf O (if j < i then j else j - 1) s2).drop i)
                 ((setSurf O' (if j < i then j else j - 1) s2).take i ++ rep ++
                   (setSurf O' (if j < i then j else j - 1) s2).drop i)) :
    ∃ Q', St (setSurf P j s2) Q' ∧ GE P' Q' := by
  have hlenP : (setSurf P j s1).length = P.length := setSurf_length P j s1
  have hset_eq : setSurf (setSurf P j s1) j s2 = setSurf P j s2 := setSurf_setSurf P j s1 s2
  have htopo_eq : M.regLives ((setSurf P j s1)[j]'(by rw [hlenP]; exact hj)).topo =
      M.regLives (P[j]).topo := by rw [getElem_setSurf_topo]
  have hsurf_self : ((setSurf P j s1)[j]'(by rw [hlenP]; exact hj)).surf = s1 :=
    getElem_setSurf_self_surf P hj s1
  have hOlen : O.length + 1 = P.length := by
    have := congrArg List.length heq1
    simp only [setSurf_length, List.length_append, List.length_singleton,
      List.length_take, List.length_drop] at this
    omega
  have hO'len : O'.length = O.length := M.extUpdate_len hExt
  let k := if j < i then j else j - 1
  let j' := if j < i then j else j + rep.length - 1
  have hkO : k < O.length := by simp only [k]; split <;> omega
  have hiO' : i ≤ O'.length := by omega
  have hj'len : j' < P'.length := by
    rw [heq2]; simp only [List.length_append, List.length_take, List.length_drop, j']; split <;> omega
  have hget1 : (setSurf P j s1)[j]'(by rw [hlenP]; exact hj) = O[k]'hkO := by
    have h := getElem_decomp_other O [⟨s_act, t_act⟩] hi (by omega) hne (by simp)
    have hj_eq : (if j < i then j else j + ([⟨s_act, t_act⟩] : Position M.Topo).length - 1) = j := by
      simp only [List.length_singleton]; split <;> omega
    have h' : (O.take i ++ [⟨s_act, t_act⟩] ++ O.drop i)[j]'(by
        simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]
        omega) = O[k]'hkO := by
      simpa only [hj_eq] using h
    rw [← h']
    congr 1
  have hget2 : P'[j']'hj'len = O'[k]'(by omega) := by
    have h := getElem_decomp_other O' rep hiO' (by omega) hne hrep
    rw [← h]
    congr 1
  have hP'_surf : (P'[j']'hj'len).surf = s1 := by
    rw [hget2, M.extUpdate_surf hExt k hkO, ← hget1, hsurf_self]
  have hP'_lives : M.regLives (P'[j']'hj'len).topo ≤ M.regLives (P[j]).topo := by
    rw [hget2, ← htopo_eq, hget1]
    exact M.extUpdate_lives_le hExt k hkO
  have hP1 : setSurf P j s2 =
      (setSurf O k s2).take i ++ [⟨s_act, t_act⟩] ++ (setSurf O k s2).drop i := by
    rw [← hset_eq, heq1]
    have h := setSurf_decomp_other O [⟨s_act, t_act⟩] hi hne s2 (by simp)
    have hj_eq : (if j < i then j else j + ([⟨s_act, t_act⟩] : Position M.Topo).length - 1) = j := by
      simp only [List.length_singleton]; split <;> omega
    simpa [hj_eq, k] using h
  have hP2 : setSurf P' j' s2 =
      (setSurf O' k s2).take i ++ rep ++ (setSurf O' k s2).drop i := by
    rw [heq2]; exact setSurf_decomp_other O' rep hiO' hne s2 hrep
  refine ⟨setSurf P' j' s2, ?_, ?_⟩
  · rw [hP1, hP2]; exact hStep2
  · have hih := hIH P' j' hj'len hpos_lt hP'_lives
    rwa [setSurf_eq_self_of_surf_eq P' hj'len hP'_surf] at hih

private theorem same_region_info
    {P O : Position M.Topo} {j : Nat} {s1 s2 s_act : Surface} {t_act : M.Topo}
    (hj : j < P.length) (hi : j ≤ O.length)
    (heq : setSurf P j s1 = O.take j ++ [⟨s_act, t_act⟩] ++ O.drop j) :
    s_act = s1 ∧ M.regLives t_act = M.regLives (P[j]).topo ∧
    setSurf P j s2 = O.take j ++ [⟨s2, t_act⟩] ++ O.drop j := by
  have hlenP : (setSurf P j s1).length = P.length := setSurf_length P j s1
  have hset_eq : setSurf (setSurf P j s1) j s2 = setSurf P j s2 := setSurf_setSurf P j s1 s2
  have htopo_eq : M.regLives ((setSurf P j s1)[j]'(by rw [hlenP]; exact hj)).topo =
      M.regLives (P[j]).topo := by rw [getElem_setSurf_topo]
  have hsurf_self : ((setSurf P j s1)[j]'(by rw [hlenP]; exact hj)).surf = s1 :=
    getElem_setSurf_self_surf P hj s1
  have hget := getElem_decomp_at O hi ⟨s_act, t_act⟩
  have helem : (setSurf P j s1)[j]'(by rw [hlenP]; exact hj) = ⟨s_act, t_act⟩ := by
    rw [← hget]; congr 1
  have hs_eq : s_act = s1 := by rw [← hsurf_self, helem]
  have ht_eq : M.regLives t_act = M.regLives (P[j]).topo := by rw [← htopo_eq, helem]
  refine ⟨hs_eq, ht_eq, ?_⟩
  rw [← hset_eq, heq, setSurf_decomp_at O hi s_act s2 t_act]

/-- Active move at region `j` with surface `s` and topology `t` (context `O`). -/
private inductive ActiveStep (M : SurfaceSproutsModel) (O : Position M.Topo) (j : Nat) :
    Surface → M.Topo → Position M.Topo → Prop where
  | kindI {O' : Position M.Topo} {s : Surface} {t t' : M.Topo} (hs : s.valid)
      (hm : M.KindITopo s.isNonOrient t t' O O') :
      ActiveStep M O j s t (O'.take j ++ [⟨s, t'⟩] ++ O'.drop j)
  | kindIIA_orient {O' : Position M.Topo} {g k : Nat} {t t1 t2 : M.Topo} (hk : k ≤ g)
      (hm : M.KindIIATopo false false t t1 t2 O O') :
      ActiveStep M O j (.orient g) t (O'.take j ++ [⟨.orient k, t1⟩, ⟨.orient (g - k), t2⟩] ++ O'.drop j)
  | kindIIA_nonOrient {O' : Position M.Topo} {c k : Nat} {t t1 t2 : M.Topo} (hk1 : 1 ≤ k) (hk2 : k < c)
      (hm : M.KindIIATopo false false t t1 t2 O O') :
      ActiveStep M O j (.nonOrient c) t (O'.take j ++ [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] ++ O'.drop j)
  | kindIIA_mixed_L {O' : Position M.Topo} {c k : Nat} {t t1 t2 : M.Topo} (hk : 2 * k < c)
      (hm : M.KindIIATopo true false t t1 t2 O O') :
      ActiveStep M O j (.nonOrient c) t (O'.take j ++ [⟨.orient k, t1⟩, ⟨.nonOrient (c - 2 * k), t2⟩] ++ O'.drop j)
  | kindIIA_mixed_R {O' : Position M.Topo} {c k : Nat} {t t1 t2 : M.Topo} (hk : 2 * k < c)
      (hm : M.KindIIATopo false true t t1 t2 O O') :
      ActiveStep M O j (.nonOrient c) t (O'.take j ++ [⟨.nonOrient (c - 2 * k), t1⟩, ⟨.orient k, t2⟩] ++ O'.drop j)
  | kindIIB1_orient {O' : Position M.Topo} {g : Nat} {t t' : M.Topo}
      (hm : M.KindIIB1Topo false t t' O O') :
      ActiveStep M O j (.orient (g + 1)) t (O'.take j ++ [⟨.orient g, t'⟩] ++ O'.drop j)
  | kindIIB1_nonOrient {O' : Position M.Topo} {c : Nat} {t t' : M.Topo} (hc : c ≥ 1)
      (hm : M.KindIIB1Topo false t t' O O') :
      ActiveStep M O j (.nonOrient (c + 2)) t (O'.take j ++ [⟨.nonOrient c, t'⟩] ++ O'.drop j)
  | kindIIB1_toOrient {O' : Position M.Topo} {g : Nat} {t t' : M.Topo}
      (hm : M.KindIIB1Topo true t t' O O') :
      ActiveStep M O j (.nonOrient (2 * g + 2)) t (O'.take j ++ [⟨.orient g, t'⟩] ++ O'.drop j)
  | kindIIB2_nonOrient {O' : Position M.Topo} {c : Nat} {t t' : M.Topo} (hc : c ≥ 1)
      (hm : M.KindIIB2Topo false t t' O O') :
      ActiveStep M O j (.nonOrient (c + 1)) t (O'.take j ++ [⟨.nonOrient c, t'⟩] ++ O'.drop j)
  | kindIIB2_toOrient {O' : Position M.Topo} {g : Nat} {t t' : M.Topo}
      (hm : M.KindIIB2Topo true t t' O O') :
      ActiveStep M O j (.nonOrient (2 * g + 1)) t (O'.take j ++ [⟨.orient g, t'⟩] ++ O'.drop j)

/-- Unified step splitter: given `St (setSurf P j s1) P'`, either the move was external (`i ≠ j`)
and is matched immediately via `hIH`, or it was an `ActiveStep` at region `j` itself. -/
private theorem step_split_at
    {P P' : Position M.Topo} {j : Nat} {s1 s2 : Surface}
    (hj : j < P.length) (hstep : St (setSurf P j s1) P')
    (hIH : ∀ (Q' : Position M.Topo) (j' : Nat) (hj' : j' < Q'.length),
      M.posLives Q' < M.posLives P →
      M.regLives (Q'[j']).topo ≤ M.regLives (P[j]).topo →
      GE (setSurf Q' j' s1) (setSurf Q' j' s2)) :
    (∃ Q', St (setSurf P j s2) Q' ∧ GE P' Q') ∨
    (∃ O t, j ≤ O.length ∧ M.regLives t = M.regLives (P[j]).topo ∧
      setSurf P j s2 = O.take j ++ [⟨s2, t⟩] ++ O.drop j ∧
      M.posLives P' < M.posLives P ∧ ActiveStep M O j s1 t P') := by
  have hpos_lt : M.posLives P' < M.posLives P := by
    have := M.toLVSystem.step_posLives_lt hstep
    rwa [M.posLives_setSurf] at this
  generalize hsrc : setSurf P j s1 = src at hstep
  cases hstep with
  | kindI hi hs hm =>
    rename_i O O' i s_act t_act t'
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      subst hs_eq; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindI hs hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindI_lives hm).2.2 hIH
        (LVSystem.Step.kindI (by rw [setSurf_length]; exact hi) hs
          (M.kindI_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIA_orient hi hk hm =>
    rename_i O O' i g k t_act t1 t2
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIA_orient hk hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIA_lives hm).2.2.2.2 hIH
        (LVSystem.Step.kindIIA_orient (by rw [setSurf_length]; exact hi) hk
          (M.kindIIA_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIA_nonOrient hi hk1 hk2 hm =>
    rename_i O O' i c k t_act t1 t2
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIA_nonOrient hk1 hk2 hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIA_lives hm).2.2.2.2 hIH
        (LVSystem.Step.kindIIA_nonOrient (by rw [setSurf_length]; exact hi) hk1 hk2
          (M.kindIIA_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIA_mixed_L hi hk hm =>
    rename_i O O' i c k t_act t1 t2
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIA_mixed_L hk hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIA_lives hm).2.2.2.2 hIH
        (LVSystem.Step.kindIIA_mixed_L (by rw [setSurf_length]; exact hi) hk
          (M.kindIIA_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIA_mixed_R hi hk hm =>
    rename_i O O' i c k t_act t1 t2
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIA_mixed_R hk hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIA_lives hm).2.2.2.2 hIH
        (LVSystem.Step.kindIIA_mixed_R (by rw [setSurf_length]; exact hi) hk
          (M.kindIIA_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIB1_orient hi hm =>
    rename_i O O' i g t_act t'
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIB1_orient hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIB1_lives hm).2.2 hIH
        (LVSystem.Step.kindIIB1_orient (by rw [setSurf_length]; exact hi)
          (M.kindIIB1_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIB1_nonOrient hi hc hm =>
    rename_i O O' i c t_act t'
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIB1_nonOrient hc hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIB1_lives hm).2.2 hIH
        (LVSystem.Step.kindIIB1_nonOrient (by rw [setSurf_length]; exact hi) hc
          (M.kindIIB1_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIB1_toOrient hi hm =>
    rename_i O O' i g t_act t'
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIB1_toOrient hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIB1_lives hm).2.2 hIH
        (LVSystem.Step.kindIIB1_toOrient (by rw [setSurf_length]; exact hi)
          (M.kindIIB1_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIB2_nonOrient hi hc hm =>
    rename_i O O' i c t_act t'
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIB2_nonOrient hc hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIB2_lives hm).2.2 hIH
        (LVSystem.Step.kindIIB2_nonOrient (by rw [setSurf_length]; exact hi) hc
          (M.kindIIB2_setSurf hm (if j < i then j else j - 1) s2)))
  | kindIIB2_toOrient hi hm =>
    rename_i O O' i g t_act t'
    by_cases hji : j = i
    · subst hji
      have ⟨hs_eq, ht_eq, hP2⟩ := M.same_region_info (s2 := s2) hj hi hsrc
      rw [← hs_eq]; exact Or.inr ⟨O, t_act, hi, ht_eq, hP2, hpos_lt, ActiveStep.kindIIB2_toOrient hm⟩
    · exact Or.inl (M.ext_step_match hj hi hji (by simp) hpos_lt hsrc rfl (M.kindIIB2_lives hm).2.2 hIH
        (LVSystem.Step.kindIIB2_toOrient (by rw [setSurf_length]; exact hi)
          (M.kindIIB2_setSurf hm (if j < i then j else j - 1) s2)))

/-! ### Theorem 2: Isolated 4-Life Universal Surface Invariance -/

private theorem single_decomp {Topo : Type} {O : Position Topo} {i : Nat} {r r0 : Region Topo}
    (hi : i ≤ O.length) (heq : O.take i ++ [r] ++ O.drop i = [r0]) :
    O = [] ∧ i = 0 ∧ r = r0 := by
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop] at hlen
  have hO : O = [] := by
    cases O with
    | nil => rfl
    | cons _ _ => simp at hlen; omega
  subst hO
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simp at heq
  exact ⟨rfl, rfl, heq⟩

/-- Every two isolated 2-life regions on any compact surfaces are `GameEquiv` (`T₁ = {0}`). -/
theorem isolated_two_unique {s1 s2 : Surface} {t1 t2 : M.Topo}
    (hs1 : s1.valid) (hs2 : s2.valid) (ht1 : M.regLives t1 = 2) (ht2 : M.regLives t2 = 2) :
    GE [⟨s1, t1⟩] [⟨s2, t2⟩] := by
  rw [LVSystem.GameEquiv_iff]
  refine ⟨fun P' hP => ?_, fun Q' hQ => ?_⟩
  · obtain ⟨Q', hQ⟩ := M.iso_ge2_has_move s2 t2 hs2 (by omega)
    refine ⟨Q', hQ, ?_⟩
    have hP1 : M.posLives P' ≤ 1 := by
      have := M.toLVSystem.step_posLives hP; rw [M.posLives_singleton] at this; omega
    have hQ1 : M.posLives Q' ≤ 1 := by
      have := M.toLVSystem.step_posLives hQ; rw [M.posLives_singleton] at this; omega
    rw [LVSystem.GameEquiv_iff]
    exact ⟨fun _ h => absurd h (M.toLVSystem.no_step_of_posLives_le_one hP1),
           fun _ h => absurd h (M.toLVSystem.no_step_of_posLives_le_one hQ1)⟩
  · obtain ⟨P', hP⟩ := M.iso_ge2_has_move s1 t1 hs1 (by omega)
    refine ⟨P', hP, ?_⟩
    have hP1 : M.posLives P' ≤ 1 := by
      have := M.toLVSystem.step_posLives hP; rw [M.posLives_singleton] at this; omega
    have hQ1 : M.posLives Q' ≤ 1 := by
      have := M.toLVSystem.step_posLives hQ; rw [M.posLives_singleton] at this; omega
    rw [LVSystem.GameEquiv_iff]
    exact ⟨fun _ h => absurd h (M.toLVSystem.no_step_of_posLives_le_one hP1),
           fun _ h => absurd h (M.toLVSystem.no_step_of_posLives_le_one hQ1)⟩

private theorem step_of_iso_three {s : Surface} {t : M.Topo} {Q : Position M.Topo}
    (ht : M.regLives t = 3) (hstep : St [⟨s, t⟩] Q) :
    ∃ (s' : Surface) (t' : M.Topo), s'.valid ∧ M.regLives t' = 2 ∧ GE Q [⟨s', t'⟩] := by
  generalize hsrc : ([⟨s, t⟩] : Position M.Topo) = src at hstep
  cases hstep with
  | kindI hi hs hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, hl, hExt⟩ := M.kindI_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    exact ⟨s, _, hs, by omega, M.toLVSystem.GameEquiv_refl _⟩
  | kindIIA_orient hi hk hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, _, _, _, hExt⟩ := M.kindIIA_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    rcases M.kindIIA_iso_dead hm ht with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact ⟨.orient _, _, trivial, h1, M.dead_region_drop_R _ _ _ _ trivial trivial h2⟩
    · exact ⟨.orient _, _, trivial, h2, M.dead_region_drop_L _ _ _ _ trivial trivial h1⟩
  | kindIIA_nonOrient hi hk1 hk2 hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, _, _, _, hExt⟩ := M.kindIIA_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    rcases M.kindIIA_iso_dead hm ht with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact ⟨.nonOrient _, _, hk1, h1, M.dead_region_drop_R _ _ _ _ hk1 (show _ ≥ 1 by omega) h2⟩
    · exact ⟨.nonOrient _, _, show _ ≥ 1 by omega, h2, M.dead_region_drop_L _ _ _ _ hk1 (show _ ≥ 1 by omega) h1⟩
  | kindIIA_mixed_L hi hk hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, _, _, _, hExt⟩ := M.kindIIA_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    rcases M.kindIIA_iso_dead hm ht with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact ⟨.orient _, _, trivial, h1, M.dead_region_drop_R _ _ _ _ trivial (show _ ≥ 1 by omega) h2⟩
    · exact ⟨.nonOrient _, _, show _ ≥ 1 by omega, h2, M.dead_region_drop_L _ _ _ _ trivial (show _ ≥ 1 by omega) h1⟩
  | kindIIA_mixed_R hi hk hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, _, _, _, hExt⟩ := M.kindIIA_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    rcases M.kindIIA_iso_dead hm ht with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact ⟨.nonOrient _, _, show _ ≥ 1 by omega, h1, M.dead_region_drop_R _ _ _ _ (show _ ≥ 1 by omega) trivial h2⟩
    · exact ⟨.orient _, _, trivial, h2, M.dead_region_drop_L _ _ _ _ (show _ ≥ 1 by omega) trivial h1⟩
  | kindIIB1_orient hi hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    exact ⟨.orient _, _, trivial, by omega, M.toLVSystem.GameEquiv_refl _⟩
  | kindIIB1_nonOrient hi hc hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    exact ⟨.nonOrient _, _, hc, by omega, M.toLVSystem.GameEquiv_refl _⟩
  | kindIIB1_toOrient hi hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    exact ⟨.orient _, _, trivial, by omega, M.toLVSystem.GameEquiv_refl _⟩
  | kindIIB2_nonOrient hi hc hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    exact ⟨.nonOrient _, _, hc, by omega, M.toLVSystem.GameEquiv_refl _⟩
  | kindIIB2_toOrient hi hm =>
    have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
    subst hO; subst hi0; cases hr
    have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
    have hO' := M.extUpdate_nil hExt; subst hO'
    exact ⟨.orient _, _, trivial, by omega, M.toLVSystem.GameEquiv_refl _⟩

/-- **Lemma (Isolated 3-Life Uniqueness):** Every two isolated 3-life regions on any compact
surfaces have the exact same canonical game tree (`T₂ = {{0}}`). -/
theorem isolated_three_unique {s1 s2 : Surface} {t1 t2 : M.Topo}
    (hs1 : s1.valid) (hs2 : s2.valid) (ht1 : M.regLives t1 = 3) (ht2 : M.regLives t2 = 3) :
    GE [⟨s1, t1⟩] [⟨s2, t2⟩] := by
  rw [LVSystem.GameEquiv_iff]
  refine ⟨fun P' hP => ?_, fun Q' hQ => ?_⟩
  · obtain ⟨Q', hQ⟩ := M.iso_ge2_has_move s2 t2 hs2 (by omega)
    obtain ⟨sa, ta, hsa, hta, heqa⟩ := M.step_of_iso_three ht1 hP
    obtain ⟨sb, tb, hsb, htb, heqb⟩ := M.step_of_iso_three ht2 hQ
    exact ⟨Q', hQ, M.toLVSystem.GameEquiv_trans heqa
      (M.toLVSystem.GameEquiv_trans (M.isolated_two_unique hsa hsb hta htb)
        (M.toLVSystem.GameEquiv_symm heqb))⟩
  · obtain ⟨P', hP⟩ := M.iso_ge2_has_move s1 t1 hs1 (by omega)
    obtain ⟨sa, ta, hsa, hta, heqa⟩ := M.step_of_iso_three ht1 hP
    obtain ⟨sb, tb, hsb, htb, heqb⟩ := M.step_of_iso_three ht2 hQ
    exact ⟨P', hP, M.toLVSystem.GameEquiv_trans heqa
      (M.toLVSystem.GameEquiv_trans (M.isolated_two_unique hsa hsb hta htb)
        (M.toLVSystem.GameEquiv_symm heqb))⟩

private theorem swap_two_le3 {s1 s2 s1' s2' : Surface} {t1 t2 : M.Topo}
    (hs1 : s1.valid) (hs2 : s2.valid) (hs1' : s1'.valid) (hs2' : s2'.valid)
    (ht1 : M.regLives t1 ≤ 3) (ht2 : M.regLives t2 ≤ 3) :
    GE [⟨s1, t1⟩, ⟨s2, t2⟩] [⟨s1', t1⟩, ⟨s2', t2⟩] := by
  have h1 : GE [⟨s1, t1⟩, ⟨s2, t2⟩] [⟨s1', t1⟩, ⟨s2, t2⟩] := by
    simpa [setSurf] using M.three_life_invariant [⟨s1, t1⟩, ⟨s2, t2⟩] 0 (by simp) s1 s1' hs1 hs1' ht1
  have h2 : GE [⟨s1', t1⟩, ⟨s2, t2⟩] [⟨s1', t1⟩, ⟨s2', t2⟩] := by
    simpa [setSurf] using M.three_life_invariant [⟨s1', t1⟩, ⟨s2, t2⟩] 1 (by simp) s2 s2' hs2 hs2' ht2
  exact M.toLVSystem.GameEquiv_trans h1 h2

/-- **Theorem 2 (Isolated 4-Life Universal Surface Invariance):**
Every isolated region with `L ≤ 4` lives has the exact same canonical game tree across all
compact surfaces `T^g` (`g ≥ 0`) and `P^c` (`c ≥ 1`). -/
theorem isolated_four_universal_invariance {t : M.Topo} (ht : M.regLives t ≤ 4)
    {s1 s2 : Surface} (hs1 : s1.valid) (hs2 : s2.valid) :
    GE [⟨s1, t⟩] [⟨s2, t⟩] := by
  suffices hS2 : ∀ (s : Surface), s.valid → GE [⟨s, t⟩] [⟨.orient 0, t⟩] by
    exact M.toLVSystem.GameEquiv_trans (hS2 s1 hs1) (M.toLVSystem.GameEquiv_symm (hS2 s2 hs2))
  intro s hs
  by_cases hle3 : M.regLives t ≤ 3
  · simpa [setSurf] using M.three_life_invariant [⟨s, t⟩] 0 (by simp) s (.orient 0) hs trivial hle3
  have ht4 : M.regLives t = 4 := by omega
  rw [LVSystem.GameEquiv_iff]
  refine ⟨fun P' hP => ?_, fun Q' hQ => ?_⟩
  · generalize hsrc : ([⟨s, t⟩] : Position M.Topo) = src at hP
    cases hP with
    | kindI hi hs0 hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindI_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨Q0, hQ0, sq, tq, hsq, htq, heqq⟩ := M.iso_four_planar_has_three t ht4
      exact ⟨Q0, hQ0, M.toLVSystem.GameEquiv_trans
        (M.isolated_three_unique hs0 hsq (by omega) htq)
        (M.toLVSystem.GameEquiv_symm heqq)⟩
    | kindIIA_orient hi hk hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl1, hl2, _, hExt⟩ := M.kindIIA_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      refine ⟨[⟨.orient 0, _⟩, ⟨.orient 0, _⟩],
        LVSystem.Step.kindIIA_orient (i := 0) (g := 0) (k := 0) (by simp) (by omega) hm,
        M.swap_two_le3 trivial trivial trivial trivial (by omega) (by omega)⟩
    | kindIIA_nonOrient hi hk1 hk2 hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl1, hl2, _, hExt⟩ := M.kindIIA_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      refine ⟨[⟨.orient 0, _⟩, ⟨.orient 0, _⟩],
        LVSystem.Step.kindIIA_orient (i := 0) (g := 0) (k := 0) (by simp) (by omega) hm,
        M.swap_two_le3 hk1 (show _ ≥ 1 by omega) trivial trivial (by omega) (by omega)⟩
    | kindIIA_mixed_L hi hk hm =>
      rename_i O O' i c k t0 t1 t2
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl1, hl2, _, hExt⟩ := M.kindIIA_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨t1', t2', O'', hm', heq'⟩ :=
        M.kindIIA_from_mixed_L (i := 0) (s1 := .orient k) (s2 := .nonOrient (c - 2 * k))
          (by simp) trivial (show c - 2 * k ≥ 1 by omega) hm ht
      have ⟨_, hl1', hl2', _, hExt'⟩ := M.kindIIA_lives hm'
      have hO'' := M.extUpdate_nil hExt'; subst hO''
      refine ⟨[⟨.orient 0, t1'⟩, ⟨.orient 0, t2'⟩],
        LVSystem.Step.kindIIA_orient (i := 0) (g := 0) (k := 0) (by simp) (by omega) hm',
        M.toLVSystem.GameEquiv_trans heq'
          (M.swap_two_le3 (s1 := .orient k) (s2 := .nonOrient (c - 2 * k))
            trivial (show c - 2 * k ≥ 1 by omega) trivial trivial (by omega) (by omega))⟩
    | kindIIA_mixed_R hi hk hm =>
      rename_i O O' i c k t0 t1 t2
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl1, hl2, _, hExt⟩ := M.kindIIA_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨t1', t2', O'', hm', heq'⟩ :=
        M.kindIIA_from_mixed_R (i := 0) (s1 := .nonOrient (c - 2 * k)) (s2 := .orient k)
          (by simp) (show c - 2 * k ≥ 1 by omega) trivial hm ht
      have ⟨_, hl1', hl2', _, hExt'⟩ := M.kindIIA_lives hm'
      have hO'' := M.extUpdate_nil hExt'; subst hO''
      refine ⟨[⟨.orient 0, t1'⟩, ⟨.orient 0, t2'⟩],
        LVSystem.Step.kindIIA_orient (i := 0) (g := 0) (k := 0) (by simp) (by omega) hm',
        M.toLVSystem.GameEquiv_trans heq'
          (M.swap_two_le3 (s1 := .nonOrient (c - 2 * k)) (s2 := .orient k)
            (show c - 2 * k ≥ 1 by omega) trivial trivial trivial (by omega) (by omega))⟩
    | kindIIB1_orient hi hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨Q0, hQ0, sq, tq, hsq, htq, heqq⟩ := M.iso_four_planar_has_three t ht4
      exact ⟨Q0, hQ0, M.toLVSystem.GameEquiv_trans
        (M.isolated_three_unique trivial hsq (by omega) htq)
        (M.toLVSystem.GameEquiv_symm heqq)⟩
    | kindIIB1_nonOrient hi hc hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨Q0, hQ0, sq, tq, hsq, htq, heqq⟩ := M.iso_four_planar_has_three t ht4
      exact ⟨Q0, hQ0, M.toLVSystem.GameEquiv_trans
        (M.isolated_three_unique hc hsq (by omega) htq)
        (M.toLVSystem.GameEquiv_symm heqq)⟩
    | kindIIB1_toOrient hi hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨Q0, hQ0, sq, tq, hsq, htq, heqq⟩ := M.iso_four_planar_has_three t ht4
      exact ⟨Q0, hQ0, M.toLVSystem.GameEquiv_trans
        (M.isolated_three_unique trivial hsq (by omega) htq)
        (M.toLVSystem.GameEquiv_symm heqq)⟩
    | kindIIB2_nonOrient hi hc hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨Q0, hQ0, sq, tq, hsq, htq, heqq⟩ := M.iso_four_planar_has_three t ht4
      exact ⟨Q0, hQ0, M.toLVSystem.GameEquiv_trans
        (M.isolated_three_unique hc hsq (by omega) htq)
        (M.toLVSystem.GameEquiv_symm heqq)⟩
    | kindIIB2_toOrient hi hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      obtain ⟨Q0, hQ0, sq, tq, hsq, htq, heqq⟩ := M.iso_four_planar_has_three t ht4
      exact ⟨Q0, hQ0, M.toLVSystem.GameEquiv_trans
        (M.isolated_three_unique trivial hsq (by omega) htq)
        (M.toLVSystem.GameEquiv_symm heqq)⟩
  · generalize hsrc : ([⟨.orient 0, t⟩] : Position M.Topo) = src at hQ
    cases hQ with
    | kindI hi hs0 hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl, hExt⟩ := M.kindI_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      cases s with
      | orient g =>
        refine ⟨[⟨.orient g, _⟩],
          LVSystem.Step.kindI (i := 0) (s := .orient g) (by simp) trivial hm,
          M.isolated_three_unique trivial trivial (by omega) (by omega)⟩
      | nonOrient c =>
        refine ⟨[⟨.nonOrient c, _⟩],
          LVSystem.Step.kindI (i := 0) (s := .nonOrient c) (by simp) hs (M.kindI_mono hm),
          M.isolated_three_unique hs trivial (by omega) (by omega)⟩
    | kindIIA_orient hi hk hm =>
      have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
      subst hO; subst hi0; cases hr
      have ⟨_, hl1, hl2, _, hExt⟩ := M.kindIIA_lives hm
      have hO' := M.extUpdate_nil hExt; subst hO'
      cases s with
      | orient g' =>
        refine ⟨[⟨.orient g', _⟩, ⟨.orient 0, _⟩], ?_,
          M.swap_two_le3 trivial trivial trivial trivial (by omega) (by omega)⟩
        have hst := LVSystem.Step.kindIIA_orient (i := 0) (g := g') (k := g') (by simp) (by omega) hm
        simpa [Nat.sub_self] using hst
      | nonOrient c =>
        have hc : c ≥ 1 := hs
        obtain ⟨t1', t2', O'', hm', heq'⟩ :=
          M.kindIIA_match_mixed_L (i := 0) (s1 := .orient 0) (s2 := .nonOrient c)
            (by simp) trivial hc hm (by omega)
        have ⟨_, hl1', hl2', _, hExt'⟩ := M.kindIIA_lives hm'
        have hO'' := M.extUpdate_nil hExt'; subst hO''
        refine ⟨[⟨.orient 0, t1'⟩, ⟨.nonOrient c, t2'⟩],
          LVSystem.Step.kindIIA_mixed_L (i := 0) (c := c) (k := 0) (by simp) (by omega) hm',
          M.toLVSystem.GameEquiv_trans (M.toLVSystem.GameEquiv_symm heq')
            (M.swap_two_le3 trivial hc trivial trivial (by omega) (by omega))⟩
    | kindIIA_nonOrient hi _ _ _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIA_mixed_L hi _ _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIA_mixed_R hi _ _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIB1_orient hi _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIB1_nonOrient hi _ _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIB1_toOrient hi _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIB2_nonOrient hi _ _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    | kindIIB2_toOrient hi _ =>
      have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr

/-! ### Theorem 3: Explicit & Sharp Orientable Limit Genus Bounds -/

/-- **Theorem 3.1 (General Multi-Region Orientable Limit Genus Bound):**
In any position `P` containing a region `R` at index `j` with `L` lives,
`g(R) ≤ max 0 (L - 3)`: for all `g ≥ L - 3` (equivalently `g + 3 ≥ L`),
`T^g ≡ T^(g + 1)` in canonical game tree. -/
theorem orientable_limit_genus_general :
    ∀ (P : Position M.Topo) (j : Nat) (hj : j < P.length) (g : Nat),
      g + 3 ≥ M.regLives (P[j]).topo →
      GE (setSurf P j (.orient g)) (setSurf P j (.orient (g + 1))) := by
  suffices hgen : ∀ n (P : Position M.Topo), M.posLives P = n →
      ∀ (j : Nat) (hj : j < P.length) (g : Nat),
        g + 3 ≥ M.regLives (P[j]).topo →
        GE (setSurf P j (.orient g)) (setSurf P j (.orient (g + 1))) from
    fun P => hgen (M.posLives P) P rfl
  exact LVSystem.strong_ind fun n ih P hn => by
    intro j hj g hg
    by_cases hle3 : M.regLives (P[j]).topo ≤ 3
    · exact M.three_life_invariant P j hj (.orient g) (.orient (g + 1)) trivial trivial hle3
    have hL4 : M.regLives (P[j]).topo ≥ 4 := by omega
    have hg1 : g ≥ 1 := by omega
    rw [LVSystem.GameEquiv_iff]
    constructor
    · -- Forward: step from `T^g` matched in `T^(g+1)`
      intro P' hstep
      rcases M.step_split_at (s2 := .orient (g + 1)) hj hstep
        (fun Q' j' hj' hlt hle => ih (M.posLives Q') (hn ▸ hlt) Q' rfl j' hj' g (by omega))
        with hExt | ⟨O, t, hi, ht_eq, hP2, hlt, hAct⟩
      · exact hExt
      · rw [hP2]
        cases hAct with
        | kindI hs hm =>
          rename_i O' t'
          have ⟨_, hl, hExt⟩ := M.kindI_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen g (by omega)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          exact ⟨_, LVSystem.Step.kindI hi trivial hm, h1⟩
        | kindIIA_orient hk hm =>
          rename_i O' k t1 t2
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient k, t1⟩, ⟨.orient (g - k), t2⟩] ++ O'.drop j
          by_cases hk1 : k + 3 ≥ M.regLives t1
          · have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen k (by omega)
            simp only [Q, setSurf_decomp_two_L O' hi'] at h1
            have hsub : g + 1 - (k + 1) = g - k := by omega
            refine ⟨_, LVSystem.Step.kindIIA_orient hi (k := k + 1) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl (j + 1) hQlen (g - k) (by omega)
            simp only [Q, setSurf_decomp_two_R O' hi'] at h1
            have hsub : g + 1 - k = g - k + 1 := by omega
            refine ⟨_, LVSystem.Step.kindIIA_orient hi (k := k) (by omega) hm, ?_⟩
            simpa [hsub] using h1
        | kindIIB1_orient hm =>
          rename_i O' g0 t'
          have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen g0 (by omega)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          exact ⟨_, LVSystem.Step.kindIIB1_orient hi hm, h1⟩
    · -- Backward: step from `T^(g+1)` matched in `T^g`
      intro Q' hstep
      have hsym : ∀ (Q'' : Position M.Topo) (j' : Nat) (hj' : j' < Q''.length),
          M.posLives Q'' < M.posLives P →
          M.regLives (Q''[j']).topo ≤ M.regLives (P[j]).topo →
          GE (setSurf Q'' j' (.orient (g + 1))) (setSurf Q'' j' (.orient g)) :=
        fun Q'' j' hj' hlt hle =>
          M.toLVSystem.GameEquiv_symm (ih (M.posLives Q'') (hn ▸ hlt) Q'' rfl j' hj' g (by omega))
      rcases M.step_split_at (s2 := .orient g) hj hstep hsym
        with ⟨P', hP', heq⟩ | ⟨O, t, hi, ht_eq, hP2, hlt, hAct⟩
      · exact ⟨P', hP', M.toLVSystem.GameEquiv_symm heq⟩
      · rw [hP2]
        cases hAct with
        | kindI hs hm =>
          rename_i O' t'
          have ⟨_, hl, hExt⟩ := M.kindI_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient (g + 1), t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen g (by omega)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          exact ⟨_, LVSystem.Step.kindI hi trivial hm, h1⟩
        | kindIIA_orient hk' hm =>
          rename_i O' k' t1 t2
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient k', t1⟩, ⟨.orient (g + 1 - k'), t2⟩] ++ O'.drop j
          by_cases hk1 : k' ≥ 1 ∧ k' - 1 + 3 ≥ M.regLives t1
          · have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (k' - 1) (by omega)
            have hkk : k' - 1 + 1 = k' := by omega
            have hsub : g - (k' - 1) = g + 1 - k' := by omega
            simp only [Q, setSurf_decomp_two_L O' hi', hkk] at h1
            refine ⟨_, LVSystem.Step.kindIIA_orient hi (k := k' - 1) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hk'le : k' ≤ g := by omega
            have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl (j + 1) hQlen (g - k') (by omega)
            have hsub : g - k' + 1 = g + 1 - k' := by omega
            simp only [Q, setSurf_decomp_two_R O' hi', hsub] at h1
            exact ⟨_, LVSystem.Step.kindIIA_orient hi (k := k') hk'le hm, h1⟩
        | kindIIB1_orient hm =>
          rename_i O' t'
          have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (g - 1) (by omega)
          have hgg : g - 1 + 1 = g := by omega
          simp only [Q, setSurf_decomp_at O' hi', hgg] at h1
          refine ⟨_, ?_, h1⟩
          have hst := LVSystem.Step.kindIIB1_orient (g := g - 1) hi hm
          simpa [hgg] using hst

/-- **Theorem 3.2 (Isolated Single-Region Orientable Limit Genus Bound):**
For every isolated region `t` with `L` lives, `g(t) ≤ max 0 (L - 4)`: for all `g ≥ L - 4`
(equivalently `g + 4 ≥ L`), `T^g ≡ T^(g + 1)` in canonical game tree. -/
theorem orientable_limit_genus_isolated :
    ∀ (t : M.Topo) (g : Nat),
      g + 4 ≥ M.regLives t →
      GE [⟨.orient g, t⟩] [⟨.orient (g + 1), t⟩] := by
  suffices hgen : ∀ n (t : M.Topo), M.regLives t = n →
      ∀ (g : Nat), g + 4 ≥ M.regLives t →
        GE [⟨.orient g, t⟩] [⟨.orient (g + 1), t⟩] from
    fun t => hgen (M.regLives t) t rfl
  exact LVSystem.strong_ind fun n ih t hn => by
    intro g hg
    by_cases hle4 : M.regLives t ≤ 4
    · exact M.isolated_four_universal_invariance hle4 trivial trivial
    have hL5 : M.regLives t ≥ 5 := by omega
    have hg1 : g ≥ 1 := by omega
    rw [LVSystem.GameEquiv_iff]
    constructor
    · -- Forward: `T^g → T^(g+1)`
      intro P' hstep
      generalize hsrc : ([⟨.orient g, t⟩] : Position M.Topo) = src at hstep
      cases hstep with
      | kindI hi _ hm =>
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindI_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        exact ⟨_, LVSystem.Step.kindI (i := 0) (by simp) trivial hm,
          ih (M.regLives _) (by omega) _ rfl g (by omega)⟩
      | kindIIA_orient hi hk hm =>
        rename_i O O' i g0 k t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        by_cases hk1 : k + 3 ≥ M.regLives t1
        · have h1 := M.orientable_limit_genus_general
            [⟨.orient k, t1⟩, ⟨.orient (g - k), t2⟩] 0 (by simp) k hk1
          have hsub : g + 1 - (k + 1) = g - k := by omega
          refine ⟨_, LVSystem.Step.kindIIA_orient (i := 0) (k := k + 1) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
        · have h1 := M.orientable_limit_genus_general
            [⟨.orient k, t1⟩, ⟨.orient (g - k), t2⟩] 1 (by simp) (g - k) (by dsimp; omega)
          have hsub : g + 1 - k = g - k + 1 := by omega
          refine ⟨_, LVSystem.Step.kindIIA_orient (i := 0) (k := k) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
      | kindIIB1_orient hi hm =>
        rename_i O O' i g0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        exact ⟨_, LVSystem.Step.kindIIB1_orient (i := 0) (by simp) hm,
          ih (M.regLives t') (by omega) t' rfl g0 (by omega)⟩
      | kindIIA_nonOrient hi _ _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIA_mixed_L hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIA_mixed_R hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB1_nonOrient hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB1_toOrient hi _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB2_nonOrient hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB2_toOrient hi _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    · -- Backward: `T^(g+1) → T^g`
      intro Q' hstep
      generalize hsrc : ([⟨.orient (g + 1), t⟩] : Position M.Topo) = src at hstep
      cases hstep with
      | kindI hi _ hm =>
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindI_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        exact ⟨_, LVSystem.Step.kindI (i := 0) (by simp) trivial hm,
          ih (M.regLives _) (by omega) _ rfl g (by omega)⟩
      | kindIIA_orient hi hk' hm =>
        rename_i O O' i g0 k' t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        by_cases hk1 : k' ≥ 1 ∧ k' - 1 + 3 ≥ M.regLives t1
        · have h1 := M.orientable_limit_genus_general
            [⟨.orient (k' - 1), t1⟩, ⟨.orient (g + 1 - k'), t2⟩] 0 (by simp) (k' - 1) (by dsimp; omega)
          have hkk : k' - 1 + 1 = k' := by omega
          have hsub : g - (k' - 1) = g + 1 - k' := by omega
          refine ⟨_, LVSystem.Step.kindIIA_orient (i := 0) (k := k' - 1) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hkk, hsub] using h1
        · have hk'le : k' ≤ g := by omega
          have h1 := M.orientable_limit_genus_general
            [⟨.orient k', t1⟩, ⟨.orient (g - k'), t2⟩] 1 (by simp) (g - k') (by dsimp; omega)
          have hsub : g - k' + 1 = g + 1 - k' := by omega
          refine ⟨_, LVSystem.Step.kindIIA_orient (i := 0) (k := k') (by simp) hk'le hm, ?_⟩
          simpa [setSurf, hsub] using h1
      | kindIIB1_orient hi hm =>
        rename_i O O' i g0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hgg : g - 1 + 1 = g := by omega
        refine ⟨[⟨.orient (g - 1), t'⟩], ?_, ?_⟩
        · have hst := LVSystem.Step.kindIIB1_orient (i := 0) (g := g - 1) (by simp) hm
          simpa [hgg] using hst
        · have h1 := ih (M.regLives t') (by omega) t' rfl (g - 1) (by omega)
          simpa [hgg] using h1
      | kindIIA_nonOrient hi _ _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIA_mixed_L hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIA_mixed_R hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB1_nonOrient hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB1_toOrient hi _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB2_nonOrient hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB2_toOrient hi _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr

/-- **Theorem 3 Corollary (`Start_p` Orientable Limit Genus):**
For every `p`-spot starting game (`p ≥ 2`), `g(Start_p) ≤ 3 * p - 4`; and `g(Start_1) = 0`. -/
theorem start_orientable_limit_genus (p g : Nat) (hg : g + 4 ≥ 3 * p) :
    GE [⟨.orient g, M.startTopo p⟩] [⟨.orient (g + 1), M.startTopo p⟩] :=
  M.orientable_limit_genus_isolated (M.startTopo p) g (by rw [M.startTopo_lives]; exact hg)

/-! ### Theorem 4: Explicit Non-Orientable Limit Genus Bounds -/

/-- Threshold function for the tight general non-orientable bound: `1` for `L ≤ 4`, `2L - 6` for `L ≥ 5`. -/
def nonOrientGenBound (L : Nat) : Nat :=
  if L ≤ 4 then 1 else 2 * L - 6

/-- **Theorem 4.1 (Tight General Non-Orientable Limit Genus Bound):**
In any position `P` containing region `j` with `L` lives, `P^c ≡ P^(c + 2)` for all
`c ≥ nonOrientGenBound L` (i.e. `c ≥ 1` for `L ≤ 4`, and `c ≥ 2L - 6` for `L ≥ 5`). -/
theorem nonorientable_limit_genus_general_tight :
    ∀ (P : Position M.Topo) (j : Nat) (hj : j < P.length) (c : Nat),
      c ≥ nonOrientGenBound (M.regLives (P[j]).topo) →
      GE (setSurf P j (.nonOrient c)) (setSurf P j (.nonOrient (c + 2))) := by
  suffices hgen : ∀ n (P : Position M.Topo), M.posLives P = n →
      ∀ (j : Nat) (hj : j < P.length) (c : Nat),
        c ≥ nonOrientGenBound (M.regLives (P[j]).topo) →
        GE (setSurf P j (.nonOrient c)) (setSurf P j (.nonOrient (c + 2))) from
    fun P => hgen (M.posLives P) P rfl
  exact LVSystem.strong_ind fun n ih P hn => by
    intro j hj c hc
    by_cases hle4 : M.regLives (P[j]).topo ≤ 4
    · have hc1 : c ≥ 1 := by simp [nonOrientGenBound, hle4] at hc; exact hc
      exact M.four_life_nonOrient_period2 P j hj c hc1 hle4
    have hL5 : M.regLives (P[j]).topo ≥ 5 := by omega
    have hc4 : c ≥ 4 := by simp [nonOrientGenBound, hle4] at hc; omega
    have hbound : c + 6 ≥ 2 * M.regLives (P[j]).topo := by
      simp [nonOrientGenBound, hle4] at hc; omega
    have hmono : ∀ L1 L2, L1 ≤ L2 → nonOrientGenBound L1 ≤ nonOrientGenBound L2 := by
      intro L1 L2 h; unfold nonOrientGenBound; split <;> split <;> omega
    rw [LVSystem.GameEquiv_iff]
    constructor
    · -- Forward: `P^c → P^(c+2)`
      intro P' hstep
      rcases M.step_split_at (s2 := .nonOrient (c + 2)) hj hstep
        (fun Q' j' hj' hlt hle =>
          ih (M.posLives Q') (hn ▸ hlt) Q' rfl j' hj' c (Nat.le_trans (hmono _ _ hle) hc))
        with hExt | ⟨O, t, hi, ht_eq, hP2, hlt, hAct⟩
      · exact hExt
      · rw [hP2]
        generalize hs_eq : Surface.nonOrient c = s_cur at hAct
        cases hAct with
        | kindI hs hm =>
          rename_i O' t'
          cases hs_eq
          have ⟨_, hl, hExt⟩ := M.kindI_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient c, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen c
            (by rw [hQtopo]; exact Nat.le_trans (hmono _ _ (by omega)) hc)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          exact ⟨_, LVSystem.Step.kindI hi (show c + 2 ≥ 1 by omega) hm, h1⟩
        | kindIIA_nonOrient hk1 hk2 hm =>
          rename_i O' c_a k t1 t2
          have hca : c_a = c := (Surface.nonOrient.inj hs_eq).symm
          subst c_a
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] ++ O'.drop j
          let c1 := nonOrientGenBound (M.regLives t1)
          let c2 := nonOrientGenBound (M.regLives t2)
          have hsum_c : c1 + c2 + 1 ≤ c := by
            simp only [c1, c2, nonOrientGenBound]; split <;> split <;> omega
          by_cases hk_ge : k ≥ c1
          · have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen k (by rw [hQtopo]; exact hk_ge)
            simp only [Q, setSurf_decomp_two_L O' hi'] at h1
            have hsub : c + 2 - (k + 2) = c - k := by omega
            refine ⟨_, LVSystem.Step.kindIIA_nonOrient hi (k := k + 2) (by omega) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl (j + 1) hQlen (c - k) (by rw [hQtopo]; omega)
            simp only [Q, setSurf_decomp_two_R O' hi'] at h1
            have hsub : c + 2 - k = c - k + 2 := by omega
            refine ⟨_, LVSystem.Step.kindIIA_nonOrient hi (k := k) hk1 (by omega) hm, ?_⟩
            simpa [hsub] using h1
        | kindIIA_mixed_L hk hm =>
          rename_i O' c_a k t1 t2
          have hca : c_a = c := (Surface.nonOrient.inj hs_eq).symm
          subst c_a
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient k, t1⟩, ⟨.nonOrient (c - 2 * k), t2⟩] ++ O'.drop j
          let c2 := nonOrientGenBound (M.regLives t2)
          by_cases hk1 : k + 3 ≥ M.regLives t1
          · have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := M.orientable_limit_genus_general Q j hQlen k (by rw [hQtopo]; exact hk1)
            simp only [Q, setSurf_decomp_two_L O' hi'] at h1
            have hsub : c + 2 - 2 * (k + 1) = c - 2 * k := by omega
            refine ⟨_, LVSystem.Step.kindIIA_mixed_L hi (k := k + 1) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hc2_le : c - 2 * k ≥ c2 := by simp only [c2, nonOrientGenBound]; split <;> omega
            have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl (j + 1) hQlen (c - 2 * k)
              (by rw [hQtopo]; exact hc2_le)
            simp only [Q, setSurf_decomp_two_R O' hi'] at h1
            have hsub : c + 2 - 2 * k = c - 2 * k + 2 := by omega
            refine ⟨_, LVSystem.Step.kindIIA_mixed_L hi (k := k) (by omega) hm, ?_⟩
            simpa [hsub] using h1
        | kindIIA_mixed_R hk hm =>
          rename_i O' c_a k t1 t2
          have hca : c_a = c := (Surface.nonOrient.inj hs_eq).symm
          subst c_a
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient (c - 2 * k), t1⟩, ⟨.orient k, t2⟩] ++ O'.drop j
          let c1 := nonOrientGenBound (M.regLives t1)
          by_cases hk2 : k + 3 ≥ M.regLives t2
          · have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := M.orientable_limit_genus_general Q (j + 1) hQlen k (by rw [hQtopo]; exact hk2)
            simp only [Q, setSurf_decomp_two_R O' hi'] at h1
            have hsub : c + 2 - 2 * (k + 1) = c - 2 * k := by omega
            refine ⟨_, LVSystem.Step.kindIIA_mixed_R hi (k := k + 1) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hc1_le : c - 2 * k ≥ c1 := by simp only [c1, nonOrientGenBound]; split <;> omega
            have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (c - 2 * k)
              (by rw [hQtopo]; exact hc1_le)
            simp only [Q, setSurf_decomp_two_L O' hi'] at h1
            have hsub : c + 2 - 2 * k = c - 2 * k + 2 := by omega
            refine ⟨_, LVSystem.Step.kindIIA_mixed_R hi (k := k) (by omega) hm, ?_⟩
            simpa [hsub] using h1
        | kindIIB1_nonOrient hc0 hm =>
          rename_i O' c0 t'
          have hc_eq : c = c0 + 2 := Surface.nonOrient.inj hs_eq
          have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient c0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have hc0_ge : c0 ≥ nonOrientGenBound (M.regLives t') := by
            unfold nonOrientGenBound; split <;> omega
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen c0 (by rw [hQtopo]; exact hc0_ge)
          simp only [Q, setSurf_decomp_at O' hi', ← hc_eq] at h1
          exact ⟨_, LVSystem.Step.kindIIB1_nonOrient hi (by omega) hm, h1⟩
        | kindIIB1_toOrient hm =>
          rename_i O' g0 t'
          have hc_eq : c = 2 * g0 + 2 := Surface.nonOrient.inj hs_eq
          have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := M.orientable_limit_genus_general Q j hQlen g0 (by rw [hQtopo]; omega)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          have hce : c + 2 = 2 * (g0 + 1) + 2 := by omega
          refine ⟨_, ?_, h1⟩
          rw [hce]; exact LVSystem.Step.kindIIB1_toOrient hi hm
        | kindIIB2_nonOrient hc0 hm =>
          rename_i O' c0 t'
          have hc_eq : c = c0 + 1 := Surface.nonOrient.inj hs_eq
          have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient c0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have hc0_ge : c0 ≥ nonOrientGenBound (M.regLives t') := by
            unfold nonOrientGenBound; split <;> omega
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen c0 (by rw [hQtopo]; exact hc0_ge)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          have hce : c + 2 = (c0 + 2) + 1 := by omega
          refine ⟨_, ?_, h1⟩
          rw [hce]; exact LVSystem.Step.kindIIB2_nonOrient hi (by omega) hm
        | kindIIB2_toOrient hm =>
          rename_i O' g0 t'
          have hc_eq : c = 2 * g0 + 1 := Surface.nonOrient.inj hs_eq
          have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := M.orientable_limit_genus_general Q j hQlen g0 (by rw [hQtopo]; omega)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          have hce : c + 2 = 2 * (g0 + 1) + 1 := by omega
          refine ⟨_, ?_, h1⟩
          rw [hce]; exact LVSystem.Step.kindIIB2_toOrient hi hm
        | kindIIA_orient _ _ => exact nomatch hs_eq
        | kindIIB1_orient _ => exact nomatch hs_eq
    · -- Backward: `P^(c+2) → P^c`
      intro Q' hstep
      have hsym : ∀ (Q'' : Position M.Topo) (j' : Nat) (hj' : j' < Q''.length),
          M.posLives Q'' < M.posLives P →
          M.regLives (Q''[j']).topo ≤ M.regLives (P[j]).topo →
          GE (setSurf Q'' j' (.nonOrient (c + 2))) (setSurf Q'' j' (.nonOrient c)) :=
        fun Q'' j' hj' hlt hle =>
          M.toLVSystem.GameEquiv_symm
            (ih (M.posLives Q'') (hn ▸ hlt) Q'' rfl j' hj' c (Nat.le_trans (hmono _ _ hle) hc))
      rcases M.step_split_at (s2 := .nonOrient c) hj hstep hsym
        with ⟨P', hP', heq⟩ | ⟨O, t, hi, ht_eq, hP2, hlt, hAct⟩
      · exact ⟨P', hP', M.toLVSystem.GameEquiv_symm heq⟩
      · rw [hP2]
        generalize hs_eq : Surface.nonOrient (c + 2) = s_cur at hAct
        cases hAct with
        | kindI hs hm =>
          rename_i O' t'
          cases hs_eq
          have ⟨_, hl, hExt⟩ := M.kindI_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient (c + 2), t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen c
            (by rw [hQtopo]; exact Nat.le_trans (hmono _ _ (by omega)) hc)
          simp only [Q, setSurf_decomp_at O' hi'] at h1
          exact ⟨_, LVSystem.Step.kindI hi (show c ≥ 1 by omega) hm, h1⟩
        | kindIIA_nonOrient hk1 hk2 hm =>
          rename_i O' c_a k' t1 t2
          have hca : c_a = c + 2 := (Surface.nonOrient.inj hs_eq).symm
          subst c_a
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient k', t1⟩, ⟨.nonOrient (c + 2 - k'), t2⟩] ++ O'.drop j
          let c1 := nonOrientGenBound (M.regLives t1)
          let c2 := nonOrientGenBound (M.regLives t2)
          have hsum_c : c1 + c2 + 1 ≤ c := by
            simp only [c1, c2, nonOrientGenBound]; split <;> split <;> omega
          have hc1_pos : c1 ≥ 1 := by simp only [c1, nonOrientGenBound]; split <;> omega
          have hc2_pos : c2 ≥ 1 := by simp only [c2, nonOrientGenBound]; split <;> omega
          by_cases hk_ge : k' ≥ c1 + 2
          · have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (k' - 2) (by rw [hQtopo]; omega)
            have hkk : k' - 2 + 2 = k' := by omega
            have hsub : c - (k' - 2) = c + 2 - k' := by omega
            simp only [Q, setSurf_decomp_two_L O' hi', hkk] at h1
            refine ⟨_, LVSystem.Step.kindIIA_nonOrient hi (k := k' - 2) (by omega) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl (j + 1) hQlen (c - k') (by rw [hQtopo]; omega)
            have hsub : c - k' + 2 = c + 2 - k' := by omega
            simp only [Q, setSurf_decomp_two_R O' hi', hsub] at h1
            exact ⟨_, LVSystem.Step.kindIIA_nonOrient hi (k := k') hk1 (by omega) hm, h1⟩
        | kindIIA_mixed_L hk' hm =>
          rename_i O' c_a k' t1 t2
          have hca : c_a = c + 2 := (Surface.nonOrient.inj hs_eq).symm
          subst c_a
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient k', t1⟩, ⟨.nonOrient (c + 2 - 2 * k'), t2⟩] ++ O'.drop j
          let c2 := nonOrientGenBound (M.regLives t2)
          by_cases hk1 : k' ≥ 1 ∧ k' - 1 + 3 ≥ M.regLives t1
          · have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := M.orientable_limit_genus_general Q j hQlen (k' - 1) (by rw [hQtopo]; omega)
            have hkk : k' - 1 + 1 = k' := by omega
            have hsub : c - 2 * (k' - 1) = c + 2 - 2 * k' := by omega
            simp only [Q, setSurf_decomp_two_L O' hi', hkk] at h1
            refine ⟨_, LVSystem.Step.kindIIA_mixed_L hi (k := k' - 1) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hc2_le : c - 2 * k' ≥ c2 := by simp only [c2, nonOrientGenBound]; split <;> omega
            have hc2_pos : c2 ≥ 1 := by simp only [c2, nonOrientGenBound]; split <;> omega
            have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl (j + 1) hQlen (c - 2 * k')
              (by rw [hQtopo]; exact hc2_le)
            have hsub : c - 2 * k' + 2 = c + 2 - 2 * k' := by omega
            simp only [Q, setSurf_decomp_two_R O' hi', hsub] at h1
            exact ⟨_, LVSystem.Step.kindIIA_mixed_L hi (k := k') (by omega) hm, h1⟩
        | kindIIA_mixed_R hk' hm =>
          rename_i O' c_a k' t1 t2
          have hca : c_a = c + 2 := (Surface.nonOrient.inj hs_eq).symm
          subst c_a
          have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient (c + 2 - 2 * k'), t1⟩, ⟨.orient k', t2⟩] ++ O'.drop j
          let c1 := nonOrientGenBound (M.regLives t1)
          by_cases hk2 : k' ≥ 1 ∧ k' - 1 + 3 ≥ M.regLives t2
          · have hQlen : j + 1 < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j + 1]'hQlen).topo = M.regLives t2 := by
              simp only [Q, getElem_decomp_two_R O' hi']
            have h1 := M.orientable_limit_genus_general Q (j + 1) hQlen (k' - 1) (by rw [hQtopo]; omega)
            have hkk : k' - 1 + 1 = k' := by omega
            have hsub : c - 2 * (k' - 1) = c + 2 - 2 * k' := by omega
            simp only [Q, setSurf_decomp_two_R O' hi', hkk] at h1
            refine ⟨_, LVSystem.Step.kindIIA_mixed_R hi (k := k' - 1) (by omega) hm, ?_⟩
            simpa [hsub] using h1
          · have hc1_le : c - 2 * k' ≥ c1 := by simp only [c1, nonOrientGenBound]; split <;> omega
            have hc1_pos : c1 ≥ 1 := by simp only [c1, nonOrientGenBound]; split <;> omega
            have hQlen : j < Q.length := by
              simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
            have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t1 := by
              simp only [Q, getElem_decomp_two_L O' hi']
            have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (c - 2 * k')
              (by rw [hQtopo]; exact hc1_le)
            have hsub : c - 2 * k' + 2 = c + 2 - 2 * k' := by omega
            simp only [Q, setSurf_decomp_two_L O' hi', hsub] at h1
            exact ⟨_, LVSystem.Step.kindIIA_mixed_R hi (k := k') (by omega) hm, h1⟩
        | kindIIB1_nonOrient hc0 hm =>
          rename_i O' c0 t'
          have hc_eq : c0 = c := by have := Surface.nonOrient.inj hs_eq; omega
          subst c0
          have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient c, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have hcm2 : c - 2 ≥ nonOrientGenBound (M.regLives t') := by
            unfold nonOrientGenBound; split <;> omega
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (c - 2) (by rw [hQtopo]; exact hcm2)
          have hcc : c - 2 + 2 = c := by omega
          simp only [Q, setSurf_decomp_at O' hi', hcc] at h1
          refine ⟨_, ?_, h1⟩
          have hst := LVSystem.Step.kindIIB1_nonOrient (c := c - 2) hi (by omega) hm
          simpa [hcc] using hst
        | kindIIB1_toOrient hm =>
          rename_i O' g0 t'
          have hc_eq : c + 2 = 2 * g0 + 2 := Surface.nonOrient.inj hs_eq
          have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := M.orientable_limit_genus_general Q j hQlen (g0 - 1) (by rw [hQtopo]; omega)
          have hgg : g0 - 1 + 1 = g0 := by omega
          simp only [Q, setSurf_decomp_at O' hi', hgg] at h1
          have hce : c = 2 * (g0 - 1) + 2 := by omega
          refine ⟨_, ?_, h1⟩
          rw [hce]; exact LVSystem.Step.kindIIB1_toOrient hi hm
        | kindIIB2_nonOrient hc0 hm =>
          rename_i O' c0 t'
          have hc_eq : c0 = c + 1 := by have := Surface.nonOrient.inj hs_eq; omega
          subst c0
          have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.nonOrient (c + 1), t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have hcm1 : c - 1 ≥ nonOrientGenBound (M.regLives t') := by
            unfold nonOrientGenBound; split <;> omega
          have h1 := ih (M.posLives Q) (hn ▸ hlt) Q rfl j hQlen (c - 1) (by rw [hQtopo]; exact hcm1)
          have hcc : c - 1 + 2 = c + 1 := by omega
          have hcc1 : c - 1 + 1 = c := by omega
          simp only [Q, setSurf_decomp_at O' hi', hcc] at h1
          refine ⟨_, ?_, h1⟩
          have hst := LVSystem.Step.kindIIB2_nonOrient (c := c - 1) hi (by omega) hm
          simpa [hcc1] using hst
        | kindIIB2_toOrient hm =>
          rename_i O' g0 t'
          have hc_eq : c + 2 = 2 * g0 + 1 := Surface.nonOrient.inj hs_eq
          have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
          have hi' : j ≤ O'.length := by rw [M.extUpdate_len hExt]; exact hi
          let Q := O'.take j ++ [⟨.orient g0, t'⟩] ++ O'.drop j
          have hQlen : j < Q.length := by
            simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega
          have hQtopo : M.regLives (Q[j]'hQlen).topo = M.regLives t' := by
            simp only [Q, getElem_decomp_at O' hi']
          have h1 := M.orientable_limit_genus_general Q j hQlen (g0 - 1) (by rw [hQtopo]; omega)
          have hgg : g0 - 1 + 1 = g0 := by omega
          simp only [Q, setSurf_decomp_at O' hi', hgg] at h1
          have hce : c = 2 * (g0 - 1) + 1 := by omega
          refine ⟨_, ?_, h1⟩
          rw [hce]; exact LVSystem.Step.kindIIB2_toOrient hi hm
        | kindIIA_orient _ _ => exact nomatch hs_eq
        | kindIIB1_orient _ => exact nomatch hs_eq

/-- **Theorem 4.1 (Headline General Multi-Region Non-Orientable Limit Genus Bound):**
`c(R) = 1` for `L ≤ 3`, and `c(R) ≤ 2L - 4` for all `L ≥ 4`. -/
theorem nonorientable_limit_genus_general
    (P : Position M.Topo) (j : Nat) (hj : j < P.length) (c : Nat)
    (hc1 : c ≥ 1) (hc : M.regLives (P[j]).topo ≥ 4 → c + 4 ≥ 2 * M.regLives (P[j]).topo) :
    GE (setSurf P j (.nonOrient c)) (setSurf P j (.nonOrient (c + 2))) := by
  apply M.nonorientable_limit_genus_general_tight P j hj c
  unfold nonOrientGenBound
  split <;> omega

/-- **Theorem 4.2 (Isolated Single-Region Non-Orientable Limit Genus Bound):**
For every isolated region `t` with `L` lives, `P^c ≡ P^(c + 2)` for all `c ≥ 1` with
`L ≥ 4 → c ≥ 2L - 7` (equivalently `c + 7 ≥ 2L`). -/
theorem nonorientable_limit_genus_isolated :
    ∀ (t : M.Topo) (c : Nat),
      c ≥ 1 → (M.regLives t ≥ 4 → c + 7 ≥ 2 * M.regLives t) →
      GE [⟨.nonOrient c, t⟩] [⟨.nonOrient (c + 2), t⟩] := by
  suffices hgen : ∀ n (t : M.Topo), M.regLives t = n →
      ∀ (c : Nat), c ≥ 1 → (M.regLives t ≥ 4 → c + 7 ≥ 2 * M.regLives t) →
        GE [⟨.nonOrient c, t⟩] [⟨.nonOrient (c + 2), t⟩] from
    fun t => hgen (M.regLives t) t rfl
  exact LVSystem.strong_ind fun n ih t hn => by
    intro c hc1 hc
    by_cases hle4 : M.regLives t ≤ 4
    · exact M.isolated_four_universal_invariance hle4 hc1 (show c + 2 ≥ 1 by omega)
    have hL5 : M.regLives t ≥ 5 := by omega
    have hbound : c + 7 ≥ 2 * M.regLives t := hc (by omega)
    have hc3 : c ≥ 3 := by omega
    rw [LVSystem.GameEquiv_iff]
    constructor
    · -- Forward: `P^c → P^(c+2)`
      intro P' hstep
      generalize hsrc : ([⟨.nonOrient c, t⟩] : Position M.Topo) = src at hstep
      cases hstep with
      | kindI hi _ hm =>
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindI_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        exact ⟨_, LVSystem.Step.kindI (i := 0) (by simp) (show c + 2 ≥ 1 by omega) hm,
          ih (M.regLives _) (by omega) _ rfl c hc1 (by intro _; omega)⟩
      | kindIIA_nonOrient hi hk1 hk2 hm =>
        rename_i O O' i c0 k t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        let c1 := nonOrientGenBound (M.regLives t1)
        let c2 := nonOrientGenBound (M.regLives t2)
        by_cases h1le3 : M.regLives t1 ≤ 3
        · have h1 := M.three_life_invariant
            [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] 0 (by simp)
            (.nonOrient k) (.nonOrient (k + 2)) hk1 (show k + 2 ≥ 1 by omega) h1le3
          have hsub : c + 2 - (k + 2) = c - k := by omega
          refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k + 2) (by simp)
            (by omega) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
        · by_cases h2le3 : M.regLives t2 ≤ 3
          · have h1 := M.three_life_invariant
              [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] 1 (by simp)
              (.nonOrient (c - k)) (.nonOrient (c - k + 2)) (show c - k ≥ 1 by omega) (show c - k + 2 ≥ 1 by omega) h2le3
            have hsub : c + 2 - k = c - k + 2 := by omega
            refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k) (by simp)
              hk1 (by omega) hm, ?_⟩
            simpa [setSurf, hsub] using h1
          · have hsum_c : c1 + c2 + 1 ≤ c := by
              simp only [c1, c2, nonOrientGenBound]; split <;> split <;> omega
            by_cases hk_ge : k ≥ c1
            · have h1 := M.nonorientable_limit_genus_general_tight
                [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] 0 (by simp) k hk_ge
              have hsub : c + 2 - (k + 2) = c - k := by omega
              refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k + 2) (by simp)
                (by omega) (by omega) hm, ?_⟩
              simpa [setSurf, hsub] using h1
            · have h1 := M.nonorientable_limit_genus_general_tight
                [⟨.nonOrient k, t1⟩, ⟨.nonOrient (c - k), t2⟩] 1 (by simp) (c - k) (by dsimp; omega)
              have hsub : c + 2 - k = c - k + 2 := by omega
              refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k) (by simp)
                hk1 (by omega) hm, ?_⟩
              simpa [setSurf, hsub] using h1
      | kindIIA_mixed_L hi hk hm =>
        rename_i O O' i c0 k t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        let c2 := nonOrientGenBound (M.regLives t2)
        by_cases hk1 : k + 3 ≥ M.regLives t1
        · have h1 := M.orientable_limit_genus_general
            [⟨.orient k, t1⟩, ⟨.nonOrient (c - 2 * k), t2⟩] 0 (by simp) k hk1
          have hsub : c + 2 - 2 * (k + 1) = c - 2 * k := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_L (i := 0) (k := k + 1) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
        · have hc2_le : c - 2 * k ≥ c2 := by
            simp only [c2, nonOrientGenBound]; split <;> omega
          have h1 := M.nonorientable_limit_genus_general_tight
            [⟨.orient k, t1⟩, ⟨.nonOrient (c - 2 * k), t2⟩] 1 (by simp) (c - 2 * k) hc2_le
          have hsub : c + 2 - 2 * k = c - 2 * k + 2 := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_L (i := 0) (k := k) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
      | kindIIA_mixed_R hi hk hm =>
        rename_i O O' i c0 k t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        let c1 := nonOrientGenBound (M.regLives t1)
        by_cases hk2 : k + 3 ≥ M.regLives t2
        · have h1 := M.orientable_limit_genus_general
            [⟨.nonOrient (c - 2 * k), t1⟩, ⟨.orient k, t2⟩] 1 (by simp) k hk2
          have hsub : c + 2 - 2 * (k + 1) = c - 2 * k := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_R (i := 0) (k := k + 1) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
        · have hc1_le : c - 2 * k ≥ c1 := by
            simp only [c1, nonOrientGenBound]; split <;> omega
          have h1 := M.nonorientable_limit_genus_general_tight
            [⟨.nonOrient (c - 2 * k), t1⟩, ⟨.orient k, t2⟩] 0 (by simp) (c - 2 * k) hc1_le
          have hsub : c + 2 - 2 * k = c - 2 * k + 2 := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_R (i := 0) (k := k) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
      | kindIIB1_nonOrient hi hc0 hm =>
        rename_i O O' i c0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        exact ⟨_, LVSystem.Step.kindIIB1_nonOrient (i := 0) (by simp) (by omega) hm,
          ih (M.regLives t') (by omega) t' rfl c0 hc0 (by omega)⟩
      | kindIIB1_toOrient hi hm =>
        rename_i O O' i g0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hce : 2 * g0 + 2 + 2 = 2 * (g0 + 1) + 2 := by omega
        refine ⟨_, ?_, M.orientable_limit_genus_isolated t' g0 (by omega)⟩
        rw [hce]; exact LVSystem.Step.kindIIB1_toOrient (i := 0) (by simp) hm
      | kindIIB2_nonOrient hi hc0 hm =>
        rename_i O O' i c0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hce : c0 + 1 + 2 = (c0 + 2) + 1 := by omega
        refine ⟨_, ?_, ih (M.regLives t') (by omega) t' rfl c0 hc0 (by omega)⟩
        rw [hce]; exact LVSystem.Step.kindIIB2_nonOrient (i := 0) (by simp) (by omega) hm
      | kindIIB2_toOrient hi hm =>
        rename_i O O' i g0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hce : 2 * g0 + 1 + 2 = 2 * (g0 + 1) + 1 := by omega
        refine ⟨_, ?_, M.orientable_limit_genus_isolated t' g0 (by omega)⟩
        rw [hce]; exact LVSystem.Step.kindIIB2_toOrient (i := 0) (by simp) hm
      | kindIIA_orient hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB1_orient hi _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
    · -- Backward: `P^(c+2) → P^c`
      intro Q' hstep
      generalize hsrc : ([⟨.nonOrient (c + 2), t⟩] : Position M.Topo) = src at hstep
      cases hstep with
      | kindI hi _ hm =>
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindI_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        exact ⟨_, LVSystem.Step.kindI (i := 0) (by simp) hc1 hm,
          ih (M.regLives _) (by omega) _ rfl c hc1 (by omega)⟩
      | kindIIA_nonOrient hi hk1 hk2 hm =>
        rename_i O O' i c0 k' t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        let c1 := nonOrientGenBound (M.regLives t1)
        let c2 := nonOrientGenBound (M.regLives t2)
        by_cases h1le3 : M.regLives t1 ≤ 3
        · by_cases hk3 : k' ≥ 3
          · have h1 := M.three_life_invariant
              [⟨.nonOrient (k' - 2), t1⟩, ⟨.nonOrient (c + 2 - k'), t2⟩] 0 (by simp)
              (.nonOrient (k' - 2)) (.nonOrient k') (show k' - 2 ≥ 1 by omega) hk1 h1le3
            have hsub : c - (k' - 2) = c + 2 - k' := by omega
            refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k' - 2) (by simp)
              (by omega) (by omega) hm, ?_⟩
            simpa [setSurf, hsub] using h1
          · by_cases hk2eq : k' = 2
            · -- `k' = 2`: `P^2 + P^c` matched on `P^c` by II.A.(c) L with `k = 0` (`T^0 + P^c`)!
              subst hk2eq
              obtain ⟨t1', t2', O'', hm', heq'⟩ :=
                M.kindIIA_match_mixed_L (i := 0) (s1 := .orient 0) (s2 := .nonOrient c)
                  (by simp) trivial hc1 hm h1le3
              have ⟨_, _, _, _, hExt'⟩ := M.kindIIA_lives hm'
              have hO'' := M.extUpdate_nil hExt'; subst hO''
              have hswap := M.three_life_invariant
                [⟨.orient 0, t1⟩, ⟨.nonOrient c, t2⟩] 0 (by simp)
                (.orient 0) (.nonOrient 2) trivial (show 2 ≥ 1 by omega) h1le3
              have hsub : c + 2 - 2 = c := by omega
              refine ⟨[⟨.orient 0, t1'⟩, ⟨.nonOrient c, t2'⟩], ?_, ?_⟩
              · have hst := LVSystem.Step.kindIIA_mixed_L (i := 0) (c := c) (k := 0)
                  (by simp) (by omega) hm'
                simpa using hst
              · simp only [setSurf] at hswap
                simpa [hsub] using M.toLVSystem.GameEquiv_trans (M.toLVSystem.GameEquiv_symm heq') hswap
            · -- `k' = 1`: `P^1 + P^(c+1)` matched on `P^c` by `P^1 + P^(c-1)` since `c - 1 ≥ c2`!
              have hk1eq : k' = 1 := by omega
              subst hk1eq
              have hcm1 : c - 1 ≥ c2 := by simp only [c2, nonOrientGenBound]; split <;> omega
              have h1 := M.nonorientable_limit_genus_general_tight
                [⟨.nonOrient 1, t1⟩, ⟨.nonOrient (c - 1), t2⟩] 1 (by simp) (c - 1) hcm1
              have hsub : c - 1 + 2 = c + 2 - 1 := by omega
              refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := 1) (by simp)
                (by omega) (by omega) hm, ?_⟩
              simpa [setSurf, hsub] using h1
        · by_cases h2le3 : M.regLives t2 ≤ 3
          · by_cases hkc : k' ≤ c - 1
            · have h1 := M.three_life_invariant
                [⟨.nonOrient k', t1⟩, ⟨.nonOrient (c - k'), t2⟩] 1 (by simp)
                (.nonOrient (c - k')) (.nonOrient (c + 2 - k')) (show c - k' ≥ 1 by omega) (show c + 2 - k' ≥ 1 by omega) h2le3
              refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k') (by simp)
                hk1 (by omega) hm, ?_⟩
              simpa [setSurf] using h1
            · by_cases hkceq : k' = c
              · -- `k' = c`: `P^c + P^2` matched on `P^c` by II.A.(c) R with `k = 0` (`P^c + T^0`)!
                rw [hkceq]
                obtain ⟨t1', t2', O'', hm', heq'⟩ :=
                  M.kindIIA_match_mixed_R (i := 0) (s1 := .nonOrient c) (s2 := .orient 0)
                    (by simp) hc1 trivial hm h2le3
                have ⟨_, _, _, _, hExt'⟩ := M.kindIIA_lives hm'
                have hO'' := M.extUpdate_nil hExt'; subst hO''
                have hswap := M.three_life_invariant
                  [⟨.nonOrient c, t1⟩, ⟨.orient 0, t2⟩] 1 (by simp)
                  (.orient 0) (.nonOrient 2) trivial (show 2 ≥ 1 by omega) h2le3
                have hsub : c + 2 - c = 2 := by omega
                refine ⟨[⟨.nonOrient c, t1'⟩, ⟨.orient 0, t2'⟩], ?_, ?_⟩
                · have hst := LVSystem.Step.kindIIA_mixed_R (i := 0) (c := c) (k := 0)
                    (by simp) (by omega) hm'
                  simpa using hst
                · simp only [setSurf] at hswap
                  simpa [hsub] using M.toLVSystem.GameEquiv_trans (M.toLVSystem.GameEquiv_symm heq') hswap
              · -- `k' = c + 1`: `P^(c+1) + P^1` matched on `P^c` by `P^(c-1) + P^1` since `c - 1 ≥ c1`!
                have hkc1 : k' = c + 1 := by omega
                subst hkc1
                have hcm1 : c - 1 ≥ c1 := by simp only [c1, nonOrientGenBound]; split <;> omega
                have h1 := M.nonorientable_limit_genus_general_tight
                  [⟨.nonOrient (c - 1), t1⟩, ⟨.nonOrient 1, t2⟩] 0 (by simp) (c - 1) hcm1
                have hsub1 : c - 1 + 2 = c + 1 := by omega
                have hsub2 : c - (c - 1) = 1 := by omega
                have hsub3 : c + 2 - (c + 1) = 1 := by omega
                refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := c - 1) (by simp)
                  (by omega) (by omega) hm, ?_⟩
                simpa [setSurf, hsub1, hsub2, hsub3] using h1
          · have hsum_c : c1 + c2 + 1 ≤ c := by
              simp only [c1, c2, nonOrientGenBound]; split <;> split <;> omega
            have hc1_pos : c1 ≥ 1 := by simp only [c1, nonOrientGenBound]; split <;> omega
            have hc2_pos : c2 ≥ 1 := by simp only [c2, nonOrientGenBound]; split <;> omega
            by_cases hk_ge : k' ≥ c1 + 2
            · have h1 := M.nonorientable_limit_genus_general_tight
                [⟨.nonOrient (k' - 2), t1⟩, ⟨.nonOrient (c + 2 - k'), t2⟩] 0 (by simp) (k' - 2)
                (by dsimp; omega)
              have hkk : k' - 2 + 2 = k' := by omega
              have hsub : c - (k' - 2) = c + 2 - k' := by omega
              refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k' - 2) (by simp)
                (by omega) (by omega) hm, ?_⟩
              simpa [setSurf, hkk, hsub] using h1
            · have h1 := M.nonorientable_limit_genus_general_tight
                [⟨.nonOrient k', t1⟩, ⟨.nonOrient (c - k'), t2⟩] 1 (by simp) (c - k') (by dsimp; omega)
              have hsub : c - k' + 2 = c + 2 - k' := by omega
              refine ⟨_, LVSystem.Step.kindIIA_nonOrient (i := 0) (k := k') (by simp)
                hk1 (by omega) hm, ?_⟩
              simpa [setSurf, hsub] using h1
      | kindIIA_mixed_L hi hk' hm =>
        rename_i O O' i c0 k' t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        let c2 := nonOrientGenBound (M.regLives t2)
        by_cases hk1 : k' ≥ 1 ∧ k' - 1 + 3 ≥ M.regLives t1
        · have h1 := M.orientable_limit_genus_general
            [⟨.orient (k' - 1), t1⟩, ⟨.nonOrient (c + 2 - 2 * k'), t2⟩] 0 (by simp) (k' - 1)
            (by dsimp; omega)
          have hkk : k' - 1 + 1 = k' := by omega
          have hsub : c - 2 * (k' - 1) = c + 2 - 2 * k' := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_L (i := 0) (k := k' - 1) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hkk, hsub] using h1
        · have hc2_le : c - 2 * k' ≥ c2 := by
            simp only [c2, nonOrientGenBound]; split <;> omega
          have hc2_pos : c2 ≥ 1 := by simp only [c2, nonOrientGenBound]; split <;> omega
          have h1 := M.nonorientable_limit_genus_general_tight
            [⟨.orient k', t1⟩, ⟨.nonOrient (c - 2 * k'), t2⟩] 1 (by simp) (c - 2 * k') hc2_le
          have hsub : c - 2 * k' + 2 = c + 2 - 2 * k' := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_L (i := 0) (k := k') (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
      | kindIIA_mixed_R hi hk' hm =>
        rename_i O O' i c0 k' t0 t1 t2
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl1, hl2, hsum, hExt⟩ := M.kindIIA_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        let c1 := nonOrientGenBound (M.regLives t1)
        by_cases hk2 : k' ≥ 1 ∧ k' - 1 + 3 ≥ M.regLives t2
        · have h1 := M.orientable_limit_genus_general
            [⟨.nonOrient (c + 2 - 2 * k'), t1⟩, ⟨.orient (k' - 1), t2⟩] 1 (by simp) (k' - 1)
            (by dsimp; omega)
          have hkk : k' - 1 + 1 = k' := by omega
          have hsub : c - 2 * (k' - 1) = c + 2 - 2 * k' := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_R (i := 0) (k := k' - 1) (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hkk, hsub] using h1
        · have hc1_le : c - 2 * k' ≥ c1 := by
            simp only [c1, nonOrientGenBound]; split <;> omega
          have hc1_pos : c1 ≥ 1 := by simp only [c1, nonOrientGenBound]; split <;> omega
          have h1 := M.nonorientable_limit_genus_general_tight
            [⟨.nonOrient (c - 2 * k'), t1⟩, ⟨.orient k', t2⟩] 0 (by simp) (c - 2 * k') hc1_le
          have hsub : c - 2 * k' + 2 = c + 2 - 2 * k' := by omega
          refine ⟨_, LVSystem.Step.kindIIA_mixed_R (i := 0) (k := k') (by simp) (by omega) hm, ?_⟩
          simpa [setSurf, hsub] using h1
      | kindIIB1_nonOrient hi hc0 hm =>
        rename_i O O' i c0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0; cases hr
        have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hcc : c - 2 + 2 = c := by omega
        refine ⟨[⟨.nonOrient (c - 2), t'⟩], ?_, ?_⟩
        · have hst := LVSystem.Step.kindIIB1_nonOrient (i := 0) (c := c - 2) (by simp) (by omega) hm
          simpa [hcc] using hst
        · have h1 := ih (M.regLives t') (by omega) t' rfl (c - 2) (by omega) (by intro _; omega)
          simpa [hcc] using h1
      | kindIIB1_toOrient hi hm =>
        rename_i O O' i g0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0
        have ⟨hsurf, hteq⟩ := Region.mk.inj hr
        subst hteq
        have hc_eq : 2 * g0 + 2 = c + 2 := Surface.nonOrient.inj hsurf
        have ⟨_, hl, hExt⟩ := M.kindIIB1_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hce : c = 2 * (g0 - 1) + 2 := by omega
        have hgg : g0 - 1 + 1 = g0 := by omega
        refine ⟨[⟨.orient (g0 - 1), t'⟩], ?_, ?_⟩
        · rw [hce]; exact LVSystem.Step.kindIIB1_toOrient (i := 0) (by simp) hm
        · have h1 := M.orientable_limit_genus_isolated t' (g0 - 1) (by omega)
          simpa [hgg] using h1
      | kindIIB2_nonOrient hi hc0 hm =>
        rename_i O O' i c0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0
        have ⟨hsurf, hteq⟩ := Region.mk.inj hr
        subst hteq
        have hc_eq : c0 + 1 = c + 2 := Surface.nonOrient.inj hsurf
        have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hcc1 : c - 1 + 1 = c := by omega
        have hcc2 : c - 1 + 2 = c0 := by omega
        refine ⟨[⟨.nonOrient (c - 1), t'⟩], ?_, ?_⟩
        · have hst := LVSystem.Step.kindIIB2_nonOrient (i := 0) (c := c - 1) (by simp) (by omega) hm
          simpa [hcc1] using hst
        · have h1 := ih (M.regLives t') (by omega) t' rfl (c - 1) (by omega) (by intro _; omega)
          simpa [hcc2] using h1
      | kindIIB2_toOrient hi hm =>
        rename_i O O' i g0 t0 t'
        have ⟨hO, hi0, hr⟩ := single_decomp hi hsrc.symm
        subst hO; subst hi0
        have ⟨hsurf, hteq⟩ := Region.mk.inj hr
        subst hteq
        have hc_eq : 2 * g0 + 1 = c + 2 := Surface.nonOrient.inj hsurf
        have ⟨_, hl, hExt⟩ := M.kindIIB2_lives hm
        have hO' := M.extUpdate_nil hExt; subst hO'
        have hce : c = 2 * (g0 - 1) + 1 := by omega
        have hgg : g0 - 1 + 1 = g0 := by omega
        refine ⟨[⟨.orient (g0 - 1), t'⟩], ?_, ?_⟩
        · rw [hce]; exact LVSystem.Step.kindIIB2_toOrient (i := 0) (by simp) hm
        · have h1 := M.orientable_limit_genus_isolated t' (g0 - 1) (by omega)
          simpa [hgg] using h1
      | kindIIA_orient hi _ _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr
      | kindIIB1_orient hi _ => have ⟨_, _, hr⟩ := single_decomp hi hsrc.symm; cases hr

/-- **Theorem 4 Corollary (`Start_p` Non-Orientable Limit Genus):**
For every `p`-spot starting game (`p ≥ 2`), `c(Start_p) ≤ 6 * p - 7`; and `c(Start_1) = 1`. -/
theorem start_nonorientable_limit_genus (p c : Nat) (hc1 : c ≥ 1)
    (hc : p ≥ 2 → c + 7 ≥ 6 * p) :
    GE [⟨.nonOrient c, M.startTopo p⟩] [⟨.nonOrient (c + 2), M.startTopo p⟩] :=
  M.nonorientable_limit_genus_isolated (M.startTopo p) c hc1
    (by rw [M.startTopo_lives]; intro h; have := hc (by omega); omega)

end SurfaceSproutsModel
end Sprouts.SurfaceLimitGenus

