/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Sprouts.SingleBoundaryPeriod3

/-!
# Length-3/2 Sprouts Chains: Unconditional Normal & Misère Solution + Degree Sharpness

Zero-dependency Lean 4 formalization of **Theorem 1** from the Sprouts Conjecture study:
1. Exact closed 3-family transition system for length-3/2 single-boundary Sprouts chains
   `T_0(r) = (3^r)`, `T_1(r) = (2, 3^(r-1))`, and `T_2(r) = (2, 3^(r-2), 2)` (`r ≥ 1`).
2. **Fixed-Parity Play-Length Invariant (`chain_fixed_parity`):** Every legal terminal play from
   any disjoint union of valid chains has fixed length parity (`k % 2 = posParity P`).
3. **Exact Normal Nimbers (`T0_normal_nimber`, `T1_normal_nimber`, `T2_normal_nimber`):**
   For all `r ≥ 1`, `G(T_0(r)) = G(T_2(r)) = (r - 1) % 2` and `G(T_1(r)) = r % 2`.
4. **Exact Misère Outcomes (`T0_misere_outcome`, `T1_misere_outcome`, `T2_misere_outcome`):**
   For all `r ≥ 1`, `P_1` wins Misère `T_0(r)` (and `T_2(r)`) iff `r` is odd, and wins Misère
   `T_1(r)` iff `r` is even.
5. **Degree-2 Sharpness Counterexample (`thm_S6_degree_sharpness`):** Pure kernel-verified
   (`decide`, zero `ofReduceBool`) proof that the 6-region degree-3 double-star
   `S_6 = [(1,2,3), (1,4,5), (2,0,0), (3,0,0), (4,0,0), (5,0,0)]` has exact Sprague–Grundy
   nimber `2 ∉ {0, 1}`.
-/

namespace Sprouts.Length32Chains

open Sprouts.SingleBoundaryPeriod3

/-! ### 1. Closed 3-Family Chain Transition System (`T0, T1, T2`) -/

/-- A single connected component in the closed `{T_0, T_1, T_2}` chain system:
- `t0 r` (`r ≥ 1`): chain of `r` length-3 faces (`T_0(1) = F_3`).
- `t1 r` (`r ≥ 1`): chain of one length-2 face and `r - 1` length-3 faces (`T_1(1) = F_2`).
- `t2 r` (`r ≥ 1`): chain of two length-2 endpoints and `r - 2` length-3 internal faces (`T_2(1) = F_1`). -/
inductive ChainComp : Type where
  | t0 (r : Nat)
  | t1 (r : Nat)
  | t2 (r : Nat)
  deriving DecidableEq, Repr

/-- Validity invariant: every chain component has `r ≥ 1`. -/
def ChainComp.valid : ChainComp → Prop
  | .t0 r => r ≥ 1
  | .t1 r => r ≥ 1
  | .t2 r => r ≥ 1

abbrev ChainPos := List ChainComp

def ChainPos.valid (P : ChainPos) : Prop := ∀ c ∈ P, c.valid

/-- Total boundary length of a single chain component (strictly decreases on every move). -/
def compWeight : ChainComp → Nat
  | .t0 r => 3 * r
  | .t1 r => 3 * r - 1
  | .t2 r => 3 * r - 2

def posWeight : ChainPos → Nat
  | [] => 0
  | c :: cs => compWeight c + posWeight cs

/-- Fixed play-length parity of a single chain component (`r ≥ 1`). -/
def compParity : ChainComp → Nat
  | .t0 r => (r - 1) % 2
  | .t1 r => r % 2
  | .t2 r => (r - 1) % 2

def posParitySum : ChainPos → Nat
  | [] => 0
  | c :: cs => compParity c + posParitySum cs

def posParity (P : ChainPos) : Nat := posParitySum P % 2

/-- Exact single-component legal moves in `{T_0, T_1, T_2}`:
every move in a length-3 face `(x, y, z)` shrinks it to `(0, z)`, and every move in a length-2
face `(x, y)` kills both `x` and `y` and deletes the face. -/
inductive ChainStep : ChainComp → List ChainComp → Prop where
  | t2_end {r : Nat} (hr : r ≥ 2) :
      ChainStep (.t2 r) [.t2 (r - 1)]
  | t2_mid_ee {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t2 r) [.t1 1, .t2 (i - 1), .t2 (r - i)]
  | t2_mid_eL0 {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t2 r) [.t2 (i - 1), .t2 (r - i + 1)]
  | t2_mid_eR0 {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t2 r) [.t2 i, .t2 (r - i)]
  | t1_base :
      ChainStep (.t1 1) []
  | t1_endL {r : Nat} (hr : r ≥ 2) :
      ChainStep (.t1 r) [.t1 (r - 1)]
  | t1_endR_00 {r : Nat} (hr : r ≥ 2) :
      ChainStep (.t1 r) [.t2 r]
  | t1_endR_e0 {r : Nat} (hr : r ≥ 2) :
      ChainStep (.t1 r) [.t1 1, .t2 (r - 1)]
  | t1_mid_ee {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t1 r) [.t1 1, .t2 (i - 1), .t1 (r - i)]
  | t1_mid_eL0 {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t1 r) [.t2 (i - 1), .t1 (r - i + 1)]
  | t1_mid_eR0 {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t1 r) [.t2 i, .t1 (r - i)]
  | t0_base :
      ChainStep (.t0 1) [.t1 1]
  | t0_end_00 {r : Nat} (hr : r ≥ 2) :
      ChainStep (.t0 r) [.t1 r]
  | t0_end_e0 {r : Nat} (hr : r ≥ 2) :
      ChainStep (.t0 r) [.t1 1, .t1 (r - 1)]
  | t0_mid_ee {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t0 r) [.t1 1, .t1 (i - 1), .t1 (r - i)]
  | t0_mid_eL0 {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t0 r) [.t1 (i - 1), .t1 (r - i + 1)]
  | t0_mid_eR0 {r i : Nat} (hi : 2 ≤ i) (hir : i ≤ r - 1) :
      ChainStep (.t0 r) [.t1 i, .t1 (r - i)]

/-- Disjunctive-sum move relation on `ChainPos`. -/
inductive PosStep : ChainPos → ChainPos → Prop where
  | step (pre suf : ChainPos) (c : ChainComp) (cs : List ChainComp) (h : ChainStep c cs) :
      PosStep (pre ++ c :: suf) (pre ++ cs ++ suf)

/-! ### 2. Termination, Validity Preservation, and Exact Parity Flip -/

private theorem posWeight_append (P Q : ChainPos) :
    posWeight (P ++ Q) = posWeight P + posWeight Q := by
  induction P with
  | nil => simp [posWeight]
  | cons c cs ih => simp [posWeight, ih, Nat.add_assoc]

private theorem posParitySum_append (P Q : ChainPos) :
    posParitySum (P ++ Q) = posParitySum P + posParitySum Q := by
  induction P with
  | nil => simp [posParitySum]
  | cons c cs ih => simp [posParitySum, ih, Nat.add_assoc]

theorem ChainStep_preserves_valid {c : ChainComp} {cs : List ChainComp}
    (h : ChainStep c cs) : ∀ c' ∈ cs, c'.valid := by
  cases h with
  | t2_end hr => intro c' hc'; simp at hc'; subst hc'; simp [ChainComp.valid]; omega
  | t2_mid_ee hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t2_mid_eL0 hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t2_mid_eR0 hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t1_base => intro c' hc'; simp at hc'
  | t1_endL hr => intro c' hc'; simp at hc'; subst hc'; simp [ChainComp.valid]; omega
  | t1_endR_00 hr => intro c' hc'; simp at hc'; subst hc'; simp [ChainComp.valid]; omega
  | t1_endR_e0 hr =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t1_mid_ee hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t1_mid_eL0 hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t1_mid_eR0 hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t0_base => intro c' hc'; simp at hc'; subst hc'; simp [ChainComp.valid]
  | t0_end_00 hr => intro c' hc'; simp at hc'; subst hc'; simp [ChainComp.valid]; omega
  | t0_end_e0 hr =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t0_mid_ee hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t0_mid_eL0 hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega
  | t0_mid_eR0 hi hir =>
    intro c' hc'; simp at hc'
    rcases hc' with rfl | rfl <;> simp [ChainComp.valid] <;> omega

theorem PosStep_preserves_valid {P Q : ChainPos} (hP : P.valid) (h : PosStep P Q) : Q.valid := by
  cases h with
  | step pre suf c cs hst =>
    intro c' hc'
    simp only [List.mem_append] at hc'
    rcases hc' with (h1 | h2) | h3
    · exact hP c' (by simp [h1])
    · exact ChainStep_preserves_valid hst c' h2
    · exact hP c' (by simp [h3])

theorem ChainStep_weight_lt {c : ChainComp} {cs : List ChainComp}
    (h : ChainStep c cs) : posWeight cs < compWeight c := by
  cases h <;> simp [posWeight, compWeight] <;> omega

theorem PosStep_weight_lt {P Q : ChainPos} (h : PosStep P Q) : posWeight Q < posWeight P := by
  cases h with
  | step pre suf c cs hst =>
    have hlt := ChainStep_weight_lt hst
    simp only [posWeight_append, posWeight]
    omega

theorem ChainStep_flips_parity {c : ChainComp} {cs : List ChainComp}
    (h : ChainStep c cs) : posParitySum cs % 2 = (compParity c + 1) % 2 := by
  cases h <;> simp [posParitySum, compParity] <;> omega

theorem PosStep_flips_parity {P Q : ChainPos} (h : PosStep P Q) :
    posParity Q = (posParity P + 1) % 2 := by
  cases h with
  | step pre suf c cs hst =>
    have hflip := ChainStep_flips_parity hst
    unfold posParity
    simp only [posParitySum_append, posParitySum]
    omega

/-- Any valid non-terminal component has a legal move; conversely, a terminal valid component
must be `t2 1` (which has parity `0`). -/
theorem comp_has_move_or_t2_one (c : ChainComp) (hc : c.valid) :
    (∃ cs, ChainStep c cs) ∨ c = .t2 1 := by
  cases c with
  | t0 r =>
    simp [ChainComp.valid] at hc
    left
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨[.t1 1], ChainStep.t0_base⟩
    · exact ⟨[.t1 r], ChainStep.t0_end_00 (by omega)⟩
  | t1 r =>
    simp [ChainComp.valid] at hc
    left
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨[], ChainStep.t1_base⟩
    · exact ⟨[.t1 (r - 1)], ChainStep.t1_endL (by omega)⟩
  | t2 r =>
    simp [ChainComp.valid] at hc
    by_cases hr1 : r = 1
    · right; rw [hr1]
    · left; exact ⟨[.t2 (r - 1)], ChainStep.t2_end (by omega)⟩

theorem terminal_parity_zero {P : ChainPos} (hP : P.valid)
    (hterm : ∀ Q, ¬ PosStep P Q) : posParity P = 0 := by
  have hall : ∀ c ∈ P, c = .t2 1 := by
    intro c hc
    rcases comp_has_move_or_t2_one c (hP c hc) with ⟨cs, hst⟩ | heq
    · exfalso
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hc
      exact hterm (pre ++ cs ++ suf) (PosStep.step pre suf c cs hst)
    · exact heq
  have hsum : posParitySum P = 0 := by
    induction P with
    | nil => rfl
    | cons c cs ih =>
      have hc1 : c = .t2 1 := hall c List.mem_cons_self
      subst hc1
      have ih' := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
        (fun Q hQ => by
          cases hQ with
          | step pre suf d ds hst =>
            exact hterm ((.t2 1 :: pre) ++ ds ++ suf) (PosStep.step (.t2 1 :: pre) suf d ds hst))
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp [posParitySum, compParity, ih']
  unfold posParity; rw [hsum]

theorem exists_step_of_parity_one {P : ChainPos} (hP : P.valid)
    (hpar : posParity P = 1) : ∃ Q, PosStep P Q := by
  have hex : ∃ c ∈ P, c ≠ .t2 1 := by
    by_cases h : ∀ c ∈ P, c = .t2 1
    · exfalso
      have hsum : posParitySum P = 0 := by
        clear hP hpar
        induction P with
        | nil => rfl
        | cons c cs ih =>
          have hc1 : c = .t2 1 := h c List.mem_cons_self
          subst hc1
          simp [posParitySum, compParity, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      unfold posParity at hpar; rw [hsum] at hpar; omega
    · exact Classical.not_forall.mp h |> fun ⟨c, hc⟩ =>
        ⟨c, Classical.not_imp.mp hc⟩
  obtain ⟨c, hcP, hne⟩ := hex
  rcases comp_has_move_or_t2_one c (hP c hcP) with ⟨cs, hst⟩ | heq
  · obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hcP
    exact ⟨pre ++ cs ++ suf, PosStep.step pre suf c cs hst⟩
  · exact absurd heq hne

/-! ### 3. Fixed-Parity Play Length, Exact Normal Nimbers, and Exact Misère Outcomes -/

/-- A complete legal play from `P` to a terminal position in exactly `k` moves. -/
inductive TerminalPlay : ChainPos → Nat → Prop where
  | stop {P : ChainPos} (hterm : ∀ Q, ¬ PosStep P Q) : TerminalPlay P 0
  | step {P Q : ChainPos} {k : Nat} (h : PosStep P Q) (hrest : TerminalPlay Q k) :
      TerminalPlay P (k + 1)

/-- **Fixed-Parity Play-Length Theorem:** Every complete legal play from any valid `P` has
length `k ≡ posParity P [MOD 2]`. -/
theorem chain_fixed_parity {P : ChainPos} {k : Nat} (hP : P.valid) (hplay : TerminalPlay P k) :
    k % 2 = posParity P := by
  induction hplay with
  | stop hterm =>
    rw [terminal_parity_zero hP hterm]
  | @step P1 _ _ hst _ ih =>
    have hflip := PosStep_flips_parity hst
    have hih := ih (PosStep_preserves_valid hP hst)
    have hlt : posParity P1 < 2 := Nat.mod_lt (posParitySum P1) (by omega)
    omega

/-- Normal-play Sprague–Grundy nimber predicate on `ChainPos`. -/
inductive ChainHasNimber : ChainPos → Nat → Prop where
  | mk {P : ChainPos} {v : Nat}
      (f : ChainPos → Nat) (g : Nat → ChainPos)
      (avoid_nim : ∀ Q, PosStep P Q → ChainHasNimber Q (f Q))
      (avoid_ne : ∀ Q, PosStep P Q → f Q ≠ v)
      (cover_mem : ∀ j < v, PosStep P (g j))
      (cover_nim : ∀ j < v, ChainHasNimber (g j) j) :
      ChainHasNimber P v

theorem ChainHasNimber_unique {P : ChainPos} {v1 v2 : Nat}
    (h1 : ChainHasNimber P v1) (h2 : ChainHasNimber P v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | @mk P v1 f1 g1 _ avoid_ne1 cover_mem1 _ ih1 ih2 =>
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

/-- **Exact Normal Nimber Theorem for `{T_0, T_1, T_2}`:**
Every valid chain position `P` has exact Sprague–Grundy nimber `posParity P ∈ {0, 1}`. -/
theorem chain_normal_nimber {P : ChainPos} (hP : P.valid) : ChainHasNimber P (posParity P) := by
  suffices ∀ n P, posWeight P ≤ n → P.valid → ChainHasNimber P (posParity P) from
    this (posWeight P) P (Nat.le_refl _) hP
  intro n
  induction n with
  | zero =>
    intro P hW hPv
    have hterm : ∀ Q, ¬ PosStep P Q := fun Q hQ => by have := PosStep_weight_lt hQ; omega
    rw [terminal_parity_zero hPv hterm]
    exact ChainHasNimber.mk (fun _ => 0) (fun _ => [])
      (fun Q hQ => absurd hQ (hterm Q)) (fun Q hQ => absurd hQ (hterm Q))
      (fun j hj => by omega) (fun j hj => by omega)
  | succ n ih =>
    intro P hW hPv
    have hpar_lt : posParity P < 2 := Nat.mod_lt _ (by omega)
    by_cases hpar0 : posParity P = 0
    · rw [hpar0]
      refine ChainHasNimber.mk posParity (fun _ => []) ?_ ?_ (fun j hj => by omega) (fun j hj => by omega)
      · intro Q hQ
        exact ih Q (by have := PosStep_weight_lt hQ; omega) (PosStep_preserves_valid hPv hQ)
      · intro Q hQ
        have hflip := PosStep_flips_parity hQ
        omega
    · have hpar1 : posParity P = 1 := by omega
      obtain ⟨Q0, hQ0⟩ := exists_step_of_parity_one hPv hpar1
      rw [hpar1]
      refine ChainHasNimber.mk posParity (fun _ => Q0) ?_ ?_ ?_ ?_
      · intro Q hQ
        exact ih Q (by have := PosStep_weight_lt hQ; omega) (PosStep_preserves_valid hPv hQ)
      · intro Q hQ
        have hflip := PosStep_flips_parity hQ
        omega
      · intro j hj; exact hQ0
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have hflip := PosStep_flips_parity hQ0
        have hq0par : posParity Q0 = 0 := by omega
        rw [← hq0par]
        exact ih Q0 (by have := PosStep_weight_lt hQ0; omega) (PosStep_preserves_valid hPv hQ0)

/-- **Theorem 1 (Normal Play for `T_0(r)`):** For all `r ≥ 1`, `G(T_0(r)) = (r - 1) % 2`. -/
theorem T0_normal_nimber (r : Nat) (hr : r ≥ 1) :
    ChainHasNimber [.t0 r] ((r - 1) % 2) := by
  have h := chain_normal_nimber (P := [.t0 r]) (by intro c hc; simp at hc; subst hc; exact hr)
  simpa [posParity, posParitySum, compParity] using h

/-- **Theorem 1 (Normal Play for `T_1(r)`):** For all `r ≥ 1`, `G(T_1(r)) = r % 2`. -/
theorem T1_normal_nimber (r : Nat) (hr : r ≥ 1) :
    ChainHasNimber [.t1 r] (r % 2) := by
  have h := chain_normal_nimber (P := [.t1 r]) (by intro c hc; simp at hc; subst hc; exact hr)
  simpa [posParity, posParitySum, compParity] using h

/-- **Theorem 1 (Normal Play for `T_2(r)`):** For all `r ≥ 1`, `G(T_2(r)) = (r - 1) % 2`. -/
theorem T2_normal_nimber (r : Nat) (hr : r ≥ 1) :
    ChainHasNimber [.t2 r] ((r - 1) % 2) := by
  have h := chain_normal_nimber (P := [.t2 r]) (by intro c hc; simp at hc; subst hc; exact hr)
  simpa [posParity, posParitySum, compParity] using h

/-! Mutual inductive Misère W/L outcome predicates on `ChainPos`
(terminal position = previous player made the last move and lost, so current player WINS). -/
mutual
  inductive ChainMisereWin : ChainPos → Prop where
    | terminal {P : ChainPos} (hterm : ∀ Q, ¬ PosStep P Q) : ChainMisereWin P
    | move {P Q : ChainPos} (h : PosStep P Q) (hloss : ChainMisereLoss Q) : ChainMisereWin P

  inductive ChainMisereLoss : ChainPos → Prop where
    | mk {P Q0 : ChainPos} (h0 : PosStep P Q0)
        (hall : ∀ Q, PosStep P Q → ChainMisereWin Q) : ChainMisereLoss P
end

private theorem ChainMisere_disjoint {P : ChainPos} :
    ChainMisereWin P → ¬ ChainMisereLoss P := by
  suffices ∀ n P, posWeight P ≤ n → ChainMisereWin P → ¬ ChainMisereLoss P from
    this (posWeight P) P (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro P hW _ hL
    cases hL with
    | mk h0 _ => have := PosStep_weight_lt h0; omega
  | succ n ih =>
    intro P hW hWin hLoss
    cases hWin with
    | terminal hterm =>
      cases hLoss with
      | mk h0 _ => exact hterm _ h0
    | move hst hL' =>
      cases hLoss with
      | mk _ hall =>
        exact ih _ (by have := PosStep_weight_lt hst; omega) (hall _ hst) hL'

/-- **Exact Misère Outcome Theorem for `{T_0, T_1, T_2}`:**
For every valid chain position `P`, `P_1` wins Misère iff `posParity P = 0`, and loses iff `posParity P = 1`. -/
theorem chain_misere_outcome {P : ChainPos} (hP : P.valid) :
    (ChainMisereWin P ↔ posParity P = 0) ∧ (ChainMisereLoss P ↔ posParity P = 1) := by
  have hdir : ∀ n P, posWeight P ≤ n → P.valid →
      (posParity P = 0 → ChainMisereWin P) ∧ (posParity P = 1 → ChainMisereLoss P) := by
    intro n
    induction n with
    | zero =>
      intro P hW hPv
      have hterm : ∀ Q, ¬ PosStep P Q := fun Q hQ => by have := PosStep_weight_lt hQ; omega
      have hpar0 := terminal_parity_zero hPv hterm
      exact ⟨fun _ => ChainMisereWin.terminal hterm, fun h1 => by omega⟩
    | succ n ih =>
      intro P hW hPv
      constructor
      · intro hpar0
        by_cases hterm : ∀ Q, ¬ PosStep P Q
        · exact ChainMisereWin.terminal hterm
        · have hex : ∃ Q, PosStep P Q := by
            obtain ⟨Q, hQ⟩ := Classical.not_forall.mp hterm
            exact ⟨Q, Classical.not_not.mp hQ⟩
          obtain ⟨Q, hQ⟩ := hex
          have hflip := PosStep_flips_parity hQ
          have hL := (ih Q (by have := PosStep_weight_lt hQ; omega) (PosStep_preserves_valid hPv hQ)).2 (by omega)
          exact ChainMisereWin.move hQ hL
      · intro hpar1
        obtain ⟨Q0, hQ0⟩ := exists_step_of_parity_one hPv hpar1
        refine ChainMisereLoss.mk hQ0 fun Q hQ => ?_
        have hflip := PosStep_flips_parity hQ
        exact (ih Q (by have := PosStep_weight_lt hQ; omega) (PosStep_preserves_valid hPv hQ)).1 (by omega)
  have ⟨h0W, h1L⟩ := hdir (posWeight P) P (Nat.le_refl _) hP
  have hpar_lt : posParity P < 2 := Nat.mod_lt _ (by omega)
  constructor
  · constructor
    · intro hW
      by_cases h0 : posParity P = 0
      · exact h0
      · exact absurd (h1L (by omega)) (ChainMisere_disjoint hW)
    · exact h0W
  · constructor
    · intro hL
      by_cases h1 : posParity P = 1
      · exact h1
      · exact absurd hL (ChainMisere_disjoint (h0W (by omega)))
    · exact h1L

/-- **Theorem 1 (Misère Play for `T_0(r)`):** For all `r ≥ 1`, `P_1` wins Misère `T_0(r)` iff `r` is odd. -/
theorem T0_misere_outcome (r : Nat) (hr : r ≥ 1) :
    (ChainMisereWin [.t0 r] ↔ r % 2 = 1) ∧ (ChainMisereLoss [.t0 r] ↔ r % 2 = 0) := by
  have h := chain_misere_outcome (P := [.t0 r]) (by intro c hc; simp at hc; subst hc; exact hr)
  have hpar : posParity [.t0 r] = (r - 1) % 2 := by simp [posParity, posParitySum, compParity]
  rw [hpar] at h
  exact ⟨⟨fun hw => by have := h.1.mp hw; omega, fun hr1 => h.1.mpr (by omega)⟩,
         ⟨fun hl => by have := h.2.mp hl; omega, fun hr0 => h.2.mpr (by omega)⟩⟩

/-- **Theorem 1 (Misère Play for `T_1(r)`):** For all `r ≥ 1`, `P_1` wins Misère `T_1(r)` iff `r` is even. -/
theorem T1_misere_outcome (r : Nat) (hr : r ≥ 1) :
    (ChainMisereWin [.t1 r] ↔ r % 2 = 0) ∧ (ChainMisereLoss [.t1 r] ↔ r % 2 = 1) := by
  have h := chain_misere_outcome (P := [.t1 r]) (by intro c hc; simp at hc; subst hc; exact hr)
  have hpar : posParity [.t1 r] = r % 2 := by simp [posParity, posParitySum, compParity]
  rw [hpar] at h
  exact h

/-- **Theorem 1 (Misère Play for `T_2(r)`):** For all `r ≥ 1`, `P_1` wins Misère `T_2(r)` iff `r` is odd. -/
theorem T2_misere_outcome (r : Nat) (hr : r ≥ 1) :
    (ChainMisereWin [.t2 r] ↔ r % 2 = 1) ∧ (ChainMisereLoss [.t2 r] ↔ r % 2 = 0) := by
  have h := chain_misere_outcome (P := [.t2 r]) (by intro c hc; simp at hc; subst hc; exact hr)
  have hpar : posParity [.t2 r] = (r - 1) % 2 := by simp [posParity, posParitySum, compParity]
  rw [hpar] at h
  exact ⟨⟨fun hw => by have := h.1.mp hw; omega, fun hr1 => h.1.mpr (by omega)⟩,
         ⟨fun hl => by have := h.2.mp hl; omega, fun hr0 => h.2.mpr (by omega)⟩⟩

/-! ### 4. Degree-2 Sharpness Counterexample: The 6-Region Double-Star `S_6` (`G(S_6) = 2`) -/

/-- Canonical normal form of the 6-region degree-3 double-star
`S_6 = [(1,2,3), (1,4,5), (2,0,0), (3,0,0), (4,0,0), (5,0,0)]`. -/
def posS6 : Pos :=
  normPos [[1, 2, 3], [1, 4, 5], [2, 0, 0], [3, 0, 0], [4, 0, 0], [5, 0, 0]]

-- certS6: norm=[[0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [1, 2, 5], [3, 4, 5]], G=2, states=114
private def certS6 : List (Pos × Nat) := [
  ([[0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [1, 2, 5], [3, 4, 5]], 2),
  ([[0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 4], [4, 3, 5], [1, 2, 5]], 3),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [0, 4], [3, 1, 5], [4, 2, 5]], 2),
  ([[0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 4], [4, 1, 5], [2, 3, 5]], 3),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [0, 4], [3, 4, 5], [1, 2, 5]], 2),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 4], [2, 1, 5], [3, 4, 5]], 3),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 2, 5], [3, 4, 5]], 2),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [0, 4], [3, 2, 5], [4, 1, 5]], 2),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 4], [2, 4, 5], [3, 1, 5]], 3),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 3, 5], [2, 4, 5]], 2),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 4], [2, 3, 5], [4, 1, 5]], 3),
  ([[0, 1], [0, 2], [0, 3], [0, 4], [1, 4, 5], [2, 3, 5]], 2),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [1, 4], [4, 2, 3]], 1),
  ([[0, 0, 1], [0, 0, 2], [0, 0, 3], [1, 4], [4, 2, 3]], 0),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 3], [3, 4, 2], [1, 4]], 0),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [3, 4, 2], [1, 4]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 3], [2, 4], [3, 4, 1]], 1),
  ([[0, 0, 1], [0, 2], [0, 3], [2, 4], [3, 4, 1]], 0),
  ([[0, 0], [0, 1], [0, 2], [0, 3], [1, 3, 4], [2, 4]], 0),
  ([[0, 1], [0, 2], [0, 3], [1, 3, 4], [2, 4]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 3], [2, 3, 4], [1, 4]], 1),
  ([[0, 0, 1], [0, 2], [0, 3], [2, 3, 4], [1, 4]], 0),
  ([[0, 0], [0, 1], [0, 2], [0, 3], [1, 4], [2, 3, 4]], 0),
  ([[0, 1], [0, 2], [0, 3], [1, 4], [2, 3, 4]], 1),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 3], [3, 4], [4, 1, 2]], 0),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [3, 4], [4, 1, 2]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 3], [2, 4, 1], [3, 4]], 1),
  ([[0, 0, 1], [0, 2], [0, 3], [2, 4, 1], [3, 4]], 0),
  ([[0, 0], [0, 1], [0, 2], [0, 3], [1, 2, 4], [3, 4]], 0),
  ([[0, 1], [0, 2], [0, 3], [1, 2, 4], [3, 4]], 1),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 0, 2], [1, 3], [3, 2]], 0),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [1, 3], [3, 2]], 1),
  ([[0, 0, 1], [0, 0, 2], [1, 3], [3, 2]], 0),
  ([[0, 0, 1], [0, 2], [2, 3], [3, 1]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [2, 3], [3, 1]], 0),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 2], [2, 3], [3, 1]], 1),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 2], [2, 3], [1, 3]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [2, 3], [1, 3]], 0),
  ([[0, 0, 1], [0, 2], [2, 3], [1, 3]], 1),
  ([[0, 0], [0, 0], [0, 1], [0, 2], [1, 3], [2, 3]], 0),
  ([[0, 0], [0, 1], [0, 2], [1, 3], [2, 3]], 1),
  ([[0, 1], [0, 2], [1, 3], [2, 3]], 0),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 2]], 0),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 2]], 1),
  ([[0, 0, 1], [0, 0, 2], [0, 1, 2]], 0),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 2], [0, 2, 1]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 2, 1]], 0),
  ([[0, 0, 1], [0, 2], [0, 2, 1]], 1),
  ([[0, 0], [0, 0], [0, 1], [0, 1, 2], [0, 2]], 0),
  ([[0, 0], [0, 1], [0, 1, 2], [0, 2]], 1),
  ([[0, 1], [0, 1, 2], [0, 2]], 0),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 1], [2, 3]], 3),
  ([[0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 1], [2, 3]], 2),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 3], [0, 3], [1, 2]], 2),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [0, 3], [1, 2]], 3),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 3], [0, 3], [2, 1]], 3),
  ([[0, 0, 1], [0, 2], [0, 3], [0, 3], [2, 1]], 2),
  ([[0, 0], [0, 1], [0, 2], [0, 3], [0, 3], [1, 2]], 2),
  ([[0, 1], [0, 2], [0, 3], [0, 3], [1, 2]], 3),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 1], [0, 3], [3, 2]], 2),
  ([[0, 0, 1], [0, 0, 2], [0, 1], [0, 3], [3, 2]], 3),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 2], [0, 3], [3, 1]], 3),
  ([[0, 0, 1], [0, 2], [0, 2], [0, 3], [3, 1]], 2),
  ([[0, 0], [0, 1], [0, 2], [0, 2], [0, 3], [1, 3]], 2),
  ([[0, 1], [0, 2], [0, 2], [0, 3], [1, 3]], 3),
  ([[0, 0], [0, 0, 1], [0, 1], [0, 2], [0, 3], [2, 3]], 3),
  ([[0, 0, 1], [0, 1], [0, 2], [0, 3], [2, 3]], 2),
  ([[0, 0], [0, 1], [0, 1], [0, 2], [0, 3], [2, 3]], 2),
  ([[0, 1], [0, 1], [0, 2], [0, 3], [2, 3]], 3),
  ([[0, 0], [0, 0], [0, 0, 0], [0, 0, 1], [0, 1]], 0),
  ([[0, 0], [0, 0, 0], [0, 0, 1], [0, 1]], 1),
  ([[0, 0, 0], [0, 0, 1], [0, 1]], 0),
  ([[0, 0], [0, 0], [0, 0, 0], [0, 1], [0, 1]], 1),
  ([[0, 0], [0, 0, 0], [0, 1], [0, 1]], 0),
  ([[0, 0, 0], [0, 1], [0, 1]], 1),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 0, 2], [0, 3], [3, 1, 2]], 0),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [0, 3], [3, 1, 2]], 1),
  ([[0, 0, 1], [0, 0, 2], [0, 3], [3, 1, 2]], 0),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 2], [0, 3], [2, 3, 1]], 1),
  ([[0, 0], [0, 0, 1], [0, 2], [0, 3], [2, 3, 1]], 0),
  ([[0, 0, 1], [0, 2], [0, 3], [2, 3, 1]], 1),
  ([[0, 0], [0, 0], [0, 1], [0, 2], [0, 3], [1, 2, 3]], 0),
  ([[0, 0], [0, 1], [0, 2], [0, 3], [1, 2, 3]], 1),
  ([[0, 1], [0, 2], [0, 3], [1, 2, 3]], 0),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 0, 2], [1, 2]], 2),
  ([[0, 0], [0, 0, 1], [0, 0, 2], [1, 2]], 3),
  ([[0, 0, 1], [0, 0, 2], [1, 2]], 2),
  ([[0, 0], [0, 0], [0, 0], [0, 0, 1], [0, 2], [2, 1]], 2),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 2], [2, 1]], 3),
  ([[0, 0], [0, 0, 1], [0, 2], [2, 1]], 2),
  ([[0, 0, 1], [0, 2], [2, 1]], 3),
  ([[0, 0], [0, 0], [0, 0], [0, 1], [0, 2], [1, 2]], 3),
  ([[0, 0], [0, 0], [0, 1], [0, 2], [1, 2]], 2),
  ([[0, 0], [0, 1], [0, 2], [1, 2]], 3),
  ([[0, 1], [0, 2], [1, 2]], 2),
  ([[0, 0], [0, 0], [0, 0], [0, 0, 0]], 1),
  ([[0, 0], [0, 0], [0, 0, 0]], 0),
  ([[0, 0], [0, 0, 0]], 1),
  ([[0, 0, 0]], 0),
  ([[0, 0], [0, 0], [0, 0], [0, 0], [0, 0]], 1),
  ([[0, 0], [0, 0], [0, 0], [0, 0, 1], [0, 1]], 1),
  ([[0, 0], [0, 0], [0, 0, 1], [0, 1]], 0),
  ([[0, 0], [0, 0, 1], [0, 1]], 1),
  ([[0, 0, 1], [0, 1]], 0),
  ([[0, 0], [0, 0], [0, 0], [0, 0], [0, 1], [0, 1]], 1),
  ([[0, 0], [0, 0], [0, 0], [0, 1], [0, 1]], 0),
  ([[0, 0], [0, 0], [0, 1], [0, 1]], 1),
  ([[0, 0], [0, 1], [0, 1]], 0),
  ([[0, 1], [0, 1]], 1),
  ([[0, 0], [0, 0], [0, 0], [0, 0]], 0),
  ([[0, 0], [0, 0], [0, 0]], 1),
  ([[0, 0], [0, 0]], 0),
  ([[0, 0]], 1),
  ([], 0)
]

private theorem certS6_c6 : checkNimberTable (certS6.drop 95) = true := by decide
private theorem certS6_c5 : checkNimberChunk ((certS6.drop 75).take 20) (certS6.drop 95) = true := by decide
private theorem certS6_c4 : checkNimberChunk ((certS6.drop 55).take 20) (certS6.drop 75) = true := by decide
private theorem certS6_c3 : checkNimberChunk ((certS6.drop 35).take 20) (certS6.drop 55) = true := by decide
private theorem certS6_c2 : checkNimberChunk ((certS6.drop 15).take 20) (certS6.drop 35) = true := by decide
private theorem certS6_c1 : checkNimberChunk (certS6.take 15) (certS6.drop 15) = true := by decide

private theorem certS6_ok : checkNimberTable certS6 = true := by
  have e5 : (certS6.drop 75).take 20 ++ certS6.drop 95 = certS6.drop 75 := by decide
  have h5 : checkNimberTable (certS6.drop 75) = true := e5 ▸ checkNimberChunk_append _ _ certS6_c5 certS6_c6
  have e4 : (certS6.drop 55).take 20 ++ certS6.drop 75 = certS6.drop 55 := by decide
  have h4 : checkNimberTable (certS6.drop 55) = true := e4 ▸ checkNimberChunk_append _ _ certS6_c4 h5
  have e3 : (certS6.drop 35).take 20 ++ certS6.drop 55 = certS6.drop 35 := by decide
  have h3 : checkNimberTable (certS6.drop 35) = true := e3 ▸ checkNimberChunk_append _ _ certS6_c3 h4
  have e2 : (certS6.drop 15).take 20 ++ certS6.drop 35 = certS6.drop 15 := by decide
  have h2 : checkNimberTable (certS6.drop 15) = true := e2 ▸ checkNimberChunk_append _ _ certS6_c2 h3
  have e1 : certS6.take 15 ++ certS6.drop 15 = certS6 := by decide
  exact e1 ▸ checkNimberChunk_append _ _ certS6_c1 h2

/-- **Degree-2 Sharpness Counterexample (`G(S_6) = 2 ∉ {0, 1}`):**
The 6-region degree-3 double-star `S_6` has exact Sprague–Grundy nimber `2`, proving that
maximum degree `≤ 2` (chains) is the exact boundary of Theorem 1. -/
theorem thm_S6_degree_sharpness : ExecHasNimber posS6 2 :=
  checkNimberTable_sound certS6 certS6_ok posS6 2 (by decide)

end Sprouts.Length32Chains
