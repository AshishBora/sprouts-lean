# `sprouts-lean`

Zero-dependency Lean 4 (`v4.23.0`) formalization of the exact extremal and spectral theory of
**Generalized `(k₁, …, kₙ; d)`-Sprouts** and **Surface `(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts**
on arbitrary compact connected surfaces (`S_g` orientable of genus `g ≥ 0`, `N_h` non-orientable of
crosscap genus `h ≥ 1`).

## Verified Modules & Headline Theorems

1. **`Sprouts/Termination.lean` — Theorem 1 (Termination Phase Transition)**
   - `(k₁, …, kₙ; d)`-Sprouts (`L₀ ≥ 2`) always terminates (`WellFounded`, with `m ≤ (L₀ - d)/(2 - d)`)
     iff `d ∈ {0, 1}`; for every `d ≥ 2`, an explicit infinite play exists (`sprouts_termination_phase_transition`).
   - `(k₁, …, kₙ; d_L, d_R)`-Brussels Sprouts (`A₀ ≥ 2`) always terminates (`WellFounded`, via
     total-arm potential for `d_L + d_R ≤ 1` and Euler-characteristic potential `A₀ - ∑ χ(f)` for
     `(1, 1)`) iff `max d_L d_R ≤ 1`; for `max d_L d_R ≥ 2`, an explicit infinite play exists
     (`brussels_termination_phase_transition`).

2. **`Sprouts/UniversalFTOZOM.lean` — Theorem 2 (Universal Surface FTOZOM & Exact Spectrum)**
   - Universal Surface FTOZOM inequality `2s - s₀ ≤ m + 1` and `3m + n₁ + 1 ≥ 2L₀` on every
     compact connected surface (`TerminalSproutsTrace.universal_surface_ftozom`), specializing to
     `2n ≤ m ≤ 3n - 1` for standard Sprouts (`TerminalSproutsTrace.standard_sprouts_bounds`).
   - Exact surface-invariant full integer spectrum `[⌊(2L₀ + 1)/3⌋, L₀ - 1]` for all `k_i ≥ 2`
     with `s = L₀ - m` and all initial spots dead (`sprouts1_exact_spectrum_achievable`).

3. **`Sprouts/SurfaceBrussels.lean` — Theorem 3 (Surface `(1, 1)`-Brussels Sprouts & Trichotomy)**
   - Boundary Arm Invariant (`boundary_arm_invariant_terminal`): at termination `F = A₀` and every
     face has `b_i = 1` boundary component with `1` free arm.
   - Exact Move Spectra: `{A₀ + n - 2 + 2j : 0 ≤ j ≤ g}` on orientable `S_g`
     (`brussels11_orientable_spectrum`) vs. `{A₀ + n - 2 + j : 0 ≤ j ≤ h}` on non-orientable `N_h`
     (`brussels11_nonorientable_spectrum`).
   - Length–Parity Trichotomy & Orientability Separation at identical Euler characteristic
     (`length_parity_trichotomy`).

4. **`Sprouts/ChiralAndSaturation.lean` — Theorem 4 (Chiral `(1, 0)` & Saturation `(0, 0)`)**
   - Chiral `(1, 0)`: exact surface-invariant spectrum `[⌊A₀/2⌋, A₀ - 1]` with `s = A₀ - m` for
     all `k_i ≥ 2` on every compact surface (`chiral_sound`, `chiral_brussels_spectrum`).
   - Saturation `(0, 0)`: universal bounds `3m + 1 ≥ A₀` and `2m ≤ A₀` with `s = A₀ - 2m`
     (`saturation_sound`), exact sharpness for all `n = 1` (`k ≥ 2`, `saturation_single_star_spectrum`)
     and all `k_i ≡ 0 (mod 3)` (`saturation_mod3_spectrum`), plus the sharp modular obstruction
     `Spec_{(0,0)}(5, 5; S²) = {4, 5}` (`saturation_5_5_obstruction`).

5. **`Sprouts/SurfaceMoveBounds.lean` — Surface Sprouts Theorem 1 (Universal Surface-Independent Move Bounds)**
   - Purely local, Euler-characteristic-free ribbon-graph proof (supporting orientable `T^g` and
     non-orientable `P^c` via Möbius twist flags) that every terminal `p`-spot Sprouts game satisfies
     `2p ≤ m ≤ 3p - 1` (`RibbonTerminalSprouts.universal_surface_move_bounds`), with sharpness across
     `[2p, 3p - 1]` on every compact surface (`universal_surface_move_bounds_sharp`).

6. **`Sprouts/SurfaceLimitGenus.lean` — Surface Sprouts Theorems 2, 3, and 4 (Isolated 4-Life Invariance & Explicit Limit Genus Bounds)**
   - **Theorem 2:** Isolated `L ≤ 4`-life universal surface invariance across all `T^g` and `P^c`
     (`isolated_three_unique`, `isolated_four_universal_invariance`).
   - **Theorem 3:** Explicit orientable limit genus bounds resolving Lemoine & Viennot (2008) §7:
     `g_gen(R) ≤ max(0, L - 3)` (`orientable_limit_genus_general`), `g_iso(R) ≤ max(0, L - 4)`
     (`orientable_limit_genus_isolated`), and `g(Start_p) ≤ 3p - 4` (`start_orientable_limit_genus`).
   - **Theorem 4:** Explicit non-orientable limit genus bounds (`P^c ≡ P^(c+2)`):
     `c_gen(R) ≤ 2L - 6` for `L ≥ 5` (`c = 1` for `L ≤ 4`, hence `c_gen(R) ≤ 2L - 4` for `L ≥ 4`,
     `nonorientable_limit_genus_general_tight`, `nonorientable_limit_genus_general`),
     `c_iso(R) ≤ 2L - 7` (`nonorientable_limit_genus_isolated`), and `c(Start_p) ≤ 6p - 7`
     (`start_nonorientable_limit_genus`).

7. **`Sprouts/SurfaceCounterexamples.lean` — Surface Sprouts Theorem 5 (Minimal Orientable Invariance Counterexamples & Depth-3 Reachability)**
   - Pure kernel-verified (`decide`, zero `ofReduceBool`) Sprague–Grundy nimber and Misère W/L
     strategy certificates on the exact orientable Surface Sprouts move generator:
     - Minimal isolated nimber flip (`L = 5`): `[(-3,), (-1,), (-1,)]`, `G_S = 2 ≠ 4 = G_T`
       (`thm5_minimal_isolated_nimber_flip`).
     - Minimal isolated normal-play W/L flip (`L = 6`): `[(-2, -1, -2, -1)]`, `G_S = 0` (P) vs.
       `G_T = 3` (N) (`thm5_minimal_isolated_wl_flip`).
     - Minimal Misère orientable W/L flip (`L = 8`): `[(-2, -1, -2, -1)] + [(-1, -1)]`, L on `S²`
       vs. W on `T¹` (`thm5_minimal_misere_wl_flip`).
     - Depth-3 reachability from `Start_3` to `P* = ([(-2, 0, -2, 1)], [(0, 1)])` with
       `G_S = 0` vs. `G_T = 3` (`thm5_depth3_reachability_start3`).

8. **`Sprouts/Length32Chains.lean` — Length-3/2 Sprouts Chains (Unconditional Normal & Misère Solution + Degree-2 Sharpness)**
   - Exact closed 3-family transition system for `T_0(r) = (3^r)`, `T_1(r) = (2, 3^(r-1))`, and
     `T_2(r) = (2, 3^(r-2), 2)` (`r ≥ 1`): every legal play has fixed length parity
     (`chain_fixed_parity`), yielding exact Normal Sprague–Grundy nimbers
     `G(T_0(r)) = G(T_2(r)) = (r - 1) % 2` and `G(T_1(r)) = r % 2`
     (`chain_normal_nimber`, `T0_normal_nimber`, `T1_normal_nimber`, `T2_normal_nimber`) and
     exact Misère outcomes (`chain_misere_outcome`, `T0_misere_outcome`, `T1_misere_outcome`,
     `T2_misere_outcome`) for all `r ≥ 1`.
   - Degree-2 sharpness counterexample: pure kernel-verified (`decide`, zero `ofReduceBool`) proof
     that the 6-region degree-3 double-star `S_6` has exact nimber `G(S_6) = 2 ∉ {0, 1}`
     (`thm_S6_degree_sharpness`).

9. **`Sprouts/SingleBoundaryPeriod3.lean` — Single-Boundary `F_k` Period-3 Reduction (Theorems 2B & 2C) & Refutations**
   - Exact planar single-boundary Sprouts transition semantics (`RawStep`), bisimulation invariance
     (region permutation, dihedral rotation/reflection, dead-region/lone-vertex demotion, vertex
     renaming), and the Sprague–Grundy disjunctive-sum theorem (`G_append_disjoint`).
   - **Theorem 2B (`thm2B_two_leaf_reduction`):** Unconditional simultaneous strong-induction
     reduction showing that `G(Q_1(x, y)) = 0` for all `L = x + y + 2 = 3j ≤ 3M` implies
     `G(P(1, 3m - 1)) = 0` (`k ≤ 3M + 5`), `G(P(1, 3m + 1)) = 1` (`k ≤ 3M + 4`),
     `G(F_{3m}) = 0` (`k ≤ 3M + 9`), `G(F_{3m + 2}) = 1` (`k ≤ 3M + 8`), and
     `G(F_{3m + 1}) ≥ 2` (`k ≤ 3M + 7`).
   - **Theorem 2C (`thm2C_separating_closure`):** Zero-gap separating-path closure proving
     `G(R(a_1, a_2; b_1, b_2)) ≠ 0` for all `(a_1 + a_2) + (b_1 + b_2) ≡ 2 (mod 3)`.
   - **Kernel-Verified Refutations (`decide`, zero `ofReduceBool`):**
     - Naive 2-parameter refutation `P(7, 5) ≠ 0` (`refutation_P7_5_nonzero`).
     - Multi-leaf closure refutations at `m = 6, L = 6` (`G = 1`, `refutation_m6_L6_nimber_one`)
       and `m = 4, L = 9` (`(0, 1, 3, 5)`, N-position, `refutation_m4_L9_nonzero`).

10. **`Sprouts/SurfacePSPACE.lean` — Surface `(k, 1)`-Sprouts PSPACE-Completeness Reduction & Structural Obstructions**
    - **Proposition 2.1 (`surfaceK1_totalLives_step`):** Every legal Surface `(k, 1)`-Sprouts move
      strictly decreases total remaining lives by `1` (giving `≤ L₀` ply depth and PSPACE membership).
    - **Theorem 2.2 (Exact Game-Tree Isomorphism `SurfaceK1Sprouts (buildTightMap G) ≃ ArcKayles G`):**
      Explicit linear-size orientable combinatorial map `buildTightMap G` (`|V| + 2|E|` vertices,
      `4|E|` edges / `8|E|` darts, uniform capacity `k = max 3 (Δ(G) + 1) = Δ(G) + 1` for `Δ ≥ 2`,
      genus `2g + |V| ≤ 2|E| + 1`, `buildTightMap_valid`, `buildTightMap_face_classification`,
      `buildTightMap_genus_bound`) with strong bisimulation to Impartial Arc Kayles
      (`buildTightMap_bisimulation`), preserving Normal outcomes
      (`surfaceK1_normalOutcome_iff_arcKayles`), Misère outcomes
      (`surfaceK1_misereOutcome_iff_arcKayles`), and Sprague–Grundy nimbers
      (`surfaceK1_hasNimber_iff_arcKayles`).
    - **Theorem 3.1 (`SurfaceRibbonGraph.universal_capacity3_incidence_cap`):** On any compact
      surface ribbon graph (orientable or non-orientable), every live capacity-3 spot (`deg v ≤ 2`)
      is incident to at most `2` distinct faces (`≤ 1` face when `deg v = 1`, `deg1_at_most_one_face`).
    - **Theorem 4.2 (`sea_trivial_partition_escape`) & Proposition 4.1 (`one_spot_island_sea_collapse`):**
      In multiply-connected planar "Sea" faces, every merge leaves all other islands intact, every
      split admits the trivial partition `(S = all other islands, S̄ = ∅)` (with adjacent degree-2
      fuse spots leaving an inert sub-face), and a sea face of `m ≥ 1` 1-spot islands collapses to
      exact Sprague–Grundy nimber `(m - 1) % 2`.

## Verification

```bash
lake build
lake env lean Statements.lean
```

All proofs compile with **0 errors**, **0 warnings**, **0 `sorry`s**, and depend **only on standard
Lean 4 axioms** (`propext`, `Classical.choice`, `Quot.sound`).
