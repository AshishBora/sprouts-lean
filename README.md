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

## Verification

```bash
lake build
lake env lean Statements.lean
```

All proofs compile with **0 errors**, **0 warnings**, **0 `sorry`s**, and depend **only on standard
Lean 4 axioms** (`propext`, `Classical.choice`, `Quot.sound`).
