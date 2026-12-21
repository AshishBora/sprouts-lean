/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Sprouts

/-!
# Semantic-Fidelity & Axiom Audit (`Statements.lean`)

Prints the exact Lean 4 type signatures (`#check`) and axiom dependencies (`#print axioms`) of
every headline theorem in `sprouts-lean`. Run `lake env lean Statements.lean` (executed in CI)
to verify zero `sorry`s and standard Lean 4 axioms only (`[propext, Classical.choice, Quot.sound]`).
-/

-- Theorem 1: Termination Phase Transition for (k₁,…,kₙ; d)-Sprouts and (k₁,…,kₙ; d_L, d_R)-Brussels Sprouts
#check @Sprouts.Termination.sprouts_wellFounded_of_le_one
#print axioms Sprouts.Termination.sprouts_wellFounded_of_le_one

#check @Sprouts.Termination.sprouts_move_bound_of_le_one
#print axioms Sprouts.Termination.sprouts_move_bound_of_le_one

#check @Sprouts.Termination.sprouts_infinite_play_of_ge_two
#print axioms Sprouts.Termination.sprouts_infinite_play_of_ge_two

#check @Sprouts.Termination.sprouts_termination_phase_transition
#print axioms Sprouts.Termination.sprouts_termination_phase_transition

#check @Sprouts.Termination.brussels_wellFounded_of_sum_le_one
#print axioms Sprouts.Termination.brussels_wellFounded_of_sum_le_one

#check @Sprouts.Termination.brussels11_wellFounded
#print axioms Sprouts.Termination.brussels11_wellFounded

#check @Sprouts.Termination.brussels11_move_bound
#print axioms Sprouts.Termination.brussels11_move_bound

#check @Sprouts.Termination.brussels_infinite_play_of_max_ge_two
#print axioms Sprouts.Termination.brussels_infinite_play_of_max_ge_two

#check @Sprouts.Termination.brussels_termination_phase_transition
#print axioms Sprouts.Termination.brussels_termination_phase_transition

-- Theorem 2: Universal Surface FTOZOM & Exact Surface-Invariant Spectrum for (k₁,…,kₙ; 1)-Sprouts
#check @Sprouts.UniversalFTOZOM.TerminalSproutsTrace.universal_surface_ftozom
#print axioms Sprouts.UniversalFTOZOM.TerminalSproutsTrace.universal_surface_ftozom

#check @Sprouts.UniversalFTOZOM.TerminalSproutsTrace.standard_sprouts_bounds
#print axioms Sprouts.UniversalFTOZOM.TerminalSproutsTrace.standard_sprouts_bounds

#check @Sprouts.UniversalFTOZOM.sprouts1_exact_spectrum_achievable
#print axioms Sprouts.UniversalFTOZOM.sprouts1_exact_spectrum_achievable

-- Theorem 3: Boundary Arm Invariant, Exact Move Spectra on S_g and N_h, & Length–Parity Trichotomy
#check @Sprouts.SurfaceBrussels.boundary_arm_invariant_terminal
#print axioms Sprouts.SurfaceBrussels.boundary_arm_invariant_terminal

#check @Sprouts.SurfaceBrussels.brussels11_orientable_spectrum
#print axioms Sprouts.SurfaceBrussels.brussels11_orientable_spectrum

#check @Sprouts.SurfaceBrussels.brussels11_nonorientable_spectrum
#print axioms Sprouts.SurfaceBrussels.brussels11_nonorientable_spectrum

#check @Sprouts.SurfaceBrussels.length_parity_trichotomy
#print axioms Sprouts.SurfaceBrussels.length_parity_trichotomy

-- Theorem 4: Exact Surface-Invariant Spectra for Chiral (1,0)- & Saturation (0,0)-Brussels Sprouts
#check @Sprouts.ChiralAndSaturation.chiral_sound
#print axioms Sprouts.ChiralAndSaturation.chiral_sound

#check @Sprouts.ChiralAndSaturation.chiral_brussels_spectrum
#print axioms Sprouts.ChiralAndSaturation.chiral_brussels_spectrum

#check @Sprouts.ChiralAndSaturation.saturation_sound
#print axioms Sprouts.ChiralAndSaturation.saturation_sound

#check @Sprouts.ChiralAndSaturation.saturation_single_star_spectrum
#print axioms Sprouts.ChiralAndSaturation.saturation_single_star_spectrum

#check @Sprouts.ChiralAndSaturation.saturation_mod3_spectrum
#print axioms Sprouts.ChiralAndSaturation.saturation_mod3_spectrum

#check @Sprouts.ChiralAndSaturation.saturation_5_5_obstruction
#print axioms Sprouts.ChiralAndSaturation.saturation_5_5_obstruction

-- Surface Sprouts Theorem 1: Universal Surface-Independent Move Bounds (2p ≤ m ≤ 3p - 1)
#check @Sprouts.SurfaceMoveBounds.RibbonTerminalSprouts.universal_surface_move_bounds
#print axioms Sprouts.SurfaceMoveBounds.RibbonTerminalSprouts.universal_surface_move_bounds

#check @Sprouts.SurfaceMoveBounds.universal_surface_move_bounds_sharp
#print axioms Sprouts.SurfaceMoveBounds.universal_surface_move_bounds_sharp

-- Surface Sprouts Theorem 2: Isolated 4-Life Universal Surface Invariance
#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.isolated_three_unique
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.isolated_three_unique

#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.isolated_four_universal_invariance
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.isolated_four_universal_invariance

-- Surface Sprouts Theorem 3: Explicit & Sharp Orientable Limit Genus Bounds
#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.orientable_limit_genus_general
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.orientable_limit_genus_general

#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.orientable_limit_genus_isolated
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.orientable_limit_genus_isolated

#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.start_orientable_limit_genus
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.start_orientable_limit_genus

-- Surface Sprouts Theorem 4: Explicit Non-Orientable Limit Genus Bounds
#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.nonorientable_limit_genus_general_tight
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.nonorientable_limit_genus_general_tight

#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.nonorientable_limit_genus_general
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.nonorientable_limit_genus_general

#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.nonorientable_limit_genus_isolated
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.nonorientable_limit_genus_isolated

#check @Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.start_nonorientable_limit_genus
#print axioms Sprouts.SurfaceLimitGenus.SurfaceSproutsModel.start_nonorientable_limit_genus

-- Surface Sprouts Theorem 5: Minimal Orientable Invariance Counterexamples & Depth-3 Reachability
#check @Sprouts.SurfaceCounterexamples.HasNimber_unique
#print axioms Sprouts.SurfaceCounterexamples.HasNimber_unique

#check @Sprouts.SurfaceCounterexamples.thm5_minimal_isolated_nimber_flip
#print axioms Sprouts.SurfaceCounterexamples.thm5_minimal_isolated_nimber_flip

#check @Sprouts.SurfaceCounterexamples.thm5_minimal_isolated_wl_flip
#print axioms Sprouts.SurfaceCounterexamples.thm5_minimal_isolated_wl_flip

#check @Sprouts.SurfaceCounterexamples.thm5_minimal_misere_wl_flip
#print axioms Sprouts.SurfaceCounterexamples.thm5_minimal_misere_wl_flip

#check @Sprouts.SurfaceCounterexamples.thm5_depth3_reachability_start3
#print axioms Sprouts.SurfaceCounterexamples.thm5_depth3_reachability_start3
