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

-- Length-3/2 Sprouts Chains: Unconditional Normal & Misère Solution + Degree-2 Sharpness
#check @Sprouts.Length32Chains.chain_fixed_parity
#print axioms Sprouts.Length32Chains.chain_fixed_parity

#check @Sprouts.Length32Chains.chain_normal_nimber
#print axioms Sprouts.Length32Chains.chain_normal_nimber

#check @Sprouts.Length32Chains.T0_normal_nimber
#print axioms Sprouts.Length32Chains.T0_normal_nimber

#check @Sprouts.Length32Chains.T1_normal_nimber
#print axioms Sprouts.Length32Chains.T1_normal_nimber

#check @Sprouts.Length32Chains.T2_normal_nimber
#print axioms Sprouts.Length32Chains.T2_normal_nimber

#check @Sprouts.Length32Chains.chain_misere_outcome
#print axioms Sprouts.Length32Chains.chain_misere_outcome

#check @Sprouts.Length32Chains.T0_misere_outcome
#print axioms Sprouts.Length32Chains.T0_misere_outcome

#check @Sprouts.Length32Chains.T1_misere_outcome
#print axioms Sprouts.Length32Chains.T1_misere_outcome

#check @Sprouts.Length32Chains.T2_misere_outcome
#print axioms Sprouts.Length32Chains.T2_misere_outcome

#check @Sprouts.Length32Chains.thm_S6_degree_sharpness
#print axioms Sprouts.Length32Chains.thm_S6_degree_sharpness

-- Single-Boundary F_k Period-3 Reduction (Theorems 2B & 2C) + Refutations
#check @Sprouts.SingleBoundaryPeriod3.G_append_disjoint
#print axioms Sprouts.SingleBoundaryPeriod3.G_append_disjoint

#check @Sprouts.SingleBoundaryPeriod3.thm2B_two_leaf_reduction
#print axioms Sprouts.SingleBoundaryPeriod3.thm2B_two_leaf_reduction

#check @Sprouts.SingleBoundaryPeriod3.thm2C_separating_closure
#print axioms Sprouts.SingleBoundaryPeriod3.thm2C_separating_closure

#check @Sprouts.SingleBoundaryPeriod3.refutation_P7_5_nonzero
#print axioms Sprouts.SingleBoundaryPeriod3.refutation_P7_5_nonzero

#check @Sprouts.SingleBoundaryPeriod3.refutation_m6_L6_nimber_one
#print axioms Sprouts.SingleBoundaryPeriod3.refutation_m6_L6_nimber_one

#check @Sprouts.SingleBoundaryPeriod3.refutation_m4_L9_nonzero
#print axioms Sprouts.SingleBoundaryPeriod3.refutation_m4_L9_nonzero

-- Surface (k, 1)-Sprouts PSPACE Reduction (Prop 2.1, Thm 2.2), Capacity-3 Cap (Thm 3.1), & Sea Faces (Prop 4.1, Thm 4.2)
#check @Sprouts.SurfacePSPACE.surfaceK1_totalLives_step
#print axioms Sprouts.SurfacePSPACE.surfaceK1_totalLives_step

#check @Sprouts.SurfacePSPACE.buildTightMap_valid
#print axioms Sprouts.SurfacePSPACE.buildTightMap_valid

#check @Sprouts.SurfacePSPACE.buildTightMap_face_classification
#print axioms Sprouts.SurfacePSPACE.buildTightMap_face_classification

#check @Sprouts.SurfacePSPACE.buildTightMap_genus_bound
#print axioms Sprouts.SurfacePSPACE.buildTightMap_genus_bound

#check @Sprouts.SurfacePSPACE.buildTightMap_bisimulation
#print axioms Sprouts.SurfacePSPACE.buildTightMap_bisimulation

#check @Sprouts.SurfacePSPACE.surfaceK1_normalOutcome_iff_arcKayles
#print axioms Sprouts.SurfacePSPACE.surfaceK1_normalOutcome_iff_arcKayles

#check @Sprouts.SurfacePSPACE.surfaceK1_misereOutcome_iff_arcKayles
#print axioms Sprouts.SurfacePSPACE.surfaceK1_misereOutcome_iff_arcKayles

#check @Sprouts.SurfacePSPACE.surfaceK1_hasNimber_iff_arcKayles
#print axioms Sprouts.SurfacePSPACE.surfaceK1_hasNimber_iff_arcKayles

#check @Sprouts.SurfacePSPACE.SurfaceRibbonGraph.deg1_at_most_one_face
#print axioms Sprouts.SurfacePSPACE.SurfaceRibbonGraph.deg1_at_most_one_face

#check @Sprouts.SurfacePSPACE.SurfaceRibbonGraph.deg2_at_most_two_faces
#print axioms Sprouts.SurfacePSPACE.SurfaceRibbonGraph.deg2_at_most_two_faces

#check @Sprouts.SurfacePSPACE.SurfaceRibbonGraph.universal_capacity3_incidence_cap
#print axioms Sprouts.SurfacePSPACE.SurfaceRibbonGraph.universal_capacity3_incidence_cap

#check @Sprouts.SurfacePSPACE.sea_trivial_partition_escape
#print axioms Sprouts.SurfacePSPACE.sea_trivial_partition_escape

#check @Sprouts.SurfacePSPACE.one_spot_island_sea_collapse
#print axioms Sprouts.SurfacePSPACE.one_spot_island_sea_collapse

-- Verified Planar Sprouts Solver: Exact Raw Semantics, Bisimulation, Sprague-Grundy, & Misère *-Pair Cancellation
#check @Sprouts.PlanarSemantics.RawStep_lives_lt
#print axioms Sprouts.PlanarSemantics.RawStep_lives_lt

#check @Sprouts.PlanarSemantics.wf_RawStep
#print axioms Sprouts.PlanarSemantics.wf_RawStep

#check @Sprouts.PlanarSemantics.normalWin_iff
#print axioms Sprouts.PlanarSemantics.normalWin_iff

#check @Sprouts.PlanarSemantics.misereWin_iff
#print axioms Sprouts.PlanarSemantics.misereWin_iff

#check @Sprouts.PlanarSemantics.hasNimber_iff
#print axioms Sprouts.PlanarSemantics.hasNimber_iff

#check @Sprouts.PlanarSemantics.hasNimber_unique
#print axioms Sprouts.PlanarSemantics.hasNimber_unique

#check @Sprouts.PlanarSemantics.hasNimber_exists
#print axioms Sprouts.PlanarSemantics.hasNimber_exists

#check @Sprouts.PlanarSemantics.normalWin_iff_not_nimber_zero
#print axioms Sprouts.PlanarSemantics.normalWin_iff_not_nimber_zero

#check @Sprouts.PlanarSemantics.PosBisim.preserves_normalWin
#print axioms Sprouts.PlanarSemantics.PosBisim.preserves_normalWin

#check @Sprouts.PlanarSemantics.PosBisim.preserves_misereWin
#print axioms Sprouts.PlanarSemantics.PosBisim.preserves_misereWin

#check @Sprouts.PlanarSemantics.PosBisim.preserves_hasNimber
#print axioms Sprouts.PlanarSemantics.PosBisim.preserves_hasNimber

#check @Sprouts.PlanarSemantics.hasNimber_append_disjoint
#print axioms Sprouts.PlanarSemantics.hasNimber_append_disjoint

#check @Sprouts.PlanarSemantics.hasNimber_self_cancel
#print axioms Sprouts.PlanarSemantics.hasNimber_self_cancel

#check @Sprouts.PlanarSemantics.misereWin_star_pair
#print axioms Sprouts.PlanarSemantics.misereWin_star_pair

-- Verified Planar Sprouts Solver: Zero-Trust Canonicalization, Move-Generator, & Reduction Soundness
#check @Sprouts.CanonicalSoundness.normalizePos_bisim
#print axioms Sprouts.CanonicalSoundness.normalizePos_bisim

#check @Sprouts.CanonicalSoundness.stepWitness_sound
#print axioms Sprouts.CanonicalSoundness.stepWitness_sound

#check @Sprouts.CanonicalSoundness.execMoves_complete
#print axioms Sprouts.CanonicalSoundness.execMoves_complete

#check @Sprouts.CanonicalSoundness.execMoves_sound
#print axioms Sprouts.CanonicalSoundness.execMoves_sound

#check @Sprouts.CanonicalSoundness.hasNimber_of_reducedLands
#print axioms Sprouts.CanonicalSoundness.hasNimber_of_reducedLands

#check @Sprouts.CanonicalSoundness.not_hasNimber_of_reducedLands
#print axioms Sprouts.CanonicalSoundness.not_hasNimber_of_reducedLands

#check @Sprouts.CanonicalSoundness.misereWin_misereReduce
#print axioms Sprouts.CanonicalSoundness.misereWin_misereReduce

-- Verified Planar Sprouts Solver: Braun-Tree O(log N) Certificate Checker Soundness
#check @Sprouts.CertChecker.BraunTree.get?_ofList
#print axioms Sprouts.CertChecker.BraunTree.get?_ofList

#check @Sprouts.CertChecker.checkNormalCert_sound
#print axioms Sprouts.CertChecker.checkNormalCert_sound

#check @Sprouts.CertChecker.normalLoss_of_cert
#print axioms Sprouts.CertChecker.normalLoss_of_cert

#check @Sprouts.CertChecker.normalWin_of_cert
#print axioms Sprouts.CertChecker.normalWin_of_cert

#check @Sprouts.CertChecker.checkMisereCert_sound
#print axioms Sprouts.CertChecker.checkMisereCert_sound

#check @Sprouts.CertChecker.misereWin_of_cert
#print axioms Sprouts.CertChecker.misereWin_of_cert

#check @Sprouts.CertChecker.misereLoss_of_cert
#print axioms Sprouts.CertChecker.misereLoss_of_cert

-- Pure-Kernel Machine-Verified Normal Sprouts Outcomes (n = 1..7)
#check @Sprouts.NormalCert_1_7.normal_sprouts_n1_loss
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n1_loss

#check @Sprouts.NormalCert_1_7.normal_sprouts_n2_loss
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n2_loss

#check @Sprouts.NormalCert_1_7.normal_sprouts_n3_win
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n3_win

#check @Sprouts.NormalCert_1_7.normal_sprouts_n4_win
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n4_win

#check @Sprouts.NormalCert_1_7.normal_sprouts_n5_win
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n5_win

#check @Sprouts.NormalCert_1_7.normal_sprouts_n6_loss
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n6_loss

#check @Sprouts.NormalCert_1_7.normal_sprouts_n7_loss
#print axioms Sprouts.NormalCert_1_7.normal_sprouts_n7_loss

-- Pure-Kernel Machine-Verified Misère Sprouts Outcomes (n = 1..5)
#check @Sprouts.MisereCert_1_5.misere_sprouts_n1_win
#print axioms Sprouts.MisereCert_1_5.misere_sprouts_n1_win

#check @Sprouts.MisereCert_1_5.misere_sprouts_n2_loss
#print axioms Sprouts.MisereCert_1_5.misere_sprouts_n2_loss

#check @Sprouts.MisereCert_1_5.misere_sprouts_n3_loss
#print axioms Sprouts.MisereCert_1_5.misere_sprouts_n3_loss

#check @Sprouts.MisereCert_1_5.misere_sprouts_n4_loss
#print axioms Sprouts.MisereCert_1_5.misere_sprouts_n4_loss

#check @Sprouts.MisereCert_1_5.misere_sprouts_n5_win
#print axioms Sprouts.MisereCert_1_5.misere_sprouts_n5_win
