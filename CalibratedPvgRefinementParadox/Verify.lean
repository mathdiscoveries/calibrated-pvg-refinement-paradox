/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CalibratedPvgRefinementParadox

/-!
# Axiom Verification (`CalibratedPvgRefinementParadox.Verify`)

Audits the 31 explicitly listed declarations in `CalibratedPvgRefinementParadox` (15 compared
theorems in `comparator.json` plus 16 helper lemmas; defs and `Sanity` not queried) via `#print axioms`.
-/

-- Fifteen compared theorems (12 main results and 3 supporting statements)
#print axioms CalibratedPvgRefinementParadox.calibrated_metric_identities
#print axioms CalibratedPvgRefinementParadox.fixed_laws_refinement_monotone
#print axioms CalibratedPvgRefinementParadox.trivial_coarse_refinement_monotone
#print axioms CalibratedPvgRefinementParadox.single_helpful_binary_coarse_monotone
#print axioms CalibratedPvgRefinementParadox.helpful_minimal_paradox
#print axioms CalibratedPvgRefinementParadox.sneaky_minimal_paradox
#print axioms CalibratedPvgRefinementParadox.direct_switch_accuracy_drop_le
#print axioms CalibratedPvgRefinementParadox.direct_switch_three_to_four_tight
#print axioms CalibratedPvgRefinementParadox.direct_switch_two_to_three_le_phi_neg_five
#print axioms CalibratedPvgRefinementParadox.direct_switch_two_to_three_tight
#print axioms CalibratedPvgRefinementParadox.three_action_cascade_beats_universal_bound
#print axioms CalibratedPvgRefinementParadox.four_action_cascade_five_metrics
#print axioms CalibratedPvgRefinementParadox.linear_pvg_stackelberg_eq_best_nash
#print axioms CalibratedPvgRefinementParadox.stackelberg_blackwell_monotone
#print axioms CalibratedPvgRefinementParadox.threshold_arbitrary_nash_nonmonotone

-- Sixteen public helper lemmas
#print axioms CalibratedPvgRefinementParadox.brierLoss_eq_sum_div
#print axioms CalibratedPvgRefinementParadox.helpfulAcc_eq_sum_div
#print axioms CalibratedPvgRefinementParadox.isProbDist_fin1
#print axioms CalibratedPvgRefinementParadox.isProbDist_mix
#print axioms CalibratedPvgRefinementParadox.isProbDist_pureDist
#print axioms CalibratedPvgRefinementParadox.isProbDist_pushforward
#print axioms CalibratedPvgRefinementParadox.logLossNats_eq_sum_log
#print axioms CalibratedPvgRefinementParadox.mix_pureDist
#print axioms CalibratedPvgRefinementParadox.pushforward_merge_last_fin3
#print axioms CalibratedPvgRefinementParadox.pushforward_merge_last_fin4
#print axioms CalibratedPvgRefinementParadox.pushforward_mix
#print axioms CalibratedPvgRefinementParadox.ratio_antitone_right
#print axioms CalibratedPvgRefinementParadox.ratio_mono_left
#print axioms CalibratedPvgRefinementParadox.sneakyAcc_eq_sum_div
#print axioms CalibratedPvgRefinementParadox.sum_fiber_eq_sum
#print axioms CalibratedPvgRefinementParadox.sum_pushforward_mul
