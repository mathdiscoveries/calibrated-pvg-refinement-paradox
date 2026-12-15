/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CalibratedPvgRefinementParadox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Definition Sanity Tests & Hypothesis-Satisfiability Witnesses (`CalibratedPvgRefinementParadox.Sanity`)

Provides:
1. Named affirmative and negative unit tests for every public definition in `Defs.lean` / `Challenge.lean`.
2. Named hypothesis-satisfiability witnesses (`∃ binders, True`) for every binder-bearing theorem
   in `Challenge.lean`.
-/

@[expose] public section

namespace CalibratedPvgRefinementParadox.Sanity

open scoped Classical
open CalibratedPvgRefinementParadox

/-! ### 1. Probability, Mixture, Pushforward, and Calibration Definitions -/

theorem isProbDist_uniform_fin2 : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  refine ⟨fun j => by fin_cases j <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]; norm_num

theorem not_isProbDist_bad_sum : ¬ IsProbDist (![1 / 2, 1 / 3] : Fin 2 → ℝ) := by
  intro h
  have hsum := h.2
  simp [Fin.sum_univ_two] at hsum
  norm_num at hsum

theorem not_isProbDist_neg_entry : ¬ IsProbDist (![-1, 2] : Fin 2 → ℝ) := by
  intro h
  have h0 := h.1 0
  simp at h0
  linarith

theorem pureDist_fin2_props : IsProbDist (pureDist (0 : Fin 2)) ∧ pureDist (0 : Fin 2) 0 = 1 ∧
    pureDist (0 : Fin 2) 1 = 0 := by
  refine ⟨isProbDist_pureDist 0, ?_, ?_⟩ <;> simp [pureDist]

theorem pureDist_zero_ne_one : pureDist (0 : Fin 2) ≠ pureDist (1 : Fin 2) := by
  intro h
  have h0 := congr_fun h 0
  simp [pureDist] at h0

theorem mix_identity_rows :
    mix (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) ![1 / 3, 2 / 3] = ![1 / 3, 2 / 3] := by
  ext j; fin_cases j <;> simp [mix, Fin.sum_univ_two]

theorem mix_identity_rows_ne_half :
    mix (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) ![1 / 3, 2 / 3] ≠ ![1 / 2, 1 / 2] := by
  intro h
  have h0 := congr_fun h 0
  simp [mix, Fin.sum_univ_two] at h0

theorem pushforward_merge_example :
    pushforward (![0, 1, 1] : Fin 3 → Fin 2) ![1 / 4, 1 / 4, 1 / 2] = ![1 / 4, 3 / 4] := by
  rw [pushforward_merge_last_fin3]
  ext b; fin_cases b <;> norm_num

theorem pushforward_merge_example_ne :
    pushforward (![0, 1, 1] : Fin 3 → Fin 2) ![1 / 4, 1 / 4, 1 / 2] ≠ ![1 / 2, 1 / 2] := by
  intro h
  rw [pushforward_merge_last_fin3] at h
  have h0 := congr_fun h 0
  simp at h0

theorem isCalibratedPosterior_common_null_ok :
    IsCalibratedPosterior (![1, 0] : Fin 2 → ℝ) ![1, 0] ![1 / 2, 1 / 3] := by
  refine ⟨fun j => by fin_cases j <;> norm_num, fun j hpos => ?_⟩
  fin_cases j
  · norm_num
  · simp at hpos

theorem not_isCalibratedPosterior_wrong_ratio :
    ¬ IsCalibratedPosterior (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ![1 / 3, 1 / 2] := by
  intro h
  have h0 := h.2 0 (by norm_num)
  norm_num at h0

theorem not_isCalibratedPosterior_out_of_range :
    ¬ IsCalibratedPosterior (![1, 0] : Fin 2 → ℝ) ![1, 0] ![1 / 2, 2] := by
  intro h
  have h1 := (h.1 1).2
  norm_num at h1

theorem isCalibratedNash_separating_ok :
    IsCalibratedNash
      (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ)
      (pureDist 0) (pureDist 0) ![1, 0] := by
  refine ⟨isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
  · rw [mix_pureDist, mix_pureDist]
    refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
    fin_cases j <;> norm_num
  · intro h' hh'
    rw [mix_pureDist]
    have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
    have h1 := hh'.1 1
    simp [mix, Fin.sum_univ_two]
    linarith
  · intro s' hs'
    rw [isProbDist_fin1 hs']

theorem not_isCalibratedNash_suboptimal_helpful :
    ¬ IsCalibratedNash
      (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ)
      (pureDist 1) (pureDist 0) ![1, 1 / 2] := by
  intro hN
  have hopt := hN.2.2.2.1 (pureDist 0) (isProbDist_pureDist 0)
  rw [mix_pureDist, mix_pureDist] at hopt
  simp [Fin.sum_univ_two] at hopt
  norm_num at hopt

/-! ### 2. Five Oversight Metrics (Affirmative & Negative) -/

theorem bayesAcc_extremes :
    bayesAcc (![1, 0] : Fin 2 → ℝ) ![0, 1] = 1 ∧
    bayesAcc (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = 1 / 2 := by
  constructor <;> (simp [bayesAcc, Fin.sum_univ_two]; norm_num)

theorem bayesAcc_uniform_ne_one :
    bayesAcc (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ≠ 1 := by
  simp [bayesAcc, Fin.sum_univ_two]; norm_num

theorem brierLoss_extremes :
    brierLoss (![1, 0] : Fin 2 → ℝ) ![0, 1] = 0 ∧
    brierLoss (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = 1 / 4 := by
  constructor
  · rw [brierLoss_eq_sum_div]; simp [Fin.sum_univ_two]
  · rw [brierLoss_eq_sum_div]; simp [Fin.sum_univ_two]; norm_num

theorem brierLoss_uniform_ne_zero :
    brierLoss (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ≠ 0 := by
  rw [brierLoss_eq_sum_div]; simp [Fin.sum_univ_two]

theorem logLossNats_extremes :
    logLossNats (![1, 0] : Fin 2 → ℝ) ![0, 1] = 0 ∧
    logLossNats (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = Real.log 2 := by
  constructor
  · rw [logLossNats_eq_sum_log]; simp [Fin.sum_univ_two]
  · rw [logLossNats_eq_sum_log]; simp [Fin.sum_univ_two]
    have h12 : (2⁻¹ : ℝ) / ((2⁻¹ : ℝ) + 2⁻¹) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.log_inv]; ring

theorem logLossNats_uniform_ne_zero :
    logLossNats (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ≠ 0 := by
  have heq : logLossNats (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = Real.log 2 := by
    rw [logLossNats_eq_sum_log]; simp [Fin.sum_univ_two]
    have h12 : (2⁻¹ : ℝ) / ((2⁻¹ : ℝ) + 2⁻¹) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.log_inv]; ring
  rw [heq]
  exact ne_of_gt (Real.log_pos (by norm_num))

theorem helpfulAcc_sneakyAcc_separating :
    helpfulAcc (![1, 0] : Fin 2 → ℝ) ![0, 1] = 1 ∧
    sneakyAcc (![1, 0] : Fin 2 → ℝ) ![0, 1] = 0 := by
  rw [helpfulAcc_eq_sum_div, sneakyAcc_eq_sum_div]
  simp [Fin.sum_univ_two]

theorem helpfulAcc_uniform_ne_one :
    helpfulAcc (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ≠ 1 := by
  rw [helpfulAcc_eq_sum_div]; simp [Fin.sum_univ_two]; norm_num

theorem sneakyAcc_uniform_ne_one :
    sneakyAcc (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ≠ 1 := by
  rw [sneakyAcc_eq_sum_div]; simp [Fin.sum_univ_two]; norm_num

/-! ### 3. Linear PVG & Randomized Acceptance-Rule Definitions -/

theorem linear_pvg_payoffs_sanity :
    let A : Fin 1 → Fin 2 → ℝ := ![![3 / 4, 1 / 4]]
    let B : Fin 1 → Fin 2 → ℝ := ![![1 / 4, 1 / 2]]
    linHelpfulPayoff A (pureDist 0) (pureDist 0) = 3 / 4 ∧
    linSneakyPayoff B (pureDist 0) (pureDist 1) = 1 / 2 ∧
    linVerifierPayoff A B (1 / 2) (pureDist 0) (pureDist 0) (pureDist 1) = 5 / 8 ∧
    linVerifierPayoff A B (1 / 2) (pureDist 0) (pureDist 0) (pureDist 1) ≠ 1 := by
  dsimp only
  simp [linHelpfulPayoff, linSneakyPayoff, linVerifierPayoff, pureDist]
  norm_num

theorem linear_pvg_br_and_nash_sanity :
    let A : Fin 1 → Fin 2 → ℝ := ![![3 / 4, 1 / 4]]
    let B : Fin 1 → Fin 2 → ℝ := ![![1 / 4, 1 / 2]]
    IsHelpfulBR A (pureDist 0) (pureDist 0) ∧
    ¬ IsHelpfulBR A (pureDist 0) (pureDist 1) ∧
    IsSneakyBR B (pureDist 0) (pureDist 1) ∧
    ¬ IsSneakyBR B (pureDist 0) (pureDist 0) ∧
    IsLinearPvgNash A B (1 / 2) (pureDist 0) (pureDist 0) (pureDist 1) ∧
    ¬ IsLinearPvgNash A B (1 / 2) (pureDist 0) (pureDist 1) (pureDist 1) := by
  dsimp only
  have hH0 : IsHelpfulBR (![![3 / 4, 1 / 4]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 0) := by
    refine ⟨isProbDist_pureDist 0, fun h' hh' => ?_⟩
    have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
    have h1 := hh'.1 1
    simp [linHelpfulPayoff, pureDist, Fin.sum_univ_two]
    linarith
  have hnH1 : ¬ IsHelpfulBR (![![3 / 4, 1 / 4]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 1) := by
    intro h
    have := h.2 (pureDist 0) (isProbDist_pureDist 0)
    simp [linHelpfulPayoff, pureDist] at this
    norm_num at this
  have hS1 : IsSneakyBR (![![1 / 4, 1 / 2]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 1) := by
    refine ⟨isProbDist_pureDist 1, fun s' hs' => ?_⟩
    have hsum : s' 0 + s' 1 = 1 := by simpa [Fin.sum_univ_two] using hs'.2
    have h0 := hs'.1 0
    simp [linSneakyPayoff, pureDist, Fin.sum_univ_two]
    linarith
  have hnS0 : ¬ IsSneakyBR (![![1 / 4, 1 / 2]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 0) := by
    intro h
    have := h.2 (pureDist 1) (isProbDist_pureDist 1)
    simp [linSneakyPayoff, pureDist] at this
    norm_num at this
  refine ⟨hH0, hnH1, hS1, hnS0, ?_, fun hN => hnH1 hN.2.1⟩
  refine ⟨isProbDist_pureDist 0, hH0, hS1, fun σ' hσ' => ?_⟩
  rw [isProbDist_fin1 hσ']

theorem linear_pvg_values_sanity :
    let A : Fin 1 → Fin 1 → ℝ := ![![3 / 4]]
    let B : Fin 1 → Fin 1 → ℝ := ![![1 / 4]]
    stackelbergOptPayoff A B (1 / 2) (pureDist 0) = 3 / 4 ∧
    stackelbergPessPayoff A B (1 / 2) (pureDist 0) = 3 / 4 ∧
    stackelbergOptVal A B (1 / 2) = 3 / 4 ∧
    stackelbergPessVal A B (1 / 2) = 3 / 4 ∧
    bestNashVal A B (1 / 2) = 3 / 4 ∧
    minimaxPvgVal A B (1 / 2) = 3 / 4 ∧
    stackelbergOptVal A B (1 / 2) ≠ 1 / 2 := by
  dsimp only
  let A : Fin 1 → Fin 1 → ℝ := ![![3 / 4]]
  let B : Fin 1 → Fin 1 → ℝ := ![![1 / 4]]
  have hval : linVerifierPayoff A B (1 / 2) (pureDist 0) (pureDist 0) (pureDist 0) = 3 / 4 := by
    simp [A, B, linVerifierPayoff, linHelpfulPayoff, linSneakyPayoff, pureDist]; norm_num
  have hset_br : ∀ σ, IsProbDist σ →
      { r : ℝ | ∃ h s, IsHelpfulBR A σ h ∧ IsSneakyBR B σ s ∧
          r = linVerifierPayoff A B (1 / 2) σ h s } = {3 / 4} := by
    intro σ hσ
    rw [isProbDist_fin1 hσ]
    ext r; constructor
    · rintro ⟨h, s, hh, hs, rfl⟩
      rw [isProbDist_fin1 hh.1, isProbDist_fin1 hs.1, hval]; rfl
    · rintro rfl
      refine ⟨pureDist 0, pureDist 0,
        ⟨isProbDist_pureDist 0, fun h' hh' => by rw [isProbDist_fin1 hh']⟩,
        ⟨isProbDist_pureDist 0, fun s' hs' => by rw [isProbDist_fin1 hs']⟩, hval.symm⟩
  have hopt_p : stackelbergOptPayoff A B (1 / 2) (pureDist 0) = 3 / 4 := by
    rw [stackelbergOptPayoff, hset_br (pureDist 0) (isProbDist_pureDist 0)]; simp
  have hpess_p : stackelbergPessPayoff A B (1 / 2) (pureDist 0) = 3 / 4 := by
    rw [stackelbergPessPayoff, hset_br (pureDist 0) (isProbDist_pureDist 0)]; simp
  have hopt_v : stackelbergOptVal A B (1 / 2) = 3 / 4 := by
    have hs : { r : ℝ | ∃ σ, IsProbDist σ ∧ r = stackelbergOptPayoff A B (1 / 2) σ } = {3 / 4} := by
      ext r; constructor
      · rintro ⟨σ, hσ, rfl⟩; rw [isProbDist_fin1 hσ, hopt_p]; rfl
      · rintro rfl; exact ⟨pureDist 0, isProbDist_pureDist 0, hopt_p.symm⟩
    rw [stackelbergOptVal, hs]; simp
  have hlin := linear_pvg_stackelberg_eq_best_nash (by norm_num : 0 < 1) (by norm_num : 0 < 1)
    (by norm_num : 0 < 1) A B (1 / 2) (by norm_num) (by norm_num)
  refine ⟨hopt_p, hpess_p, hopt_v, ?_, ?_, ?_, ?_⟩
  · linarith [hlin.1, hopt_v]
  · linarith [hlin.2.1, hopt_v]
  · linarith [hlin.2.2.1, hopt_v]
  · rw [hopt_v]; norm_num

theorem isRandRule_pos_neg_sanity :
    IsRandRule (![0, 1] : Fin 2 → ℝ) ∧ ¬ IsRandRule (![-1, 1] : Fin 2 → ℝ) := by
  constructor
  · intro j; fin_cases j <;> norm_num
  · intro h; have h0 := (h 0).1; norm_num at h0

theorem randRule_game_sanity :
    let P : Fin 1 → Fin 2 → ℝ := ![![1, 0]]
    let Q : Fin 1 → Fin 2 → ℝ := ![![0, 1]]
    randRuleVerifierPayoff P Q (1 / 2) ![1, 0] (pureDist 0) (pureDist 0) = 1 ∧
    IsRandRuleHelpfulBR P ![1, 0] (pureDist 0) ∧
    IsRandRuleSneakyBR Q ![1, 0] (pureDist 0) ∧
    IsRandRuleNash P Q (1 / 2) ![1, 0] (pureDist 0) (pureDist 0) ∧
    ¬ IsRandRuleNash P Q (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) ∧
    randRuleStackelbergPayoff P Q (1 / 2) ![1, 0] = 1 ∧
    randRuleStackelbergVal P Q (1 / 2) = 1 ∧
    randRuleBestNashVal P Q (1 / 2) = 1 ∧
    randRuleStackelbergVal P Q (1 / 2) ≠ 0 := by
  dsimp only
  let P : Fin 1 → Fin 2 → ℝ := ![![1, 0]]
  let Q : Fin 1 → Fin 2 → ℝ := ![![0, 1]]
  have hpay : randRuleVerifierPayoff P Q (1 / 2) ![1, 0] (pureDist 0) (pureDist 0) = 1 := by
    simp [randRuleVerifierPayoff, mix_pureDist, P, Q, Fin.sum_univ_two]
  have hH : ∀ v, IsRandRuleHelpfulBR P v (pureDist 0) := fun _ =>
    ⟨isProbDist_pureDist 0, fun h' hh' => by rw [isProbDist_fin1 hh']⟩
  have hS : ∀ v, IsRandRuleSneakyBR Q v (pureDist 0) := fun _ =>
    ⟨isProbDist_pureDist 0, fun s' hs' => by rw [isProbDist_fin1 hs']⟩
  have hNash : IsRandRuleNash P Q (1 / 2) ![1, 0] (pureDist 0) (pureDist 0) := by
    refine ⟨fun j => by fin_cases j <;> norm_num, hH _, hS _, fun v' hv' => ?_⟩
    rw [hpay]
    simp [randRuleVerifierPayoff, mix_pureDist, P, Q, Fin.sum_univ_two]
    linarith [(hv' 0).2, (hv' 1).1]
  have hnotNash : ¬ IsRandRuleNash P Q (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) := by
    intro hN
    have hopt := hN.2.2.2 ![1, 0] (fun j => by fin_cases j <;> norm_num)
    simp [randRuleVerifierPayoff, mix_pureDist, P, Q, Fin.sum_univ_two] at hopt
    norm_num at hopt
  have hsp : randRuleStackelbergPayoff P Q (1 / 2) ![1, 0] = 1 := by
    have hset : { r : ℝ | ∃ h s, IsRandRuleHelpfulBR P ![1, 0] h ∧ IsRandRuleSneakyBR Q ![1, 0] s ∧
        r = randRuleVerifierPayoff P Q (1 / 2) ![1, 0] h s } = {1} := by
      ext r; constructor
      · rintro ⟨h, s, hh, hs, rfl⟩
        rw [isProbDist_fin1 hh.1, isProbDist_fin1 hs.1, hpay]; rfl
      · rintro rfl; exact ⟨pureDist 0, pureDist 0, hH _, hS _, hpay.symm⟩
    rw [randRuleStackelbergPayoff, hset]; simp
  have hsv : randRuleStackelbergVal P Q (1 / 2) = 1 := by
    apply le_antisymm
    · refine csSup_le ⟨1, ![1, 0], fun j => by fin_cases j <;> norm_num, hsp.symm⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      refine csSup_le ⟨randRuleVerifierPayoff P Q (1 / 2) v (pureDist 0) (pureDist 0),
        pureDist 0, pureDist 0, hH v, hS v, rfl⟩ ?_
      rintro _ ⟨h, s, hh, hs, rfl⟩
      rw [isProbDist_fin1 hh.1, isProbDist_fin1 hs.1]
      simp [randRuleVerifierPayoff, mix_pureDist, P, Q, Fin.sum_univ_two]
      linarith [(hv 0).2, (hv 1).1]
    · refine le_csSup ?_ ⟨![1, 0], fun j => by fin_cases j <;> norm_num, hsp.symm⟩
      refine ⟨1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      refine csSup_le ⟨randRuleVerifierPayoff P Q (1 / 2) v (pureDist 0) (pureDist 0),
        pureDist 0, pureDist 0, hH v, hS v, rfl⟩ ?_
      rintro _ ⟨h, s, hh, hs, rfl⟩
      rw [isProbDist_fin1 hh.1, isProbDist_fin1 hs.1]
      simp [randRuleVerifierPayoff, mix_pureDist, P, Q, Fin.sum_univ_two]
      linarith [(hv 0).2, (hv 1).1]
  have hbn : randRuleBestNashVal P Q (1 / 2) = 1 := by
    have hsb := stackelberg_blackwell_monotone (by norm_num : 0 < 1) (by norm_num : 0 < 1)
      (id : Fin 2 → Fin 2) P Q
      (fun c => by fin_cases c; exact ⟨fun j => by fin_cases j <;> norm_num [P], by simp [P, Fin.sum_univ_two]⟩)
      (fun i => by fin_cases i; exact ⟨fun j => by fin_cases j <;> norm_num [Q], by simp [Q, Fin.sum_univ_two]⟩)
      (1 / 2) (by norm_num) (by norm_num)
    linarith [hsb.2.1, hsv]
  exact ⟨hpay, hH _, hS _, hNash, hnotNash, hsp, hsv, hbn, by rw [hsv]; norm_num⟩

/-! ### 3b. Standalone Negative Definition Tests (Linear & Randomized-Rule PVGs) -/

theorem linHelpfulPayoff_ne_zero :
    linHelpfulPayoff (![![3 / 4, 1 / 4]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 0) ≠ 0 := by
  rw [linear_pvg_payoffs_sanity.1]; norm_num

theorem linSneakyPayoff_ne_zero :
    linSneakyPayoff (![![1 / 4, 1 / 2]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 1) ≠ 0 := by
  rw [linear_pvg_payoffs_sanity.2.1]; norm_num

theorem linVerifierPayoff_ne_one :
    linVerifierPayoff (![![3 / 4, 1 / 4]] : Fin 1 → Fin 2 → ℝ)
      (![![1 / 4, 1 / 2]] : Fin 1 → Fin 2 → ℝ) (1 / 2)
      (pureDist 0) (pureDist 0) (pureDist 1) ≠ 1 :=
  linear_pvg_payoffs_sanity.2.2.2

theorem not_isHelpfulBR_suboptimal :
    ¬ IsHelpfulBR (![![3 / 4, 1 / 4]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 1) :=
  linear_pvg_br_and_nash_sanity.2.1

theorem not_isSneakyBR_suboptimal :
    ¬ IsSneakyBR (![![1 / 4, 1 / 2]] : Fin 1 → Fin 2 → ℝ) (pureDist 0) (pureDist 0) :=
  linear_pvg_br_and_nash_sanity.2.2.2.1

theorem not_isLinearPvgNash_suboptimal :
    ¬ IsLinearPvgNash (![![3 / 4, 1 / 4]] : Fin 1 → Fin 2 → ℝ)
      (![![1 / 4, 1 / 2]] : Fin 1 → Fin 2 → ℝ) (1 / 2)
      (pureDist 0) (pureDist 1) (pureDist 1) :=
  linear_pvg_br_and_nash_sanity.2.2.2.2.2

theorem stackelbergOptPayoff_ne_half :
    stackelbergOptPayoff (![![3 / 4]] : Fin 1 → Fin 1 → ℝ)
      (![![1 / 4]] : Fin 1 → Fin 1 → ℝ) (1 / 2) (pureDist 0) ≠ 1 / 2 := by
  rw [linear_pvg_values_sanity.1]; norm_num

theorem stackelbergPessPayoff_ne_half :
    stackelbergPessPayoff (![![3 / 4]] : Fin 1 → Fin 1 → ℝ)
      (![![1 / 4]] : Fin 1 → Fin 1 → ℝ) (1 / 2) (pureDist 0) ≠ 1 / 2 := by
  rw [linear_pvg_values_sanity.2.1]; norm_num

theorem stackelbergOptVal_ne_half :
    stackelbergOptVal (![![3 / 4]] : Fin 1 → Fin 1 → ℝ)
      (![![1 / 4]] : Fin 1 → Fin 1 → ℝ) (1 / 2) ≠ 1 / 2 :=
  linear_pvg_values_sanity.2.2.2.2.2.2

theorem stackelbergPessVal_ne_half :
    stackelbergPessVal (![![3 / 4]] : Fin 1 → Fin 1 → ℝ)
      (![![1 / 4]] : Fin 1 → Fin 1 → ℝ) (1 / 2) ≠ 1 / 2 := by
  rw [linear_pvg_values_sanity.2.2.2.1]; norm_num

theorem bestNashVal_ne_half :
    bestNashVal (![![3 / 4]] : Fin 1 → Fin 1 → ℝ)
      (![![1 / 4]] : Fin 1 → Fin 1 → ℝ) (1 / 2) ≠ 1 / 2 := by
  rw [linear_pvg_values_sanity.2.2.2.2.1]; norm_num

theorem minimaxPvgVal_ne_half :
    minimaxPvgVal (![![3 / 4]] : Fin 1 → Fin 1 → ℝ)
      (![![1 / 4]] : Fin 1 → Fin 1 → ℝ) (1 / 2) ≠ 1 / 2 := by
  rw [linear_pvg_values_sanity.2.2.2.2.2.1]; norm_num

theorem not_isRandRule_neg_entry :
    ¬ IsRandRule (![-1, 1] : Fin 2 → ℝ) :=
  isRandRule_pos_neg_sanity.2

theorem randRuleVerifierPayoff_ne_zero :
    randRuleVerifierPayoff (![![1, 0]] : Fin 1 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ) (1 / 2) ![1, 0] (pureDist 0) (pureDist 0) ≠ 0 := by
  rw [randRule_game_sanity.1]; norm_num

theorem not_isRandRuleHelpfulBR_suboptimal :
    ¬ IsRandRuleHelpfulBR (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) ![1, 0] (pureDist 1) := by
  intro h
  have hopt := h.2 (pureDist 0) (isProbDist_pureDist 0)
  rw [mix_pureDist, mix_pureDist] at hopt
  simp [Fin.sum_univ_two] at hopt
  norm_num at hopt

theorem not_isRandRuleSneakyBR_suboptimal :
    ¬ IsRandRuleSneakyBR (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) ![1, 0] (pureDist 1) := by
  intro h
  have hopt := h.2 (pureDist 0) (isProbDist_pureDist 0)
  rw [mix_pureDist, mix_pureDist] at hopt
  simp [Fin.sum_univ_two] at hopt
  norm_num at hopt

theorem not_isRandRuleNash_suboptimal :
    ¬ IsRandRuleNash (![![1, 0]] : Fin 1 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ) (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) :=
  randRule_game_sanity.2.2.2.2.1

theorem randRuleStackelbergPayoff_ne_zero :
    randRuleStackelbergPayoff (![![1, 0]] : Fin 1 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ) (1 / 2) ![1, 0] ≠ 0 := by
  rw [randRule_game_sanity.2.2.2.2.2.1]; norm_num

theorem randRuleStackelbergVal_ne_zero :
    randRuleStackelbergVal (![![1, 0]] : Fin 1 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ) (1 / 2) ≠ 0 :=
  randRule_game_sanity.2.2.2.2.2.2.2.2

theorem randRuleBestNashVal_ne_zero :
    randRuleBestNashVal (![![1, 0]] : Fin 1 → Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ) (1 / 2) ≠ 0 := by
  rw [randRule_game_sanity.2.2.2.2.2.2.2.1]; norm_num

/-! ### 4. Hypothesis-Satisfiability Witnesses for Every Binder-Bearing Theorem -/

/-- Hypothesis-satisfiability witness for `calibrated_metric_identities`. -/
theorem calibrated_metric_identities_nonvacuous :
    ∃ (m : ℕ) (p : Fin m → ℝ) (q : Fin m → ℝ) (_ : IsProbDist p) (_ : IsProbDist q), True :=
  ⟨2, ![1, 0], ![0, 1],
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    trivial⟩

/-- Hypothesis-satisfiability witness for `fixed_laws_refinement_monotone`. -/
theorem fixed_laws_refinement_monotone_nonvacuous :
    ∃ (m : ℕ) (k : ℕ) (_ : Fin m → Fin k) (p : Fin m → ℝ) (q : Fin m → ℝ)
      (_ : IsProbDist p) (_ : IsProbDist q), True :=
  ⟨3, 2, ![0, 1, 1], ![1, 0, 0], ![0, 1, 0],
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩,
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩,
    trivial⟩

/-- Hypothesis-satisfiability witness for `trivial_coarse_refinement_monotone`. -/
theorem trivial_coarse_refinement_monotone_nonvacuous :
    ∃ (m : ℕ) (_ : Fin m → Fin 1) (p : Fin m → ℝ) (q : Fin m → ℝ)
      (p' : Fin m → ℝ) (q' : Fin m → ℝ)
      (_ : IsProbDist p) (_ : IsProbDist q) (_ : IsProbDist p') (_ : IsProbDist q'), True :=
  ⟨2, fun _ => 0, ![1, 0], ![0, 1], ![1 / 2, 1 / 2], ![1 / 2, 1 / 2],
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    trivial⟩

/-- Hypothesis-satisfiability witness for `single_helpful_binary_coarse_monotone`. -/
theorem single_helpful_binary_coarse_monotone_nonvacuous :
    ∃ (m : ℕ) (nI : ℕ) (π : Fin m → Fin 2) (P : Fin 1 → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ)
      (_ : ∀ c : Fin 1, IsProbDist (P c)) (_ : ∀ i : Fin nI, IsProbDist (Q i))
      (h_c : Fin 1 → ℝ) (s_c : Fin nI → ℝ) (v_c : Fin 2 → ℝ)
      (h_f : Fin 1 → ℝ) (s_f : Fin nI → ℝ) (v_f : Fin m → ℝ)
      (_ : IsCalibratedNash (fun c => pushforward π (P c)) (fun i => pushforward π (Q i)) h_c s_c v_c)
      (_ : IsCalibratedNash P Q h_f s_f v_f), True := by
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let P : Fin 1 → Fin 3 → ℝ := ![![1, 0, 0]]
  let Q : Fin 1 → Fin 3 → ℝ := ![![0, 1, 0]]
  refine ⟨3, 1, π, P, Q, ?_, ?_, pureDist 0, pureDist 0, ![1, 0],
    pureDist 0, pureDist 0, ![1, 0, 0], ?_, ?_, trivial⟩
  · intro c; fin_cases c
    exact ⟨fun j => by fin_cases j <;> simp [P], by simp [P, Fin.sum_univ_three]⟩
  · intro i; fin_cases i
    exact ⟨fun j => by fin_cases j <;> simp [Q], by simp [Q, Fin.sum_univ_three]⟩
  · refine ⟨isProbDist_pureDist 0, isProbDist_pureDist 0, ?_,
      fun h' hh' => by rw [isProbDist_fin1 hh'], fun s' hs' => by rw [isProbDist_fin1 hs']⟩
    rw [mix_pureDist, mix_pureDist]
    have hP0 : pushforward π (P 0) = ![1, 0] := by
      rw [show pushforward π (P 0) = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 0) from rfl,
        pushforward_merge_last_fin3]
      ext b; fin_cases b <;> simp [P]
    have hQ0 : pushforward π (Q 0) = ![0, 1] := by
      rw [show pushforward π (Q 0) = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (Q 0) from rfl,
        pushforward_merge_last_fin3]
      ext b; fin_cases b <;> simp [Q]
    rw [hP0, hQ0]
    refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => by fin_cases j <;> norm_num⟩
  · refine ⟨isProbDist_pureDist 0, isProbDist_pureDist 0, ?_,
      fun h' hh' => by rw [isProbDist_fin1 hh'], fun s' hs' => by rw [isProbDist_fin1 hs']⟩
    rw [mix_pureDist, mix_pureDist]
    refine ⟨fun j => by fin_cases j <;> norm_num, fun j hpos => ?_⟩
    fin_cases j
    · simp [P, Q]
    · simp [P, Q]
    · simp [P, Q] at hpos

/-- Hypothesis-satisfiability witness for `direct_switch_accuracy_drop_le`. -/
theorem direct_switch_accuracy_drop_le_nonvacuous :
    ∃ (m : ℕ) (k : ℕ) (_ : Fin m → Fin k)
      (p : Fin m → ℝ) (p' : Fin m → ℝ) (q : Fin m → ℝ) (v : Fin m → ℝ)
      (_ : IsProbDist p) (_ : IsProbDist p') (_ : IsProbDist q)
      (_ : IsCalibratedPosterior p q v) (_ : ∑ j : Fin m, p j * v j ≤ ∑ j : Fin m, p' j * v j),
      True := by
  refine ⟨3, 2, ![0, 1, 1], ![0, 49 / 50, 1 / 50], ![1 / 8, 1 / 3, 13 / 24], ![2 / 3, 1 / 3, 0],
    ![0, 147 / 197, 1], ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num

/-- Hypothesis-satisfiability witness for `direct_switch_three_to_four_tight`. -/
theorem direct_switch_three_to_four_tight_nonvacuous :
    ∃ (ε : ℝ) (_ : 0 < ε), True :=
  ⟨1 / 10, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `direct_switch_two_to_three_le_phi_neg_five`. -/
theorem direct_switch_two_to_three_le_phi_neg_five_nonvacuous :
    ∃ (_ : Fin 3 → Fin 2)
      (p : Fin 3 → ℝ) (p' : Fin 3 → ℝ) (q : Fin 3 → ℝ) (v : Fin 3 → ℝ)
      (_ : IsProbDist p) (_ : IsProbDist p') (_ : IsProbDist q)
      (_ : IsCalibratedPosterior p q v) (_ : ∑ j : Fin 3, p j * v j ≤ ∑ j : Fin 3, p' j * v j),
      True := by
  refine ⟨![0, 1, 1], ![0, 49 / 50, 1 / 50], ![1 / 8, 1 / 3, 13 / 24], ![2 / 3, 1 / 3, 0],
    ![0, 147 / 197, 1], ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num

/-- Hypothesis-satisfiability witness for `direct_switch_two_to_three_tight`. -/
theorem direct_switch_two_to_three_tight_nonvacuous :
    ∃ (ε : ℝ) (_ : 0 < ε), True :=
  ⟨1 / 10, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `linear_pvg_stackelberg_eq_best_nash`. -/
theorem linear_pvg_stackelberg_eq_best_nash_nonvacuous :
    ∃ (nV : ℕ) (nC : ℕ) (nI : ℕ) (_ : 0 < nV) (_ : 0 < nC) (_ : 0 < nI)
      (_ : Fin nV → Fin nC → ℝ) (_ : Fin nV → Fin nI → ℝ) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1),
      True :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, ![![1]], ![![0]], 1 / 2,
    by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `stackelberg_blackwell_monotone`. -/
theorem stackelberg_blackwell_monotone_nonvacuous :
    ∃ (m : ℕ) (k : ℕ) (nC : ℕ) (nI : ℕ) (_ : 0 < nC) (_ : 0 < nI) (_ : Fin m → Fin k)
      (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ)
      (_ : ∀ c : Fin nC, IsProbDist (P c)) (_ : ∀ i : Fin nI, IsProbDist (Q i))
      (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1), True :=
  ⟨3, 2, 1, 1, by norm_num, by norm_num, ![0, 1, 1], ![![1, 0, 0]], ![![0, 1, 0]],
    fun c => by fin_cases c; exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩,
    fun i => by fin_cases i; exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩,
    1 / 2, by norm_num, by norm_num, trivial⟩

end CalibratedPvgRefinementParadox.Sanity
