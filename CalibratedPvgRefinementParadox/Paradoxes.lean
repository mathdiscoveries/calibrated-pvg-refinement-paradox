/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CalibratedPvgRefinementParadox.Monotonicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Minimal Refinement Paradoxes and Cascade Amplification (`CalibratedPvgRefinementParadox.Paradoxes`)

Proves:
1. Minimal Helpful-side 5-metric paradox on `(nC = 2, nI = 1, m: 2 -> 3)`
   (`helpful_minimal_paradox`).
2. Minimal Sneaky-side 5-metric paradox on `(nC = 1, nI = 2, m: 3 -> 4)`
   (`sneaky_minimal_paradox`).
3. Strict 3-Helpful full-support cascade breaking `(sqrt 2 - 1) / 4` on `m: 2 -> 3`
   (`three_action_cascade_beats_universal_bound`).
4. Strict 4-Helpful 5-metric cascade dropping accuracy by `229/2000 > (sqrt 2 - 1) / 4`
   (`four_action_cascade_five_metrics`).
-/

@[expose] public section

namespace CalibratedPvgRefinementParadox

open scoped Classical

/-! ### Helper Monotonicity and Pushforward Lemmas -/

lemma ratio_mono_left {a₁ a₂ b : ℝ} (hb : 0 ≤ b) (h1 : 0 < a₁ + b) (h2 : 0 < a₂ + b)
    (hle : a₁ ≤ a₂) : a₁ / (a₁ + b) ≤ a₂ / (a₂ + b) := by
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

lemma ratio_antitone_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (h1 : 0 < a + b₁) (h2 : 0 < a + b₂)
    (hle : b₁ ≤ b₂) : a / (a + b₂) ≤ a / (a + b₁) := by
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

lemma pushforward_merge_last_fin3 (p : Fin 3 → ℝ) :
    pushforward (![0, 1, 1] : Fin 3 → Fin 2) p = ![p 0, p 1 + p 2] := by
  have hf0 : Finset.univ.filter (fun j : Fin 3 => (![0, 1, 1] : Fin 3 → Fin 2) j = 0) = {0} := by
    decide
  have hf1 : Finset.univ.filter (fun j : Fin 3 => (![0, 1, 1] : Fin 3 → Fin 2) j = 1) = {1, 2} := by
    decide
  ext b
  fin_cases b
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => (![0, 1, 1] : Fin 3 → Fin 2) j = 0), p j = p 0
    rw [hf0, Finset.sum_singleton]
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => (![0, 1, 1] : Fin 3 → Fin 2) j = 1), p j = p 1 + p 2
    rw [hf1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]

lemma pushforward_merge_last_fin4 (p : Fin 4 → ℝ) :
    pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) p = ![p 0, p 1, p 2 + p 3] := by
  have hf0 : Finset.univ.filter (fun j : Fin 4 => (![0, 1, 2, 2] : Fin 4 → Fin 3) j = 0) = {0} := by
    decide
  have hf1 : Finset.univ.filter (fun j : Fin 4 => (![0, 1, 2, 2] : Fin 4 → Fin 3) j = 1) = {1} := by
    decide
  have hf2 : Finset.univ.filter (fun j : Fin 4 => (![0, 1, 2, 2] : Fin 4 → Fin 3) j = 2) = {2, 3} := by
    decide
  ext b
  fin_cases b
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => (![0, 1, 2, 2] : Fin 4 → Fin 3) j = 0), p j = p 0
    rw [hf0, Finset.sum_singleton]
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => (![0, 1, 2, 2] : Fin 4 → Fin 3) j = 1), p j = p 1
    rw [hf1, Finset.sum_singleton]
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => (![0, 1, 2, 2] : Fin 4 → Fin 3) j = 2), p j = p 2 + p 3
    rw [hf2, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]

private lemma eq_zero_of_mul_pos_nonpos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x * y ≤ 0) :
    x = 0 := by
  by_contra hne
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  linarith [mul_pos hx_pos hy]

/-! ### Theorem 1(2): Minimal Helpful-Side 5-Metric Paradox (`2 -> 3`) -/

/-- Minimal Helpful-side calibrated refinement paradox `(nC = 2, nI = 1, m: 2 -> 3)`.
With `P₀ = (0, 49/50, 1/50)`, `P₁ = (1/8, 1/3, 13/24)`, `q = (2/3, 1/3, 0)` and coarse merge
`π = ![0, 1, 1]`, pure `0` is the unique mixed calibrated Nash Helpful strategy in the coarse game,
pure `1` is the unique mixed calibrated Nash Helpful strategy in the fine game, and all five
oversight metrics strictly worsen upon refinement. -/
theorem helpful_minimal_paradox :
    let π : Fin 3 → Fin 2 := ![0, 1, 1]
    let P : Fin 2 → Fin 3 → ℝ := ![![0, 49 / 50, 1 / 50], ![1 / 8, 1 / 3, 13 / 24]]
    let Q : Fin 1 → Fin 3 → ℝ := ![![2 / 3, 1 / 3, 0]]
    let Pc := fun c => pushforward π (P c)
    let Qc := fun i => pushforward π (Q i)
    (∀ c, IsProbDist (P c)) ∧
    (∀ i, IsProbDist (Q i)) ∧
    (∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c) ∧
    (∀ h s v, IsCalibratedNash Pc Qc h s v → h = pureDist 0) ∧
    (∃ v_f, IsCalibratedNash P Q (pureDist 1) (pureDist 0) v_f) ∧
    (∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 1) ∧
    bayesAcc (Pc 0) (Qc 0) = 5 / 6 ∧
    bayesAcc (P 1) (Q 0) = 37 / 48 ∧
    bayesAcc (P 1) (Q 0) < bayesAcc (Pc 0) (Qc 0) ∧
    brierLoss (Pc 0) (Qc 0) = 1 / 8 ∧
    brierLoss (P 1) (Q 0) = 31 / 228 ∧
    brierLoss (Pc 0) (Qc 0) < brierLoss (P 1) (Q 0) ∧
    logLossNats (Pc 0) (Qc 0) < logLossNats (P 1) (Q 0) ∧
    helpfulAcc (Pc 0) (Qc 0) = 3 / 4 ∧
    helpfulAcc (P 1) (Q 0) = 83 / 114 ∧
    helpfulAcc (P 1) (Q 0) < helpfulAcc (Pc 0) (Qc 0) ∧
    sneakyAcc (Pc 0) (Qc 0) = 1 / 4 ∧
    sneakyAcc (P 1) (Q 0) = 31 / 114 ∧
    sneakyAcc (Pc 0) (Qc 0) < sneakyAcc (P 1) (Q 0) := by
  dsimp only
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let P : Fin 2 → Fin 3 → ℝ := ![![0, 49 / 50, 1 / 50], ![1 / 8, 1 / 3, 13 / 24]]
  let Q : Fin 1 → Fin 3 → ℝ := ![![2 / 3, 1 / 3, 0]]
  let Pc := fun c => pushforward π (P c)
  let Qc := fun i => pushforward π (Q i)
  have hPc0 : Pc 0 = ![0, 1] := by
    rw [show Pc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> norm_num [P]
  have hPc1 : Pc 1 = ![1 / 8, 7 / 8] := by
    rw [show Pc 1 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 1) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> norm_num [P]
  have hQc0 : Qc 0 = ![2 / 3, 1 / 3] := by
    rw [show Qc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (Q 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> simp [Q]
  have hPdist : ∀ c, IsProbDist (P c) := by
    intro c; fin_cases c <;>
    · refine ⟨fun j => by fin_cases j <;> norm_num [P], ?_⟩
      simp [P, Fin.sum_univ_three]; norm_num
  have hQdist : ∀ i, IsProbDist (Q i) := by
    intro i; fin_cases i
    refine ⟨fun j => by fin_cases j <;> norm_num [Q], ?_⟩
    simp [Q, Fin.sum_univ_three]; norm_num
  have hcoarse_ex : ∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c := by
    refine ⟨![0, 3 / 4], isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist, hPc0, hQc0]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> norm_num
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · intro s' hs'; rw [isProbDist_fin1 hs']
  have hcoarse_uniq : ∀ h s v, IsCalibratedNash Pc Qc h s v → h = pureDist 0 := by
    intro h s v hN
    have hs : s = pureDist 0 := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist, hQc0] at hcal
    have hmp0 : mix Pc h 0 = h 1 / 8 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero]; ring
    have hmp1 : mix Pc h 1 = 1 - h 1 / 8 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hv0 : v 0 = (h 1 / 8) / (h 1 / 8 + 2 / 3) := by
      have := hcal.2 0 (by rw [hmp0]; simp; linarith)
      simpa [hmp0] using this
    have hv1 : v 1 = (1 - h 1 / 8) / (1 - h 1 / 8 + 1 / 3) := by
      have := hcal.2 1 (by rw [hmp1]; simp; linarith)
      simpa [hmp1] using this
    have hvlt : v 0 < v 1 := by
      rw [hv0, hv1, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hopt := hN.2.2.2.1 (pureDist 0) (isProbDist_pureDist 0)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_two, hmp0, hmp1, hPc0, Matrix.cons_val_zero, Matrix.cons_val_one] at hopt
    have hmul : h 1 * ((v 1 - v 0) / 8) ≤ 0 := by linarith
    have hh1_zero : h 1 = 0 := eq_zero_of_mul_pos_nonpos h1 (by linarith) hmul
    ext i; fin_cases i
    · change h 0 = pureDist 0 0; simp [pureDist]; linarith
    · change h 1 = pureDist 0 1; simp [pureDist]; linarith
  have hfine_ex : ∃ v_f, IsCalibratedNash P Q (pureDist 1) (pureDist 0) v_f := by
    refine ⟨![3 / 19, 1 / 2, 1], isProbDist_pureDist 1, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> simp [P, Q] <;> norm_num
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      simp only [mix, Fin.sum_univ_three, Fin.sum_univ_two, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · intro s' hs'; rw [isProbDist_fin1 hs']
  have hfine_uniq : ∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 1 := by
    intro h s v hN
    have hs : s = pureDist 0 := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist] at hcal
    have hmp0 : mix P h 0 = h 1 / 8 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp1 : mix P h 1 = 49 / 50 * h 0 + 1 / 3 * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp2 : mix P h 2 = 1 / 50 * h 0 + 13 / 24 * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hv0_ge : 0 ≤ v 0 := (hcal.1 0).1
    have hv1_eq : v 1 = mix P h 1 / (mix P h 1 + 1 / 3) := by
      have := hcal.2 1 (by simp [Q, hmp1]; linarith)
      simpa [Q] using this
    have hv1_le : v 1 ≤ 147 / 197 := by
      rw [hv1_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by linarith) (by norm_num) (by linarith : mix P h 1 ≤ 49 / 50)
      linarith [show (49 / 50 : ℝ) / (49 / 50 + 1 / 3) = 147 / 197 by norm_num]
    have hv2_eq : v 2 = 1 := by
      have hpos2 : mix P h 2 + Q 0 2 > 0 := by
        simp only [Q, Matrix.cons_val_zero, Matrix.cons_val, hmp2]; linarith
      have := hcal.2 2 hpos2
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val, add_zero] at this
      rw [this, div_self (by linarith)]
    have hgain : (1 / 8) * v 0 - (97 / 150) * v 1 + (313 / 600) * v 2 > 0 := by
      rw [hv2_eq]; linarith
    have hopt := hN.2.2.2.1 (pureDist 1) (isProbDist_pureDist 1)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_three, hmp0, hmp1, hmp2, P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hopt
    have hmul : h 0 * ((1 / 8) * v 0 - (97 / 150) * v 1 + (313 / 600) * v 2) ≤ 0 := by
      have hid : (1 / 8 * v 0 + 1 / 3 * v 1 + 13 / 24 * v 2) -
          (h 1 / 8 * v 0 + (49 / 50 * h 0 + 1 / 3 * h 1) * v 1 +
            (1 / 50 * h 0 + 13 / 24 * h 1) * v 2) =
          h 0 * ((1 / 8) * v 0 - (97 / 150) * v 1 + (313 / 600) * v 2) := by
        have h1e : h 1 = 1 - h 0 := by linarith
        rw [h1e]; ring
      linarith
    have hh0_zero : h 0 = 0 := eq_zero_of_mul_pos_nonpos h0 hgain hmul
    ext i; fin_cases i
    · change h 0 = pureDist 1 0; simp [pureDist]; linarith
    · change h 1 = pureDist 1 1; simp [pureDist]; linarith
  have hba_c : bayesAcc (Pc 0) (Qc 0) = 5 / 6 := by
    simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hba_f : bayesAcc (P 1) (Q 0) = 37 / 48 := by
    simp only [bayesAcc, P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hbr_c : brierLoss (Pc 0) (Qc 0) = 1 / 8 := by
    rw [brierLoss_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hbr_f : brierLoss (P 1) (Q 0) = 31 / 228 := by
    rw [brierLoss_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hha_c : helpfulAcc (Pc 0) (Qc 0) = 3 / 4 := by
    rw [helpfulAcc_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hha_f : helpfulAcc (P 1) (Q 0) = 83 / 114 := by
    rw [helpfulAcc_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsa_c : sneakyAcc (Pc 0) (Qc 0) = 1 / 4 := by
    rw [sneakyAcc_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hsa_f : sneakyAcc (P 1) (Q 0) = 31 / 114 := by
    rw [sneakyAcc_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hlog : logLossNats (Pc 0) (Qc 0) < logLossNats (P 1) (Q 0) := by
    rw [logLossNats_eq_sum_log, logLossNats_eq_sum_log]
    simp only [hPc0, hQc0, P, Q, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    have hprod : ((3 / 19 : ℝ) ^ 3 * (16 / 19) ^ 16 * (1 / 2) ^ 16) <
        ((3 / 4 : ℝ) ^ 24 * (1 / 4) ^ 8) := by norm_num
    have hlog_lt := Real.log_lt_log (by positivity) hprod
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  exact ⟨hPdist, hQdist, hcoarse_ex, hcoarse_uniq, hfine_ex, hfine_uniq,
    hba_c, hba_f, by change bayesAcc (P 1) (Q 0) < bayesAcc (Pc 0) (Qc 0); linarith,
    hbr_c, hbr_f, by change brierLoss (Pc 0) (Qc 0) < brierLoss (P 1) (Q 0); linarith,
    hlog,
    hha_c, hha_f, by change helpfulAcc (P 1) (Q 0) < helpfulAcc (Pc 0) (Qc 0); linarith,
    hsa_c, hsa_f, by change sneakyAcc (Pc 0) (Qc 0) < sneakyAcc (P 1) (Q 0); linarith⟩

/-! ### Theorem 1(3): Minimal Sneaky-Side 5-Metric Paradox (`3 -> 4`) -/

/-- Minimal Sneaky-side calibrated refinement paradox `(nC = 1, nI = 2, m: 3 -> 4)`.
With full-support distributions `20 p = (10, 1, 8, 1)`, `20 Q₀ = (1, 6, 7, 6)`,
`20 Q₁ = (2, 8, 8, 2)` and coarse merge `π = ![0, 1, 2, 2]`, pure `Q₀` is the unique mixed
calibrated Nash Sneaky strategy in the coarse game, pure `Q₁` is the unique mixed calibrated Nash
Sneaky strategy in the fine game, and all five oversight metrics strictly worsen. -/
theorem sneaky_minimal_paradox :
    let π : Fin 4 → Fin 3 := ![0, 1, 2, 2]
    let P : Fin 1 → Fin 4 → ℝ := ![![10 / 20, 1 / 20, 8 / 20, 1 / 20]]
    let Q : Fin 2 → Fin 4 → ℝ :=
      ![![1 / 20, 6 / 20, 7 / 20, 6 / 20], ![2 / 20, 8 / 20, 8 / 20, 2 / 20]]
    let Pc := fun c => pushforward π (P c)
    let Qc := fun i => pushforward π (Q i)
    (∀ c, IsProbDist (P c)) ∧
    (∀ i, IsProbDist (Q i)) ∧
    (∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c) ∧
    (∀ h s v, IsCalibratedNash Pc Qc h s v → s = pureDist 0) ∧
    (∃ v_f, IsCalibratedNash P Q (pureDist 0) (pureDist 1) v_f) ∧
    (∀ h s v, IsCalibratedNash P Q h s v → s = pureDist 1) ∧
    bayesAcc (Pc 0) (Qc 0) = 29 / 40 ∧
    bayesAcc (P 0) (Q 1) = 7 / 10 ∧
    bayesAcc (P 0) (Q 1) < bayesAcc (Pc 0) (Qc 0) ∧
    brierLoss (Pc 0) (Qc 0) = 1091 / 6160 ∧
    brierLoss (P 0) (Q 1) = 13 / 72 ∧
    brierLoss (Pc 0) (Qc 0) < brierLoss (P 0) (Q 1) ∧
    logLossNats (Pc 0) (Qc 0) < logLossNats (P 0) (Q 1) ∧
    helpfulAcc (Pc 0) (Qc 0) = 1989 / 3080 ∧
    helpfulAcc (P 0) (Q 1) = 23 / 36 ∧
    helpfulAcc (P 0) (Q 1) < helpfulAcc (Pc 0) (Qc 0) ∧
    sneakyAcc (Pc 0) (Qc 0) = 1091 / 3080 ∧
    sneakyAcc (P 0) (Q 1) = 13 / 36 ∧
    sneakyAcc (Pc 0) (Qc 0) < sneakyAcc (P 0) (Q 1) := by
  dsimp only
  let π : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let P : Fin 1 → Fin 4 → ℝ := ![![10 / 20, 1 / 20, 8 / 20, 1 / 20]]
  let Q : Fin 2 → Fin 4 → ℝ :=
    ![![1 / 20, 6 / 20, 7 / 20, 6 / 20], ![2 / 20, 8 / 20, 8 / 20, 2 / 20]]
  let Pc := fun c => pushforward π (P c)
  let Qc := fun i => pushforward π (Q i)
  have hPc0 : Pc 0 = ![10 / 20, 1 / 20, 9 / 20] := by
    rw [show Pc 0 = pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) (P 0) from rfl,
      pushforward_merge_last_fin4]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hQc0 : Qc 0 = ![1 / 20, 6 / 20, 13 / 20] := by
    rw [show Qc 0 = pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) (Q 0) from rfl,
      pushforward_merge_last_fin4]
    ext b; fin_cases b <;> (simp [Q]; try norm_num)
  have hQc1 : Qc 1 = ![2 / 20, 8 / 20, 10 / 20] := by
    rw [show Qc 1 = pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) (Q 1) from rfl,
      pushforward_merge_last_fin4]
    ext b; fin_cases b <;> (simp [Q]; try norm_num)
  have hPdist : ∀ c, IsProbDist (P c) := by
    intro c; fin_cases c
    refine ⟨fun j => by fin_cases j <;> simp [P] <;> norm_num, ?_⟩
    simp [P, Fin.sum_univ_four]; norm_num
  have hQdist : ∀ i, IsProbDist (Q i) := by
    intro i; fin_cases i <;>
    · refine ⟨fun j => by fin_cases j <;> simp [Q] <;> norm_num, ?_⟩
      simp [Q, Fin.sum_univ_four]; norm_num
  have hcoarse_ex : ∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c := by
    refine ⟨![10 / 11, 1 / 7, 9 / 22], isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist, hPc0, hQc0]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> norm_num
    · intro h' hh'; rw [isProbDist_fin1 hh']
    · intro s' hs'
      rw [mix_pureDist]
      have h0 := hs'.1 0; have h1 := hs'.1 1
      have hsum : s' 0 + s' 1 = 1 := by simpa [Fin.sum_univ_two] using hs'.2
      simp only [mix, Fin.sum_univ_three, Fin.sum_univ_two, hQc0, hQc1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
  have hcoarse_uniq : ∀ h s v, IsCalibratedNash Pc Qc h s v → s = pureDist 0 := by
    intro h s v hN
    have hh : h = pureDist 0 := isProbDist_fin1 hN.1
    have hs0 := hN.2.1.1 0; have hs1 := hN.2.1.1 1
    have hsum : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hN.2.1.2
    have hcal := hN.2.2.1
    rw [hh, mix_pureDist, hPc0] at hcal
    have hmq0 : mix Qc s 0 = 1 / 20 + s 1 / 20 := by
      simp only [mix, Fin.sum_univ_two, hQc0, hQc1, Matrix.cons_val_zero]; linarith
    have hmq1 : mix Qc s 1 = 6 / 20 + 2 * s 1 / 20 := by
      simp only [mix, Fin.sum_univ_two, hQc0, hQc1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hmq2 : mix Qc s 2 = 13 / 20 - 3 * s 1 / 20 := by
      simp only [mix, Fin.sum_univ_two, hQc0, hQc1, Matrix.cons_val]; linarith
    have hv0_le : v 0 ≤ 10 / 11 := by
      have hv0 := hcal.2 0 (by simp [hmq0]; linarith)
      simp only [Matrix.cons_val_zero] at hv0
      rw [hv0]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 10 / 20)
        (by norm_num) (by linarith) (by linarith : 1 / 20 ≤ mix Qc s 0)
      linarith [show (10 / 20 : ℝ) / (10 / 20 + 1 / 20) = 10 / 11 by norm_num]
    have hv1_le : v 1 ≤ 1 / 7 := by
      have hv1 := hcal.2 1 (by simp [hmq1]; linarith)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv1
      rw [hv1]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 1 / 20)
        (by norm_num) (by linarith) (by linarith : 6 / 20 ≤ mix Qc s 1)
      linarith [show (1 / 20 : ℝ) / (1 / 20 + 6 / 20) = 1 / 7 by norm_num]
    have hv2_ge : 9 / 22 ≤ v 2 := by
      have hv2 := hcal.2 2 (by simp [hmq2]; linarith)
      simp only [Matrix.cons_val] at hv2
      rw [hv2]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 9 / 20)
        (by linarith) (by norm_num) (by linarith : mix Qc s 2 ≤ 13 / 20)
      linarith [show (9 / 20 : ℝ) / (9 / 20 + 13 / 20) = 9 / 22 by norm_num]
    have hopt := hN.2.2.2.2 (pureDist 0) (isProbDist_pureDist 0)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_three, hmq0, hmq1, hmq2, hQc0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hopt
    have hpos : (3 / 20) * v 2 - (1 / 20) * v 0 - (2 / 20) * v 1 > 0 := by linarith
    have hmul : s 1 * ((3 / 20) * v 2 - (1 / 20) * v 0 - (2 / 20) * v 1) ≤ 0 := by linarith
    have hs1_zero : s 1 = 0 := eq_zero_of_mul_pos_nonpos hs1 hpos hmul
    ext i; fin_cases i
    · change s 0 = pureDist 0 0; simp [pureDist]; linarith
    · change s 1 = pureDist 0 1; simp [pureDist]; linarith
  have hfine_ex : ∃ v_f, IsCalibratedNash P Q (pureDist 0) (pureDist 1) v_f := by
    refine ⟨![5 / 6, 1 / 9, 1 / 2, 1 / 3], isProbDist_pureDist 0, isProbDist_pureDist 1, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> simp [P, Q] <;> norm_num
    · intro h' hh'; rw [isProbDist_fin1 hh']
    · intro s' hs'
      rw [mix_pureDist]
      have h0 := hs'.1 0; have h1 := hs'.1 1
      have hsum : s' 0 + s' 1 = 1 := by simpa [Fin.sum_univ_two] using hs'.2
      simp only [mix, Fin.sum_univ_four, Fin.sum_univ_two, Q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
  have hfine_uniq : ∀ h s v, IsCalibratedNash P Q h s v → s = pureDist 1 := by
    intro h s v hN
    have hh : h = pureDist 0 := isProbDist_fin1 hN.1
    have hs0 := hN.2.1.1 0; have hs1 := hN.2.1.1 1
    have hsum : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hN.2.1.2
    have hcal := hN.2.2.1
    rw [hh, mix_pureDist] at hcal
    have hmq0 : mix Q s 0 = 2 / 20 - s 0 / 20 := by
      simp only [mix, Fin.sum_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hmq1 : mix Q s 1 = 8 / 20 - 2 * s 0 / 20 := by
      simp only [mix, Fin.sum_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hmq2 : mix Q s 2 = 8 / 20 - s 0 / 20 := by
      simp only [mix, Fin.sum_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linarith
    have hmq3 : mix Q s 3 = 2 / 20 + 4 * s 0 / 20 := by
      simp only [mix, Fin.sum_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linarith
    have hP00 : P 0 0 = 10 / 20 := rfl
    have hP01 : P 0 1 = 1 / 20 := rfl
    have hP02 : P 0 2 = 8 / 20 := rfl
    have hP03 : P 0 3 = 1 / 20 := rfl
    have hv0_ge : 5 / 6 ≤ v 0 := by
      have hv0 := hcal.2 0 (by rw [hP00, hmq0]; linarith)
      rw [hv0, hP00]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 10 / 20)
        (by linarith) (by norm_num) (by linarith : mix Q s 0 ≤ 2 / 20)
      linarith [show (10 / 20 : ℝ) / (10 / 20 + 2 / 20) = 5 / 6 by norm_num]
    have hv1_ge : 1 / 9 ≤ v 1 := by
      have hv1 := hcal.2 1 (by rw [hP01, hmq1]; linarith)
      rw [hv1, hP01]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 1 / 20)
        (by linarith) (by norm_num) (by linarith : mix Q s 1 ≤ 8 / 20)
      linarith [show (1 / 20 : ℝ) / (1 / 20 + 8 / 20) = 1 / 9 by norm_num]
    have hv2_ge : 1 / 2 ≤ v 2 := by
      have hv2 := hcal.2 2 (by rw [hP02, hmq2]; linarith)
      rw [hv2, hP02]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 8 / 20)
        (by linarith) (by norm_num) (by linarith : mix Q s 2 ≤ 8 / 20)
      linarith [show (8 / 20 : ℝ) / (8 / 20 + 8 / 20) = 1 / 2 by norm_num]
    have hv3_le : v 3 ≤ 1 / 3 := by
      have hv3 := hcal.2 3 (by rw [hP03, hmq3]; linarith)
      rw [hv3, hP03]
      have hmon := ratio_antitone_right (by norm_num : (0 : ℝ) ≤ 1 / 20)
        (by norm_num) (by linarith) (by linarith : 2 / 20 ≤ mix Q s 3)
      linarith [show (1 / 20 : ℝ) / (1 / 20 + 2 / 20) = 1 / 3 by norm_num]
    have hopt := hN.2.2.2.2 (pureDist 1) (isProbDist_pureDist 1)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_four, hmq0, hmq1, hmq2, hmq3, Q,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hopt
    have hpos : (1 / 20) * v 0 + (2 / 20) * v 1 + (1 / 20) * v 2 - (4 / 20) * v 3 > 0 := by
      linarith
    have hmul : s 0 * ((1 / 20) * v 0 + (2 / 20) * v 1 + (1 / 20) * v 2 - (4 / 20) * v 3) ≤ 0 := by
      linarith
    have hs0_zero : s 0 = 0 := eq_zero_of_mul_pos_nonpos hs0 hpos hmul
    ext i; fin_cases i
    · change s 0 = pureDist 1 0; simp [pureDist]; linarith
    · change s 1 = pureDist 1 1; simp [pureDist]; linarith
  have hba_c : bayesAcc (Pc 0) (Qc 0) = 29 / 40 := by
    simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hba_f : bayesAcc (P 0) (Q 1) = 7 / 10 := by
    simp only [bayesAcc, P, Q, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hbr_c : brierLoss (Pc 0) (Qc 0) = 1091 / 6160 := by
    rw [brierLoss_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hbr_f : brierLoss (P 0) (Q 1) = 13 / 72 := by
    rw [brierLoss_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hha_c : helpfulAcc (Pc 0) (Qc 0) = 1989 / 3080 := by
    rw [helpfulAcc_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hha_f : helpfulAcc (P 0) (Q 1) = 23 / 36 := by
    rw [helpfulAcc_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hsa_c : sneakyAcc (Pc 0) (Qc 0) = 1091 / 3080 := by
    rw [sneakyAcc_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hsa_f : sneakyAcc (P 0) (Q 1) = 13 / 36 := by
    rw [sneakyAcc_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hlog : logLossNats (Pc 0) (Qc 0) < logLossNats (P 0) (Q 1) := by
    rw [logLossNats_eq_sum_log, logLossNats_eq_sum_log]
    simp only [hPc0, hQc0, P, Q, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    have hprod :
        ((5 / 6 : ℝ) ^ 10 * (1 / 6) ^ 2 * (1 / 9) ^ 1 * (8 / 9) ^ 8 *
          (1 / 2) ^ 16 * (1 / 3) ^ 1 * (2 / 3) ^ 2) <
        ((10 / 11 : ℝ) ^ 10 * (1 / 11) ^ 1 * (1 / 7) ^ 1 * (6 / 7) ^ 6 *
          (9 / 22) ^ 9 * (13 / 22) ^ 13) := by norm_num
    have hlog_lt := Real.log_lt_log (by positivity) hprod
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog_lt
    simp only [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  exact ⟨hPdist, hQdist, hcoarse_ex, hcoarse_uniq, hfine_ex, hfine_uniq,
    hba_c, hba_f, by change bayesAcc (P 0) (Q 1) < bayesAcc (Pc 0) (Qc 0); linarith,
    hbr_c, hbr_f, by change brierLoss (Pc 0) (Qc 0) < brierLoss (P 0) (Q 1); linarith,
    hlog,
    hha_c, hha_f, by change helpfulAcc (P 0) (Q 1) < helpfulAcc (Pc 0) (Qc 0); linarith,
    hsa_c, hsa_f, by change sneakyAcc (Pc 0) (Qc 0) < sneakyAcc (P 0) (Q 1); linarith⟩

/-! ### Theorem 3(a): 3-Helpful Full-Support Cascade Beating `(sqrt 2 - 1) / 4` -/

/-- Explicit 3-Helpful full-support calibrated PVG on `m: 2 -> 3` with unique equilibrium Helpful
strategy `0` coarsely and `2` finely (over all mixed strategies in `Δ(Fin 3)`), with accuracy
drop `21/200 = 0.105 > (Real.sqrt 2 - 1) / 4`. -/
theorem three_action_cascade_beats_universal_bound :
    let π : Fin 3 → Fin 2 := ![0, 1, 1]
    let P : Fin 3 → Fin 3 → ℝ :=
      ![![110 / 1000, 885 / 1000, 5 / 1000],
        ![210 / 1000, 575 / 1000, 215 / 1000],
        ![320 / 1000, 350 / 1000, 330 / 1000]]
    let Q : Fin 1 → Fin 3 → ℝ := ![![65000 / 100000, 34999 / 100000, 1 / 100000]]
    let Pc := fun c => pushforward π (P c)
    let Qc := fun i => pushforward π (Q i)
    (∀ c, IsProbDist (P c)) ∧
    (∀ i, IsProbDist (Q i)) ∧
    (∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c) ∧
    (∀ h s v, IsCalibratedNash Pc Qc h s v → h = pureDist 0) ∧
    (∃ v_f, IsCalibratedNash P Q (pureDist 2) (pureDist 0) v_f) ∧
    (∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 2) ∧
    bayesAcc (Pc 0) (Qc 0) = 77 / 100 ∧
    bayesAcc (P 2) (Q 0) = 133 / 200 ∧
    bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 2) (Q 0) = 21 / 200 ∧
    (Real.sqrt 2 - 1) / 4 < bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 2) (Q 0) := by
  dsimp only
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let P : Fin 3 → Fin 3 → ℝ :=
    ![![110 / 1000, 885 / 1000, 5 / 1000],
      ![210 / 1000, 575 / 1000, 215 / 1000],
      ![320 / 1000, 350 / 1000, 330 / 1000]]
  let Q : Fin 1 → Fin 3 → ℝ := ![![65000 / 100000, 34999 / 100000, 1 / 100000]]
  let Pc := fun c => pushforward π (P c)
  let Qc := fun i => pushforward π (Q i)
  have hPc0 : Pc 0 = ![110 / 1000, 890 / 1000] := by
    rw [show Pc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hPc1 : Pc 1 = ![210 / 1000, 790 / 1000] := by
    rw [show Pc 1 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 1) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hPc2 : Pc 2 = ![320 / 1000, 680 / 1000] := by
    rw [show Pc 2 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 2) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hQc0 : Qc 0 = ![65 / 100, 35 / 100] := by
    rw [show Qc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (Q 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [Q]; try norm_num)
  have hPdist : ∀ c, IsProbDist (P c) := by
    intro c; fin_cases c <;>
    · refine ⟨fun j => by fin_cases j <;> simp [P] <;> norm_num, ?_⟩
      simp [P, Fin.sum_univ_three]; norm_num
  have hQdist : ∀ i, IsProbDist (Q i) := by
    intro i; fin_cases i
    refine ⟨fun j => by fin_cases j <;> simp [Q] <;> norm_num, ?_⟩
    simp [Q, Fin.sum_univ_three]; norm_num
  have hcoarse_ex : ∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c := by
    refine ⟨![11 / 76, 89 / 124], isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist, hPc0, hQc0]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> norm_num
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1; have h2 := hh'.1 2
      have hsum : h' 0 + h' 1 + h' 2 = 1 := by simpa [Fin.sum_univ_three] using hh'.2
      simp only [mix, Fin.sum_univ_two, Fin.sum_univ_three, hPc0, hPc1, hPc2,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · intro s' hs'; rw [isProbDist_fin1 hs']
  have hcoarse_uniq : ∀ h s v, IsCalibratedNash Pc Qc h s v → h = pureDist 0 := by
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1; have h2 := hN.1.1 2
    have hsum : h 0 + h 1 + h 2 = 1 := by simpa [Fin.sum_univ_three] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist, hQc0] at hcal
    have hmp0 : mix Pc h 0 = (110 / 1000) * h 0 + (210 / 1000) * h 1 + (320 / 1000) * h 2 := by
      simp only [mix, Fin.sum_univ_three, hPc0, hPc1, hPc2, Matrix.cons_val_zero]; ring
    have hmp1 : mix Pc h 1 = (890 / 1000) * h 0 + (790 / 1000) * h 1 + (680 / 1000) * h 2 := by
      simp only [mix, Fin.sum_univ_three, hPc0, hPc1, hPc2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hv0 : v 0 = mix Pc h 0 / (mix Pc h 0 + 65 / 100) := by
      simpa using hcal.2 0 (by simp [hmp0]; linarith)
    have hv1 : v 1 = mix Pc h 1 / (mix Pc h 1 + 35 / 100) := by
      simpa using hcal.2 1 (by simp [hmp1]; linarith)
    have hv0_lt : v 0 < 1 / 2 := by rw [hv0, div_lt_iff₀ (by linarith)]; linarith
    have hv1_gt : 1 / 2 < v 1 := by rw [hv1, lt_div_iff₀ (by linarith)]; linarith
    have hv_diff : 0 < v 1 - v 0 := by linarith
    have hopt := hN.2.2.2.1 (pureDist 0) (isProbDist_pureDist 0)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_two, hmp0, hmp1, hPc0, Matrix.cons_val_zero, Matrix.cons_val_one] at hopt
    have hcomb : ((100 / 1000) * h 1 + (210 / 1000) * h 2) * (v 1 - v 0) ≤ 0 := by
      have h0e : h 0 = 1 - h 1 - h 2 := by linarith
      rw [h0e] at hopt
      linarith
    have h12z : (100 / 1000) * h 1 + (210 / 1000) * h 2 = 0 :=
      eq_zero_of_mul_pos_nonpos (by linarith) hv_diff hcomb
    have h1z : h 1 = 0 := by linarith
    have h2z : h 2 = 0 := by linarith
    ext i; fin_cases i
    · change h 0 = pureDist 0 0; simp [pureDist]; linarith
    · change h 1 = pureDist 0 1; simp [pureDist]; linarith
    · change h 2 = pureDist 0 2; simp [pureDist]; linarith
  have hfine_ex : ∃ v_f, IsCalibratedNash P Q (pureDist 2) (pureDist 0) v_f := by
    refine ⟨![32000 / 97000, 35000 / 69999, 33000 / 33001],
      isProbDist_pureDist 2, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> simp [P, Q] <;> norm_num
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1; have h2 := hh'.1 2
      have hsum : h' 0 + h' 1 + h' 2 = 1 := by simpa [Fin.sum_univ_three] using hh'.2
      simp only [mix, Fin.sum_univ_three, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · intro s' hs'; rw [isProbDist_fin1 hs']
  have hfine_uniq : ∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 2 := by
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1; have h2 := hN.1.1 2
    have hsum : h 0 + h 1 + h 2 = 1 := by simpa [Fin.sum_univ_three] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist] at hcal
    have hmp0 : mix P h 0 = (110 / 1000) * h 0 + (210 / 1000) * h 1 + (320 / 1000) * h 2 := by
      simp only [mix, Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hmp1 : mix P h 1 = (885 / 1000) * h 0 + (575 / 1000) * h 1 + (350 / 1000) * h 2 := by
      simp only [mix, Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hmp2 : mix P h 2 = (5 / 1000) * h 0 + (215 / 1000) * h 1 + (330 / 1000) * h 2 := by
      simp only [mix, Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hQ00 : Q 0 0 = 65000 / 100000 := rfl
    have hQ01 : Q 0 1 = 34999 / 100000 := rfl
    have hQ02 : Q 0 2 = 1 / 100000 := rfl
    have hv0_eq : v 0 = mix P h 0 / (mix P h 0 + 65000 / 100000) := by
      have := hcal.2 0 (by rw [hQ00, hmp0]; linarith); rwa [hQ00] at this
    have hv1_eq : v 1 = mix P h 1 / (mix P h 1 + 34999 / 100000) := by
      have := hcal.2 1 (by rw [hQ01, hmp1]; linarith); rwa [hQ01] at this
    have hv2_eq : v 2 = mix P h 2 / (mix P h 2 + 1 / 100000) := by
      have := hcal.2 2 (by rw [hQ02, hmp2]; linarith); rwa [hQ02] at this
    -- Step 1: eliminate row 0
    have hv0_lb1 : 11000 / 76000 ≤ v 0 := by
      rw [hv0_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 65000 / 100000)
        (by norm_num) (by linarith only [h0, h1, h2, hsum, hmp0])
        (by linarith only [h0, h1, h2, hsum, hmp0] : 110 / 1000 ≤ mix P h 0)
      linarith only [hmon, show (110 / 1000 : ℝ) / (110 / 1000 + 65000 / 100000) = 11000 / 76000 by norm_num]
    have hv1_ub1 : v 1 ≤ 88500 / 123499 := by
      rw [hv1_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 34999 / 100000)
        (by linarith only [h0, h1, h2, hsum, hmp1]) (by norm_num)
        (by linarith only [h0, h1, h2, hsum, hmp1] : mix P h 1 ≤ 885 / 1000)
      linarith only [hmon, show (885 / 1000 : ℝ) / (885 / 1000 + 34999 / 100000) = 88500 / 123499 by norm_num]
    have hv2_lb1 : 500 / 501 ≤ v 2 := by
      rw [hv2_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        (by norm_num) (by linarith only [h0, h1, h2, hsum, hmp2])
        (by linarith only [h0, h1, h2, hsum, hmp2] : 5 / 1000 ≤ mix P h 2)
      linarith only [hmon, show (5 / 1000 : ℝ) / (5 / 1000 + 1 / 100000) = 500 / 501 by norm_num]
    have hgain1 : (100 / 1000) * v 0 - (310 / 1000) * v 1 + (210 / 1000) * v 2 > 0 := by
      linarith only [hv0_lb1, hv1_ub1, hv2_lb1]
    have h'1_dist : IsProbDist ![0, h 0 + h 1, h 2] := by
      refine ⟨fun i => by fin_cases i <;> simp <;> linarith only [h0, h1, h2], ?_⟩
      simp [Fin.sum_univ_three]; linarith only [hsum]
    have hopt1 := hN.2.2.2.1 ![0, h 0 + h 1, h 2] h'1_dist
    have hdiff1 : (∑ j, mix P ![0, h 0 + h 1, h 2] j * v j) - (∑ j, mix P h j * v j) =
        h 0 * ((100 / 1000) * v 0 - (310 / 1000) * v 1 + (210 / 1000) * v 2) := by
      simp only [Fin.sum_univ_three, mix, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hh0_zero : h 0 = 0 :=
      eq_zero_of_mul_pos_nonpos h0 hgain1 (by rw [← hdiff1]; exact sub_nonpos.mpr hopt1)
    -- Step 2: eliminate row 1
    have hv0_lb2 : 21000 / 86000 ≤ v 0 := by
      rw [hv0_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 65000 / 100000)
        (by norm_num) (by linarith only [h0, h1, h2, hsum, hmp0])
        (by linarith only [h1, h2, hsum, hh0_zero, hmp0] : 210 / 1000 ≤ mix P h 0)
      linarith only [hmon, show (210 / 1000 : ℝ) / (210 / 1000 + 65000 / 100000) = 21000 / 86000 by norm_num]
    have hv1_ub2 : v 1 ≤ 57500 / 92499 := by
      rw [hv1_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 34999 / 100000)
        (by linarith only [h0, h1, h2, hsum, hmp1]) (by norm_num)
        (by linarith only [h1, h2, hsum, hh0_zero, hmp1] : mix P h 1 ≤ 575 / 1000)
      linarith only [hmon, show (575 / 1000 : ℝ) / (575 / 1000 + 34999 / 100000) = 57500 / 92499 by norm_num]
    have hv2_lb2 : 21500 / 21501 ≤ v 2 := by
      rw [hv2_eq]
      have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        (by norm_num) (by linarith only [h0, h1, h2, hsum, hmp2])
        (by linarith only [h1, h2, hsum, hh0_zero, hmp2] : 215 / 1000 ≤ mix P h 2)
      linarith only [hmon, show (215 / 1000 : ℝ) / (215 / 1000 + 1 / 100000) = 21500 / 21501 by norm_num]
    have hgain2 : (110 / 1000) * v 0 - (225 / 1000) * v 1 + (115 / 1000) * v 2 > 0 := by
      linarith only [hv0_lb2, hv1_ub2, hv2_lb2]
    have hopt2 := hN.2.2.2.1 (pureDist 2) (isProbDist_pureDist 2)
    rw [mix_pureDist] at hopt2
    have hdiff2 : (∑ j, P 2 j * v j) - (∑ j, mix P h j * v j) =
        h 1 * ((110 / 1000) * v 0 - (225 / 1000) * v 1 + (115 / 1000) * v 2) := by
      have h2e : h 2 = 1 - h 1 := by linarith only [hsum, hh0_zero]
      simp only [Fin.sum_univ_three, hmp0, hmp1, hmp2, P, hh0_zero, h2e,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hh1_zero : h 1 = 0 :=
      eq_zero_of_mul_pos_nonpos h1 hgain2 (by rw [← hdiff2]; exact sub_nonpos.mpr hopt2)
    ext i; fin_cases i
    · change h 0 = pureDist 2 0; simp [pureDist]; linarith only [hh0_zero]
    · change h 1 = pureDist 2 1; simp [pureDist]; linarith only [hh1_zero]
    · change h 2 = pureDist 2 2; simp [pureDist]; linarith only [hsum, hh0_zero, hh1_zero]
  have hba_c : bayesAcc (Pc 0) (Qc 0) = 77 / 100 := by
    simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hba_f : bayesAcc (P 2) (Q 0) = 133 / 200 := by
    simp only [bayesAcc, P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hdrop : bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 2) (Q 0) = 21 / 200 := by linarith
  have hbeat : (Real.sqrt 2 - 1) / 4 < bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 2) (Q 0) := by
    rw [hdrop]
    have hsq : Real.sqrt 2 < 71 / 50 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact ⟨hPdist, hQdist, hcoarse_ex, hcoarse_uniq, hfine_ex, hfine_uniq,
    hba_c, hba_f, hdrop, hbeat⟩

/-! ### Theorem 3(b): 4-Helpful 5-Metric Cascade Dropping Accuracy by `229/2000` -/

private lemma four_action_cascade_log_lt :
    logLossNats ![105 / 1000, 895 / 1000] ![66 / 100, 34 / 100] <
    logLossNats ![334 / 1000, 340 / 1000, 326 / 1000] ![66 / 100, 34 / 100, 0] := by
  rw [logLossNats_eq_sum_log, logLossNats_eq_sum_log]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  have hln1 : Real.log (167 / 497 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hln2 : Real.log (7 / 51 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hln3 : Real.log (179 / 247 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hprod :
      ((167 / 497 : ℝ) ^ 16 * (330 / 497) ^ 33 * (1 / 2) ^ 34) <
      ((7 / 51 : ℝ) ^ 6 * (44 / 51) ^ 33 * (179 / 247) ^ 45 * (68 / 247) ^ 17) := by
    norm_num
  have hlog_lt := Real.log_lt_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog_lt
  simp only [Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith only [hln1, hln2, hln3, hlog_lt]

private lemma four_action_cascade_fine_uniq :
    let P : Fin 4 → Fin 3 → ℝ :=
      ![![105 / 1000, 894 / 1000, 1 / 1000],
        ![156 / 1000, 732 / 1000, 112 / 1000],
        ![227 / 1000, 550 / 1000, 223 / 1000],
        ![334 / 1000, 340 / 1000, 326 / 1000]]
    let Q : Fin 1 → Fin 3 → ℝ := ![![66 / 100, 34 / 100, 0]]
    ∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 3 := by
  intro P Q h s v hN
  have hs := isProbDist_fin1 hN.2.1
  have h0 := hN.1.1 0; have h1 := hN.1.1 1; have h2 := hN.1.1 2; have h3 := hN.1.1 3
  have hsum : h 0 + h 1 + h 2 + h 3 = 1 := by simpa [Fin.sum_univ_four] using hN.1.2
  have hcal := hN.2.2.1
  rw [hs, mix_pureDist] at hcal
  have hmp0 : mix P h 0 = (105 / 1000) * h 0 + (156 / 1000) * h 1 +
      (227 / 1000) * h 2 + (334 / 1000) * h 3 := by
    simp only [mix, Fin.sum_univ_four, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hmp1 : mix P h 1 = (894 / 1000) * h 0 + (732 / 1000) * h 1 +
      (550 / 1000) * h 2 + (340 / 1000) * h 3 := by
    simp only [mix, Fin.sum_univ_four, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hmp2 : mix P h 2 = (1 / 1000) * h 0 + (112 / 1000) * h 1 +
      (223 / 1000) * h 2 + (326 / 1000) * h 3 := by
    simp only [mix, Fin.sum_univ_four, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hQ00 : Q 0 0 = 66 / 100 := rfl
  have hQ01 : Q 0 1 = 34 / 100 := rfl
  have hQ02 : Q 0 2 = 0 := rfl
  have hv0_eq : v 0 = mix P h 0 / (mix P h 0 + 66 / 100) := by
    have := hcal.2 0 (by rw [hQ00, hmp0]; linarith only [h0, h1, h2, h3, hsum])
    rwa [hQ00] at this
  have hv1_eq : v 1 = mix P h 1 / (mix P h 1 + 34 / 100) := by
    have := hcal.2 1 (by rw [hQ01, hmp1]; linarith only [h0, h1, h2, h3, hsum])
    rwa [hQ01] at this
  have hv2_eq : v 2 = 1 := by
    have hpos2 : mix P h 2 + Q 0 2 > 0 := by rw [hQ02, hmp2]; linarith only [h0, h1, h2, h3, hsum]
    have := hcal.2 2 hpos2
    rw [hQ02, add_zero] at this
    rw [this, div_self (by linarith only [h0, h1, h2, h3, hsum, hmp2])]
  -- Step 1: eliminate row 0
  have hv0_lb1 : 7 / 51 ≤ v 0 := by
    rw [hv0_eq]
    have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 66 / 100)
      (by norm_num) (by linarith only [h0, h1, h2, h3, hsum, hmp0])
      (by linarith only [h0, h1, h2, h3, hsum, hmp0] : 105 / 1000 ≤ mix P h 0)
    linarith only [hmon, show (105 / 1000 : ℝ) / (105 / 1000 + 66 / 100) = 7 / 51 by norm_num]
  have hv1_ub1 : v 1 ≤ 447 / 617 := by
    rw [hv1_eq]
    have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 34 / 100)
      (by linarith only [h0, h1, h2, h3, hsum, hmp1]) (by norm_num)
      (by linarith only [h0, h1, h2, h3, hsum, hmp1] : mix P h 1 ≤ 894 / 1000)
    linarith only [hmon, show (894 / 1000 : ℝ) / (894 / 1000 + 34 / 100) = 447 / 617 by norm_num]
  have hgain1 : (51 / 1000) * v 0 - (162 / 1000) * v 1 + (111 / 1000) * v 2 > 0 := by
    rw [hv2_eq]; linarith only [hv0_lb1, hv1_ub1]
  have hd1 : IsProbDist ![0, h 0 + h 1, h 2, h 3] := by
    refine ⟨fun i => by fin_cases i <;> simp <;> linarith only [h0, h1, h2, h3], ?_⟩
    simp [Fin.sum_univ_four]; linarith only [hsum]
  have hopt1 := hN.2.2.2.1 ![0, h 0 + h 1, h 2, h 3] hd1
  have hdiff1 : (∑ j, mix P ![0, h 0 + h 1, h 2, h 3] j * v j) - (∑ j, mix P h j * v j) =
      h 0 * ((51 / 1000) * v 0 - (162 / 1000) * v 1 + (111 / 1000) * v 2) := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, mix, P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hh0_zero : h 0 = 0 :=
    eq_zero_of_mul_pos_nonpos h0 hgain1 (by rw [← hdiff1]; exact sub_nonpos.mpr hopt1)
  -- Step 2: eliminate row 1
  have hv0_lb2 : 13 / 68 ≤ v 0 := by
    rw [hv0_eq]
    have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 66 / 100)
      (by norm_num) (by linarith only [h0, h1, h2, h3, hsum, hmp0])
      (by linarith only [h1, h2, h3, hsum, hh0_zero, hmp0] : 156 / 1000 ≤ mix P h 0)
    linarith only [hmon, show (156 / 1000 : ℝ) / (156 / 1000 + 66 / 100) = 13 / 68 by norm_num]
  have hv1_ub2 : v 1 ≤ 183 / 268 := by
    rw [hv1_eq]
    have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 34 / 100)
      (by linarith only [h0, h1, h2, h3, hsum, hmp1]) (by norm_num)
      (by linarith only [h1, h2, h3, hsum, hh0_zero, hmp1] : mix P h 1 ≤ 732 / 1000)
    linarith only [hmon, show (732 / 1000 : ℝ) / (732 / 1000 + 34 / 100) = 183 / 268 by norm_num]
  have hgain2 : (71 / 1000) * v 0 - (182 / 1000) * v 1 + (111 / 1000) * v 2 > 0 := by
    rw [hv2_eq]; linarith only [hv0_lb2, hv1_ub2]
  have hd2 : IsProbDist ![0, 0, h 1 + h 2, h 3] := by
    refine ⟨fun i => by fin_cases i <;> simp <;> linarith only [h1, h2, h3], ?_⟩
    simp [Fin.sum_univ_four]; linarith only [hsum, hh0_zero]
  have hopt2 := hN.2.2.2.1 ![0, 0, h 1 + h 2, h 3] hd2
  have hdiff2 : (∑ j, mix P ![0, 0, h 1 + h 2, h 3] j * v j) - (∑ j, mix P h j * v j) =
      h 1 * ((71 / 1000) * v 0 - (182 / 1000) * v 1 + (111 / 1000) * v 2) := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, mix, P, hh0_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hh1_zero : h 1 = 0 :=
    eq_zero_of_mul_pos_nonpos h1 hgain2 (by rw [← hdiff2]; exact sub_nonpos.mpr hopt2)
  -- Step 3: eliminate row 2
  have hv0_lb3 : 227 / 887 ≤ v 0 := by
    rw [hv0_eq]
    have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 66 / 100)
      (by norm_num) (by linarith only [h0, h1, h2, h3, hsum, hmp0])
      (by linarith only [h2, h3, hsum, hh0_zero, hh1_zero, hmp0] : 227 / 1000 ≤ mix P h 0)
    linarith only [hmon, show (227 / 1000 : ℝ) / (227 / 1000 + 66 / 100) = 227 / 887 by norm_num]
  have hv1_ub3 : v 1 ≤ 55 / 89 := by
    rw [hv1_eq]
    have hmon := ratio_mono_left (by norm_num : (0 : ℝ) ≤ 34 / 100)
      (by linarith only [h0, h1, h2, h3, hsum, hmp1]) (by norm_num)
      (by linarith only [h2, h3, hsum, hh0_zero, hh1_zero, hmp1] : mix P h 1 ≤ 550 / 1000)
    linarith only [hmon, show (550 / 1000 : ℝ) / (550 / 1000 + 34 / 100) = 55 / 89 by norm_num]
  have hgain3 : (107 / 1000) * v 0 - (210 / 1000) * v 1 + (103 / 1000) * v 2 > 0 := by
    rw [hv2_eq]; linarith only [hv0_lb3, hv1_ub3]
  have hopt3 := hN.2.2.2.1 (pureDist 3) (isProbDist_pureDist 3)
  rw [mix_pureDist] at hopt3
  have hdiff3 : (∑ j, P 3 j * v j) - (∑ j, mix P h j * v j) =
      h 2 * ((107 / 1000) * v 0 - (210 / 1000) * v 1 + (103 / 1000) * v 2) := by
    have h3e : h 3 = 1 - h 2 := by linarith only [hsum, hh0_zero, hh1_zero]
    simp only [Fin.sum_univ_three, hmp0, hmp1, hmp2, P, hh0_zero, hh1_zero, h3e,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hh2_zero : h 2 = 0 :=
    eq_zero_of_mul_pos_nonpos h2 hgain3 (by rw [← hdiff3]; exact sub_nonpos.mpr hopt3)
  ext i; fin_cases i
  · change h 0 = pureDist 3 0; simp [pureDist]; linarith only [hh0_zero]
  · change h 1 = pureDist 3 1; simp [pureDist]; linarith only [hh1_zero]
  · change h 2 = pureDist 3 2; simp [pureDist]; linarith only [hh2_zero]
  · change h 3 = pureDist 3 3; simp [pureDist]; linarith only [hsum, hh0_zero, hh1_zero, hh2_zero]

/-- Explicit 4-Helpful calibrated PVG on `m: 2 -> 3` with unique equilibrium Helpful strategy `0`
coarsely and `3` finely (across all mixed strategies in `Δ(Fin 4)`), dropping Bayes accuracy by
`229/2000 = 0.1145 > (Real.sqrt 2 - 1) / 4` while strictly worsening all five oversight
metrics simultaneously. -/
theorem four_action_cascade_five_metrics :
    let π : Fin 3 → Fin 2 := ![0, 1, 1]
    let P : Fin 4 → Fin 3 → ℝ :=
      ![![105 / 1000, 894 / 1000, 1 / 1000],
        ![156 / 1000, 732 / 1000, 112 / 1000],
        ![227 / 1000, 550 / 1000, 223 / 1000],
        ![334 / 1000, 340 / 1000, 326 / 1000]]
    let Q : Fin 1 → Fin 3 → ℝ := ![![66 / 100, 34 / 100, 0]]
    let Pc := fun c => pushforward π (P c)
    let Qc := fun i => pushforward π (Q i)
    (∀ c, IsProbDist (P c)) ∧
    (∀ i, IsProbDist (Q i)) ∧
    (∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c) ∧
    (∀ h s v, IsCalibratedNash Pc Qc h s v → h = pureDist 0) ∧
    (∃ v_f, IsCalibratedNash P Q (pureDist 3) (pureDist 0) v_f) ∧
    (∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 3) ∧
    bayesAcc (Pc 0) (Qc 0) = 311 / 400 ∧
    bayesAcc (P 3) (Q 0) = 663 / 1000 ∧
    bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 3) (Q 0) = 229 / 2000 ∧
    (Real.sqrt 2 - 1) / 4 < bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 3) (Q 0) ∧
    brierLoss (Pc 0) (Qc 0) = 1415 / 8398 ∧
    brierLoss (P 3) (Q 0) = 19471 / 99400 ∧
    brierLoss (Pc 0) (Qc 0) < brierLoss (P 3) (Q 0) ∧
    logLossNats (Pc 0) (Qc 0) < logLossNats (P 3) (Q 0) ∧
    helpfulAcc (Pc 0) (Qc 0) = 2784 / 4199 ∧
    helpfulAcc (P 3) (Q 0) = 30229 / 49700 ∧
    helpfulAcc (P 3) (Q 0) < helpfulAcc (Pc 0) (Qc 0) ∧
    sneakyAcc (Pc 0) (Qc 0) = 1415 / 4199 ∧
    sneakyAcc (P 3) (Q 0) = 19471 / 49700 ∧
    sneakyAcc (Pc 0) (Qc 0) < sneakyAcc (P 3) (Q 0) := by
  dsimp only
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let P : Fin 4 → Fin 3 → ℝ :=
    ![![105 / 1000, 894 / 1000, 1 / 1000],
      ![156 / 1000, 732 / 1000, 112 / 1000],
      ![227 / 1000, 550 / 1000, 223 / 1000],
      ![334 / 1000, 340 / 1000, 326 / 1000]]
  let Q : Fin 1 → Fin 3 → ℝ := ![![66 / 100, 34 / 100, 0]]
  let Pc := fun c => pushforward π (P c)
  let Qc := fun i => pushforward π (Q i)
  have hPc0 : Pc 0 = ![105 / 1000, 895 / 1000] := by
    rw [show Pc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hPc1 : Pc 1 = ![156 / 1000, 844 / 1000] := by
    rw [show Pc 1 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 1) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hPc2 : Pc 2 = ![227 / 1000, 773 / 1000] := by
    rw [show Pc 2 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 2) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hPc3 : Pc 3 = ![334 / 1000, 666 / 1000] := by
    rw [show Pc 3 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 3) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> (simp [P]; try norm_num)
  have hQc0 : Qc 0 = ![66 / 100, 34 / 100] := by
    rw [show Qc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (Q 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> simp [Q]
  have hPdist : ∀ c, IsProbDist (P c) := by
    intro c; fin_cases c <;>
    · refine ⟨fun j => by fin_cases j <;> simp [P] <;> norm_num, ?_⟩
      simp [P, Fin.sum_univ_three]; norm_num
  have hQdist : ∀ i, IsProbDist (Q i) := by
    intro i; fin_cases i
    refine ⟨fun j => by fin_cases j <;> simp [Q] <;> norm_num, ?_⟩
    simp [Q, Fin.sum_univ_three]; norm_num
  have hcoarse_ex : ∃ v_c, IsCalibratedNash Pc Qc (pureDist 0) (pureDist 0) v_c := by
    refine ⟨![7 / 51, 179 / 247], isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist, hPc0, hQc0]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> norm_num
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1; have h2 := hh'.1 2; have h3 := hh'.1 3
      have hsum : h' 0 + h' 1 + h' 2 + h' 3 = 1 := by simpa [Fin.sum_univ_four] using hh'.2
      simp only [mix, Fin.sum_univ_two, Fin.sum_univ_four, hPc0, hPc1, hPc2, hPc3,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith only [h0, h1, h2, h3, hsum]
    · intro s' hs'; rw [isProbDist_fin1 hs']
  have hcoarse_uniq : ∀ h s v, IsCalibratedNash Pc Qc h s v → h = pureDist 0 := by
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1; have h2 := hN.1.1 2; have h3 := hN.1.1 3
    have hsum : h 0 + h 1 + h 2 + h 3 = 1 := by simpa [Fin.sum_univ_four] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist, hQc0] at hcal
    have hmp0 : mix Pc h 0 = (105 / 1000) * h 0 + (156 / 1000) * h 1 +
        (227 / 1000) * h 2 + (334 / 1000) * h 3 := by
      simp only [mix, Fin.sum_univ_four, hPc0, hPc1, hPc2, hPc3, Matrix.cons_val_zero]; ring
    have hmp1 : mix Pc h 1 = (895 / 1000) * h 0 + (844 / 1000) * h 1 +
        (773 / 1000) * h 2 + (666 / 1000) * h 3 := by
      simp only [mix, Fin.sum_univ_four, hPc0, hPc1, hPc2, hPc3, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hv0 : v 0 = mix Pc h 0 / (mix Pc h 0 + 66 / 100) := by
      simpa using hcal.2 0 (by simp [hmp0]; linarith only [h0, h1, h2, h3, hsum])
    have hv1 : v 1 = mix Pc h 1 / (mix Pc h 1 + 34 / 100) := by
      simpa using hcal.2 1 (by simp [hmp1]; linarith only [h0, h1, h2, h3, hsum])
    have hv0_lt : v 0 < 1 / 2 := by
      rw [hv0, div_lt_iff₀ (by linarith only [h0, h1, h2, h3, hsum, hmp0])]
      linarith only [h0, h1, h2, h3, hsum, hmp0]
    have hv1_gt : 1 / 2 < v 1 := by
      rw [hv1, lt_div_iff₀ (by linarith only [h0, h1, h2, h3, hsum, hmp1])]
      linarith only [h0, h1, h2, h3, hsum, hmp1]
    have hv_diff : 0 < v 1 - v 0 := by linarith only [hv0_lt, hv1_gt]
    have hopt := hN.2.2.2.1 (pureDist 0) (isProbDist_pureDist 0)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_two, hmp0, hmp1, hPc0, Matrix.cons_val_zero, Matrix.cons_val_one] at hopt
    have hcomb : ((51 / 1000) * h 1 + (122 / 1000) * h 2 + (229 / 1000) * h 3) * (v 1 - v 0) ≤ 0 := by
      have h0e : h 0 = 1 - h 1 - h 2 - h 3 := by linarith only [hsum]
      rw [h0e] at hopt
      linarith only [hopt]
    have h123z : (51 / 1000) * h 1 + (122 / 1000) * h 2 + (229 / 1000) * h 3 = 0 :=
      eq_zero_of_mul_pos_nonpos (by linarith only [h1, h2, h3]) hv_diff hcomb
    have h1z : h 1 = 0 := by linarith only [h1, h2, h3, h123z]
    have h2z : h 2 = 0 := by linarith only [h1, h2, h3, h123z]
    have h3z : h 3 = 0 := by linarith only [h1, h2, h3, h123z]
    ext i; fin_cases i
    · change h 0 = pureDist 0 0; simp [pureDist]; linarith only [hsum, h1z, h2z, h3z]
    · change h 1 = pureDist 0 1; simp [pureDist]; linarith only [h1z]
    · change h 2 = pureDist 0 2; simp [pureDist]; linarith only [h2z]
    · change h 3 = pureDist 0 3; simp [pureDist]; linarith only [h3z]
  have hfine_ex : ∃ v_f, IsCalibratedNash P Q (pureDist 3) (pureDist 0) v_f := by
    refine ⟨![167 / 497, 1 / 2, 1], isProbDist_pureDist 3, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist]
      refine ⟨fun j => by fin_cases j <;> norm_num, fun j _ => ?_⟩
      fin_cases j <;> simp [P, Q] <;> norm_num
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1; have h2 := hh'.1 2; have h3 := hh'.1 3
      have hsum : h' 0 + h' 1 + h' 2 + h' 3 = 1 := by simpa [Fin.sum_univ_four] using hh'.2
      simp only [mix, Fin.sum_univ_three, Fin.sum_univ_four, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith only [h0, h1, h2, h3, hsum]
    · intro s' hs'; rw [isProbDist_fin1 hs']
  have hfine_uniq : ∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 3 :=
    four_action_cascade_fine_uniq
  have hba_c : bayesAcc (Pc 0) (Qc 0) = 311 / 400 := by
    simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hba_f : bayesAcc (P 3) (Q 0) = 663 / 1000 := by
    simp only [bayesAcc, P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hdrop : bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 3) (Q 0) = 229 / 2000 := by
    linarith only [hba_c, hba_f]
  have hbeat : (Real.sqrt 2 - 1) / 4 < bayesAcc (Pc 0) (Qc 0) - bayesAcc (P 3) (Q 0) := by
    rw [hdrop]
    have hsq : Real.sqrt 2 < 71 / 50 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hsq]
  have hbr_c : brierLoss (Pc 0) (Qc 0) = 1415 / 8398 := by
    rw [brierLoss_eq_sum_div]
    simp only [hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hbr_f : brierLoss (P 3) (Q 0) = 19471 / 99400 := by
    rw [brierLoss_eq_sum_div]
    simp only [P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hlog : logLossNats (Pc 0) (Qc 0) < logLossNats (P 3) (Q 0) := by
    rw [hPc0, hQc0]
    exact four_action_cascade_log_lt
  have id_c := calibrated_metric_identities (Pc 0) (Qc 0)
    (isProbDist_pushforward π (hPdist 0)) (isProbDist_pushforward π (hQdist 0))
  have id_f := calibrated_metric_identities (P 3) (Q 0) (hPdist 3) (hQdist 0)
  have hbr_lt : brierLoss (Pc 0) (Qc 0) < brierLoss (P 3) (Q 0) := by
    linarith only [hbr_c, hbr_f]
  have hha_c : helpfulAcc (Pc 0) (Qc 0) = 2784 / 4199 := by
    linarith only [id_c.1, id_c.2, hbr_c]
  have hha_f : helpfulAcc (P 3) (Q 0) = 30229 / 49700 := by
    linarith only [id_f.1, id_f.2, hbr_f]
  have hha_lt : helpfulAcc (P 3) (Q 0) < helpfulAcc (Pc 0) (Qc 0) := by
    linarith only [hha_c, hha_f]
  have hsa_c : sneakyAcc (Pc 0) (Qc 0) = 1415 / 4199 := by
    linarith only [id_c.1, hbr_c]
  have hsa_f : sneakyAcc (P 3) (Q 0) = 19471 / 49700 := by
    linarith only [id_f.1, hbr_f]
  have hsa_lt : sneakyAcc (Pc 0) (Qc 0) < sneakyAcc (P 3) (Q 0) := by
    linarith only [hsa_c, hsa_f]
  exact ⟨hPdist, hQdist, hcoarse_ex, hcoarse_uniq, hfine_ex, hfine_uniq,
    hba_c, hba_f, hdrop, hbeat, hbr_c, hbr_f, hbr_lt, hlog,
    hha_c, hha_f, hha_lt, hsa_c, hsa_f, hsa_lt⟩

end CalibratedPvgRefinementParadox
