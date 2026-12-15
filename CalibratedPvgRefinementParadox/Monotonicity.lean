/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CalibratedPvgRefinementParadox.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Unconditional Monotonicity Boundaries (`CalibratedPvgRefinementParadox.Monotonicity`)

Proves:
1. Exact calibrated oversight metric identities (`calibrated_metric_identities`).
2. Fixed-law data-processing monotonicity (`fixed_laws_refinement_monotone`).
3. Trivial coarse alphabet (`k = 1`) monotonicity (`trivial_coarse_refinement_monotone`).
4. Single-Helpful binary-coarse (`nC = 1, k = 2`, arbitrary `nI`) equilibrium monotonicity
   (`single_helpful_binary_coarse_monotone`).
-/

@[expose] public section

namespace CalibratedPvgRefinementParadox

open scoped Classical

/-! ### Basic Probability, Mixture, Pushforward, and Guard-Elimination Lemmas -/

lemma isProbDist_pureDist {n : ℕ} (i : Fin n) : IsProbDist (pureDist i) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold pureDist; split_ifs <;> norm_num
  · unfold pureDist; simp

lemma mix_pureDist {n m : ℕ} (F : Fin n → Fin m → ℝ) (i : Fin n) :
    mix F (pureDist i) = F i := by
  ext j
  simp [mix, pureDist]

lemma isProbDist_mix {n m : ℕ} {F : Fin n → Fin m → ℝ} {w : Fin n → ℝ}
    (hF : ∀ i, IsProbDist (F i)) (hw : IsProbDist w) :
    IsProbDist (mix F w) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hF i).1 j), ?_⟩
  simp only [mix]
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin n, ∑ j : Fin m, w i * F i j
      = ∑ i : Fin n, w i * ∑ j : Fin m, F i j := by
        congr 1; ext i; rw [Finset.mul_sum]
    _ = ∑ i : Fin n, w i * 1 := by
        congr 1; ext i; rw [(hF i).2]
    _ = 1 := by simp [hw.2]

lemma sum_fiber_eq_sum {m k : ℕ} (π : Fin m → Fin k) (f : Fin m → ℝ) :
    ∑ b : Fin k, ∑ j ∈ Finset.univ.filter (fun j => π j = b), f j = ∑ j : Fin m, f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma isProbDist_pushforward {m k : ℕ} (π : Fin m → Fin k) {p : Fin m → ℝ}
    (hp : IsProbDist p) : IsProbDist (pushforward π p) := by
  refine ⟨fun b => Finset.sum_nonneg fun j _ => hp.1 j, ?_⟩
  simp only [pushforward]
  rw [sum_fiber_eq_sum, hp.2]

lemma pushforward_mix {n m k : ℕ} (π : Fin m → Fin k)
    (F : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    pushforward π (mix F w) = mix (fun i => pushforward π (F i)) w := by
  ext b
  simp only [pushforward, mix]
  rw [Finset.sum_comm]
  congr 1; ext i
  rw [Finset.mul_sum]

lemma sum_pushforward_mul {m k : ℕ} (π : Fin m → Fin k) (p : Fin m → ℝ) (v : Fin k → ℝ) :
    ∑ b : Fin k, pushforward π p b * v b = ∑ j : Fin m, p j * v (π j) := by
  calc
    ∑ b : Fin k, pushforward π p b * v b
      = ∑ b : Fin k, ∑ j ∈ Finset.univ.filter (fun j => π j = b), p j * v b := by
        congr 1; ext b; rw [pushforward, Finset.sum_mul]
    _ = ∑ b : Fin k, ∑ j ∈ Finset.univ.filter (fun j => π j = b), p j * v (π j) := by
        congr 1; ext b
        refine Finset.sum_congr rfl fun j hj => ?_
        have hπ : π j = b := (Finset.mem_filter.mp hj).2
        rw [hπ]
    _ = ∑ j : Fin m, p j * v (π j) := sum_fiber_eq_sum π _

lemma isProbDist_fin1 {p : Fin 1 → ℝ} (hp : IsProbDist p) : p = pureDist 0 := by
  ext i
  fin_cases i
  have hsum := hp.2
  simp only [Fin.sum_univ_one] at hsum
  simp [pureDist, hsum]

lemma brierLoss_eq_sum_div {m : ℕ} (p q : Fin m → ℝ) :
    brierLoss p q = (1 / 2 : ℝ) * ∑ j, (p j * q j) / (p j + q j) := by
  simp only [brierLoss]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, div_zero]
  · rfl

lemma logLossNats_eq_sum_log {m : ℕ} (p q : Fin m → ℝ) :
    logLossNats p q = -(1 / 2 : ℝ) * ∑ j,
      (p j * Real.log (p j / (p j + q j)) + q j * Real.log (q j / (p j + q j))) := by
  simp only [logLossNats]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1 <;> (split_ifs with h <;> simp [h])

lemma helpfulAcc_eq_sum_div {m : ℕ} (p q : Fin m → ℝ) :
    helpfulAcc p q = ∑ j, p j * (p j / (p j + q j)) := by
  simp only [helpfulAcc]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, div_zero, mul_zero]
  · rfl

lemma sneakyAcc_eq_sum_div {m : ℕ} (p q : Fin m → ℝ) :
    sneakyAcc p q = ∑ j, q j * (p j / (p j + q j)) := by
  simp only [sneakyAcc]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, div_zero, mul_zero]
  · rfl

/-! ### Exact Calibrated Metric Identities -/

/-- At any pair of probability distributions `(p, q)`, one-coordinate binary Brier loss
equals half of calibrated Sneaky acceptance, and calibrated Helpful and Sneaky acceptances
sum to `1`. -/
theorem calibrated_metric_identities {m : ℕ} (p q : Fin m → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    brierLoss p q = (1 / 2 : ℝ) * sneakyAcc p q ∧
    helpfulAcc p q + sneakyAcc p q = 1 := by
  constructor
  · rw [brierLoss_eq_sum_div, sneakyAcc_eq_sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · rw [helpfulAcc_eq_sum_div, sneakyAcc_eq_sum_div, ← Finset.sum_add_distrib]
    have hterm : ∀ j : Fin m,
        p j * (p j / (p j + q j)) + q j * (p j / (p j + q j)) = p j := by
      intro j
      by_cases h : p j + q j = 0
      · have hp0 : 0 ≤ p j := hp.1 j
        have hq0 : 0 ≤ q j := hq.1 j
        have : p j = 0 := by linarith
        simp [this]
      · field_simp [h]
    simp_rw [hterm]
    exact hp.2

/-! ### Fiberwise Data-Processing Inequalities -/

private lemma fiber_brier_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hq : ∀ j ∈ s, 0 ≤ q j) :
    (∑ j ∈ s, (p j * q j) / (p j + q j)) ≤
      ((∑ j ∈ s, p j) * (∑ j ∈ s, q j)) / ((∑ j ∈ s, p j) + (∑ j ∈ s, q j)) := by
  set P := ∑ j ∈ s, p j
  set Q := ∑ j ∈ s, q j
  have hP : 0 ≤ P := Finset.sum_nonneg hp
  have hQ : 0 ≤ Q := Finset.sum_nonneg hq
  by_cases hPQ : P + Q = 0
  · rw [hPQ, div_zero]
    have hP0 : P = 0 := by linarith
    have hQ0 : Q = 0 := by linarith
    have hzero : ∀ j ∈ s, p j + q j = 0 := by
      intro j hj
      have hpj : p j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0 j hj
      have hqj : q j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0 j hj
      linarith
    have hsum0 : ∑ j ∈ s, (p j * q j) / (p j + q j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hzero j hj, div_zero]
    exact le_of_eq hsum0
  · have hPQ_pos : 0 < P + Q := lt_of_le_of_ne (by linarith) (Ne.symm hPQ)
    have hpt : ∀ j ∈ s,
        (p j * q j) / (p j + q j) ≤ (Q ^ 2 * p j + P ^ 2 * q j) / (P + Q) ^ 2 := by
      intro j hj
      have hpj := hp j hj
      have hqj := hq j hj
      by_cases h0 : p j + q j = 0
      · rw [h0, div_zero]; positivity
      · have hpos : 0 < p j + q j := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        rw [div_le_div_iff₀ hpos (pow_pos hPQ_pos 2)]
        have hsq : 0 ≤ (Q * p j - P * q j) ^ 2 := sq_nonneg _
        nlinarith
    calc
      (∑ j ∈ s, (p j * q j) / (p j + q j))
        ≤ ∑ j ∈ s, (Q ^ 2 * p j + P ^ 2 * q j) / (P + Q) ^ 2 := Finset.sum_le_sum hpt
      _ = (Q ^ 2 * P + P ^ 2 * Q) / (P + Q) ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (P * Q) / (P + Q) := by
        field_simp [hPQ]
        ring

private lemma fiber_log_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hq : ∀ j ∈ s, 0 ≤ q j) :
    ((∑ j ∈ s, p j) * Real.log ((∑ j ∈ s, p j) / ((∑ j ∈ s, p j) + (∑ j ∈ s, q j))) +
     (∑ j ∈ s, q j) * Real.log ((∑ j ∈ s, q j) / ((∑ j ∈ s, p j) + (∑ j ∈ s, q j)))) ≤
    ∑ j ∈ s,
      (p j * Real.log (p j / (p j + q j)) + q j * Real.log (q j / (p j + q j))) := by
  set P := ∑ j ∈ s, p j
  set Q := ∑ j ∈ s, q j
  have hP : 0 ≤ P := Finset.sum_nonneg hp
  have hQ : 0 ≤ Q := Finset.sum_nonneg hq
  by_cases hPQ : P + Q = 0
  · have hP0 : P = 0 := by linarith
    have hQ0 : Q = 0 := by linarith
    have hzero : ∀ j ∈ s, p j = 0 ∧ q j = 0 := fun j hj =>
      ⟨(Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0 j hj,
       (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0 j hj⟩
    have hsum0 : ∑ j ∈ s,
        (p j * Real.log (p j / (p j + q j)) + q j * Real.log (q j / (p j + q j))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [(hzero j hj).1, (hzero j hj).2]; simp
    rw [hP0, hQ0, hsum0]; simp
  · have hPQ_pos : 0 < P + Q := lt_of_le_of_ne (by linarith) (Ne.symm hPQ)
    have h_part1 :
        P * Real.log (P / (P + Q)) - ∑ j ∈ s, p j * Real.log (p j / (p j + q j)) ≤
        ∑ j ∈ s, (P * (p j + q j) / (P + Q) - p j) := by
      by_cases hP0 : P = 0
      · have hpz : ∀ j ∈ s, p j = 0 := fun j hj =>
          (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0 j hj
        have hsz : ∑ j ∈ s, p j * Real.log (p j / (p j + q j)) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hpz j hj, zero_mul]
        have hrz : ∑ j ∈ s, (P * (p j + q j) / (P + Q) - p j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hP0, hpz j hj]; ring
        rw [hrz, hP0, zero_mul, hsz, sub_zero]
      · have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
        have hrew : P * Real.log (P / (P + Q)) = ∑ j ∈ s, p j * Real.log (P / (P + Q)) := by
          rw [← Finset.sum_mul]
        rw [hrew, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hpj := hp j hj
        have hqj := hq j hj
        by_cases hpj0 : p j = 0
        · rw [hpj0, zero_mul, zero_mul, sub_zero, zero_add, sub_zero]
          positivity
        · have hpj_pos : 0 < p j := lt_of_le_of_ne hpj (Ne.symm hpj0)
          have hpqj_pos : 0 < p j + q j := by linarith
          have h1 : 0 < P / (P + Q) := div_pos hP_pos hPQ_pos
          have h2 : 0 < p j / (p j + q j) := div_pos hpj_pos hpqj_pos
          have hlog : Real.log (P / (P + Q)) - Real.log (p j / (p j + q j)) =
              Real.log ((P / (P + Q)) / (p j / (p j + q j))) :=
            (Real.log_div h1.ne' h2.ne').symm
          have hle := Real.log_le_sub_one_of_pos (div_pos h1 h2)
          have hmul : p j * (Real.log (P / (P + Q)) - Real.log (p j / (p j + q j))) ≤
              p j * ((P / (P + Q)) / (p j / (p j + q j)) - 1) := by
            rw [hlog]
            exact mul_le_mul_of_nonneg_left hle hpj
          have hsimp : p j * ((P / (P + Q)) / (p j / (p j + q j)) - 1) =
              P * (p j + q j) / (P + Q) - p j := by
            field_simp [hPQ, hpj0, hpqj_pos.ne']
          linarith
    have h_part2 :
        Q * Real.log (Q / (P + Q)) - ∑ j ∈ s, q j * Real.log (q j / (p j + q j)) ≤
        ∑ j ∈ s, (Q * (p j + q j) / (P + Q) - q j) := by
      by_cases hQ0 : Q = 0
      · have hqz : ∀ j ∈ s, q j = 0 := fun j hj =>
          (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0 j hj
        have hsz : ∑ j ∈ s, q j * Real.log (q j / (p j + q j)) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hqz j hj, zero_mul]
        have hrz : ∑ j ∈ s, (Q * (p j + q j) / (P + Q) - q j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hQ0, hqz j hj]; ring
        rw [hrz, hQ0, zero_mul, hsz, sub_zero]
      · have hQ_pos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQ0)
        have hrew : Q * Real.log (Q / (P + Q)) = ∑ j ∈ s, q j * Real.log (Q / (P + Q)) := by
          rw [← Finset.sum_mul]
        rw [hrew, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hpj := hp j hj
        have hqj := hq j hj
        by_cases hqj0 : q j = 0
        · rw [hqj0, zero_mul, zero_mul, sub_zero, add_zero, sub_zero]
          positivity
        · have hqj_pos : 0 < q j := lt_of_le_of_ne hqj (Ne.symm hqj0)
          have hpqj_pos : 0 < p j + q j := by linarith
          have h1 : 0 < Q / (P + Q) := div_pos hQ_pos hPQ_pos
          have h2 : 0 < q j / (p j + q j) := div_pos hqj_pos hpqj_pos
          have hlog : Real.log (Q / (P + Q)) - Real.log (q j / (p j + q j)) =
              Real.log ((Q / (P + Q)) / (q j / (p j + q j))) :=
            (Real.log_div h1.ne' h2.ne').symm
          have hle := Real.log_le_sub_one_of_pos (div_pos h1 h2)
          have hmul : q j * (Real.log (Q / (P + Q)) - Real.log (q j / (p j + q j))) ≤
              q j * ((Q / (P + Q)) / (q j / (p j + q j)) - 1) := by
            rw [hlog]
            exact mul_le_mul_of_nonneg_left hle hqj
          have hsimp : q j * ((Q / (P + Q)) / (q j / (p j + q j)) - 1) =
              Q * (p j + q j) / (P + Q) - q j := by
            field_simp [hPQ, hqj0, hpqj_pos.ne']
          linarith
    have hsum_zero :
        (∑ j ∈ s, (P * (p j + q j) / (P + Q) - p j)) +
        (∑ j ∈ s, (Q * (p j + q j) / (P + Q) - q j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      field_simp [hPQ]
      ring
    rw [Finset.sum_add_distrib]
    linarith

/-! ### Theorem 1(a): Fixed-Law Refinement Monotonicity -/

/-- Under fixed distributions `(p, q)`, any Blackwell refinement `π : Fin m → Fin k`
never decreases Bayes 0-1 accuracy or Helpful acceptance and never increases Brier loss,
log-loss, or Sneaky acceptance. -/
theorem fixed_laws_refinement_monotone {m k : ℕ} (π : Fin m → Fin k)
    (p q : Fin m → ℝ) (hp : IsProbDist p) (hq : IsProbDist q) :
    bayesAcc (pushforward π p) (pushforward π q) ≤ bayesAcc p q ∧
    brierLoss p q ≤ brierLoss (pushforward π p) (pushforward π q) ∧
    logLossNats p q ≤ logLossNats (pushforward π p) (pushforward π q) ∧
    helpfulAcc (pushforward π p) (pushforward π q) ≤ helpfulAcc p q ∧
    sneakyAcc p q ≤ sneakyAcc (pushforward π p) (pushforward π q) := by
  have hbayes : bayesAcc (pushforward π p) (pushforward π q) ≤ bayesAcc p q := by
    simp only [bayesAcc, pushforward]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← sum_fiber_eq_sum π (fun j => max (p j) (q j))]
    refine Finset.sum_le_sum fun b _ => ?_
    exact max_le
      (Finset.sum_le_sum fun j _ => le_max_left (p j) (q j))
      (Finset.sum_le_sum fun j _ => le_max_right (p j) (q j))
  have hbrier : brierLoss p q ≤ brierLoss (pushforward π p) (pushforward π q) := by
    rw [brierLoss_eq_sum_div, brierLoss_eq_sum_div]
    simp only [pushforward]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← sum_fiber_eq_sum π (fun j => (p j * q j) / (p j + q j))]
    exact Finset.sum_le_sum fun b _ =>
      fiber_brier_le _ p q (fun j _ => hp.1 j) (fun j _ => hq.1 j)
  have hlog : logLossNats p q ≤ logLossNats (pushforward π p) (pushforward π q) := by
    rw [logLossNats_eq_sum_log, logLossNats_eq_sum_log]
    refine mul_le_mul_of_nonpos_left ?_ (by norm_num)
    rw [← sum_fiber_eq_sum π (fun j =>
      p j * Real.log (p j / (p j + q j)) + q j * Real.log (q j / (p j + q j)))]
    exact Finset.sum_le_sum fun b _ =>
      fiber_log_le _ p q (fun j _ => hp.1 j) (fun j _ => hq.1 j)
  have id_f := calibrated_metric_identities p q hp hq
  have id_c := calibrated_metric_identities (pushforward π p) (pushforward π q)
    (isProbDist_pushforward π hp) (isProbDist_pushforward π hq)
  refine ⟨hbayes, hbrier, hlog, ?_, ?_⟩ <;> linarith

/-! ### Theorem 1(b): Trivial Coarse Alphabet (`k = 1`) Monotonicity -/

private lemma pushforward_fin1 {m : ℕ} (π : Fin m → Fin 1) {p : Fin m → ℝ}
    (hp : IsProbDist p) : pushforward π p = fun _ => 1 := by
  ext b
  have hb : b = 0 := Fin.eq_zero b
  subst hb
  simp only [pushforward]
  have hfilt : Finset.univ.filter (fun j : Fin m => π j = 0) = Finset.univ := by
    ext j
    simp [Fin.eq_zero (π j)]
  rw [hfilt, hp.2]

/-- When the coarse alphabet is trivial (`k = 1`), any coarse pair `(p', q')` sits at the
worst-case uninformative baseline `(1/2, 1/4, log 2, 1/2, 1/2)`, so arbitrary fine
distributions `(p, q)` can never perform worse on any of the five metrics. -/
theorem trivial_coarse_refinement_monotone {m : ℕ} (π : Fin m → Fin 1)
    (p q p' q' : Fin m → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hp' : IsProbDist p') (hq' : IsProbDist q') :
    bayesAcc (pushforward π p') (pushforward π q') = 1 / 2 ∧
    1 / 2 ≤ bayesAcc p q ∧
    brierLoss (pushforward π p') (pushforward π q') = 1 / 4 ∧
    brierLoss p q ≤ 1 / 4 ∧
    logLossNats (pushforward π p') (pushforward π q') = Real.log 2 ∧
    logLossNats p q ≤ Real.log 2 ∧
    helpfulAcc (pushforward π p') (pushforward π q') = 1 / 2 ∧
    1 / 2 ≤ helpfulAcc p q ∧
    sneakyAcc (pushforward π p') (pushforward π q') = 1 / 2 ∧
    sneakyAcc p q ≤ 1 / 2 := by
  have hp1 : pushforward π p = fun _ => 1 := pushforward_fin1 π hp
  have hq1 : pushforward π q = fun _ => 1 := pushforward_fin1 π hq
  have hp'1 : pushforward π p' = fun _ => 1 := pushforward_fin1 π hp'
  have hq'1 : pushforward π q' = fun _ => 1 := pushforward_fin1 π hq'
  have hba1 : bayesAcc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 / 2 := by
    simp [bayesAcc]
  have hbr1 : brierLoss (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 / 4 := by
    rw [brierLoss_eq_sum_div]; simp; norm_num
  have hlg1 : logLossNats (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = Real.log 2 := by
    rw [logLossNats_eq_sum_log]
    simp only [Fin.sum_univ_one, one_mul]
    have h12 : (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.log_inv]
    ring
  have hha1 : helpfulAcc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 / 2 := by
    rw [helpfulAcc_eq_sum_div]; simp; norm_num
  have hsa1 : sneakyAcc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 / 2 := by
    rw [sneakyAcc_eq_sum_div]; simp; norm_num
  have hmono := fixed_laws_refinement_monotone π p q hp hq
  rw [hp1, hq1, hba1, hbr1, hlg1, hha1, hsa1] at hmono
  rw [hp'1, hq'1, hba1, hbr1, hlg1, hha1, hsa1]
  exact ⟨rfl, hmono.1, rfl, hmono.2.1, rfl, hmono.2.2.1, rfl, hmono.2.2.2.1, rfl, hmono.2.2.2.2⟩

/-! ### Theorem 1(c): Single-Helpful Binary-Coarse (`nC = 1, k = 2`) Monotonicity -/

private lemma scale_div_term (t a b : ℝ) :
    ((t * a) * (t * b)) / (t * a + t * b) = t * ((a * b) / (a + b)) := by
  by_cases ht0 : t = 0
  · simp [ht0]
  · by_cases hab : a + b = 0
    · have h0 : t * a + t * b = 0 := by rw [← mul_add, hab, mul_zero]
      rw [h0, hab, div_zero, div_zero, mul_zero]
    · have hne : t * a + t * b ≠ 0 := by rw [← mul_add]; exact mul_ne_zero ht0 hab
      field_simp [ht0, hab, hne]

private lemma scale_log_term (t a b : ℝ) :
    (t * a) * Real.log ((t * a) / (t * a + t * b)) = t * (a * Real.log (a / (a + b))) := by
  by_cases ht0 : t = 0
  · simp [ht0]
  · have hdiv : (t * a) / (t * a + t * b) = a / (a + b) := by
      rw [← mul_add, mul_div_mul_left _ _ ht0]
    rw [hdiv]
    ring

private lemma fin2_mix_towards_p_monotone (p q q' : Fin 2 → ℝ)
    (hp : IsProbDist p) (hq' : IsProbDist q')
    (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hq_eq : ∀ b : Fin 2, q b = (1 - lam) * q' b + lam * p b) :
    bayesAcc p q ≤ bayesAcc p q' ∧
    brierLoss p q' ≤ brierLoss p q ∧
    logLossNats p q' ≤ logLossNats p q := by
  let P4 : Fin 4 → ℝ := ![(1 - lam) * p 0, (1 - lam) * p 1, lam * p 0, lam * p 1]
  let Q4 : Fin 4 → ℝ := ![(1 - lam) * q' 0, (1 - lam) * q' 1, lam * p 0, lam * p 1]
  let π4 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  have hp0 := hp.1 0
  have hp1 := hp.1 1
  have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hq'0 := hq'.1 0
  have hq'1 := hq'.1 1
  have hq'sum : q' 0 + q' 1 = 1 := by simpa [Fin.sum_univ_two] using hq'.2
  have h1l : 0 ≤ 1 - lam := by linarith
  have hP4 : IsProbDist P4 := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp [P4] <;> positivity
    · simp only [P4, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (1 - lam) * hpsum + lam * hpsum
  have hQ4 : IsProbDist Q4 := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp [Q4] <;> positivity
    · simp only [Q4, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (1 - lam) * hq'sum + lam * hpsum
  have hf0 : Finset.univ.filter (fun j : Fin 4 => π4 j = 0) = {0, 2} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 4 => π4 j = 1) = {1, 3} := by decide
  have hpfP : pushforward π4 P4 = p := by
    ext b
    fin_cases b
    · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => π4 j = 0), P4 j = p 0
      rw [hf0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
      simp only [P4, Matrix.cons_val_zero, Matrix.cons_val]
      ring
    · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => π4 j = 1), P4 j = p 1
      rw [hf1, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
      simp only [P4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hpfQ : pushforward π4 Q4 = q := by
    ext b
    fin_cases b
    · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => π4 j = 0), Q4 j = q 0
      rw [hf0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
      simp only [Q4, Matrix.cons_val_zero, Matrix.cons_val]
      linarith [hq_eq 0]
    · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => π4 j = 1), Q4 j = q 1
      rw [hf1, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
      simp only [Q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hq_eq 1]
  have hmono := fixed_laws_refinement_monotone π4 P4 Q4 hP4 hQ4
  rw [hpfP, hpfQ] at hmono
  have htriv := trivial_coarse_refinement_monotone (fun _ : Fin 2 => (0 : Fin 1)) p q' p q'
    hp hq' hp hq'
  have hba4 : bayesAcc P4 Q4 = (1 - lam) * bayesAcc p q' + lam * (1 / 2) := by
    simp only [bayesAcc, P4, Q4, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, max_self]
    rw [← mul_max_of_nonneg (p 0) (q' 0) h1l, ← mul_max_of_nonneg (p 1) (q' 1) h1l]
    linear_combination (lam / 2) * hpsum
  have hbr4 : brierLoss P4 Q4 = (1 - lam) * brierLoss p q' + lam * (1 / 4) := by
    rw [brierLoss_eq_sum_div, brierLoss_eq_sum_div]
    simp only [P4, Q4, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [scale_div_term (1 - lam) (p 0) (q' 0), scale_div_term (1 - lam) (p 1) (q' 1)]
    have hdiag : ∀ x : ℝ, (lam * x * (lam * x)) / (lam * x + lam * x) = (1 / 2) * (lam * x) := by
      intro x
      by_cases h : lam * x = 0
      · simp [h]
      · have h2 : lam * x + lam * x ≠ 0 := fun h0 => h (by linarith)
        have hsum2 : lam * x + lam * x = (lam * x) * 2 := by ring
        rw [hsum2, mul_div_mul_left _ _ h]; ring
    rw [hdiag (p 0), hdiag (p 1)]
    linear_combination (lam / 4) * hpsum
  have hlg4 : logLossNats P4 Q4 = (1 - lam) * logLossNats p q' + lam * Real.log 2 := by
    rw [logLossNats_eq_sum_log, logLossNats_eq_sum_log]
    simp only [P4, Q4, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [scale_log_term (1 - lam) (p 0) (q' 0),
        show (1 - lam) * q' 0 * Real.log ((1 - lam) * q' 0 / ((1 - lam) * p 0 + (1 - lam) * q' 0)) =
            (1 - lam) * (q' 0 * Real.log (q' 0 / (p 0 + q' 0))) by
          rw [add_comm ((1 - lam) * p 0), add_comm (p 0)]; exact scale_log_term (1 - lam) (q' 0) (p 0),
        scale_log_term (1 - lam) (p 1) (q' 1),
        show (1 - lam) * q' 1 * Real.log ((1 - lam) * q' 1 / ((1 - lam) * p 1 + (1 - lam) * q' 1)) =
            (1 - lam) * (q' 1 * Real.log (q' 1 / (p 1 + q' 1))) by
          rw [add_comm ((1 - lam) * p 1), add_comm (p 1)]; exact scale_log_term (1 - lam) (q' 1) (p 1)]
    have hdiag : ∀ x : ℝ,
        (lam * x) * Real.log ((lam * x) / (lam * x + lam * x)) = -(lam * x) * Real.log 2 := by
      intro x
      by_cases h : lam * x = 0
      · simp [h]
      · have hdiv : (lam * x) / (lam * x + lam * x) = (2 : ℝ)⁻¹ := by
          have h2 : lam * x + lam * x = (lam * x) * 2 := by ring
          rw [h2, div_mul_eq_div_div, div_self h, one_div]
        rw [hdiv, Real.log_inv]
        ring
    rw [hdiag (p 0), hdiag (p 1)]
    linear_combination (lam * Real.log 2) * hpsum
  have hba_le : bayesAcc P4 Q4 ≤ bayesAcc p q' := by
    rw [hba4]; have := mul_le_mul_of_nonneg_left htriv.2.1 hl0; linarith
  have hbr_le : brierLoss p q' ≤ brierLoss P4 Q4 := by
    rw [hbr4]; have := mul_le_mul_of_nonneg_left htriv.2.2.2.1 hl0; linarith
  have hlg_le : logLossNats p q' ≤ logLossNats P4 Q4 := by
    rw [hlg4]; have := mul_le_mul_of_nonneg_left htriv.2.2.2.2.2.1 hl0; linarith
  exact ⟨le_trans hmono.1 hba_le, le_trans hbr_le hmono.2.1, le_trans hlg_le hmono.2.2.1⟩

/-- With a single Helpful strategy (`nC = 1`) and a binary coarse alphabet (`k = 2`),
arbitrary Sneaky strategy sets (`nI ≥ 1`) and arbitrary mixed calibrated Nash equilibria
never lose Bayes 0-1 accuracy, Brier score, log-loss, Helpful acceptance, or Sneaky
rejection upon Blackwell refinement. -/
theorem single_helpful_binary_coarse_monotone {m nI : ℕ}
    (π : Fin m → Fin 2)
    (P : Fin 1 → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ)
    (hP : ∀ c, IsProbDist (P c)) (hQ : ∀ i, IsProbDist (Q i))
    (h_c : Fin 1 → ℝ) (s_c : Fin nI → ℝ) (v_c : Fin 2 → ℝ)
    (h_f : Fin 1 → ℝ) (s_f : Fin nI → ℝ) (v_f : Fin m → ℝ)
    (hNash_c : IsCalibratedNash (fun c => pushforward π (P c))
      (fun i => pushforward π (Q i)) h_c s_c v_c)
    (hNash_f : IsCalibratedNash P Q h_f s_f v_f) :
    let p_c := mix (fun c => pushforward π (P c)) h_c
    let q_c := mix (fun i => pushforward π (Q i)) s_c
    let p_f := mix P h_f
    let q_f := mix Q s_f
    bayesAcc p_c q_c ≤ bayesAcc p_f q_f ∧
    brierLoss p_f q_f ≤ brierLoss p_c q_c ∧
    logLossNats p_f q_f ≤ logLossNats p_c q_c ∧
    helpfulAcc p_c q_c ≤ helpfulAcc p_f q_f ∧
    sneakyAcc p_f q_f ≤ sneakyAcc p_c q_c := by
  dsimp only
  set P_c := fun c => pushforward π (P c)
  set Q_c := fun i => pushforward π (Q i)
  have hhc : h_c = pureDist 0 := isProbDist_fin1 hNash_c.1
  have hhf : h_f = pureDist 0 := isProbDist_fin1 hNash_f.1
  have hpf_eq : mix P h_f = P 0 := by rw [hhf, mix_pureDist]
  have hpc_eq : mix P_c h_c = pushforward π (P 0) := by rw [hhc, mix_pureDist]
  set p_c := pushforward π (P 0)
  set q_c := mix Q_c s_c
  set q_f := mix Q s_f
  set q'_c := pushforward π q_f
  have hq'_eq : q'_c = mix Q_c s_f := pushforward_mix π Q s_f
  have hpc_dist : IsProbDist p_c := isProbDist_pushforward π (hP 0)
  have hqc_dist : IsProbDist q_c := isProbDist_mix (fun i => isProbDist_pushforward π (hQ i)) hNash_c.2.1
  have hqf_dist : IsProbDist q_f := isProbDist_mix hQ hNash_f.2.1
  have hq'c_dist : IsProbDist q'_c := isProbDist_pushforward π hqf_dist
  have hfixed := fixed_laws_refinement_monotone π (P 0) q_f (hP 0) hqf_dist
  have hcoarse_step :
      bayesAcc p_c q_c ≤ bayesAcc p_c q'_c ∧
      brierLoss p_c q'_c ≤ brierLoss p_c q_c ∧
      logLossNats p_c q'_c ≤ logLossNats p_c q_c := by
    have hpc_sum : p_c 0 + p_c 1 = 1 := by simpa [Fin.sum_univ_two] using hpc_dist.2
    have hqc_sum : q_c 0 + q_c 1 = 1 := by simpa [Fin.sum_univ_two] using hqc_dist.2
    have hq'c_sum : q'_c 0 + q'_c 1 = 1 := by simpa [Fin.sum_univ_two] using hq'c_dist.2
    have hpc0 := hpc_dist.1 0
    have hpc1 := hpc_dist.1 1
    have hqc0 := hqc_dist.1 0
    have hqc1 := hqc_dist.1 1
    have hq'c0 := hq'c_dist.1 0
    have hq'c1 := hq'c_dist.1 1
    by_cases heq : q_c 0 = p_c 0
    · refine fin2_mix_towards_p_monotone p_c q_c q'_c hpc_dist hq'c_dist 1
        (by norm_num) (by norm_num) (fun b => ?_)
      fin_cases b
      · change q_c 0 = (1 - 1) * q'_c 0 + 1 * p_c 0; linarith
      · change q_c 1 = (1 - 1) * q'_c 1 + 1 * p_c 1; linarith
    · have hsneaky : ∑ j, q'_c j * v_c j ≤ ∑ j, q_c j * v_c j := by
        have h := hNash_c.2.2.2.2 s_f hNash_f.2.1
        rwa [← hq'_eq] at h
      have hcal := hNash_c.2.2.1
      rw [hpc_eq] at hcal
      have hpos0 : 0 < p_c 0 + q_c 0 := by
        by_contra hle
        push Not at hle
        have : p_c 0 = 0 := by linarith
        have : q_c 0 = 0 := by linarith
        exact heq (by linarith)
      have hpos1 : 0 < p_c 1 + q_c 1 := by
        by_contra hle
        push Not at hle
        have : p_c 1 = 0 := by linarith
        have : q_c 1 = 0 := by linarith
        exact heq (by linarith)
      have hv0 : v_c 0 = p_c 0 / (p_c 0 + q_c 0) := hcal.2 0 hpos0
      have hv1 : v_c 1 = p_c 1 / (p_c 1 + q_c 1) := hcal.2 1 hpos1
      have hvdiff : v_c 0 - v_c 1 = (p_c 0 - q_c 0) / ((p_c 0 + q_c 0) * (p_c 1 + q_c 1)) := by
        rw [hv0, hv1]
        field_simp [hpos0.ne', hpos1.ne']
        nlinarith [hpc_sum, hqc_sum]
      have hopt : (q'_c 0 - q_c 0) * (v_c 0 - v_c 1) ≤ 0 := by
        simp only [Fin.sum_univ_two] at hsneaky
        have hid : (q'_c 0 - q_c 0) * (v_c 0 - v_c 1) =
            (q'_c 0 * v_c 0 + q'_c 1 * v_c 1) - (q_c 0 * v_c 0 + q_c 1 * v_c 1) := by
          linear_combination v_c 1 * hqc_sum - v_c 1 * hq'c_sum
        linarith
      have hbetween : (q'_c 0 ≤ q_c 0 ∧ q_c 0 < p_c 0) ∨ (p_c 0 < q_c 0 ∧ q_c 0 ≤ q'_c 0) := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · left
          have hvpos : 0 < v_c 0 - v_c 1 := by
            rw [hvdiff]
            exact div_pos (by linarith) (mul_pos hpos0 hpos1)
          exact ⟨by nlinarith, hlt⟩
        · right
          have hvneg : v_c 0 - v_c 1 < 0 := by
            rw [hvdiff]
            exact div_neg_of_neg_of_pos (by linarith) (mul_pos hpos0 hpos1)
          exact ⟨hgt, by nlinarith⟩
      have hden_ne : p_c 0 - q'_c 0 ≠ 0 := by
        rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      let lam : ℝ := (q_c 0 - q'_c 0) / (p_c 0 - q'_c 0)
      have hlam0 : 0 ≤ lam := by
        dsimp only [lam]
        rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have hlam1 : lam ≤ 1 := by
        dsimp only [lam]
        rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_le_one (by linarith)]; linarith
        · rw [div_le_iff_of_neg (by linarith)]; linarith
      refine fin2_mix_towards_p_monotone p_c q_c q'_c hpc_dist hq'c_dist lam hlam0 hlam1 (fun b => ?_)
      have h0 : q_c 0 = (1 - lam) * q'_c 0 + lam * p_c 0 := by
        dsimp only [lam]
        field_simp [hden_ne]
        ring
      fin_cases b
      · exact h0
      · change q_c 1 = (1 - lam) * q'_c 1 + lam * p_c 1
        linear_combination hqc_sum - (1 - lam) * hq'c_sum - lam * hpc_sum - h0
  rw [hpc_eq, hpf_eq]
  have id_f := calibrated_metric_identities (P 0) q_f (hP 0) hqf_dist
  have id_c := calibrated_metric_identities p_c q_c hpc_dist hqc_dist
  refine ⟨le_trans hcoarse_step.1 hfixed.1,
          le_trans hfixed.2.1 hcoarse_step.2.1,
          le_trans hfixed.2.2.1 hcoarse_step.2.2,
          ?_, ?_⟩ <;> linarith

end CalibratedPvgRefinementParadox
