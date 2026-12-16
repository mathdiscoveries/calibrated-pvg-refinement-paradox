/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CalibratedPvgRefinementParadox.Paradoxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Sharp Direct-Switch Constants (`CalibratedPvgRefinementParadox.SharpBounds`)

Proves:
1. Universal arbitrary-alphabet direct-switch accuracy drop upper bound `(sqrt 2 - 1) / 4`
   (`direct_switch_accuracy_drop_le`).
2. Exact sharpness of `(sqrt 2 - 1) / 4` at `m: 3 -> 4` via `(nC = 2, nI = 1)` calibrated PVGs
   with unique equilibrium Helpful strategies (`direct_switch_three_to_four_tight`).
3. Minimal binary-to-ternary (`m: 2 -> 3`) direct-switch accuracy drop upper bound
   `phi^{-5} = (5 * sqrt 5 - 11) / 2` (`direct_switch_two_to_three_le_phi_neg_five`).
4. Exact sharpness of `(5 * sqrt 5 - 11) / 2` at `m: 2 -> 3` via `(nC = 2, nI = 1)` calibrated
   PVGs with unique equilibrium Helpful strategies (`direct_switch_two_to_three_tight`).
-/

@[expose] public section

namespace CalibratedPvgRefinementParadox

open scoped Classical

/-! ### Common Direct-Switch Reduction Lemmas -/

private noncomputable def wOf {m : ℕ} (q v : Fin m → ℝ) : Fin m → ℝ :=
  fun j => if q j = 0 then 0 else 1 - v j

private noncomputable def zOf {m : ℕ} (p' q : Fin m → ℝ) : Fin m → ℝ :=
  fun j => if q j = 0 then 0 else max 0 (1 - p' j / q j)

private lemma eq_zero_of_mul_pos_nonpos' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x * y ≤ 0) :
    x = 0 := by
  by_contra hne
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  linarith [mul_pos hx_pos hy]

private lemma sum_w_ineq {m : ℕ} {p p' q v : Fin m → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (_hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j) :
    (∀ j, 0 ≤ wOf q v j ∧ wOf q v j ≤ 1) ∧
    (∀ j, q j > 0 → wOf q v j = q j / (p j + q j)) ∧
    ∑ j, p' j * wOf q v j ≤ ∑ j, p j * wOf q v j := by
  have hw01 : ∀ j, 0 ≤ wOf q v j ∧ wOf q v j ≤ 1 := by
    intro j
    dsimp only [wOf]
    split_ifs
    · exact ⟨le_rfl, by norm_num⟩
    · have hv := hcal.1 j
      exact ⟨by linarith, by linarith⟩
  have hw_pos : ∀ j, q j > 0 → wOf q v j = q j / (p j + q j) := by
    intro j hqj
    dsimp only [wOf]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hqj.ne')]
    have hsum_pos : p j + q j > 0 := by linarith [hp.1 j]
    rw [hcal.2 j hsum_pos]
    field_simp [hsum_pos.ne']
    ring
  have hp_eq : ∑ j, p j * wOf q v j = ∑ j, p j * (1 - v j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [wOf]
    split_ifs with hq0
    · by_cases hp0 : p j = 0
      · simp [hp0]
      · have hp_pos : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm hp0)
        have hv1 : v j = 1 := by
          have := hcal.2 j (by linarith)
          rw [hq0, add_zero, div_self hp_pos.ne'] at this
          exact this
        rw [hv1]; ring
    · rfl
  have hp'_le : ∑ j, p' j * wOf q v j ≤ ∑ j, p' j * (1 - v j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [wOf]
    split_ifs
    · have hv := hcal.1 j
      have hp'j := hp'.1 j
      nlinarith
    · exact le_rfl
  have h1m : ∑ j, p' j * (1 - v j) ≤ ∑ j, p j * (1 - v j) := by
    have hrewrite : ∀ r : Fin m → ℝ, IsProbDist r →
        ∑ j, r j * (1 - v j) = 1 - ∑ j, r j * v j := by
      intro r hr
      calc
        ∑ j, r j * (1 - v j) = ∑ j, (r j - r j * v j) := by
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, r j - ∑ j, r j * v j := by rw [Finset.sum_sub_distrib]
        _ = 1 - ∑ j, r j * v j := by rw [hr.2]
    rw [hrewrite p' hp', hrewrite p hp]
    linarith
  exact ⟨hw01, hw_pos, le_trans hp'_le (le_trans h1m (le_of_eq hp_eq.symm))⟩

private lemma two_mul_bayesAcc_eq {m : ℕ} {p q : Fin m → ℝ}
    (hp : IsProbDist p) :
    2 * bayesAcc p q = 1 + ∑ j, max 0 (q j - p j) := by
  simp only [bayesAcc]
  have hterm : ∀ j : Fin m, max (p j) (q j) = p j + max 0 (q j - p j) := by
    intro j
    rcases le_total (p j) (q j) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  calc
    2 * ((1 / 2 : ℝ) * ∑ j, max (p j) (q j)) = ∑ j, max (p j) (q j) := by ring
    _ = ∑ j, (p j + max 0 (q j - p j)) := Finset.sum_congr rfl fun j _ => hterm j
    _ = ∑ j, p j + ∑ j, max 0 (q j - p j) := Finset.sum_add_distrib
    _ = 1 + ∑ j, max 0 (q j - p j) := by rw [hp.2]

private lemma direct_switch_moment_bound {m : ℕ} {p p' q v : Fin m → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j) :
    ∑ j, q j * ((2 - zOf p' q j) * wOf q v j - 1) ≤ 0 := by
  obtain ⟨hw01, hw_pos, hpw⟩ := sum_w_ineq hp hp' hq hcal hdev
  have h1 : ∑ j, q j * (1 - zOf p' q j) * wOf q v j ≤ ∑ j, p' j * wOf q v j := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hq0 : q j = 0
    · simp [wOf, hq0]
    · have hq_pos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hq0)
      have hle : q j * (1 - zOf p' q j) ≤ p' j := by
        dsimp only [zOf]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hq0)]
        rcases le_total 0 (1 - p' j / q j) with h | h
        · rw [max_eq_right h]
          have : q j * (1 - (1 - p' j / q j)) = p' j := by field_simp [hq0]; ring
          linarith
        · rw [max_eq_left h]
          have : 1 ≤ p' j / q j := by linarith
          have := (one_le_div hq_pos).mp this
          linarith
      exact mul_le_mul_of_nonneg_right hle (hw01 j).1
  have h2 : ∑ j, p j * wOf q v j = ∑ j, q j * (1 - wOf q v j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hq0 : q j = 0
    · simp [wOf, hq0]
    · have hq_pos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hq0)
      have hsum_pos : 0 < p j + q j := by linarith [hp.1 j]
      rw [hw_pos j hq_pos]
      field_simp [hsum_pos.ne']
      ring
  have hcomb : ∑ j, q j * (1 - zOf p' q j) * wOf q v j ≤ ∑ j, q j * (1 - wOf q v j) :=
    le_trans h1 (le_trans hpw (le_of_eq h2))
  have hsub : ∑ j, q j * ((2 - zOf p' q j) * wOf q v j - 1) =
      ∑ j, q j * (1 - zOf p' q j) * wOf q v j - ∑ j, q j * (1 - wOf q v j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-! ### Theorem 2(1a): Universal Arbitrary-Alphabet Bound `(sqrt 2 - 1) / 4` -/

private lemma pointwise_sqrt2_dual (r z : ℝ) (hr : 0 ≤ r) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    max 0 (1 - r) - z ≤
      ((Real.sqrt 2 - 1) / 2) * r + (1 + (Real.sqrt 2 - 1) / 2) * ((2 - z) / (1 + r) - 1) := by
  set k : ℝ := Real.sqrt 2 - 1
  set A : ℝ := k / 2
  set B : ℝ := 1 + A
  have hk_sq : k ^ 2 = 1 - 2 * k := by
    dsimp only [k]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h4AB : 4 * A * B = 1 := by
    dsimp only [A, B]
    nlinarith [hk_sq]
  have hr1 : 0 < 1 + r := by linarith
  have hA0 : 0 ≤ A := by
    dsimp only [A, k]
    have : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hz_zero : max 0 (1 - r) ≤ A * r + B * (2 / (1 + r) - 1) := by
    rcases le_total 1 r with hge | hle
    · rw [max_eq_left (by linarith)]
      have hnum : 0 ≤ A * r * (1 + r) + B * (1 - r) := by
        have hABk : A = B * k ^ 2 := by dsimp only [A, B]; nlinarith [hk_sq]
        have hAB_diff : A - B = -1 := by dsimp only [B]; ring
        have h2Bk : 2 * B * k = 1 := by dsimp only [A, B]; nlinarith [hk_sq]
        have hsq : A * r * (1 + r) + B * (1 - r) = B * (k * r - 1) ^ 2 := by
          linear_combination r ^ 2 * hABk + r * hAB_diff + r * h2Bk
        rw [hsq]
        positivity
      have heq : A * r + B * (2 / (1 + r) - 1) = (A * r * (1 + r) + B * (1 - r)) / (1 + r) := by
        field_simp [hr1.ne']; ring
      rw [heq]
      exact div_nonneg hnum hr1.le
    · rw [max_eq_right (by linarith)]
      have hnum : 0 ≤ A * r * (1 + r) + B * (1 - r) - (1 - r) * (1 + r) := by
        have hsq : 4 * B * (A * r * (1 + r) + B * (1 - r) - (1 - r) * (1 + r)) =
            (2 * B * r - 1) ^ 2 := by
          dsimp only [B] at *; nlinarith [h4AB]
        nlinarith [sq_nonneg (2 * B * r - 1)]
      have heq : A * r + B * (2 / (1 + r) - 1) - (1 - r) =
          (A * r * (1 + r) + B * (1 - r) - (1 - r) * (1 + r)) / (1 + r) := by
        field_simp [hr1.ne']; ring
      linarith [div_nonneg hnum hr1.le]
  have hz_one : max 0 (1 - r) - 1 ≤ A * r + B * (1 / (1 + r) - 1) := by
    have hmin : max 0 (1 - r) - 1 ≤ -(r / (1 + r)) := by
      rcases le_total 1 r with hge | hle
      · rw [max_eq_left (by linarith)]
        have : r / (1 + r) ≤ 1 := by rw [div_le_one hr1]; linarith
        linarith
      · rw [max_eq_right (by linarith)]
        have : r / (1 + r) ≤ r := by rw [div_le_iff₀ hr1]; nlinarith
        linarith
    have hrhs : -(r / (1 + r)) ≤ A * r + B * (1 / (1 + r) - 1) := by
      have heq : A * r + B * (1 / (1 + r) - 1) + r / (1 + r) = (A * r ^ 2) / (1 + r) := by
        dsimp only [B]; field_simp [hr1.ne']; ring
      have hnn : 0 ≤ (A * r ^ 2) / (1 + r) := by positivity
      linarith
    linarith
  have hcomb : (1 - z) * (max 0 (1 - r)) + z * (max 0 (1 - r) - 1) ≤
      (1 - z) * (A * r + B * (2 / (1 + r) - 1)) + z * (A * r + B * (1 / (1 + r) - 1)) := by
    nlinarith
  have hl : (1 - z) * (max 0 (1 - r)) + z * (max 0 (1 - r) - 1) = max 0 (1 - r) - z := by ring
  have hr_eq : (1 - z) * (A * r + B * (2 / (1 + r) - 1)) +
      z * (A * r + B * (1 / (1 + r) - 1)) = A * r + B * ((2 - z) / (1 + r) - 1) := by
    field_simp [hr1.ne']; ring
  linarith

/-- Universal direct-switch accuracy drop upper bound: for any finite alphabet `Fin m`,
any distributions `p, p', q`, and any calibrated posterior `v` for `(p, q)` such that `p'`
weakly improves Helpful acceptance over `p`, the Bayes 0-1 accuracy drop is at most
`(Real.sqrt 2 - 1) / 4` (both at the fine resolution and from any coarse merge `π`). -/
theorem direct_switch_accuracy_drop_le {m k : ℕ} (π : Fin m → Fin k)
    (p p' q v : Fin m → ℝ)
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j) :
    bayesAcc p q - bayesAcc p' q ≤ (Real.sqrt 2 - 1) / 4 ∧
    bayesAcc (pushforward π p) (pushforward π q) - bayesAcc p' q ≤ (Real.sqrt 2 - 1) / 4 := by
  have hfine : bayesAcc p q - bayesAcc p' q ≤ (Real.sqrt 2 - 1) / 4 := by
    set A : ℝ := (Real.sqrt 2 - 1) / 2
    set B : ℝ := 1 + A
    have hA0 : 0 ≤ A := by
      dsimp only [A]
      have : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hB0 : 0 ≤ B := by dsimp only [B]; linarith
    obtain ⟨_, hw_pos, _⟩ := sum_w_ineq hp hp' hq hcal hdev
    have hmom : ∑ j, q j * ((2 - zOf p' q j) * wOf q v j - 1) ≤ 0 :=
      direct_switch_moment_bound hp hp' hq hcal hdev
    have h2diff : 2 * (bayesAcc p q - bayesAcc p' q) =
        ∑ j, (max 0 (q j - p j) - max 0 (q j - p' j)) := by
      rw [mul_sub, two_mul_bayesAcc_eq hp, two_mul_bayesAcc_eq hp', Finset.sum_sub_distrib]
      ring
    have hpt : ∀ j : Fin m,
        max 0 (q j - p j) - max 0 (q j - p' j) ≤
          A * p j + B * (q j * ((2 - zOf p' q j) * wOf q v j - 1)) := by
      intro j
      by_cases hq0 : q j = 0
      · have hpj := hp.1 j
        have hp'j := hp'.1 j
        rw [hq0, zero_sub, zero_sub, max_eq_left (by linarith), max_eq_left (by linarith),
          sub_self, zero_mul, mul_zero, add_zero]
        exact mul_nonneg hA0 hpj
      · have hq_pos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hq0)
        have hr0 : 0 ≤ p j / q j := div_nonneg (hp.1 j) hq_pos.le
        have hz0 : 0 ≤ zOf p' q j := by dsimp only [zOf]; simp [hq0]
        have hz1 : zOf p' q j ≤ 1 := by
          dsimp only [zOf]; simp only [hq0, ↓reduceIte]
          exact max_le (by norm_num) (by linarith [div_nonneg (hp'.1 j) hq_pos.le])
        have hdual := pointwise_sqrt2_dual (p j / q j) (zOf p' q j) hr0 hz0 hz1
        have hw_eq : wOf q v j = 1 / (1 + p j / q j) := by
          rw [hw_pos j hq_pos,
            show 1 + p j / q j = (p j + q j) / q j by field_simp [hq0]; ring,
            one_div_div]
        have hmq : max 0 (q j - p j) = q j * max 0 (1 - p j / q j) := by
          rw [mul_max_of_nonneg _ _ hq_pos.le, mul_zero]
          congr 1; field_simp [hq0]
        have hmq' : max 0 (q j - p' j) = q j * zOf p' q j := by
          dsimp only [zOf]; simp only [hq0, ↓reduceIte]
          rw [mul_max_of_nonneg _ _ hq_pos.le, mul_zero]
          congr 1; field_simp [hq0]
        have hmul : q j * (max 0 (1 - p j / q j) - zOf p' q j) ≤
            q j * (A * (p j / q j) + B * ((2 - zOf p' q j) / (1 + p j / q j) - 1)) :=
          mul_le_mul_of_nonneg_left hdual hq_pos.le
        have hlhs : q j * (max 0 (1 - p j / q j) - zOf p' q j) =
            max 0 (q j - p j) - max 0 (q j - p' j) := by rw [hmq, hmq']; ring
        have hrhs : q j * (A * (p j / q j) + B * ((2 - zOf p' q j) / (1 + p j / q j) - 1)) =
            A * p j + B * (q j * ((2 - zOf p' q j) * wOf q v j - 1)) := by
          rw [hw_eq]; field_simp [hq0]
        linarith only [hmul, hlhs, hrhs]
    have hsum_le : 2 * (bayesAcc p q - bayesAcc p' q) ≤
        A * ∑ j, p j + B * ∑ j, q j * ((2 - zOf p' q j) * wOf q v j - 1) := by
      rw [h2diff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hpt j
    rw [hp.2, mul_one] at hsum_le
    have hBmom : B * ∑ j, q j * ((2 - zOf p' q j) * wOf q v j - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hB0 hmom
    dsimp only [A] at hsum_le
    linarith only [hsum_le, hBmom]
  have hmono := (fixed_laws_refinement_monotone π p q hp hq).1
  exact ⟨hfine, by linarith only [hfine, hmono]⟩

/-! ### Theorem 2(1b): Exact Tightness of `(sqrt 2 - 1) / 4` at `m: 3 -> 4` -/

private lemma three_to_four_fine_gain {e : ℝ} (he_pos : 0 < e) (he_le : e ≤ 1 / 100) :
    let s2 : ℝ := Real.sqrt 2
    let k : ℝ := s2 - 1
    let b : ℝ := s2 / 4
    let u : ℝ := 1 - 2 * b
    (b - 3 * e - k * b) * ((k * b) / (k * b + b)) -
      (1 - k * b - e - b) * ((1 - k * b - e) / (1 - k * b - e + b)) +
      (u + 2 * e) * 1 > 0 := by
  dsimp only
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : 141 / 100 < s2 := by dsimp only [s2]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_lt : s2 < 142 / 100 := by dsimp only [s2]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set k : ℝ := s2 - 1
  set b : ℝ := s2 / 4
  set u : ℝ := 1 - 2 * b
  set X : ℝ := b / (k * b + b)
  set Ye : ℝ := b / (1 - k * b - e + b)
  set Y0 : ℝ := b / (1 - k * b + b)
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hkb_pos : 0 < k * b := by dsimp only [k, b]; nlinarith
  have hden_e : 0 < 1 - k * b - e + b := by dsimp only [k, b]; nlinarith
  have hden_0 : 0 < 1 - k * b + b := by dsimp only [k, b]; nlinarith
  have hX_def : X = s2 / 2 := by
    dsimp only [X, k, b]
    field_simp [show s2 ≠ 0 by linarith]
    nlinarith [hs2_sq]
  have hY0_def : Y0 = (2 - s2) / 2 := by
    dsimp only [Y0]
    rw [div_eq_iff hden_0.ne']
    dsimp only [k, b]
    linear_combination ((4 - s2) / 8) * hs2_sq
  have hYe_gt : Y0 < Ye := by
    dsimp only [Ye, Y0]; rw [div_lt_div_iff₀ hden_0 hden_e]; nlinarith
  have hYe_le1 : Ye ≤ 1 := by
    dsimp only [Ye]; rw [div_le_one hden_e]; dsimp only [k, b]; nlinarith
  have h3X_gt : Ye < 3 * X := by linarith [hX_def]
  have hbal : (1 - k * b - b) * Y0 - (b - k * b) * X = 0 := by
    rw [hX_def, hY0_def]; dsimp only [k, b]; nlinarith [hs2_sq]
  have hrew1 : (k * b) / (k * b + b) = 1 - X := by
    have hkb_sum : k * b + b ≠ 0 := by linarith
    dsimp only [X]; rw [eq_sub_iff_add_eq, ← add_div, div_self hkb_sum]
  have hrew2 : (1 - k * b - e) / (1 - k * b - e + b) = 1 - Ye := by
    dsimp only [Ye]; rw [eq_sub_iff_add_eq, ← add_div, div_self hden_e.ne']
  rw [hrew1, hrew2]
  have hdiff_id : (b - 3 * e - k * b) * (1 - X) - (1 - k * b - e - b) * (1 - Ye) + (u + 2 * e) * 1 =
      3 * e * X - e * Ye + (1 - k * b - b) * (Ye - Y0) + ((1 - k * b - b) * Y0 - (b - k * b) * X) := by
    dsimp only [u]; ring
  rw [hdiff_id, hbal, add_zero]
  have h1kbb : 0 < 1 - k * b - b := by dsimp only [k, b]; nlinarith
  have ht1 : 0 < e * (3 * X - Ye) := mul_pos he_pos (by linarith)
  have ht2 : 0 < (1 - k * b - b) * (Ye - Y0) := mul_pos h1kbb (by linarith)
  linarith

/-- Exact sharpness of `(Real.sqrt 2 - 1) / 4` on `m: 3 -> 4`: for every `ε > 0`, there is a
`(nC = 2, nI = 1, m: 3 -> 4)` calibrated PVG with unique equilibrium Helpful strategy `0` coarsely
and `1` finely (verifier free at common-null messages), with drop `> (Real.sqrt 2 - 1) / 4 - ε`. -/
theorem direct_switch_three_to_four_tight :
    ∀ ε : ℝ, 0 < ε →
      ∃ (π : Fin 4 → Fin 3) (P : Fin 2 → Fin 4 → ℝ) (Q : Fin 1 → Fin 4 → ℝ),
        (∀ c, IsProbDist (P c)) ∧
        (∀ i, IsProbDist (Q i)) ∧
        (∃ v_c, IsCalibratedNash (fun c => pushforward π (P c))
          (fun i => pushforward π (Q i)) (pureDist 0) (pureDist 0) v_c) ∧
        (∀ h s v, IsCalibratedNash (fun c => pushforward π (P c))
          (fun i => pushforward π (Q i)) h s v → h = pureDist 0) ∧
        (∃ v_f, IsCalibratedNash P Q (pureDist 1) (pureDist 0) v_f) ∧
        (∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 1) ∧
        bayesAcc (pushforward π (P 0)) (pushforward π (Q 0)) - bayesAcc (P 1) (Q 0) >
          (Real.sqrt 2 - 1) / 4 - ε := by
  intro ε hε
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : 141 / 100 < s2 := by dsimp only [s2]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_lt : s2 < 142 / 100 := by dsimp only [s2]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let k : ℝ := s2 - 1
  let b : ℝ := s2 / 4
  let u : ℝ := 1 - 2 * b
  let e : ℝ := min (1 / 100) (ε / 2)
  have he_pos : 0 < e := lt_min (by norm_num) (by linarith)
  have he_le1 : e ≤ 1 / 100 := min_le_left _ _
  have he_le2 : e ≤ ε / 2 := min_le_right _ _
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hu_pos : 0 < u := by dsimp only [u, b]; linarith
  have hkb_pos : 0 < k * b := by dsimp only [k, b]; nlinarith
  have hkb_lt_b : k * b < b := by dsimp only [k, b]; nlinarith
  have hgap : k * b < b - 3 * e := by dsimp only [k, b]; nlinarith
  have h1kb_gt_b : b < 1 - k * b - e := by dsimp only [k, b]; nlinarith
  let π : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let P : Fin 2 → Fin 4 → ℝ :=
    ![![0, k * b, 1 - k * b - e, e], ![0, b - 3 * e, b, u + 3 * e]]
  let Q : Fin 1 → Fin 4 → ℝ := ![![u, b, b, 0]]
  have hPc0 : pushforward π (P 0) = ![0, k * b, 1 - k * b] := by
    rw [show pushforward π (P 0) = pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) (P 0) from rfl,
      pushforward_merge_last_fin4]
    ext j; fin_cases j <;> simp [P]
  have hPc1 : pushforward π (P 1) = ![0, b - 3 * e, 1 - b + 3 * e] := by
    rw [show pushforward π (P 1) = pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) (P 1) from rfl,
      pushforward_merge_last_fin4]
    ext j; fin_cases j
    · simp [P]
    · simp [P]
    · simp [P, u]; ring
  have hQc0 : pushforward π (Q 0) = ![u, b, b] := by
    rw [show pushforward π (Q 0) = pushforward (![0, 1, 2, 2] : Fin 4 → Fin 3) (Q 0) from rfl,
      pushforward_merge_last_fin4]
    ext j; fin_cases j <;> simp [Q]
  have hgain0 :
      (b - 3 * e - k * b) * ((k * b) / (k * b + b)) -
        (1 - k * b - e - b) * ((1 - k * b - e) / (1 - k * b - e + b)) +
        (u + 2 * e) * 1 > 0 :=
    three_to_four_fine_gain he_pos he_le1
  refine ⟨π, P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; fin_cases c
    · refine ⟨fun j => by fin_cases j <;> simp [P] <;> linarith, ?_⟩
      simp [P, Fin.sum_univ_four]; ring
    · refine ⟨fun j => by fin_cases j <;> simp [P] <;> linarith, ?_⟩
      simp [P, Fin.sum_univ_four]; dsimp only [u]; ring
  · intro i; fin_cases i
    refine ⟨fun j => by fin_cases j <;> simp [Q] <;> linarith, ?_⟩
    simp [Q, Fin.sum_univ_four]; dsimp only [u]; ring
  · -- Coarse existence at pureDist 0
    refine ⟨![0, (k * b) / (k * b + b), (1 - k * b) / (1 - k * b + b)],
      isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist, hPc0, hQc0]
      refine ⟨fun j => ?_, fun j _ => ?_⟩
      · fin_cases j
        · simp
        · simp; exact ⟨div_nonneg hkb_pos.le (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
        · simp; exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
      · fin_cases j <;> simp
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      have hv1_lt : (k * b) / (k * b + b) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hv2_gt : 1 / 2 < (1 - k * b) / (1 - k * b + b) := by rw [lt_div_iff₀ (by linarith)]; linarith
      simp only [mix, Fin.sum_univ_three, Fin.sum_univ_two, hPc0, hPc1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hdiff :
          (0 * 0 + k * b * (k * b / (k * b + b)) + (1 - k * b) * ((1 - k * b) / (1 - k * b + b))) -
          ((h' 0 * 0 + h' 1 * 0) * 0 + (h' 0 * (k * b) + h' 1 * (b - 3 * e)) * (k * b / (k * b + b)) +
            (h' 0 * (1 - k * b) + h' 1 * (1 - b + 3 * e)) * ((1 - k * b) / (1 - k * b + b))) =
          h' 1 * (b - 3 * e - k * b) * ((1 - k * b) / (1 - k * b + b) - k * b / (k * b + b)) := by
        rw [show h' 0 = 1 - h' 1 by linarith]; ring
      have hnn : 0 ≤ h' 1 * (b - 3 * e - k * b) *
          ((1 - k * b) / (1 - k * b + b) - k * b / (k * b + b)) :=
        mul_nonneg (mul_nonneg h1 (by linarith)) (by linarith)
      linarith only [hdiff, hnn]
    · intro s' hs'; rw [isProbDist_fin1 hs']
  · -- Coarse uniqueness
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist, hQc0] at hcal
    have hmp0 : mix (fun c => pushforward π (P c)) h 0 = 0 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero]; ring
    have hmp1 : mix (fun c => pushforward π (P c)) h 1 = k * b * h 0 + (b - 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp2 : mix (fun c => pushforward π (P c)) h 2 =
        (1 - k * b) * h 0 + (1 - b + 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val]; ring
    have hmp1_pos : 0 < mix (fun c => pushforward π (P c)) h 1 + b := by
      rw [hmp1]; have : 0 ≤ k * b * h 0 := mul_nonneg hkb_pos.le h0
      have : 0 ≤ (b - 3 * e) * h 1 := mul_nonneg (by linarith) h1
      linarith
    have hmp1_lt : mix (fun c => pushforward π (P c)) h 1 < b := by
      rw [hmp1]
      have : k * b * h 0 + (b - 3 * e) * h 1 ≤ (b - 3 * e) * (h 0 + h 1) := by
        have := mul_le_mul_of_nonneg_right hgap.le h0; linarith
      rw [hsum, mul_one] at this; linarith
    have hmp2_gt : b < mix (fun c => pushforward π (P c)) h 2 := by
      rw [hmp2]
      have : (1 - b + 3 * e) * (h 0 + h 1) ≤ (1 - k * b) * h 0 + (1 - b + 3 * e) * h 1 := by
        have := mul_le_mul_of_nonneg_right hgap.le h0; linarith
      rw [hsum, mul_one] at this; dsimp only [u] at hu_pos; linarith
    have hv1 : v 1 = mix (fun c => pushforward π (P c)) h 1 /
        (mix (fun c => pushforward π (P c)) h 1 + b) := by
      simpa using hcal.2 1 (by simp [hmp1_pos])
    have hv2 : v 2 = mix (fun c => pushforward π (P c)) h 2 /
        (mix (fun c => pushforward π (P c)) h 2 + b) := by
      simpa using hcal.2 2 (by simp; linarith)
    have hv1_lt : v 1 < 1 / 2 := by rw [hv1, div_lt_iff₀ hmp1_pos]; linarith
    have hv2_gt : 1 / 2 < v 2 := by rw [hv2, lt_div_iff₀ (by linarith)]; linarith
    have hopt := hN.2.2.2.1 (pureDist 0) (isProbDist_pureDist 0)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_three, hmp0, hmp1, hmp2, hPc0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hopt
    have hdiff :
        (0 * v 0 + k * b * v 1 + (1 - k * b) * v 2) -
        (0 * v 0 + (k * b * h 0 + (b - 3 * e) * h 1) * v 1 +
          ((1 - k * b) * h 0 + (1 - b + 3 * e) * h 1) * v 2) =
        h 1 * ((b - 3 * e - k * b) * (v 2 - v 1)) := by
      rw [show h 0 = 1 - h 1 by linarith]; ring
    have hpos_c : 0 < (b - 3 * e - k * b) * (v 2 - v 1) :=
      mul_pos (by linarith) (by linarith only [hv1_lt, hv2_gt])
    have hh1_zero : h 1 = 0 :=
      eq_zero_of_mul_pos_nonpos' h1 hpos_c (by linarith only [hopt, hdiff])
    ext i; fin_cases i
    · change h 0 = pureDist 0 0; simp [pureDist]; linarith only [hsum, hh1_zero]
    · change h 1 = pureDist 0 1; simp [pureDist]; exact hh1_zero
  · -- Fine existence at pureDist 1
    refine ⟨![0, (b - 3 * e) / (b - 3 * e + b), 1 / 2, 1],
      isProbDist_pureDist 1, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist]
      refine ⟨fun j => ?_, fun j _ => ?_⟩
      · fin_cases j
        · simp
        · simp; exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
        · simp; norm_num
        · simp
      · fin_cases j
        · simp [P, Q]
        · simp [P, Q]
        · simp [P, Q]; rw [show b + b = b * 2 by ring, div_mul_eq_div_div, div_self hb_pos.ne', one_div]
        · simp [P, Q]; rw [div_self (by linarith)]
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      have hv1_ge : (k * b) / (k * b + b) ≤ (b - 3 * e) / (b - 3 * e + b) :=
        ratio_mono_left hb_pos.le (by linarith) (by linarith) hgap.le
      have hv2_le : (1 / 2 : ℝ) ≤ (1 - k * b - e) / (1 - k * b - e + b) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hgain1 : (b - 3 * e - k * b) * ((b - 3 * e) / (b - 3 * e + b)) -
          (1 - k * b - e - b) * (1 / 2 : ℝ) + (u + 2 * e) * 1 > 0 := by
        have ht1 := mul_le_mul_of_nonneg_left hv1_ge (by linarith : 0 ≤ b - 3 * e - k * b)
        have ht2 := mul_le_mul_of_nonneg_left hv2_le (by linarith : 0 ≤ 1 - k * b - e - b)
        linarith only [hgain0, ht1, ht2]
      have hdiff : (∑ j, P 1 j * ![0, (b - 3 * e) / (b - 3 * e + b), 1 / 2, 1] j) -
          (∑ j, mix P h' j * ![0, (b - 3 * e) / (b - 3 * e + b), 1 / 2, 1] j) =
          h' 0 * ((b - 3 * e - k * b) * ((b - 3 * e) / (b - 3 * e + b)) -
            (1 - k * b - e - b) * (1 / 2 : ℝ) + (u + 2 * e) * 1) := by
        simp only [mix, Fin.sum_univ_four, Fin.sum_univ_two, P,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [show h' 1 = 1 - h' 0 by linarith]
        ring
      have hnn : 0 ≤ h' 0 * ((b - 3 * e - k * b) * ((b - 3 * e) / (b - 3 * e + b)) -
          (1 - k * b - e - b) * (1 / 2 : ℝ) + (u + 2 * e) * 1) :=
        mul_nonneg h0 hgain1.le
      linarith only [hdiff, hnn]
    · intro s' hs'; rw [isProbDist_fin1 hs']
  · -- Fine uniqueness
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist] at hcal
    have hmp0 : mix P h 0 = 0 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp1 : mix P h 1 = k * b * h 0 + (b - 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp2 : mix P h 2 = (1 - k * b - e) * h 0 + b * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hmp3 : mix P h 3 = e * h 0 + (u + 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hmp1_ge : k * b ≤ mix P h 1 := by
      rw [hmp1]
      have := mul_le_mul_of_nonneg_right hgap.le h1
      linarith [show k * b * (h 0 + h 1) = k * b by rw [hsum, mul_one]]
    have hmp2_le : mix P h 2 ≤ 1 - k * b - e := by
      rw [hmp2]
      have := mul_le_mul_of_nonneg_right h1kb_gt_b.le h1
      linarith [show (1 - k * b - e) * (h 0 + h 1) = 1 - k * b - e by rw [hsum, mul_one]]
    have hmp2_pos : 0 < mix P h 2 + b := by
      rw [hmp2]
      have : 0 ≤ (1 - k * b - e) * h 0 := mul_nonneg (by linarith) h0
      have : 0 ≤ b * h 1 := mul_nonneg hb_pos.le h1
      linarith
    have hmp3_pos : 0 < mix P h 3 := by
      rw [hmp3]
      have : e * (h 0 + h 1) ≤ e * h 0 + (u + 3 * e) * h 1 := by
        have := mul_le_mul_of_nonneg_right (by linarith : e ≤ u + 3 * e) h1; linarith
      rw [hsum, mul_one] at this; linarith
    have hv1_ge : (k * b) / (k * b + b) ≤ v 1 := by
      have hv1 := hcal.2 1 (by simp [Q]; linarith)
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one] at hv1
      rw [hv1]
      exact ratio_mono_left hb_pos.le (by linarith) (by linarith) hmp1_ge
    have hv2_le : v 2 ≤ (1 - k * b - e) / (1 - k * b - e + b) := by
      have hv2 := hcal.2 2 (by simp [Q]; linarith)
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val] at hv2
      rw [hv2]
      exact ratio_mono_left hb_pos.le hmp2_pos (by linarith) hmp2_le
    have hv3_eq : v 3 = 1 := by
      have hv3 := hcal.2 3 (by simp [Q]; linarith)
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val, add_zero] at hv3
      rw [hv3, div_self hmp3_pos.ne']
    have hgain : (b - 3 * e - k * b) * v 1 - (1 - k * b - e - b) * v 2 + (u + 2 * e) * v 3 > 0 := by
      rw [hv3_eq]
      have ht1 := mul_le_mul_of_nonneg_left hv1_ge (by linarith : 0 ≤ b - 3 * e - k * b)
      have ht2 := mul_le_mul_of_nonneg_left hv2_le (by linarith : 0 ≤ 1 - k * b - e - b)
      linarith only [hgain0, ht1, ht2]
    have hopt := hN.2.2.2.1 (pureDist 1) (isProbDist_pureDist 1)
    rw [mix_pureDist] at hopt
    have hdiff : (∑ j, P 1 j * v j) - (∑ j, mix P h j * v j) =
        h 0 * ((b - 3 * e - k * b) * v 1 - (1 - k * b - e - b) * v 2 + (u + 2 * e) * v 3) := by
      simp only [Fin.sum_univ_four, hmp0, hmp1, hmp2, hmp3, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show h 1 = 1 - h 0 by linarith]
      ring
    have hh0_zero : h 0 = 0 :=
      eq_zero_of_mul_pos_nonpos' h0 hgain (by rw [← hdiff]; exact sub_nonpos.mpr hopt)
    ext i; fin_cases i
    · change h 0 = pureDist 1 0; simp [pureDist]; exact hh0_zero
    · change h 1 = pureDist 1 1; simp [pureDist]; linarith only [hsum, hh0_zero]
  · -- Accuracy drop > (sqrt 2 - 1) / 4 - ε
    have hba_c : bayesAcc (pushforward π (P 0)) (pushforward π (Q 0)) =
        (1 / 2) * (u + b + (1 - k * b)) := by
      simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [max_eq_right hu_pos.le, max_eq_right hkb_lt_b.le, max_eq_left (by linarith)]
    have hba_f : bayesAcc (P 1) (Q 0) = (1 / 2) * (u + b + b + (u + 3 * e)) := by
      simp only [bayesAcc, P, Q, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [max_eq_right hu_pos.le, max_eq_right (by linarith : b - 3 * e ≤ b),
        max_self, max_eq_left (by linarith)]
    rw [hba_c, hba_f]
    have halg : (1 / 2 : ℝ) * (u + b + (1 - k * b)) - (1 / 2) * (u + b + b + (u + 3 * e)) =
        (s2 - 1) / 4 - (3 / 2) * e := by
      dsimp only [u, k, b]; nlinarith [hs2_sq]
    rw [halg]
    dsimp only [s2]
    linarith

/-! ### Theorem 2(2a): Binary-to-Ternary Direct-Switch Upper Bound `phi^{-5} = (5 * sqrt 5 - 11) / 2` -/

private lemma sum_sub_mul_le_tv_mul_range {m : ℕ} {q p' w : Fin m → ℝ}
    (hq : IsProbDist q) (hp' : IsProbDist p') {lo hi : ℝ}
    (hw : ∀ j, lo ≤ w j ∧ w j ≤ hi) :
    ∑ j, (q j - p' j) * w j ≤ (∑ j, max 0 (q j - p' j)) * (hi - lo) := by
  have hsum_zero : ∑ j, (q j - p' j) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hp'.2, sub_self]
  have hpos_eq : ∑ j, max 0 (q j - p' j) = ∑ j, max 0 (p' j - q j) := by
    have hdiff : ∑ j, (max 0 (q j - p' j) - max 0 (p' j - q j)) = ∑ j, (q j - p' j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases le_total (q j) (p' j) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hrew : ∑ j, (q j - p' j) * w j =
      ∑ j, (max 0 (q j - p' j) * w j - max 0 (p' j - q j) * w j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_total (q j) (p' j) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [hrew, Finset.sum_sub_distrib]
  have h1 : ∑ j, max 0 (q j - p' j) * w j ≤ (∑ j, max 0 (q j - p' j)) * hi := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j).2 (le_max_left _ _)
  have h2 : (∑ j, max 0 (p' j - q j)) * lo ≤ ∑ j, max 0 (p' j - q j) * w j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j).1 (le_max_left _ _)
  rw [← hpos_eq] at h2
  linarith

private lemma phi_neg_five_cubic_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2 : ℝ) * (t - 8 * t ^ 2 / (2 + t) ^ 2) ≤ (5 * Real.sqrt 5 - 11) / 2 := by
  set s := Real.sqrt 5
  have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_gt : 2 < s := by dsimp only [s]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hden : 0 < (2 + t) ^ 2 := by positivity
  have hfac :
      (5 * s - 11) * (2 + t) ^ 2 - (t * (2 + t) ^ 2 - 8 * t ^ 2) =
      (s + 1 - t) * (t - (2 * s - 4)) ^ 2 := by
    nlinarith [hs_sq]
  have hnn : 0 ≤ (5 * s - 11) * (2 + t) ^ 2 - (t * (2 + t) ^ 2 - 8 * t ^ 2) := by
    rw [hfac]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hdiv : t - 8 * t ^ 2 / (2 + t) ^ 2 = (t * (2 + t) ^ 2 - 8 * t ^ 2) / (2 + t) ^ 2 := by
    field_simp [hden.ne']
  rw [hdiv]
  have hle : (t * (2 + t) ^ 2 - 8 * t ^ 2) / (2 + t) ^ 2 ≤ 5 * s - 11 := by
    rw [div_le_iff₀ hden]; linarith
  linarith

private lemma split_tangent_lower_bound {p p' q v : Fin 3 → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hw_pos : ∀ j, q j > 0 → wOf q v j = q j / (p j + q j))
    {X Y : ℝ} (hX_ge : (4 - 2 * Real.sqrt 2) * Y ≤ X) (j : Fin 3) :
    2 * (2 * Y * q j - Y ^ 2 * (q j + p j)) - X * max 0 (q j - p' j) ≤
    q j * (2 - zOf p' q j) * wOf q v j := by
  by_cases hq0 : q j = 0
  · rw [hq0, zero_mul, zero_mul, zero_sub, max_eq_left (by linarith [hp'.1 j])]
    have : 0 ≤ Y ^ 2 * p j := mul_nonneg (sq_nonneg Y) (hp.1 j)
    linarith
  · have hqp : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hq0)
    have hsp : 0 < p j + q j := by linarith [hp.1 j]
    set r : ℝ := p j / q j
    have hr0 : 0 ≤ r := div_nonneg (hp.1 j) hqp.le
    have hr1 : 0 < 1 + r := by linarith
    have hw_eq : wOf q v j = 1 / (1 + r) := by
      rw [hw_pos j hqp]; dsimp only [r]
      rw [show 1 + p j / q j = (p j + q j) / q j by field_simp [hq0]; ring, one_div_div]
    have hz0 : 0 ≤ zOf p' q j := by dsimp only [zOf]; simp [hq0]
    have hz1 : zOf p' q j ≤ 1 := by
      dsimp only [zOf]; simp only [hq0, ↓reduceIte]
      exact max_le (by norm_num) (by linarith [div_nonneg (hp'.1 j) hqp.le])
    have hmq' : max 0 (q j - p' j) = q j * zOf p' q j := by
      dsimp only [zOf]; simp only [hq0, ↓reduceIte]
      rw [mul_max_of_nonneg _ _ hqp.le, mul_zero]
      congr 1; field_simp [hq0]
    have hz_zero : 2 * (2 * Y - Y ^ 2 * (1 + r)) ≤ 2 / (1 + r) := by
      have hsq : 0 ≤ (1 - Y * (1 + r)) ^ 2 := sq_nonneg _
      have hsub : 2 / (1 + r) - 2 * (2 * Y - Y ^ 2 * (1 + r)) =
          2 * (1 - Y * (1 + r)) ^ 2 / (1 + r) := by field_simp [hr1.ne']; ring
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsq) hr1.le]
    have hz_one : 2 * (2 * Y - Y ^ 2 * (1 + r)) - X ≤ 1 / (1 + r) := by
      have hsq : 0 ≤ (Y * Real.sqrt 2 * (1 + r) - 1) ^ 2 := sq_nonneg _
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnum : 2 * Y ^ 2 * (1 + r) ^ 2 + 1 - 2 * Real.sqrt 2 * Y * (1 + r) =
          (Y * Real.sqrt 2 * (1 + r) - 1) ^ 2 := by
        linear_combination -(Y ^ 2 * (1 + r) ^ 2) * hs2_sq
      have hdiv : 2 * Y ^ 2 * (1 + r) + 1 / (1 + r) - 2 * Real.sqrt 2 * Y =
          (Y * Real.sqrt 2 * (1 + r) - 1) ^ 2 / (1 + r) := by
        field_simp [hr1.ne']; linarith
      linarith [div_nonneg hsq hr1.le, hX_ge]
    have hpt : 2 * (2 * Y - Y ^ 2 * (1 + r)) - zOf p' q j * X ≤ (2 - zOf p' q j) / (1 + r) := by
      have hcomb : (1 - zOf p' q j) * (2 * (2 * Y - Y ^ 2 * (1 + r))) +
          zOf p' q j * (2 * (2 * Y - Y ^ 2 * (1 + r)) - X) ≤
          (1 - zOf p' q j) * (2 / (1 + r)) + zOf p' q j * (1 / (1 + r)) := by
        have h1 := mul_le_mul_of_nonneg_left hz_zero (by linarith : 0 ≤ 1 - zOf p' q j)
        have h2 := mul_le_mul_of_nonneg_left hz_one hz0
        linarith
      have hr_eq : (1 - zOf p' q j) * (2 / (1 + r)) + zOf p' q j * (1 / (1 + r)) =
          (2 - zOf p' q j) / (1 + r) := by field_simp [hr1.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpt hqp.le
    have hl_eq : q j * (2 * (2 * Y - Y ^ 2 * (1 + r)) - zOf p' q j * X) =
        2 * (2 * Y * q j - Y ^ 2 * (q j + p j)) - X * max 0 (q j - p' j) := by
      rw [hmq']; dsimp only [r]; field_simp [hq0]
    have hr_eq : q j * ((2 - zOf p' q j) / (1 + r)) = q j * (2 - zOf p' q j) * wOf q v j := by
      rw [hw_eq]; ring
    linarith

private lemma two_to_three_ordered_bound
    (π : Fin 3 → Fin 2) (p p' q v : Fin 3 → ℝ)
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j)
    (horder : pushforward π p 0 ≤ pushforward π q 0) :
    bayesAcc (pushforward π p) (pushforward π q) - bayesAcc p' q ≤
      (5 * Real.sqrt 5 - 11) / 2 := by
  set p_c := pushforward π p
  set q_c := pushforward π q
  have hpc : IsProbDist p_c := isProbDist_pushforward π hp
  have hqc : IsProbDist q_c := isProbDist_pushforward π hq
  set b : ℝ := q_c 0
  set c : ℝ := q_c 1
  set t : ℝ := q_c 0 - p_c 0
  set u : ℝ := ∑ j : Fin 3, max 0 (q j - p' j)
  have hbc : b + c = 1 := by simpa [Fin.sum_univ_two] using hqc.2
  have hpc_sum : p_c 0 + p_c 1 = 1 := by simpa [Fin.sum_univ_two] using hpc.2
  have hb0 : 0 ≤ b := hqc.1 0
  have hc0 : 0 ≤ c := hqc.1 1
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have htb : t ≤ b := by dsimp only [t, b]; linarith [hpc.1 0]
  have ht1 : t ≤ 1 := by linarith
  have hpc0 : p_c 0 = b - t := by dsimp only [t, b]; ring
  have hpc1 : p_c 1 = c + t := by dsimp only [t, b, c]; linarith
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun j _ => le_max_left _ _
  have hba_c : bayesAcc p_c q_c = (1 + t) / 2 := by
    simp only [bayesAcc, Fin.sum_univ_two]
    have h0 : max (p_c 0) (q_c 0) = b := max_eq_right horder
    have h1 : max (p_c 1) (q_c 1) = c + t := by rw [hpc1]; exact max_eq_left (by linarith)
    rw [h0, h1]; linarith
  have hba_f : bayesAcc p' q = (1 + u) / 2 := by
    have h2 := two_mul_bayesAcc_eq hp' (q := q); linarith
  have hdrop_eq : bayesAcc p_c q_c - bayesAcc p' q = (t - u) / 2 := by
    rw [hba_c, hba_f]; ring
  by_cases ht_small : t ≤ 5 * Real.sqrt 5 - 11
  · rw [hdrop_eq]; linarith
  push Not at ht_small
  have hs5_gt : 223 / 100 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht_pos : 0 < t := by linarith
  have hb_pos : 0 < b := by linarith
  have h2bt : 0 < 2 * b - t := by linarith
  have h2ct : 0 < 2 * c + t := by linarith
  set X : ℝ := b / (2 * b - t)
  set Y : ℝ := c / (2 * c + t)
  set D : ℝ := t * (X - Y)
  have hX_pos : 0 < X := div_pos hb_pos h2bt
  have hY0 : 0 ≤ Y := div_nonneg hc0 h2ct.le
  have hY_lt_half : Y < 1 / 2 := by dsimp only [Y]; rw [div_lt_iff₀ h2ct]; linarith
  have hX_gt_half : 1 / 2 < X := by dsimp only [X]; rw [lt_div_iff₀ h2bt]; linarith
  have hD_eq : D = t ^ 2 / ((2 * b - t) * (2 * c + t)) := by
    dsimp only [D, X, Y]
    rw [div_sub_div _ _ h2bt.ne' h2ct.ne']
    have hnum : b * (2 * c + t) - (2 * b - t) * c = t := by linear_combination t * hbc
    rw [hnum]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hfinish_X : D / X ≤ u → bayesAcc p_c q_c - bayesAcc p' q ≤ (5 * Real.sqrt 5 - 11) / 2 := by
    intro huX
    have hDX : D / X = t ^ 2 / (b * (2 * c + t)) := by
      rw [hD_eq]; dsimp only [X]; field_simp [hb_pos.ne', h2bt.ne', h2ct.ne']
    have hden_le : b * (2 * c + t) ≤ (2 + t) ^ 2 / 8 := by
      have hsum2 : 2 * b + (2 * c + t) = 2 + t := by linarith only [hbc]
      have hid : (2 + t) ^ 2 - 8 * (b * (2 * c + t)) = (2 * b - (2 * c + t)) ^ 2 := by
        rw [← hsum2]; ring
      linarith only [hid, sq_nonneg (2 * b - (2 * c + t))]
    have h8 : 8 * t ^ 2 / (2 + t) ^ 2 ≤ D / X := by
      rw [hDX, div_le_div_iff₀ (by positivity) (mul_pos hb_pos h2ct)]
      have := mul_le_mul_of_nonneg_left hden_le (sq_nonneg t)
      linarith only [this]
    rw [hdrop_eq]
    linarith only [huX, h8, phi_neg_five_cubic_bound t ht0 ht1]
  have hfinish_1Y : D / (1 - Y) ≤ u →
      bayesAcc p_c q_c - bayesAcc p' q ≤ (5 * Real.sqrt 5 - 11) / 2 := by
    intro huY
    have h1Y : 1 - Y = (c + t) / (2 * c + t) := by dsimp only [Y]; field_simp [h2ct.ne']; ring
    have hct_pos : 0 < c + t := by linarith
    have hD1Y : D / (1 - Y) = t ^ 2 / ((2 * b - t) * (c + t)) := by
      rw [hD_eq, h1Y]; field_simp [h2bt.ne', h2ct.ne', hct_pos.ne']
    have hden_le : (2 * b - t) * (c + t) ≤ (2 + t) ^ 2 / 8 := by
      have hsum2 : (2 * b - t) + 2 * (c + t) = 2 + t := by linarith only [hbc]
      have hid : (2 + t) ^ 2 - 8 * ((2 * b - t) * (c + t)) = ((2 * b - t) - 2 * (c + t)) ^ 2 := by
        rw [← hsum2]; ring
      linarith only [hid, sq_nonneg ((2 * b - t) - 2 * (c + t))]
    have h8 : 8 * t ^ 2 / (2 + t) ^ 2 ≤ D / (1 - Y) := by
      rw [hD1Y, div_le_div_iff₀ (by positivity) (mul_pos h2bt hct_pos)]
      have := mul_le_mul_of_nonneg_left hden_le (sq_nonneg t)
      linarith only [this]
    rw [hdrop_eq]
    linarith only [huY, h8, phi_neg_five_cubic_bound t ht0 ht1]
  obtain ⟨hw01, hw_pos, hpw⟩ := sum_w_ineq hp hp' hq hcal hdev
  set D_f : ℝ := ∑ j : Fin 3, (q j - p j) * wOf q v j
  have hDf_le_qp' : D_f ≤ ∑ j : Fin 3, (q j - p' j) * wOf q v j := by
    dsimp only [D_f]
    have h1 : ∑ j : Fin 3, (q j - p j) * wOf q v j =
        ∑ j, q j * wOf q v j - ∑ j, p j * wOf q v j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin 3, (q j - p' j) * wOf q v j =
        ∑ j, q j * wOf q v j - ∑ j, p' j * wOf q v j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith only [hpw, h1, h2]
  have hDf_qw : D_f = 2 * (∑ j : Fin 3, q j * wOf q v j) - 1 := by
    have hsum_pqw : ∑ j : Fin 3, (p j + q j) * wOf q v j = 1 := by
      have hterm : ∀ j : Fin 3, (p j + q j) * wOf q v j = q j := by
        intro j
        by_cases hq0 : q j = 0
        · simp [wOf, hq0]
        · have hq_pos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hq0)
          have hsum_pos : 0 < p j + q j := by linarith [hp.1 j]
          rw [hw_pos j hq_pos]; field_simp [hsum_pos.ne']
      simp_rw [hterm]; exact hq.2
    have hrew : ∑ j : Fin 3, (q j - p j) * wOf q v j + ∑ j : Fin 3, (p j + q j) * wOf q v j =
        2 * ∑ j : Fin 3, q j * wOf q v j := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith only [hsum_pqw, hrew]
  have hD_bXY : 1 + D = 2 * (b * X + c * Y) := by
    have h1 : 2 * (b * X + c * Y) - (b + c) = b * (2 * X - 1) + c * (2 * Y - 1) := by ring
    have h2X : 2 * X - 1 = t / (2 * b - t) := by dsimp only [X]; field_simp [h2bt.ne']; ring
    have h2Y : 2 * Y - 1 = -t / (2 * c + t) := by dsimp only [Y]; field_simp [h2ct.ne']; ring
    have h3 : b * (t / (2 * b - t)) + c * (-t / (2 * c + t)) = D := by
      dsimp only [D, X, Y]; ring
    rw [h2X, h2Y] at h1
    linarith only [h1, h3, hbc]
  have hDf_ge_D : D ≤ D_f := by
    have hbrier_mono := (fixed_laws_refinement_monotone π p q hp hq).2.1
    have hqw_brier : ∑ j : Fin 3, q j * wOf q v j = 1 - 2 * brierLoss p q := by
      rw [brierLoss_eq_sum_div]
      have hterm : ∀ j : Fin 3, q j * wOf q v j + (p j * q j) / (p j + q j) = q j := by
        intro j
        by_cases hq0 : q j = 0
        · simp [wOf, hq0]
        · have hq_pos : 0 < q j := lt_of_le_of_ne (hq.1 j) (Ne.symm hq0)
          have hsum_pos : 0 < p j + q j := by linarith [hp.1 j]
          rw [hw_pos j hq_pos]; field_simp [hsum_pos.ne']; ring
      have hsum : (∑ j, q j * wOf q v j) + (∑ j, (p j * q j) / (p j + q j)) = 1 := by
        rw [← Finset.sum_add_distrib]; simp_rw [hterm]; exact hq.2
      linarith only [hsum]
    have hbXY_brier : b * X + c * Y = 1 - 2 * brierLoss p_c q_c := by
      rw [brierLoss_eq_sum_div]
      simp only [Fin.sum_univ_two, hpc0, hpc1]
      have h0 : (b - t) * q_c 0 / (b - t + q_c 0) = b - b * X := by
        change (b - t) * b / (b - t + b) = b - b * (b / (2 * b - t))
        rw [show b - t + b = 2 * b - t by ring, eq_sub_iff_add_eq, mul_div_assoc', ← add_div,
          show (b - t) * b + b * b = b * (2 * b - t) by ring, mul_div_cancel_right₀ _ h2bt.ne']
      have h1 : (c + t) * q_c 1 / (c + t + q_c 1) = c - c * Y := by
        change (c + t) * c / (c + t + c) = c - c * (c / (2 * c + t))
        rw [show c + t + c = 2 * c + t by ring, eq_sub_iff_add_eq, mul_div_assoc', ← add_div,
          show (c + t) * c + c * c = c * (2 * c + t) by ring, mul_div_cancel_right₀ _ h2ct.ne']
      rw [h0, h1]; linarith only [hbc]
    linarith only [hbrier_mono, hqw_brier, hbXY_brier, hDf_qw, hD_bXY]
  -- Fiber structure of π : Fin 3 → Fin 2
  set F0 := Finset.univ.filter (fun j : Fin 3 => π j = 0)
  set F1 := Finset.univ.filter (fun j : Fin 3 => π j = 1)
  have hF_disj : Disjoint F0 F1 := by
    rw [Finset.disjoint_filter]; intro j _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  have hF_union : F0 ∪ F1 = Finset.univ := by
    ext j; simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize π j = y; fin_cases y <;> simp
  have hcard_sum : F0.card + F1.card = 3 := by
    rw [← Finset.card_union_of_disjoint hF_disj, hF_union]; decide
  have hF0_ne0 : F0.card ≠ 0 := by
    intro h0
    have hF0e : F0 = ∅ := Finset.card_eq_zero.mp h0
    have hb0' : b = 0 := by change ∑ j ∈ F0, q j = 0; rw [hF0e]; simp
    linarith only [hb_pos, hb0']
  have hF1_ne0 : F1.card ≠ 0 := by
    intro h0
    have hF1e : F1 = ∅ := Finset.card_eq_zero.mp h0
    have hp1' : p_c 1 = 0 := by change ∑ j ∈ F1, p j = 0; rw [hF1e]; simp
    linarith only [hc0, ht_pos, hpc1, hp1']
  have hcard_cases : (F0.card = 2 ∧ F1.card = 1) ∨ (F0.card = 1 ∧ F1.card = 2) := by omega
  rcases hcard_cases with ⟨hF0_2, hF1_1⟩ | ⟨hF0_1, hF1_2⟩
  · -- CASE 1: Deficit atom 0 is split (|F0| = 2, |F1| = 1)
    obtain ⟨j1, j2, hj12, hF0_eq⟩ := Finset.card_eq_two.mp hF0_2
    obtain ⟨j3, hF1_eq⟩ := Finset.card_eq_one.mp hF1_1
    have hsum3 : ∀ f : Fin 3 → ℝ, ∑ j : Fin 3, f j = f j1 + f j2 + f j3 := by
      intro f
      rw [← hF_union, Finset.sum_union hF_disj, hF0_eq, hF1_eq,
        Finset.sum_pair hj12, Finset.sum_singleton]
    have hq_j3 : q j3 = c := by
      have : q_c 1 = ∑ j ∈ F1, q j := rfl
      rw [hF1_eq, Finset.sum_singleton] at this; exact this.symm
    have hp_j3 : p j3 = c + t := by
      have : p_c 1 = ∑ j ∈ F1, p j := rfl
      rw [hF1_eq, Finset.sum_singleton] at this; linarith only [this, hpc1]
    have hq_12 : q j1 + q j2 = b := by
      have : q_c 0 = ∑ j ∈ F0, q j := rfl
      rw [hF0_eq, Finset.sum_pair hj12] at this; exact this.symm
    have hp_12 : p j1 + p j2 = b - t := by
      have : p_c 0 = ∑ j ∈ F0, p j := rfl
      rw [hF0_eq, Finset.sum_pair hj12] at this; linarith only [this, hpc0]
    have hw_j3 : wOf q v j3 = Y := by
      by_cases hc_zero : c = 0
      · simp [wOf, hq_j3, hc_zero, Y]
      · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
        rw [hw_pos j3 (by linarith only [hq_j3, hc_pos]), hq_j3, hp_j3]
        dsimp only [Y]; congr 1; ring
    by_cases hboth : Y ≤ wOf q v j1 ∧ Y ≤ wOf q v j2
    · have hw_range : ∀ j : Fin 3, Y ≤ wOf q v j ∧ wOf q v j ≤ 1 := by
        intro j
        have hmem : j ∈ F0 ∪ F1 := by rw [hF_union]; exact Finset.mem_univ j
        rw [hF0_eq, hF1_eq] at hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with (rfl | rfl) | rfl
        · exact ⟨hboth.1, (hw01 _).2⟩
        · exact ⟨hboth.2, (hw01 _).2⟩
        · exact ⟨by linarith only [hw_j3], (hw01 _).2⟩
      have hub := sum_sub_mul_le_tv_mul_range hq hp' hw_range
      refine hfinish_1Y ?_
      rw [div_le_iff₀ (by linarith only [hY_lt_half])]
      linarith only [hDf_ge_D, hDf_le_qp', hub]
    · have hmin_lt : wOf q v j1 < Y ∨ wOf q v j2 < Y := by
        push Not at hboth
        by_cases h1 : wOf q v j1 < Y
        · exact Or.inl h1
        · exact Or.inr (hboth (not_lt.mp h1))
      have hsub1b : ∀ (a1 a2 : Fin 3),
          (∀ j : Fin 3, j = a1 ∨ j = a2 ∨ j = j3) →
          q a1 + q a2 = b → p a1 + p a2 = b - t →
          (∑ j : Fin 3, q j * wOf q v j) =
            q a1 * wOf q v a1 + q a2 * wOf q v a2 + q j3 * wOf q v j3 →
          wOf q v a1 < Y → D / X ≤ u := by
        intro a1 a2 hall hqa hpa hqsum hwa1_lt
        set m0 : ℝ := wOf q v a1
        set L0 : ℝ := wOf q v a2
        set s1 : ℝ := p a1 + q a1
        set s2 : ℝ := p a2 + q a2
        have hs1 : 0 ≤ s1 := add_nonneg (hp.1 a1) (hq.1 a1)
        have hs2 : 0 ≤ s2 := add_nonneg (hp.1 a2) (hq.1 a2)
        have hs12 : s1 + s2 = 2 * b - t := by dsimp only [s1, s2]; linarith only [hqa, hpa]
        have hq1_eq : q a1 = s1 * m0 := by
          by_cases hq0 : q a1 = 0
          · simp [m0, wOf, hq0]
          · have hqp : 0 < q a1 := lt_of_le_of_ne (hq.1 a1) (Ne.symm hq0)
            have hsp : 0 < s1 := by dsimp only [s1]; linarith [hp.1 a1]
            dsimp only [m0, s1]; rw [hw_pos a1 hqp, mul_comm, div_mul_cancel₀ _ hsp.ne']
        have hq2_eq : q a2 = s2 * L0 := by
          by_cases hq0 : q a2 = 0
          · simp [L0, wOf, hq0]
          · have hqp : 0 < q a2 := lt_of_le_of_ne (hq.1 a2) (Ne.symm hq0)
            have hsp : 0 < s2 := by dsimp only [s2]; linarith [hp.1 a2]
            dsimp only [L0, s2]; rw [hw_pos a2 hqp, mul_comm, div_mul_cancel₀ _ hsp.ne']
        have hb_eq : b = (s1 + s2) * X := by
          dsimp only [X]; rw [hs12, mul_comm, div_mul_cancel₀ _ h2bt.ne']
        have hbal : s1 * (X - m0) = s2 * (L0 - X) := by
          have h1 : s1 * X + s2 * X = s1 * m0 + s2 * L0 := by
            rw [← add_mul, ← hb_eq, ← hq1_eq, ← hq2_eq, hqa]
          linarith only [h1]
        have hL0_ge_X : X ≤ L0 := by
          by_cases hs20 : s2 = 0
          · have hs1_pos : 0 < s1 := by linarith only [hs12, h2bt, hs20]
            have : s1 * (X - m0) = 0 := by rw [hbal, hs20, zero_mul]
            nlinarith only [hs1_pos, hwa1_lt, hY_lt_half, hX_gt_half, this]
          · have hs2_pos : 0 < s2 := lt_of_le_of_ne hs2 (Ne.symm hs20)
            have hprod : 0 ≤ s2 * (L0 - X) := by
              rw [← hbal]; exact mul_nonneg hs1 (by linarith only [hwa1_lt, hY_lt_half, hX_gt_half])
            nlinarith only [hs2_pos, hprod]
        have hw_range : ∀ j : Fin 3, m0 ≤ wOf q v j ∧ wOf q v j ≤ L0 := by
          intro j
          rcases hall j with rfl | rfl | rfl
          · exact ⟨le_rfl, by linarith only [hwa1_lt, hY_lt_half, hX_gt_half, hL0_ge_X]⟩
          · exact ⟨by linarith only [hwa1_lt, hY_lt_half, hX_gt_half, hL0_ge_X], le_rfl⟩
          · rw [hw_j3]; exact ⟨by linarith only [hwa1_lt], by linarith only [hY_lt_half, hX_gt_half, hL0_ge_X]⟩
        have hub := sum_sub_mul_le_tv_mul_range hq hp' hw_range
        have hDf_var : D_f - D = 2 * (s1 + s2) * (L0 - X) * (X - m0) := by
          have h1 : D_f - D = 2 * (q a1 * m0 + q a2 * L0 - b * X) := by
            rw [hDf_qw, hqsum, hq_j3, hw_j3]; linarith only [hD_bXY]
          have hvar_id : ∀ a₁ a₂ c₁ c₂ c₃ : ℝ,
              a₁ * (c₃ - c₁) = a₂ * (c₂ - c₃) →
              2 * (a₁ * c₁ * c₁ + a₂ * c₂ * c₂ - (a₁ + a₂) * c₃ * c₃) =
                2 * (a₁ + a₂) * (c₂ - c₃) * (c₃ - c₁) := by
            intro a₁ a₂ c₁ c₂ c₃ h; linear_combination -2 * (c₁ + c₂) * h
          rw [h1, hq1_eq, hq2_eq, hb_eq]
          exact hvar_id s1 s2 m0 L0 X hbal
        have hD_le_b : D ≤ b * (X - m0) := by
          dsimp only [D]
          have h1 := mul_le_mul_of_nonneg_right htb (by linarith only [hY_lt_half, hX_gt_half] : 0 ≤ X - Y)
          have h2 := mul_le_mul_of_nonneg_left (by linarith only [hwa1_lt] : X - Y ≤ X - m0) hb0
          linarith only [h1, h2]
        have hstep : D * (L0 - X) ≤ 2 * (s1 + s2) * X * (L0 - X) * (X - m0) := by
          have h1 := mul_le_mul_of_nonneg_right hD_le_b (by linarith only [hL0_ge_X] : 0 ≤ L0 - X)
          have h2 : 0 ≤ b * (X - m0) * (L0 - X) :=
            mul_nonneg (mul_nonneg hb0 (by linarith only [hwa1_lt, hY_lt_half, hX_gt_half]))
              (by linarith only [hL0_ge_X])
          have h3 : 2 * (s1 + s2) * X * (L0 - X) * (X - m0) = 2 * (b * (X - m0) * (L0 - X)) := by
            rw [hb_eq]; ring
          linarith only [h1, h2, h3]
        have hDL_le : D * L0 ≤ D_f * X := by
          have := congr_arg (· * X) hDf_var
          linarith only [this, hstep]
        have hm0_nn : 0 ≤ m0 := (hw01 a1).1
        have hLm_pos : 0 < L0 - m0 := by linarith only [hwa1_lt, hY_lt_half, hX_gt_half, hL0_ge_X]
        have hDLm : D * (L0 - m0) ≤ D * L0 := by nlinarith only [hD_pos, hm0_nn]
        have hDf_u : D_f * X ≤ u * (L0 - m0) * X :=
          mul_le_mul_of_nonneg_right (le_trans hDf_le_qp' hub) hX_pos.le
        rw [div_le_iff₀ hX_pos]
        have hprod_le : D * (L0 - m0) ≤ (u * X) * (L0 - m0) := by linarith only [hDLm, hDL_le, hDf_u]
        exact le_of_mul_le_mul_right hprod_le hLm_pos
      refine hfinish_X ?_
      rcases hmin_lt with h1 | h2
      · refine hsub1b j1 j2 (fun j => ?_) hq_12 hp_12 (hsum3 _) h1
        have hmem : j ∈ F0 ∪ F1 := by rw [hF_union]; exact Finset.mem_univ j
        rw [hF0_eq, hF1_eq] at hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with (rfl | rfl) | rfl <;> simp
      · refine hsub1b j2 j1 (fun j => ?_) (by linarith only [hq_12]) (by linarith only [hp_12])
          (by rw [hsum3]; ring) h2
        have hmem : j ∈ F0 ∪ F1 := by rw [hF_union]; exact Finset.mem_univ j
        rw [hF0_eq, hF1_eq] at hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with (rfl | rfl) | rfl <;> simp
  · -- CASE 2: Surplus atom 1 is split (|F0| = 1, |F1| = 2)
    obtain ⟨j0, hF0_eq⟩ := Finset.card_eq_one.mp hF0_1
    obtain ⟨j1, j2, hj12, hF1_eq⟩ := Finset.card_eq_two.mp hF1_2
    have hsum3 : ∀ f : Fin 3 → ℝ, ∑ j : Fin 3, f j = f j0 + f j1 + f j2 := by
      intro f
      rw [← hF_union, Finset.sum_union hF_disj, hF0_eq, hF1_eq,
        Finset.sum_singleton, Finset.sum_pair hj12]; ring
    have hq_j0 : q j0 = b := by
      have : q_c 0 = ∑ j ∈ F0, q j := rfl
      rw [hF0_eq, Finset.sum_singleton] at this; exact this.symm
    have hp_j0 : p j0 = b - t := by
      have : p_c 0 = ∑ j ∈ F0, p j := rfl
      rw [hF0_eq, Finset.sum_singleton] at this; linarith only [this, hpc0]
    have hq_12 : q j1 + q j2 = c := by
      have : q_c 1 = ∑ j ∈ F1, q j := rfl
      rw [hF1_eq, Finset.sum_pair hj12] at this; exact this.symm
    have hp_12 : p j1 + p j2 = c + t := by
      have : p_c 1 = ∑ j ∈ F1, p j := rfl
      rw [hF1_eq, Finset.sum_pair hj12] at this; linarith only [this, hpc1]
    have hw_j0 : wOf q v j0 = X := by
      rw [hw_pos j0 (by linarith only [hq_j0, hb_pos]), hq_j0, hp_j0]
      dsimp only [X]; congr 1; ring
    refine hfinish_X ?_
    by_cases hc_zero : c = 0
    · have hq1_0 : q j1 = 0 := by linarith only [hq.1 j1, hq.1 j2, hq_12, hc_zero]
      have hq2_0 : q j2 = 0 := by linarith only [hq.1 j1, hq.1 j2, hq_12, hc_zero]
      have hw_range : ∀ j : Fin 3, 0 ≤ wOf q v j ∧ wOf q v j ≤ X := by
        intro j
        have hmem : j ∈ F0 ∪ F1 := by rw [hF_union]; exact Finset.mem_univ j
        rw [hF0_eq, hF1_eq] at hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · rw [hw_j0]; exact ⟨hX_pos.le, le_rfl⟩
        · simp [wOf, hq1_0, hX_pos.le]
        · simp [wOf, hq2_0, hX_pos.le]
      have hub := sum_sub_mul_le_tv_mul_range hq hp' hw_range
      rw [sub_zero] at hub
      rw [div_le_iff₀ hX_pos]
      linarith only [hDf_ge_D, hDf_le_qp', hub]
    · have hXY_ratio : (1 + 2 * t) * Y ≤ X := by
        dsimp only [X, Y]
        rw [mul_div_assoc', div_le_div_iff₀ h2ct h2bt]
        have hpoly : ∀ x y z : ℝ, x + y = 1 →
            x * (2 * y + z) - (1 + 2 * z) * y * (2 * x - z) =
              z * ((x - y) ^ 2 + 2 * y * z) := by
          intro x y z hxy; linear_combination -z * (x + y) * hxy
        have hid := hpoly b c t hbc
        have hnn : 0 ≤ t * ((b - c) ^ 2 + 2 * c * t) :=
          mul_nonneg ht0 (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hc0]) ht0))
        linarith only [hid, hnn]
      have hs2_gt : 141 / 100 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hX_ge : (4 - 2 * Real.sqrt 2) * Y ≤ X := by
        have h1 : 4 - 2 * Real.sqrt 2 ≤ 1 + 2 * t := by linarith only [ht_small, hs5_gt, hs2_gt]
        have := mul_le_mul_of_nonneg_right h1 hY0
        linarith only [this, hXY_ratio]
      have hmom := direct_switch_moment_bound hp hp' hq hcal hdev
      have hmom1 : ∑ j : Fin 3, q j * (2 - zOf p' q j) * wOf q v j ≤ 1 := by
        have hrew : ∑ j : Fin 3, q j * ((2 - zOf p' q j) * wOf q v j - 1) =
            (∑ j : Fin 3, q j * (2 - zOf p' q j) * wOf q v j) - ∑ j : Fin 3, q j := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew, hq.2] at hmom; linarith only [hmom]
      have hlb1 := split_tangent_lower_bound hp hp' hq hw_pos hX_ge j1
      have hlb2 := split_tangent_lower_bound hp hp' hq hw_pos hX_ge j2
      have hj0_eq : q j0 * (2 - zOf p' q j0) * wOf q v j0 =
          2 * b * X - X * max 0 (q j0 - p' j0) := by
        rw [hw_j0, hq_j0]
        have hmq0 : max 0 (b - p' j0) = b * zOf p' q j0 := by
          dsimp only [zOf]; simp only [hq_j0, hb_pos.ne', ↓reduceIte]
          rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero]
          congr 1; field_simp [hb_pos.ne']
        rw [hmq0]; ring
      rw [hsum3] at hmom1
      have hu_sum : u = max 0 (q j0 - p' j0) + max 0 (q j1 - p' j1) + max 0 (q j2 - p' j2) :=
        hsum3 _
      have hYc : Y * (2 * c + t) = c := by dsimp only [Y]; rw [div_mul_cancel₀ _ h2ct.ne']
      have h12 : 2 * (2 * Y * q j1 - Y ^ 2 * (q j1 + p j1)) +
          2 * (2 * Y * q j2 - Y ^ 2 * (q j2 + p j2)) = 2 * c * Y := by
        have ha : 2 * (2 * Y * q j1 - Y ^ 2 * (q j1 + p j1)) +
            2 * (2 * Y * q j2 - Y ^ 2 * (q j2 + p j2)) =
            4 * Y * (q j1 + q j2) - 2 * Y ^ 2 * ((q j1 + q j2) + (p j1 + p j2)) := by ring
        rw [ha, hq_12, hp_12]
        have hYsq : Y ^ 2 * (c + (c + t)) = Y * c := by
          rw [sq, mul_assoc, show c + (c + t) = 2 * c + t by ring, hYc]
        linarith only [hYsq]
      have huX_eq : u * X = X * max 0 (q j0 - p' j0) + X * max 0 (q j1 - p' j1) +
          X * max 0 (q j2 - p' j2) := by
        rw [hu_sum]; ring
      rw [div_le_iff₀ hX_pos]
      linarith only [hmom1, hlb1, hlb2, hj0_eq, huX_eq, h12, hD_bXY]

/-- Minimal binary-to-ternary (`m: 2 -> 3`) direct-switch accuracy drop upper bound:
for any coarsening `π : Fin 3 → Fin 2`, any distributions `p, p', q` on `Fin 3`, and any
calibrated posterior `v` for `(p, q)` with `p'` weakly improving Helpful acceptance over `p`,
the accuracy drop from the coarse law `(pushforward π p, pushforward π q)` to the fine law
`(p', q)` is at most `phi^{-5} = (5 * Real.sqrt 5 - 11) / 2`. -/
theorem direct_switch_two_to_three_le_phi_neg_five (π : Fin 3 → Fin 2)
    (p p' q v : Fin 3 → ℝ)
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j) :
    bayesAcc (pushforward π p) (pushforward π q) - bayesAcc p' q ≤
      (5 * Real.sqrt 5 - 11) / 2 := by
  by_cases horder : pushforward π p 0 ≤ pushforward π q 0
  · exact two_to_three_ordered_bound π p p' q v hp hp' hq hcal hdev horder
  · let σ : Fin 2 → Fin 2 := ![1, 0]
    let π' : Fin 3 → Fin 2 := fun j => σ (π j)
    have hpf0 : ∀ r : Fin 3 → ℝ, pushforward π' r 0 = pushforward π r 1 := by
      intro r
      simp only [pushforward, π', σ]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize π j = y; fin_cases y <;> decide
    have hpf1 : ∀ r : Fin 3 → ℝ, pushforward π' r 1 = pushforward π r 0 := by
      intro r
      simp only [pushforward, π', σ]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize π j = y; fin_cases y <;> decide
    have hba_eq : bayesAcc (pushforward π' p) (pushforward π' q) =
        bayesAcc (pushforward π p) (pushforward π q) := by
      simp only [bayesAcc, Fin.sum_univ_two, hpf0, hpf1]; ring
    have hpc_sum : pushforward π p 0 + pushforward π p 1 = 1 := by
      simpa [Fin.sum_univ_two] using (isProbDist_pushforward π hp).2
    have hqc_sum : pushforward π q 0 + pushforward π q 1 = 1 := by
      simpa [Fin.sum_univ_two] using (isProbDist_pushforward π hq).2
    have horder' : pushforward π' p 0 ≤ pushforward π' q 0 := by
      rw [hpf0, hpf0]; linarith
    rw [← hba_eq]
    exact two_to_three_ordered_bound π' p p' q v hp hp' hq hcal hdev horder'

/-! ### Theorem 2(2b): Exact Tightness of `(5 * sqrt 5 - 11) / 2` at `m: 2 -> 3` -/

private lemma two_to_three_fine_gain {e : ℝ} (he_pos : 0 < e) (he_le : e ≤ 1 / 100) :
    let s5 : ℝ := Real.sqrt 5
    let t : ℝ := 2 * s5 - 4
    let b : ℝ := (s5 - 1) / 2
    let c : ℝ := (3 - s5) / 2
    let u0 : ℝ := 7 - 3 * s5
    (t - u0 - 3 * e) * ((b - t) / (2 * b - t)) -
      (t - e) * ((c + t - e) / (2 * c + t - e)) + (u0 + 2 * e) * 1 > 0 := by
  dsimp only
  set s5 : ℝ := Real.sqrt 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : 223 / 100 < s5 := by dsimp only [s5]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : s5 < 224 / 100 := by dsimp only [s5]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set t : ℝ := 2 * s5 - 4
  set b : ℝ := (s5 - 1) / 2
  set c : ℝ := (3 - s5) / 2
  set u0 : ℝ := 7 - 3 * s5
  set X : ℝ := b / (2 * b - t)
  set Ye : ℝ := c / (2 * c + t - e)
  set Y0 : ℝ := c / (2 * c + t)
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hden_e : 0 < 2 * c + t - e := by dsimp only [c, t]; linarith
  have hden_0 : 0 < 2 * c + t := by dsimp only [c, t]; linarith
  have h2bt_ne : (2 * b - t : ℝ) ≠ 0 := by dsimp only [b, t]; linarith
  have hX_def : X = (s5 + 1) / 4 := by
    dsimp only [X]
    rw [div_eq_iff h2bt_ne]
    dsimp only [b, t]
    linear_combination (1 / 4 : ℝ) * hs5_sq
  have hY0_def : Y0 = (s5 - 1) / 4 := by
    dsimp only [Y0]
    rw [div_eq_iff hden_0.ne']
    dsimp only [c, t]
    linear_combination -(1 / 4 : ℝ) * hs5_sq
  have hYe_gt : Y0 < Ye := by
    dsimp only [Ye, Y0]; rw [div_lt_div_iff₀ hden_0 hden_e]; nlinarith
  have hYe_le1 : Ye ≤ 1 := by
    dsimp only [Ye]; rw [div_le_one hden_e]; dsimp only [c, t]; linarith
  have h3X_gt : Ye < 3 * X := by linarith [hX_def]
  have hbal : u0 * X - t * (X - Y0) = 0 := by
    rw [hX_def, hY0_def]; dsimp only [u0, t]; nlinarith [hs5_sq]
  have hrew1 : (b - t) / (2 * b - t) = 1 - X := by
    dsimp only [X]
    rw [eq_sub_iff_add_eq, ← add_div, show b - t + b = 2 * b - t by ring, div_self h2bt_ne]
  have hrew2 : (c + t - e) / (2 * c + t - e) = 1 - Ye := by
    dsimp only [Ye]
    rw [eq_sub_iff_add_eq, ← add_div, show c + t - e + c = 2 * c + t - e by ring,
      div_self hden_e.ne']
  rw [hrew1, hrew2]
  have hdiff_id : (t - u0 - 3 * e) * (1 - X) - (t - e) * (1 - Ye) + (u0 + 2 * e) * 1 =
      3 * e * X - e * Ye + t * (Ye - Y0) + (u0 * X - t * (X - Y0)) := by ring
  rw [hdiff_id, hbal, add_zero]
  have ht1 : 0 < e * (3 * X - Ye) := mul_pos he_pos (by linarith)
  have ht2 : 0 < t * (Ye - Y0) := mul_pos ht_pos (by linarith)
  linarith

/-- Exact sharpness of `phi^{-5} = (5 * Real.sqrt 5 - 11) / 2` on `m: 2 -> 3`: for every
`ε > 0`, there exists a `(nC = 2, nI = 1, m: 2 -> 3)` calibrated PVG with unique equilibrium
Helpful strategy `0` coarsely and `1` finely (verifier free at common-null messages), and accuracy
drop strictly exceeding `(5 * Real.sqrt 5 - 11) / 2 - ε`. -/
theorem direct_switch_two_to_three_tight :
    ∀ ε : ℝ, 0 < ε →
      ∃ (π : Fin 3 → Fin 2) (P : Fin 2 → Fin 3 → ℝ) (Q : Fin 1 → Fin 3 → ℝ),
        (∀ c, IsProbDist (P c)) ∧
        (∀ i, IsProbDist (Q i)) ∧
        (∃ v_c, IsCalibratedNash (fun c => pushforward π (P c))
          (fun i => pushforward π (Q i)) (pureDist 0) (pureDist 0) v_c) ∧
        (∀ h s v, IsCalibratedNash (fun c => pushforward π (P c))
          (fun i => pushforward π (Q i)) h s v → h = pureDist 0) ∧
        (∃ v_f, IsCalibratedNash P Q (pureDist 1) (pureDist 0) v_f) ∧
        (∀ h s v, IsCalibratedNash P Q h s v → h = pureDist 1) ∧
        bayesAcc (pushforward π (P 0)) (pushforward π (Q 0)) - bayesAcc (P 1) (Q 0) >
          (5 * Real.sqrt 5 - 11) / 2 - ε := by
  intro ε hε
  let s5 : ℝ := Real.sqrt 5
  have hs5_gt : 223 / 100 < s5 := by dsimp only [s5]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : s5 < 224 / 100 := by dsimp only [s5]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let t : ℝ := 2 * s5 - 4
  let b : ℝ := (s5 - 1) / 2
  let c : ℝ := (3 - s5) / 2
  let u0 : ℝ := 7 - 3 * s5
  let e : ℝ := min (1 / 100) (ε / 2)
  have he_pos : 0 < e := lt_min (by norm_num) (by linarith)
  have he_le1 : e ≤ 1 / 100 := min_le_left _ _
  have he_le2 : e ≤ ε / 2 := min_le_right _ _
  have hbc : b + c = 1 := by dsimp only [b, c]; ring
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith
  have hbt_pos : 0 < b - t := by dsimp only [b, t]; linarith
  have hbu0_pos : 0 < b - u0 - 3 * e := by dsimp only [b, u0]; linarith
  have hgap : 0 < t - u0 - 3 * e := by dsimp only [t, u0]; linarith
  have hte_pos : 0 < t - e := by dsimp only [t]; linarith
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let P : Fin 2 → Fin 3 → ℝ :=
    ![![b - t, c + t - e, e], ![b - u0 - 3 * e, c, u0 + 3 * e]]
  let Q : Fin 1 → Fin 3 → ℝ := ![![b, c, 0]]
  have hPc0 : pushforward π (P 0) = ![b - t, c + t] := by
    rw [show pushforward π (P 0) = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 0) from rfl,
      pushforward_merge_last_fin3]
    ext j; fin_cases j <;> simp [P]
  have hPc1 : pushforward π (P 1) = ![b - u0 - 3 * e, c + u0 + 3 * e] := by
    rw [show pushforward π (P 1) = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 1) from rfl,
      pushforward_merge_last_fin3]
    ext j; fin_cases j
    · simp [P]
    · simp [P]; ring
  have hQc0 : pushforward π (Q 0) = ![b, c] := by
    rw [show pushforward π (Q 0) = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (Q 0) from rfl,
      pushforward_merge_last_fin3]
    ext j; fin_cases j <;> simp [Q]
  have hgain0 :
      (t - u0 - 3 * e) * ((b - t) / (2 * b - t)) -
        (t - e) * ((c + t - e) / (2 * c + t - e)) + (u0 + 2 * e) * 1 > 0 :=
    two_to_three_fine_gain he_pos he_le1
  refine ⟨π, P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx; fin_cases idx
    · refine ⟨fun j => by fin_cases j <;> simp [P] <;> linarith, ?_⟩
      simp [P, Fin.sum_univ_three]; linarith [hbc]
    · refine ⟨fun j => by fin_cases j <;> simp [P] <;> linarith, ?_⟩
      simp [P, Fin.sum_univ_three]; linarith [hbc]
  · intro idx; fin_cases idx
    refine ⟨fun j => by fin_cases j <;> simp [Q] <;> linarith, ?_⟩
    simp [Q, Fin.sum_univ_three]; linarith [hbc]
  · -- Coarse existence at pureDist 0
    refine ⟨![(b - t) / (2 * b - t), (c + t) / (2 * c + t)],
      isProbDist_pureDist 0, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist, hPc0, hQc0]
      refine ⟨fun j => ?_, fun j _ => ?_⟩
      · fin_cases j
        · simp; exact ⟨div_nonneg hbt_pos.le (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
        · simp; exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
      · fin_cases j <;> simp <;> congr 1 <;> ring
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      have hv0_lt : (b - t) / (2 * b - t) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hv1_gt : 1 / 2 < (c + t) / (2 * c + t) := by rw [lt_div_iff₀ (by linarith)]; linarith
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiff :
          ((b - t) * ((b - t) / (2 * b - t)) + (c + t) * ((c + t) / (2 * c + t))) -
          ((h' 0 * (b - t) + h' 1 * (b - u0 - 3 * e)) * ((b - t) / (2 * b - t)) +
            (h' 0 * (c + t) + h' 1 * (c + u0 + 3 * e)) * ((c + t) / (2 * c + t))) =
          h' 1 * (t - u0 - 3 * e) * ((c + t) / (2 * c + t) - (b - t) / (2 * b - t)) := by
        rw [show h' 0 = 1 - h' 1 by linarith]; ring
      have hnn : 0 ≤ h' 1 * (t - u0 - 3 * e) *
          ((c + t) / (2 * c + t) - (b - t) / (2 * b - t)) :=
        mul_nonneg (mul_nonneg h1 hgap.le) (by linarith)
      linarith only [hdiff, hnn]
    · intro s' hs'; rw [isProbDist_fin1 hs']
  · -- Coarse uniqueness
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist, hQc0] at hcal
    have hmp0 : mix (fun idx => pushforward π (P idx)) h 0 =
        (b - t) * h 0 + (b - u0 - 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero]; ring
    have hmp1 : mix (fun idx => pushforward π (P idx)) h 1 =
        (c + t) * h 0 + (c + u0 + 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp0_pos : 0 < mix (fun idx => pushforward π (P idx)) h 0 + b := by
      rw [hmp0]
      have := mul_nonneg hbt_pos.le h0
      have := mul_nonneg hbu0_pos.le h1
      linarith
    have hmp0_lt : mix (fun idx => pushforward π (P idx)) h 0 < b := by
      rw [hmp0]
      have : (b - t) * h 0 + (b - u0 - 3 * e) * h 1 ≤ (b - u0 - 3 * e) * (h 0 + h 1) := by
        have := mul_le_mul_of_nonneg_right hgap.le h0; linarith
      rw [hsum, mul_one] at this; linarith
    have hmp1_gt : c < mix (fun idx => pushforward π (P idx)) h 1 := by
      rw [hmp1]
      have : (c + u0 + 3 * e) * (h 0 + h 1) ≤ (c + t) * h 0 + (c + u0 + 3 * e) * h 1 := by
        have := mul_le_mul_of_nonneg_right hgap.le h0; linarith
      rw [hsum, mul_one] at this; linarith
    have hv0 : v 0 = mix (fun idx => pushforward π (P idx)) h 0 /
        (mix (fun idx => pushforward π (P idx)) h 0 + b) := by
      simpa using hcal.2 0 (by simp [hmp0_pos])
    have hv1 : v 1 = mix (fun idx => pushforward π (P idx)) h 1 /
        (mix (fun idx => pushforward π (P idx)) h 1 + c) := by
      simpa using hcal.2 1 (by simp; linarith)
    have hv0_lt : v 0 < 1 / 2 := by rw [hv0, div_lt_iff₀ hmp0_pos]; linarith
    have hv1_gt : 1 / 2 < v 1 := by rw [hv1, lt_div_iff₀ (by linarith)]; linarith
    have hopt := hN.2.2.2.1 (pureDist 0) (isProbDist_pureDist 0)
    rw [mix_pureDist] at hopt
    simp only [Fin.sum_univ_two, hmp0, hmp1, hPc0, Matrix.cons_val_zero, Matrix.cons_val_one] at hopt
    have hdiff : ((b - t) * v 0 + (c + t) * v 1) -
        (((b - t) * h 0 + (b - u0 - 3 * e) * h 1) * v 0 +
          ((c + t) * h 0 + (c + u0 + 3 * e) * h 1) * v 1) =
        h 1 * ((t - u0 - 3 * e) * (v 1 - v 0)) := by
      rw [show h 0 = 1 - h 1 by linarith]; ring
    have hpos_c : 0 < (t - u0 - 3 * e) * (v 1 - v 0) :=
      mul_pos hgap (by linarith only [hv0_lt, hv1_gt])
    have hh1_zero : h 1 = 0 :=
      eq_zero_of_mul_pos_nonpos' h1 hpos_c (by linarith only [hopt, hdiff])
    ext i; fin_cases i
    · change h 0 = pureDist 0 0; simp [pureDist]; linarith only [hsum, hh1_zero]
    · change h 1 = pureDist 0 1; simp [pureDist]; exact hh1_zero
  · -- Fine existence at pureDist 1
    refine ⟨![(b - u0 - 3 * e) / (2 * b - u0 - 3 * e), 1 / 2, 1],
      isProbDist_pureDist 1, isProbDist_pureDist 0, ?_, ?_, ?_⟩
    · rw [mix_pureDist, mix_pureDist]
      refine ⟨fun j => ?_, fun j _ => ?_⟩
      · fin_cases j
        · simp; exact ⟨div_nonneg hbu0_pos.le (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
        · simp; norm_num
        · simp
      · fin_cases j
        · simp [P, Q]; congr 1; ring
        · simp [P, Q]; rw [show c + c = c * 2 by ring, div_mul_eq_div_div, div_self hc_pos.ne', one_div]
        · simp [P, Q]; rw [div_self (by linarith)]
    · intro h' hh'
      rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      have hv0_ge : (b - t) / (2 * b - t) ≤ (b - u0 - 3 * e) / (2 * b - u0 - 3 * e) := by
        have := ratio_mono_left hb_pos.le (by linarith : 0 < (b - t) + b)
          (by linarith : 0 < (b - u0 - 3 * e) + b) (by linarith)
        have heq1 : (b - t) + b = 2 * b - t := by ring
        have heq2 : (b - u0 - 3 * e) + b = 2 * b - u0 - 3 * e := by ring
        rwa [heq1, heq2] at this
      have hv1_le : (1 / 2 : ℝ) ≤ (c + t - e) / (2 * c + t - e) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hgain1 : (t - u0 - 3 * e) * ((b - u0 - 3 * e) / (2 * b - u0 - 3 * e)) -
          (t - e) * (1 / 2 : ℝ) + (u0 + 2 * e) * 1 > 0 := by
        have ht1 := mul_le_mul_of_nonneg_left hv0_ge hgap.le
        have ht2 := mul_le_mul_of_nonneg_left hv1_le hte_pos.le
        linarith only [hgain0, ht1, ht2]
      have hdiff : (∑ j, P 1 j * ![(b - u0 - 3 * e) / (2 * b - u0 - 3 * e), 1 / 2, 1] j) -
          (∑ j, mix P h' j * ![(b - u0 - 3 * e) / (2 * b - u0 - 3 * e), 1 / 2, 1] j) =
          h' 0 * ((t - u0 - 3 * e) * ((b - u0 - 3 * e) / (2 * b - u0 - 3 * e)) -
            (t - e) * (1 / 2 : ℝ) + (u0 + 2 * e) * 1) := by
        simp only [mix, Fin.sum_univ_three, Fin.sum_univ_two, P,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [show h' 1 = 1 - h' 0 by linarith]
        ring
      have hnn : 0 ≤ h' 0 * ((t - u0 - 3 * e) * ((b - u0 - 3 * e) / (2 * b - u0 - 3 * e)) -
          (t - e) * (1 / 2 : ℝ) + (u0 + 2 * e) * 1) := mul_nonneg h0 hgain1.le
      linarith only [hdiff, hnn]
    · intro s' hs'; rw [isProbDist_fin1 hs']
  · -- Fine uniqueness
    intro h s v hN
    have hs := isProbDist_fin1 hN.2.1
    have h0 := hN.1.1 0; have h1 := hN.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.1.2
    have hcal := hN.2.2.1
    rw [hs, mix_pureDist] at hcal
    have hmp0 : mix P h 0 = (b - t) * h 0 + (b - u0 - 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp1 : mix P h 1 = (c + t - e) * h 0 + c * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hmp2 : mix P h 2 = e * h 0 + (u0 + 3 * e) * h 1 := by
      simp only [mix, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hmp0_ge : b - t ≤ mix P h 0 := by
      rw [hmp0]
      have := mul_le_mul_of_nonneg_right hgap.le h1
      linarith [show (b - t) * (h 0 + h 1) = b - t by rw [hsum, mul_one]]
    have hmp1_le : mix P h 1 ≤ c + t - e := by
      rw [hmp1]
      have := mul_le_mul_of_nonneg_right hte_pos.le h1
      linarith [show (c + t - e) * (h 0 + h 1) = c + t - e by rw [hsum, mul_one]]
    have hmp1_pos : 0 < mix P h 1 + c := by
      rw [hmp1]
      have := mul_nonneg (by linarith : 0 ≤ c + t - e) h0
      have := mul_nonneg hc_pos.le h1
      linarith
    have hmp2_pos : 0 < mix P h 2 := by
      rw [hmp2]
      have : e * (h 0 + h 1) ≤ e * h 0 + (u0 + 3 * e) * h 1 := by
        have := mul_le_mul_of_nonneg_right (by linarith : e ≤ u0 + 3 * e) h1; linarith
      rw [hsum, mul_one] at this; linarith
    have hv0_ge : (b - t) / (2 * b - t) ≤ v 0 := by
      have hv0 := hcal.2 0 (by simp [Q]; linarith)
      simp only [Q, Matrix.cons_val_zero] at hv0
      rw [hv0]
      have hmon := ratio_mono_left hb_pos.le (by linarith : 0 < (b - t) + b)
        (by linarith) hmp0_ge
      rwa [show (b - t) + b = 2 * b - t by ring] at hmon
    have hv1_le : v 1 ≤ (c + t - e) / (2 * c + t - e) := by
      have hv1 := hcal.2 1 (by simp [Q]; linarith)
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one] at hv1
      rw [hv1]
      have hmon := ratio_mono_left hc_pos.le hmp1_pos (by linarith) hmp1_le
      rwa [show (c + t - e) + c = 2 * c + t - e by ring] at hmon
    have hv2_eq : v 2 = 1 := by
      have hv2 := hcal.2 2 (by simp [Q]; linarith)
      simp only [Q, Matrix.cons_val_zero, Matrix.cons_val, add_zero] at hv2
      rw [hv2, div_self hmp2_pos.ne']
    have hgain : (t - u0 - 3 * e) * v 0 - (t - e) * v 1 + (u0 + 2 * e) * v 2 > 0 := by
      rw [hv2_eq]
      have ht1 := mul_le_mul_of_nonneg_left hv0_ge hgap.le
      have ht2 := mul_le_mul_of_nonneg_left hv1_le hte_pos.le
      linarith only [hgain0, ht1, ht2]
    have hopt := hN.2.2.2.1 (pureDist 1) (isProbDist_pureDist 1)
    rw [mix_pureDist] at hopt
    have hdiff : (∑ j, P 1 j * v j) - (∑ j, mix P h j * v j) =
        h 0 * ((t - u0 - 3 * e) * v 0 - (t - e) * v 1 + (u0 + 2 * e) * v 2) := by
      simp only [Fin.sum_univ_three, hmp0, hmp1, hmp2, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show h 1 = 1 - h 0 by linarith]
      ring
    have hh0_zero : h 0 = 0 :=
      eq_zero_of_mul_pos_nonpos' h0 hgain (by rw [← hdiff]; exact sub_nonpos.mpr hopt)
    ext i; fin_cases i
    · change h 0 = pureDist 1 0; simp [pureDist]; exact hh0_zero
    · change h 1 = pureDist 1 1; simp [pureDist]; linarith only [hsum, hh0_zero]
  · -- Accuracy drop > (5 * sqrt 5 - 11) / 2 - ε
    have hba_c : bayesAcc (pushforward π (P 0)) (pushforward π (Q 0)) = (1 + t) / 2 := by
      simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      linarith [hbc]
    have hba_f : bayesAcc (P 1) (Q 0) = (1 + u0 + 3 * e) / 2 := by
      simp only [bayesAcc, P, Q, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [max_eq_right (by linarith), max_self, max_eq_left (by linarith)]
      linarith [hbc]
    rw [hba_c, hba_f]
    have halg : (1 + t) / 2 - (1 + u0 + 3 * e) / 2 = (5 * s5 - 11) / 2 - (3 / 2) * e := by
      dsimp only [t, u0]; ring
    rw [halg]
    dsimp only [s5]
    linarith

end CalibratedPvgRefinementParadox
