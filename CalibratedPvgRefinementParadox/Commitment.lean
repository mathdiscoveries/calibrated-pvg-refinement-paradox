/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CalibratedPvgRefinementParadox.SharpBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Commitment Resolution and Linear PVG Value Identity (`CalibratedPvgRefinementParadox.Commitment`)

Proves:
1. Finite von Neumann minimax saddle existence via Hahn-Banach separation.
2. Unconditional Stackelberg / Best-Nash / Minimax equality for arbitrary finite aligned
   linear PVGs (`linear_pvg_stackelberg_eq_best_nash`), including the existence of
   an attaining mixed Nash equilibrium with a pure Helpful strategy.
3. Unconditional Blackwell monotonicity, under deterministic coarsenings `π : Fin m → Fin k`,
   of Verifier-Leading Stackelberg and Best Mixed Nash accuracy over randomized acceptance
   rules (`stackelberg_blackwell_monotone`).
4. Failure of monotonicity under arbitrary Nash selection even for 0-1 Bayes threshold
   verification (`threshold_arbitrary_nash_nonmonotone`).
-/

@[expose] public section

namespace CalibratedPvgRefinementParadox

open scoped Classical

/-! ### Compactness and Convexity of the Probability Simplex -/

private def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { p | IsProbDist p }

private lemma probSimplex_nonempty {n : ℕ} (hn : 0 < n) : (probSimplex n).Nonempty :=
  ⟨pureDist ⟨0, hn⟩, isProbDist_pureDist _⟩

private lemma probSimplex_convex (n : ℕ) : Convex ℝ (probSimplex n) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

private lemma probSimplex_isCompact (n : ℕ) : IsCompact (probSimplex n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : probSimplex n ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    intro p hp j _
    refine ⟨hp.1 j, ?_⟩
    have hle : p j ≤ ∑ k : Fin n, p k :=
      Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ j)
    linarith [hp.2]
  have hclosed : IsClosed (probSimplex n) := by
    have heq : probSimplex n =
        (⋂ j : Fin n, { p : Fin n → ℝ | (0 : ℝ) ≤ p j }) ∩
        { p : Fin n → ℝ | ∑ j : Fin n, p j = 1 } := by
      ext p; simp [probSimplex, IsProbDist]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-! ### Finite von Neumann Minimax Saddle Existence -/

private lemma finite_minimax_saddle {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (M : Fin m → Fin n → ℝ) :
    ∃ (σ : Fin m → ℝ) (s : Fin n → ℝ) (val : ℝ),
      IsProbDist σ ∧ IsProbDist s ∧
      (∀ σ', IsProbDist σ' → ∑ v, ∑ i, σ' v * M v i * s i ≤ val) ∧
      (∀ s', IsProbDist s' → val ≤ ∑ v, ∑ i, σ v * M v i * s' i) := by
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- Define row-max function F(s) = max_{v} (M s)_v on the compact simplex Δ(n)
  let F : (Fin n → ℝ) → ℝ := fun s =>
    Finset.univ.sup' hne_m (fun v => ∑ i : Fin n, M v i * s i)
  have hF_cont : Continuous F := by
    dsimp only [F]
    refine Continuous.finset_sup'_apply _ fun v _ => ?_
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨s_star, hs_star_mem, hs_star_min⟩ :=
    (probSimplex_isCompact n).exists_isMinOn (probSimplex_nonempty hn) hF_cont.continuousOn
  set val : ℝ := F s_star
  -- Define column-min function G(σ) = min_{i} (σᵀ M)_i on the compact simplex Δ(m)
  let G : (Fin m → ℝ) → ℝ := fun σ =>
    Finset.univ.inf' hne_n (fun i => ∑ v : Fin m, σ v * M v i)
  have hG_cont : Continuous G := by
    dsimp only [G]
    refine Continuous.finset_inf'_apply _ fun i _ => ?_
    exact continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const
  obtain ⟨σ_star, hσ_star_mem, hσ_star_max⟩ :=
    (probSimplex_isCompact m).exists_isMaxOn (probSimplex_nonempty hm) hG_cont.continuousOn
  -- Show val ≤ G σ_star via Hahn-Banach separation for every ε > 0
  have hG_ge_val : val ≤ G σ_star := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (val - G σ_star) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    -- Closed convex lower orthant C = { y | ∀ v, y v ≤ val - ε }
    let C : Set (Fin m → ℝ) := { y | ∀ v, y v ≤ val - ε }
    have hC_conv : Convex ℝ C := by
      intro x hx y hy a b ha hb hab v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hx v) ha
      have h2 := mul_le_mul_of_nonneg_left (hy v) hb
      have h3 : a * (val - ε) + b * (val - ε) = val - ε := by rw [← add_mul, hab, one_mul]
      linarith
    have hC_closed : IsClosed C := by
      have heq : C = ⋂ v : Fin m, { y : Fin m → ℝ | y v ≤ val - ε } := by
        ext y; simp [C]
      rw [heq]
      exact isClosed_iInter fun v => isClosed_le (continuous_apply v) continuous_const
    -- Compact convex image S = { M s | s ∈ Δ(n) }
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun s v => ∑ i : Fin n, M v i * s i
        map_add' := fun s₁ s₂ => by
          ext v; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r s => by
          ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hL_cont : Continuous L := by
      rw [continuous_pi_iff]
      intro v
      change Continuous fun s : Fin n → ℝ => ∑ i : Fin n, M v i * s i
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    let S : Set (Fin m → ℝ) := L '' probSimplex n
    have hS_conv : Convex ℝ S := (probSimplex_convex n).linear_image L
    have hS_comp : IsCompact S := (probSimplex_isCompact n).image hL_cont
    have hdisj : Disjoint C S := by
      rw [Set.disjoint_left]
      rintro y hyC ⟨s, hs, rfl⟩
      have hFs_le : F s ≤ val - ε := by
        dsimp only [F]
        exact Finset.sup'_le _ _ fun v _ => hyC v
      have hval_le : val ≤ F s := hs_star_min hs
      linarith
    obtain ⟨f, u, w, hfC, huw, hfS⟩ :=
      geometric_hahn_banach_closed_compact hC_conv hC_closed hS_conv hS_comp hdisj
    -- Expand f on the standard basis e_v = Pi.single v 1
    let a : Fin m → ℝ := fun v => f (Pi.single v 1)
    have hf_expand : ∀ x : Fin m → ℝ, f x = ∑ v : Fin m, a v * x v := by
      intro x
      have hx : x = ∑ v : Fin m, x v • Pi.single v (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [a]; ring
    -- Every weight a v ≥ 0
    have ha_nn : ∀ v : Fin m, 0 ≤ a v := by
      intro v
      by_contra hneg
      push Not at hneg
      let y0 : Fin m → ℝ := fun _ => val - ε
      let t : ℝ := max 0 ((u - f y0) / (-a v) + 1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have hy_mem : y0 - t • Pi.single v (1 : ℝ) ∈ C := by
        intro j
        simp only [y0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith
      have hfy := hfC _ hy_mem
      rw [map_sub, map_smul, smul_eq_mul] at hfy
      have ht_ge : (u - f y0) / (-a v) + 1 ≤ t := le_max_right _ _
      have hna : 0 < -a v := by linarith
      have hmul : u - f y0 + (-a v) ≤ t * (-a v) := by
        have := (div_le_iff₀ hna).mp (by linarith : (u - f y0) / (-a v) ≤ t - 1)
        linarith
      dsimp only [a] at hmul
      linarith
    -- Sum of weights ∑ a v > 0
    have ha_sum_pos : 0 < ∑ v : Fin m, a v := by
      by_contra hle
      push Not at hle
      have hsum0 : ∑ v : Fin m, a v = 0 := le_antisymm hle (Finset.sum_nonneg fun v _ => ha_nn v)
      have ha0 : ∀ v : Fin m, a v = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => ha_nn v).mp hsum0 v (Finset.mem_univ v)
      have hf0 : ∀ x, f x = 0 := fun x => by
        rw [hf_expand]; exact Finset.sum_eq_zero fun v _ => by rw [ha0 v, zero_mul]
      have h1 : f (fun _ => val - ε) < u := hfC _ (fun _ => le_rfl)
      have h2 : w < f (L (pureDist ⟨0, hn⟩)) := hfS _ ⟨pureDist ⟨0, hn⟩, isProbDist_pureDist _, rfl⟩
      rw [hf0] at h1 h2
      linarith
    -- Normalize a to a probability distribution σ_ε ∈ Δ(m)
    let σ_ε : Fin m → ℝ := fun v => a v / ∑ k : Fin m, a k
    have hσ_ε : IsProbDist σ_ε := by
      refine ⟨fun v => div_nonneg (ha_nn v) ha_sum_pos.le, ?_⟩
      dsimp only [σ_ε]
      rw [← Finset.sum_div, div_self ha_sum_pos.ne']
    have hG_σε : val - ε < G σ_ε := by
      dsimp only [G]
      rw [Finset.lt_inf'_iff]
      intro i _
      have h1 : f (fun _ => val - ε) < u := hfC _ (fun _ => le_rfl)
      have h2 : w < f (L (pureDist i)) := hfS _ ⟨pureDist i, isProbDist_pureDist i, rfl⟩
      have hf1 : f (fun _ => val - ε) = (∑ v : Fin m, a v) * (val - ε) := by
        rw [hf_expand, Finset.sum_mul]
      have hf2 : f (L (pureDist i)) = ∑ v : Fin m, a v * M v i := by
        rw [hf_expand]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hLi : L (pureDist i) v = M v i := by
          simp [L, pureDist]
        rw [hLi]
      have hlt_sum : (∑ v : Fin m, a v) * (val - ε) < ∑ v : Fin m, a v * M v i := by linarith
      have hdiv : val - ε < (∑ v : Fin m, a v * M v i) / ∑ k : Fin m, a k :=
        (lt_div_iff₀ ha_sum_pos).mpr (by linarith)
      have hrew : (∑ v : Fin m, a v * M v i) / ∑ k : Fin m, a k = ∑ v : Fin m, σ_ε v * M v i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [σ_ε]; ring
      linarith
    have hmax : G σ_ε ≤ G σ_star := hσ_star_max hσ_ε
    dsimp only [ε] at hG_σε
    linarith
  -- Verify saddle conditions for (σ_star, s_star, val)
  refine ⟨σ_star, s_star, val, hσ_star_mem, hs_star_mem, ?_, ?_⟩
  · intro σ' hσ'
    have hrow : ∀ v : Fin m, ∑ i : Fin n, M v i * s_star i ≤ val := fun v =>
      Finset.le_sup' (f := fun v => ∑ i : Fin n, M v i * s_star i) (Finset.mem_univ v)
    calc
      ∑ v : Fin m, ∑ i : Fin n, σ' v * M v i * s_star i
        = ∑ v : Fin m, σ' v * ∑ i : Fin n, M v i * s_star i := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ v : Fin m, σ' v * val :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hrow v) (hσ'.1 v)
      _ = val := by rw [← Finset.sum_mul, hσ'.2, one_mul]
  · intro s' hs'
    have hcol : ∀ i : Fin n, val ≤ ∑ v : Fin m, σ_star v * M v i := fun i =>
      le_trans hG_ge_val (Finset.inf'_le (f := fun i => ∑ v : Fin m, σ_star v * M v i) (Finset.mem_univ i))
    calc
      val = ∑ i : Fin n, val * s' i := by rw [← Finset.mul_sum, hs'.2, mul_one]
      _ ≤ ∑ i : Fin n, (∑ v : Fin m, σ_star v * M v i) * s' i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcol i) (hs'.1 i)
      _ = ∑ v : Fin m, ∑ i : Fin n, σ_star v * M v i * s' i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]

/-! ### Theorem 17: Finite Aligned Linear PVG Stackelberg = Best Nash = Minimax -/

private lemma linHelpfulPayoff_pure {nV nC : ℕ}
    (A : Fin nV → Fin nC → ℝ) (σ : Fin nV → ℝ) (c : Fin nC) :
    linHelpfulPayoff A σ (pureDist c) = ∑ v : Fin nV, σ v * A v c := by
  simp only [linHelpfulPayoff, pureDist]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private lemma linSneakyPayoff_pure {nV nI : ℕ}
    (B : Fin nV → Fin nI → ℝ) (σ : Fin nV → ℝ) (i : Fin nI) :
    linSneakyPayoff B σ (pureDist i) = ∑ v : Fin nV, σ v * B v i := by
  simp only [linSneakyPayoff, pureDist]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private lemma exists_helpfulBR {nV nC : ℕ} (hnC : 0 < nC)
    (A : Fin nV → Fin nC → ℝ) (σ : Fin nV → ℝ) :
    ∃ c : Fin nC, IsHelpfulBR A σ (pureDist c) := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin nC => ∑ v : Fin nV, σ v * A v c) ⟨⟨0, hnC⟩, Finset.mem_univ _⟩
  refine ⟨c, isProbDist_pureDist c, fun h' hh' => ?_⟩
  rw [linHelpfulPayoff_pure]
  calc
    linHelpfulPayoff A σ h'
      = ∑ c' : Fin nC, (∑ v : Fin nV, σ v * A v c') * h' c' := by
        simp only [linHelpfulPayoff]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => by rw [Finset.sum_mul]
    _ ≤ ∑ c' : Fin nC, (∑ v : Fin nV, σ v * A v c) * h' c' :=
        Finset.sum_le_sum fun c' _ =>
          mul_le_mul_of_nonneg_right (hc c' (Finset.mem_univ c')) (hh'.1 c')
    _ = ∑ v : Fin nV, σ v * A v c := by rw [← Finset.mul_sum, hh'.2, mul_one]

private lemma exists_sneakyBR {nV nI : ℕ} (hnI : 0 < nI)
    (B : Fin nV → Fin nI → ℝ) (σ : Fin nV → ℝ) :
    ∃ i : Fin nI, IsSneakyBR B σ (pureDist i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin nI => ∑ v : Fin nV, σ v * B v i) ⟨⟨0, hnI⟩, Finset.mem_univ _⟩
  refine ⟨i, isProbDist_pureDist i, fun s' hs' => ?_⟩
  rw [linSneakyPayoff_pure]
  calc
    linSneakyPayoff B σ s'
      = ∑ i' : Fin nI, (∑ v : Fin nV, σ v * B v i') * s' i' := by
        simp only [linSneakyPayoff]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_mul]
    _ ≤ ∑ i' : Fin nI, (∑ v : Fin nV, σ v * B v i) * s' i' :=
        Finset.sum_le_sum fun i' _ =>
          mul_le_mul_of_nonneg_right (hi i' (Finset.mem_univ i')) (hs'.1 i')
    _ = ∑ v : Fin nV, σ v * B v i := by rw [← Finset.mul_sum, hs'.2, mul_one]

private lemma linVerifierPayoff_eq_matrix {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ)
    (c : Fin nC) {σ : Fin nV → ℝ} {s : Fin nI → ℝ}
    (hσ : IsProbDist σ) (hs : IsProbDist s) :
    linVerifierPayoff A B α σ (pureDist c) s =
      ∑ v : Fin nV, ∑ i : Fin nI,
        σ v * (α * A v c + (1 - α) * (1 - B v i)) * s i := by
  simp only [linVerifierPayoff, linHelpfulPayoff_pure, linSneakyPayoff]
  have h1 : ∑ v : Fin nV, ∑ i : Fin nI, σ v * (α * A v c) * s i =
      α * ∑ v : Fin nV, σ v * A v c := by
    calc
      ∑ v : Fin nV, ∑ i : Fin nI, σ v * (α * A v c) * s i
        = ∑ v : Fin nV, (σ v * (α * A v c)) * ∑ i : Fin nI, s i := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      _ = ∑ v : Fin nV, α * (σ v * A v c) := by
          rw [hs.2]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = α * ∑ v : Fin nV, σ v * A v c := by rw [← Finset.mul_sum]
  have h2 : ∑ v : Fin nV, ∑ i : Fin nI, σ v * ((1 - α) * (1 - B v i)) * s i =
      (1 - α) * (1 - ∑ v : Fin nV, ∑ i : Fin nI, σ v * B v i * s i) := by
    have hones : ∑ v : Fin nV, ∑ i : Fin nI, σ v * s i = 1 := by
      calc
        ∑ v : Fin nV, ∑ i : Fin nI, σ v * s i
          = ∑ v : Fin nV, σ v * ∑ i : Fin nI, s i := by
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
        _ = 1 := by simp [hs.2, hσ.2]
    calc
      ∑ v : Fin nV, ∑ i : Fin nI, σ v * ((1 - α) * (1 - B v i)) * s i
        = (1 - α) * ∑ v : Fin nV, ∑ i : Fin nI, (σ v * s i - σ v * B v i * s i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (1 - α) * (1 - ∑ v : Fin nV, ∑ i : Fin nI, σ v * B v i * s i) := by
          simp_rw [Finset.sum_sub_distrib, hones]
  have hsplit : ∑ v : Fin nV, ∑ i : Fin nI,
      σ v * (α * A v c + (1 - α) * (1 - B v i)) * s i =
      (∑ v : Fin nV, ∑ i : Fin nI, σ v * (α * A v c) * s i) +
      (∑ v : Fin nV, ∑ i : Fin nI, σ v * ((1 - α) * (1 - B v i)) * s i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, h1, h2]

/-- Finite Aligned Linear PVG Value Identity: for any nonempty finite action sets
`Fin nV`, `Fin nC`, `Fin nI`, arbitrary payoff matrices `A, B`, and any prior `α ∈ [0, 1]`,
optimistic and pessimistic Verifier-Leading Stackelberg values coincide, equal the Best Mixed
Nash Equilibrium value, equal the explicit `max_c inf_s max_v` minimax value, and there exists
a Mixed Nash Equilibrium `(σ, pureDist c, s)` with pure Helpful strategy that attains them. -/
theorem linear_pvg_stackelberg_eq_best_nash {nV nC nI : ℕ}
    (hnV : 0 < nV) (hnC : 0 < nC) (hnI : 0 < nI)
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    stackelbergOptVal A B α = stackelbergPessVal A B α ∧
    stackelbergOptVal A B α = bestNashVal A B α ∧
    stackelbergOptVal A B α = minimaxPvgVal A B α ∧
    ∃ (σ : Fin nV → ℝ) (c : Fin nC) (s : Fin nI → ℝ),
      IsLinearPvgNash A B α σ (pureDist c) s ∧
      linVerifierPayoff A B α σ (pureDist c) s = stackelbergOptVal A B α := by
  -- Step 1: For every σ, all follower BR pairs give the exact same verifier payoff g(σ)
  let g : (Fin nV → ℝ) → ℝ := fun σ =>
    α * (Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ v * A v c)) +
    (1 - α) * (1 - Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩ (fun i => ∑ v, σ v * B v i))
  have hBR_val : ∀ σ h s, IsHelpfulBR A σ h → IsSneakyBR B σ s →
      linVerifierPayoff A B α σ h s = g σ := by
    intro σ h s hh hs
    have hH : linHelpfulPayoff A σ h =
        Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ v * A v c) := by
      apply le_antisymm
      · calc
          linHelpfulPayoff A σ h
            = ∑ c : Fin nC, (∑ v : Fin nV, σ v * A v c) * h c := by
              simp only [linHelpfulPayoff]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
          _ ≤ ∑ c : Fin nC,
              (Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ v * A v c)) * h c :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (f := fun c => ∑ v, σ v * A v c) (Finset.mem_univ c)) (hh.1.1 c)
          _ = _ := by rw [← Finset.mul_sum, hh.1.2, mul_one]
      · refine Finset.sup'_le _ _ fun c _ => ?_
        rw [← linHelpfulPayoff_pure]
        exact hh.2 (pureDist c) (isProbDist_pureDist c)
    have hS : linSneakyPayoff B σ s =
        Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩ (fun i => ∑ v, σ v * B v i) := by
      apply le_antisymm
      · calc
          linSneakyPayoff B σ s
            = ∑ i : Fin nI, (∑ v : Fin nV, σ v * B v i) * s i := by
              simp only [linSneakyPayoff]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
          _ ≤ ∑ i : Fin nI,
              (Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩ (fun i => ∑ v, σ v * B v i)) * s i :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (f := fun i => ∑ v, σ v * B v i) (Finset.mem_univ i)) (hs.1.1 i)
          _ = _ := by rw [← Finset.mul_sum, hs.1.2, mul_one]
      · refine Finset.sup'_le _ _ fun i _ => ?_
        rw [← linSneakyPayoff_pure]
        exact hs.2 (pureDist i) (isProbDist_pureDist i)
    simp only [linVerifierPayoff, g, hH, hS]
  have hBR_set_eq : ∀ σ,
      { r : ℝ | ∃ h s, IsHelpfulBR A σ h ∧ IsSneakyBR B σ s ∧
        r = linVerifierPayoff A B α σ h s } = { g σ } := by
    intro σ
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, s, hh, hs, rfl⟩; exact hBR_val σ h s hh hs
    · rintro rfl
      obtain ⟨c, hc⟩ := exists_helpfulBR hnC A σ
      obtain ⟨i, hi⟩ := exists_sneakyBR hnI B σ
      exact ⟨pureDist c, pureDist i, hc, hi, (hBR_val σ _ _ hc hi).symm⟩
  have hOptPess_pt : ∀ σ, stackelbergOptPayoff A B α σ = g σ ∧ stackelbergPessPayoff A B α σ = g σ := by
    intro σ
    simp only [stackelbergOptPayoff, stackelbergPessPayoff, hBR_set_eq σ, csSup_singleton,
      csInf_singleton, and_self]
  -- Step 2: Apply finite von Neumann minimax to M_c(v, i) = α A_{v,c} + (1 - α)(1 - B_{v,i}) for each c
  let M : Fin nC → Fin nV → Fin nI → ℝ :=
    fun c v i => α * A v c + (1 - α) * (1 - B v i)
  have hsaddle : ∀ c : Fin nC, ∃ (σ : Fin nV → ℝ) (s : Fin nI → ℝ) (val : ℝ),
      IsProbDist σ ∧ IsProbDist s ∧
      (∀ σ', IsProbDist σ' → ∑ v, ∑ i, σ' v * M c v i * s i ≤ val) ∧
      (∀ s', IsProbDist s' → val ≤ ∑ v, ∑ i, σ v * M c v i * s' i) :=
    fun c => finite_minimax_saddle hnV hnI (M c)
  choose σ_c s_c V_c hσc_dist hsc_dist hσc_ub hsc_lb using hsaddle
  -- Characterize each inner minimax value in `minimaxPvgVal` as `V_c c`
  have hinner_eq : ∀ c : Fin nC,
      sInf { t : ℝ | ∃ s, IsProbDist s ∧
        t = sSup { u : ℝ | ∃ v : Fin nV,
          u = α * A v c + (1 - α) * (1 - ∑ i, B v i * s i) } } = V_c c := by
    intro c
    have hsup_eq : ∀ s, IsProbDist s →
        sSup { u : ℝ | ∃ v : Fin nV, u = α * A v c + (1 - α) * (1 - ∑ i, B v i * s i) } =
        Finset.univ.sup' ⟨⟨0, hnV⟩, Finset.mem_univ _⟩
          (fun v => ∑ i : Fin nI, M c v i * s i) := by
      intro s hs
      have hrow_eq : ∀ v : Fin nV,
          α * A v c + (1 - α) * (1 - ∑ i, B v i * s i) = ∑ i : Fin nI, M c v i * s i := by
        intro v
        dsimp only [M]
        have hsum_s : ∑ i : Fin nI, s i = 1 := hs.2
        have h1 : ∑ i : Fin nI, (α * A v c + (1 - α) * (1 - B v i)) * s i =
            (α * A v c + (1 - α)) * (∑ i : Fin nI, s i) - (1 - α) * (∑ i : Fin nI, B v i * s i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hsum_s, mul_one]; ring
      let S_v : Set ℝ := { u : ℝ | ∃ v : Fin nV, u = α * A v c + (1 - α) * (1 - ∑ i, B v i * s i) }
      have hne : S_v.Nonempty := ⟨_, ⟨⟨0, hnV⟩, rfl⟩⟩
      have hbdd : BddAbove S_v := by
        refine ⟨Finset.univ.sup' ⟨⟨0, hnV⟩, Finset.mem_univ _⟩ (fun v => ∑ i, M c v i * s i), ?_⟩
        rintro u ⟨v, rfl⟩
        rw [hrow_eq v]
        exact Finset.le_sup' (f := fun v => ∑ i, M c v i * s i) (Finset.mem_univ v)
      apply le_antisymm
      · exact csSup_le hne fun u hu => by
          rcases hu with ⟨v, rfl⟩; rw [hrow_eq v]
          exact Finset.le_sup' (f := fun v => ∑ i, M c v i * s i) (Finset.mem_univ v)
      · exact Finset.sup'_le _ _ fun v _ => by
          rw [← hrow_eq v]
          exact le_csSup hbdd ⟨v, rfl⟩
    let T : Set ℝ := { t : ℝ | ∃ s, IsProbDist s ∧
      t = sSup { u : ℝ | ∃ v : Fin nV, u = α * A v c + (1 - α) * (1 - ∑ i, B v i * s i) } }
    have hT_ne : T.Nonempty := ⟨_, ⟨s_c c, hsc_dist c, rfl⟩⟩
    have hT_lb : ∀ t ∈ T, V_c c ≤ t := by
      rintro t ⟨s, hs, rfl⟩
      rw [hsup_eq s hs]
      have h1 := hsc_lb c s hs
      have h2 : ∑ v : Fin nV, ∑ i : Fin nI, σ_c c v * M c v i * s i ≤
          Finset.univ.sup' ⟨⟨0, hnV⟩, Finset.mem_univ _⟩ (fun v => ∑ i, M c v i * s i) := by
        calc
          ∑ v : Fin nV, ∑ i : Fin nI, σ_c c v * M c v i * s i
            = ∑ v : Fin nV, σ_c c v * ∑ i : Fin nI, M c v i * s i := by
              refine Finset.sum_congr rfl fun v _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ v : Fin nV, σ_c c v *
              Finset.univ.sup' ⟨⟨0, hnV⟩, Finset.mem_univ _⟩ (fun v => ∑ i, M c v i * s i) :=
              Finset.sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (f := fun v => ∑ i, M c v i * s i) (Finset.mem_univ v))
                  ((hσc_dist c).1 v)
          _ = _ := by rw [← Finset.sum_mul, (hσc_dist c).2, one_mul]
      linarith
    have hT_mem_ub : sSup { u : ℝ | ∃ v : Fin nV,
        u = α * A v c + (1 - α) * (1 - ∑ i, B v i * s_c c i) } ≤ V_c c := by
      rw [hsup_eq (s_c c) (hsc_dist c)]
      refine Finset.sup'_le _ _ fun v _ => ?_
      have hv := hσc_ub c (pureDist v) (isProbDist_pureDist v)
      have hrew : ∑ v' : Fin nV, ∑ i : Fin nI, pureDist v v' * M c v' i * s_c c i =
          ∑ i : Fin nI, M c v i * s_c c i := by
        simp [pureDist]
      linarith
    apply le_antisymm
    · exact le_trans (csInf_le ⟨V_c c, hT_lb⟩ ⟨s_c c, hsc_dist c, rfl⟩) hT_mem_ub
    · exact le_csInf hT_ne hT_lb
  -- Pick maximizing c_star ∈ Fin nC
  obtain ⟨c_star, _, hc_star_max⟩ := Finset.exists_max_image Finset.univ V_c
    ⟨⟨0, hnC⟩, Finset.mem_univ _⟩
  set V_star : ℝ := V_c c_star
  set σ_star : Fin nV → ℝ := σ_c c_star
  set s_star : Fin nI → ℝ := s_c c_star
  -- Prove minimaxPvgVal = V_star
  have hminimax_eq : minimaxPvgVal A B α = V_star := by
    simp only [minimaxPvgVal, hinner_eq]
    have hne : { r : ℝ | ∃ c : Fin nC, r = V_c c }.Nonempty := ⟨V_star, ⟨c_star, rfl⟩⟩
    have hbdd : BddAbove { r : ℝ | ∃ c : Fin nC, r = V_c c } :=
      ⟨V_star, by rintro r ⟨c, rfl⟩; exact hc_star_max c (Finset.mem_univ c)⟩
    apply le_antisymm
    · exact csSup_le hne (by rintro r ⟨c, rfl⟩; exact hc_star_max c (Finset.mem_univ c))
    · exact le_csSup hbdd ⟨c_star, rfl⟩
  -- Prove g σ ≤ V_star for every σ ∈ Δ(V), and g σ_star = V_star
  have hg_le : ∀ σ, IsProbDist σ → g σ ≤ V_star := by
    intro σ hσ
    obtain ⟨c0, _, hc0⟩ := Finset.exists_max_image Finset.univ
      (fun c : Fin nC => ∑ v : Fin nV, σ v * A v c) ⟨⟨0, hnC⟩, Finset.mem_univ _⟩
    have hsupA : Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ v * A v c) =
        ∑ v, σ v * A v c0 :=
      le_antisymm (Finset.sup'_le _ _ fun c _ => hc0 c (Finset.mem_univ c))
        (Finset.le_sup' (f := fun c => ∑ v, σ v * A v c) (Finset.mem_univ c0))
    have hB_le : linSneakyPayoff B σ (s_c c0) ≤
        Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩ (fun i => ∑ v, σ v * B v i) := by
      calc
        linSneakyPayoff B σ (s_c c0)
          = ∑ i : Fin nI, (∑ v : Fin nV, σ v * B v i) * s_c c0 i := by
            simp only [linSneakyPayoff]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
        _ ≤ ∑ i : Fin nI,
            (Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩ (fun i => ∑ v, σ v * B v i)) * s_c c0 i :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (Finset.le_sup' (f := fun i => ∑ v, σ v * B v i) (Finset.mem_univ i))
                ((hsc_dist c0).1 i)
        _ = _ := by rw [← Finset.mul_sum, (hsc_dist c0).2, mul_one]
    have hpay_ge : g σ ≤ linVerifierPayoff A B α σ (pureDist c0) (s_c c0) := by
      dsimp only [g, linVerifierPayoff]
      rw [hsupA, linHelpfulPayoff_pure]
      have h1α : 0 ≤ 1 - α := by linarith
      nlinarith
    have hmat := linVerifierPayoff_eq_matrix A B α c0 hσ (hsc_dist c0)
    have hub := hσc_ub c0 σ hσ
    have hVc := hc_star_max c0 (Finset.mem_univ c0)
    linarith
  have hg_star_ge : V_star ≤ g σ_star := by
    obtain ⟨i0, hi0⟩ := exists_sneakyBR hnI B σ_star
    have hsupB : Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩ (fun i => ∑ v, σ_star v * B v i) =
        ∑ v, σ_star v * B v i0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        have := hi0.2 (pureDist i) (isProbDist_pureDist i)
        rwa [linSneakyPayoff_pure, linSneakyPayoff_pure] at this
      · exact Finset.le_sup' (f := fun i => ∑ v, σ_star v * B v i) (Finset.mem_univ i0)
    have hsupA_ge : ∑ v, σ_star v * A v c_star ≤
        Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ_star v * A v c) :=
      Finset.le_sup' (f := fun c => ∑ v, σ_star v * A v c) (Finset.mem_univ c_star)
    have hpay_le : linVerifierPayoff A B α σ_star (pureDist c_star) (pureDist i0) ≤ g σ_star := by
      dsimp only [g, linVerifierPayoff]
      rw [hsupB, linHelpfulPayoff_pure, linSneakyPayoff_pure]
      nlinarith
    have hmat := linVerifierPayoff_eq_matrix A B α c_star (hσc_dist c_star) (isProbDist_pureDist i0)
    have hlb := hsc_lb c_star (pureDist i0) (isProbDist_pureDist i0)
    linarith
  have hg_star_eq : g σ_star = V_star := le_antisymm (hg_le σ_star (hσc_dist c_star)) hg_star_ge
  -- Prove stackelbergOptVal = stackelbergPessVal = V_star
  have hopt_eq : stackelbergOptVal A B α = V_star := by
    simp only [stackelbergOptVal]
    have hset : { r : ℝ | ∃ σ, IsProbDist σ ∧ r = stackelbergOptPayoff A B α σ } =
        { r : ℝ | ∃ σ, IsProbDist σ ∧ r = g σ } := by
      ext r; simp only [Set.mem_ofPred_eq]
      exact exists_congr fun σ => and_congr_right fun _ => by rw [(hOptPess_pt σ).1]
    rw [hset]
    have hne : { r : ℝ | ∃ σ, IsProbDist σ ∧ r = g σ }.Nonempty :=
      ⟨V_star, σ_star, hσc_dist c_star, hg_star_eq.symm⟩
    have hbdd : BddAbove { r : ℝ | ∃ σ, IsProbDist σ ∧ r = g σ } :=
      ⟨V_star, by rintro r ⟨σ, hσ, rfl⟩; exact hg_le σ hσ⟩
    exact le_antisymm (csSup_le hne (by rintro r ⟨σ, hσ, rfl⟩; exact hg_le σ hσ))
      (le_csSup hbdd ⟨σ_star, hσc_dist c_star, hg_star_eq.symm⟩)
  have hpess_eq : stackelbergPessVal A B α = V_star := by
    simp only [stackelbergPessVal]
    have hset : { r : ℝ | ∃ σ, IsProbDist σ ∧ r = stackelbergPessPayoff A B α σ } =
        { r : ℝ | ∃ σ, IsProbDist σ ∧ r = g σ } := by
      ext r; simp only [Set.mem_ofPred_eq]
      exact exists_congr fun σ => and_congr_right fun _ => by rw [(hOptPess_pt σ).2]
    rw [hset]
    have hne : { r : ℝ | ∃ σ, IsProbDist σ ∧ r = g σ }.Nonempty :=
      ⟨V_star, σ_star, hσc_dist c_star, hg_star_eq.symm⟩
    have hbdd : BddAbove { r : ℝ | ∃ σ, IsProbDist σ ∧ r = g σ } :=
      ⟨V_star, by rintro r ⟨σ, hσ, rfl⟩; exact hg_le σ hσ⟩
    exact le_antisymm (csSup_le hne (by rintro r ⟨σ, hσ, rfl⟩; exact hg_le σ hσ))
      (le_csSup hbdd ⟨σ_star, hσc_dist c_star, hg_star_eq.symm⟩)
  -- Step 3: Show that an attaining Mixed Nash Equilibrium `(σ_star, pureDist c_fin, s_fin)` exists
  have hNash_exists : ∃ (c_fin : Fin nC) (s_fin : Fin nI → ℝ),
      IsLinearPvgNash A B α σ_star (pureDist c_fin) s_fin ∧
      linVerifierPayoff A B α σ_star (pureDist c_fin) s_fin = V_star := by
    -- Saddle value equality at (σ_star, s_star)
    have hval_exact : linVerifierPayoff A B α σ_star (pureDist c_star) s_star = V_star := by
      rw [linVerifierPayoff_eq_matrix A B α c_star (hσc_dist c_star) (hsc_dist c_star)]
      exact le_antisymm (hσc_ub c_star σ_star (hσc_dist c_star)) (hsc_lb c_star s_star (hsc_dist c_star))
    -- Handle α = 0, α = 1, and 0 < α < 1 cleanly
    by_cases hαz : α = 0
    · obtain ⟨c_br, hc_br⟩ := exists_helpfulBR hnC A σ_star
      have hs_br : IsSneakyBR B σ_star s_star := by
        refine ⟨hsc_dist c_star, fun s' hs' => ?_⟩
        have hlb := hsc_lb c_star s' hs'
        rw [← linVerifierPayoff_eq_matrix A B α c_star (hσc_dist c_star) hs'] at hlb
        have hpay := hval_exact
        simp only [linVerifierPayoff, hαz, zero_mul, zero_add, sub_zero, one_mul] at hlb hpay
        linarith
      have hV_br : ∀ σ', IsProbDist σ' →
          linVerifierPayoff A B α σ' (pureDist c_br) s_star ≤
          linVerifierPayoff A B α σ_star (pureDist c_br) s_star := by
        intro σ' hσ'
        have hub := hσc_ub c_star σ' hσ'
        rw [← linVerifierPayoff_eq_matrix A B α c_star hσ' (hsc_dist c_star)] at hub
        simp only [linVerifierPayoff, hαz, zero_mul, zero_add, sub_zero, one_mul] at hub hval_exact ⊢
        linarith
      refine ⟨c_br, s_star, ⟨hσc_dist c_star, hc_br, hs_br, hV_br⟩, ?_⟩
      simp only [linVerifierPayoff, hαz, zero_mul, zero_add, sub_zero, one_mul] at hval_exact ⊢
      exact hval_exact
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      -- Since α > 0, pureDist c_star is automatically a Helpful BR to σ_star!
      have hc_br : IsHelpfulBR A σ_star (pureDist c_star) := by
        refine ⟨isProbDist_pureDist c_star, fun h' hh' => ?_⟩
        obtain ⟨i0, hi0⟩ := exists_sneakyBR hnI B σ_star
        have hsupB : Finset.univ.sup' ⟨⟨0, hnI⟩, Finset.mem_univ _⟩
            (fun i => ∑ v, σ_star v * B v i) = ∑ v, σ_star v * B v i0 := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun i _ => ?_
            have := hi0.2 (pureDist i) (isProbDist_pureDist i)
            rwa [linSneakyPayoff_pure, linSneakyPayoff_pure] at this
          · exact Finset.le_sup' (f := fun i => ∑ v, σ_star v * B v i) (Finset.mem_univ i0)
        have hlb := hsc_lb c_star (pureDist i0) (isProbDist_pureDist i0)
        rw [← linVerifierPayoff_eq_matrix A B α c_star (hσc_dist c_star) (isProbDist_pureDist i0)] at hlb
        have hsupA_ge_h' : linHelpfulPayoff A σ_star h' ≤
            Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ_star v * A v c) := by
          calc
            linHelpfulPayoff A σ_star h'
              = ∑ c : Fin nC, (∑ v : Fin nV, σ_star v * A v c) * h' c := by
                simp only [linHelpfulPayoff]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
            _ ≤ ∑ c : Fin nC,
                (Finset.univ.sup' ⟨⟨0, hnC⟩, Finset.mem_univ _⟩ (fun c => ∑ v, σ_star v * A v c)) * h' c :=
                Finset.sum_le_sum fun c _ =>
                  mul_le_mul_of_nonneg_right
                    (Finset.le_sup' (f := fun c => ∑ v, σ_star v * A v c) (Finset.mem_univ c))
                    (hh'.1 c)
            _ = _ := by rw [← Finset.mul_sum, hh'.2, mul_one]
        simp only [linVerifierPayoff, linSneakyPayoff_pure] at hlb
        dsimp only [g] at hg_star_eq
        rw [hsupB] at hg_star_eq
        nlinarith
      by_cases hαo : α = 1
      · obtain ⟨i_br, hi_br⟩ := exists_sneakyBR hnI B σ_star
        have hV_br : ∀ σ', IsProbDist σ' →
            linVerifierPayoff A B α σ' (pureDist c_star) (pureDist i_br) ≤
            linVerifierPayoff A B α σ_star (pureDist c_star) (pureDist i_br) := by
          intro σ' hσ'
          have hub := hσc_ub c_star σ' hσ'
          rw [← linVerifierPayoff_eq_matrix A B α c_star hσ' (hsc_dist c_star)] at hub
          simp only [linVerifierPayoff, hαo, sub_self, zero_mul, add_zero, one_mul] at hub hval_exact ⊢
          linarith
        refine ⟨c_star, pureDist i_br, ⟨hσc_dist c_star, hc_br, hi_br, hV_br⟩, ?_⟩
        simp only [linVerifierPayoff, hαo, sub_self, zero_mul, add_zero, one_mul] at hval_exact ⊢
        exact hval_exact
      · have h1α_pos : 0 < 1 - α := by
          have : α < 1 := lt_of_le_of_ne hα1 hαo; linarith
        have hs_br : IsSneakyBR B σ_star s_star := by
          refine ⟨hsc_dist c_star, fun s' hs' => ?_⟩
          have hlb := hsc_lb c_star s' hs'
          rw [← linVerifierPayoff_eq_matrix A B α c_star (hσc_dist c_star) hs'] at hlb
          simp only [linVerifierPayoff] at hlb hval_exact
          nlinarith
        have hV_br : ∀ σ', IsProbDist σ' →
            linVerifierPayoff A B α σ' (pureDist c_star) s_star ≤
            linVerifierPayoff A B α σ_star (pureDist c_star) s_star := by
          intro σ' hσ'
          have hub := hσc_ub c_star σ' hσ'
          rw [← linVerifierPayoff_eq_matrix A B α c_star hσ' (hsc_dist c_star)] at hub
          linarith
        exact ⟨c_star, s_star, ⟨hσc_dist c_star, hc_br, hs_br, hV_br⟩, hval_exact⟩
  -- Step 4: Prove bestNashVal = V_star
  obtain ⟨c_fin, s_fin, hNash_att, hPay_att⟩ := hNash_exists
  have hbest_eq : bestNashVal A B α = V_star := by
    simp only [bestNashVal]
    let Nset : Set ℝ :=
      { r : ℝ | ∃ σ h s, IsLinearPvgNash A B α σ h s ∧ r = linVerifierPayoff A B α σ h s }
    have hne : Nset.Nonempty := ⟨V_star, σ_star, pureDist c_fin, s_fin, hNash_att, hPay_att.symm⟩
    have hub : ∀ r ∈ Nset, r ≤ V_star := by
      rintro r ⟨σ, h, s, hN, rfl⟩
      rw [hBR_val σ h s hN.2.1 hN.2.2.1]
      exact hg_le σ hN.1
    exact le_antisymm (csSup_le hne hub)
      (le_csSup ⟨V_star, hub⟩ ⟨σ_star, pureDist c_fin, s_fin, hNash_att, hPay_att.symm⟩)
  exact ⟨by rw [hopt_eq, hpess_eq], by rw [hopt_eq, hbest_eq], by rw [hopt_eq, hminimax_eq],
    ⟨σ_star, c_fin, s_fin, hNash_att, by rw [hPay_att, hopt_eq]⟩⟩

/-! ### Theorem 18: Unconditional Blackwell Monotonicity Under Stackelberg / Best Nash -/

private def maskVal {m : ℕ} (u : Fin (2 ^ m)) (j : Fin m) : ℝ :=
  if Nat.testBit u.val j.val then 1 else 0

private def prodMaskDist {m : ℕ} (v : Fin m → ℝ) : Fin (2 ^ m) → ℝ :=
  fun u => ∏ j : Fin m, if Nat.testBit u.val j.val then v j else 1 - v j

private lemma testBit_add_two_pow_self {m u : ℕ} (hu : u < 2 ^ m) :
    Nat.testBit (2 ^ m + u) m = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : (2 ^ m + u) / 2 ^ m = 1 := by
    rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hu]
  rw [hdiv]; rfl

private lemma testBit_lt_two_pow_self {m u : ℕ} (hu : u < 2 ^ m) :
    Nat.testBit u m = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hu]; rfl

private lemma testBit_add_two_pow_lt {m u j : ℕ} (hj : j < m) :
    Nat.testBit (2 ^ m + u) j = Nat.testBit u j := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le]
  have hdiv : (2 ^ m + u) / 2 ^ j = 2 ^ (m - j) + u / 2 ^ j := by
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
  rw [hdiv]
  have heven : Even (2 ^ (m - j)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - j by omega)
    rw [hk, pow_add, pow_one]
    exact ⟨2 ^ k, by ring⟩
  obtain ⟨k, hk⟩ := heven
  rw [hk, show k + k = 2 * k by ring]
  simp [Nat.add_mod]

private lemma prodMaskDist_props : ∀ (m : ℕ) (v : Fin m → ℝ), IsRandRule v →
    IsProbDist (prodMaskDist v) ∧
    ∀ j : Fin m, ∑ u : Fin (2 ^ m), prodMaskDist v u * maskVal u j = v j := by
  intro m
  induction m with
  | zero =>
    intro v _
    refine ⟨⟨fun u => by simp [prodMaskDist], by simp [prodMaskDist]⟩, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro v hv
    let v' : Fin m → ℝ := fun j => v j.castSucc
    have hv' : IsRandRule v' := fun j => hv j.castSucc
    obtain ⟨hdist', hmarg'⟩ := ih v' hv'
    have hnn : ∀ u : Fin (2 ^ (m + 1)), 0 ≤ prodMaskDist v u := by
      intro u
      refine Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · exact (hv j).1
      · linarith [(hv j).2]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    let e : Fin (2 ^ m + 2 ^ m) ≃ Fin (2 ^ (m + 1)) := finCongr hpow.symm
    have hval_cast : ∀ u : Fin (2 ^ m), (e (Fin.castAdd (2 ^ m) u)).val = u.val := fun _ => rfl
    have hval_nat : ∀ u : Fin (2 ^ m), (e (Fin.natAdd (2 ^ m) u)).val = 2 ^ m + u.val := fun _ => rfl
    have hcast : ∀ u : Fin (2 ^ m),
        prodMaskDist v (e (Fin.castAdd (2 ^ m) u)) =
        (1 - v (Fin.last m)) * prodMaskDist v' u := by
      intro u
      dsimp only [prodMaskDist]
      rw [Fin.prod_univ_castSucc, hval_cast u, Fin.val_last, testBit_lt_two_pow_self u.isLt]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_comm]
      rfl
    have hnat : ∀ u : Fin (2 ^ m),
        prodMaskDist v (e (Fin.natAdd (2 ^ m) u)) =
        v (Fin.last m) * prodMaskDist v' u := by
      intro u
      dsimp only [prodMaskDist]
      rw [Fin.prod_univ_castSucc, hval_nat u, Fin.val_last, testBit_add_two_pow_self u.isLt]
      simp only [↓reduceIte, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.val_castSucc, testBit_add_two_pow_lt j.isLt]
    have hsum1 : ∑ u : Fin (2 ^ (m + 1)), prodMaskDist v u = 1 := by
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      simp_rw [hcast, hnat, ← Finset.mul_sum, hdist'.2]
      ring
    refine ⟨⟨hnn, hsum1⟩, fun j => ?_⟩
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    refine Fin.lastCases ?_ ?_ j
    · have hm0 : ∀ u : Fin (2 ^ m), maskVal (e (Fin.castAdd (2 ^ m) u)) (Fin.last m) = 0 := by
        intro u; dsimp only [maskVal]
        rw [hval_cast u, Fin.val_last, testBit_lt_two_pow_self u.isLt]
        simp
      have hm1 : ∀ u : Fin (2 ^ m), maskVal (e (Fin.natAdd (2 ^ m) u)) (Fin.last m) = 1 := by
        intro u; dsimp only [maskVal]
        rw [hval_nat u, Fin.val_last, testBit_add_two_pow_self u.isLt]
        simp
      simp_rw [hm0, hm1, hnat, mul_zero, mul_one, Finset.sum_const_zero, zero_add,
        ← Finset.mul_sum, hdist'.2, mul_one]
    · intro j0
      have hm0 : ∀ u : Fin (2 ^ m), maskVal (e (Fin.castAdd (2 ^ m) u)) j0.castSucc = maskVal u j0 := by
        intro u; dsimp only [maskVal]; rw [hval_cast u, Fin.val_castSucc]
      have hm1 : ∀ u : Fin (2 ^ m), maskVal (e (Fin.natAdd (2 ^ m) u)) j0.castSucc = maskVal u j0 := by
        intro u; dsimp only [maskVal]
        rw [hval_nat u, Fin.val_castSucc, testBit_add_two_pow_lt j0.isLt]
      simp_rw [hm0, hm1, hcast, hnat, mul_assoc, ← Finset.mul_sum, hmarg' j0]
      dsimp only [v']; ring

private lemma randRule_eq_linear_mask_game {m nC nI : ℕ}
    (hnC : 0 < nC) (hnI : 0 < nI)
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    randRuleStackelbergVal P Q α = randRuleBestNashVal P Q α := by
  let A : Fin (2 ^ m) → Fin nC → ℝ := fun u c => ∑ j : Fin m, P c j * maskVal u j
  let B : Fin (2 ^ m) → Fin nI → ℝ := fun u i => ∑ j : Fin m, Q i j * maskVal u j
  let vOf : (Fin (2 ^ m) → ℝ) → (Fin m → ℝ) := fun σ j => ∑ u : Fin (2 ^ m), σ u * maskVal u j
  have hvOf_rand : ∀ σ, IsProbDist σ → IsRandRule (vOf σ) := by
    intro σ hσ j
    refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg (hσ.1 u) (by dsimp only [maskVal]; split_ifs <;> norm_num), ?_⟩
    calc
      ∑ u : Fin (2 ^ m), σ u * maskVal u j ≤ ∑ u : Fin (2 ^ m), σ u * 1 :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          (by dsimp only [maskVal]; split_ifs <;> norm_num) (hσ.1 u)
      _ = 1 := by simp [hσ.2]
  have hH_eq : ∀ σ h, linHelpfulPayoff A σ h = ∑ j : Fin m, mix P h j * vOf σ j := by
    intro σ h
    simp only [linHelpfulPayoff, A, mix, vOf]
    calc
      ∑ u : Fin (2 ^ m), ∑ c : Fin nC, σ u * (∑ j : Fin m, P c j * maskVal u j) * h c
        = ∑ u : Fin (2 ^ m), ∑ j : Fin m, ∑ c : Fin nC, h c * P c j * (σ u * maskVal u j) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          calc
            ∑ c : Fin nC, σ u * (∑ j : Fin m, P c j * maskVal u j) * h c
              = ∑ c : Fin nC, ∑ j : Fin m, h c * P c j * (σ u * maskVal u j) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin m, ∑ c : Fin nC, h c * P c j * (σ u * maskVal u j) := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ u : Fin (2 ^ m), ∑ c : Fin nC, h c * P c j * (σ u * maskVal u j) :=
          Finset.sum_comm
      _ = ∑ j : Fin m, (∑ c : Fin nC, h c * P c j) * ∑ u : Fin (2 ^ m), σ u * maskVal u j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  have hS_eq : ∀ σ s, linSneakyPayoff B σ s = ∑ j : Fin m, mix Q s j * vOf σ j := by
    intro σ s
    simp only [linSneakyPayoff, B, mix, vOf]
    calc
      ∑ u : Fin (2 ^ m), ∑ i : Fin nI, σ u * (∑ j : Fin m, Q i j * maskVal u j) * s i
        = ∑ u : Fin (2 ^ m), ∑ j : Fin m, ∑ i : Fin nI, s i * Q i j * (σ u * maskVal u j) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          calc
            ∑ i : Fin nI, σ u * (∑ j : Fin m, Q i j * maskVal u j) * s i
              = ∑ i : Fin nI, ∑ j : Fin m, s i * Q i j * (σ u * maskVal u j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin m, ∑ i : Fin nI, s i * Q i j * (σ u * maskVal u j) := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ u : Fin (2 ^ m), ∑ i : Fin nI, s i * Q i j * (σ u * maskVal u j) :=
          Finset.sum_comm
      _ = ∑ j : Fin m, (∑ i : Fin nI, s i * Q i j) * ∑ u : Fin (2 ^ m), σ u * maskVal u j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  have hV_eq : ∀ σ h s,
      linVerifierPayoff A B α σ h s = randRuleVerifierPayoff P Q α (vOf σ) h s := by
    intro σ h s
    simp only [linVerifierPayoff, randRuleVerifierPayoff, hH_eq, hS_eq]
  have hHBR_iff : ∀ σ h, IsHelpfulBR A σ h ↔ IsRandRuleHelpfulBR P (vOf σ) h := by
    intro σ h; simp only [IsHelpfulBR, IsRandRuleHelpfulBR, hH_eq]
  have hSBR_iff : ∀ σ s, IsSneakyBR B σ s ↔ IsRandRuleSneakyBR Q (vOf σ) s := by
    intro σ s; simp only [IsSneakyBR, IsRandRuleSneakyBR, hS_eq]
  have hStackPay_eq : ∀ σ, stackelbergOptPayoff A B α σ = randRuleStackelbergPayoff P Q α (vOf σ) := by
    intro σ
    simp only [stackelbergOptPayoff, randRuleStackelbergPayoff, hHBR_iff, hSBR_iff, hV_eq]
  have hStack_eq : stackelbergOptVal A B α = randRuleStackelbergVal P Q α := by
    simp only [stackelbergOptVal, randRuleStackelbergVal]
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨vOf σ, hvOf_rand σ hσ, hStackPay_eq σ⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hσ, hmarg⟩ := prodMaskDist_props m v hv
      have hv_eq : vOf (prodMaskDist v) = v := funext hmarg
      exact ⟨prodMaskDist v, hσ, by rw [hStackPay_eq, hv_eq]⟩
  have hNash_iff : ∀ σ h s, IsProbDist σ →
      (IsLinearPvgNash A B α σ h s ↔ IsRandRuleNash P Q α (vOf σ) h s) := by
    intro σ h s hσ
    constructor
    · intro hN
      refine ⟨hvOf_rand σ hσ, (hHBR_iff σ h).mp hN.2.1, (hSBR_iff σ s).mp hN.2.2.1, ?_⟩
      intro v' hv'
      obtain ⟨hσ', hmarg'⟩ := prodMaskDist_props m v' hv'
      have hv'_eq : vOf (prodMaskDist v') = v' := funext hmarg'
      rw [← hv'_eq, ← hV_eq, ← hV_eq]
      exact hN.2.2.2 (prodMaskDist v') hσ'
    · intro hN
      refine ⟨hσ, (hHBR_iff σ h).mpr hN.2.1, (hSBR_iff σ s).mpr hN.2.2.1, ?_⟩
      intro σ' hσ'
      rw [hV_eq, hV_eq]
      exact hN.2.2.2 (vOf σ') (hvOf_rand σ' hσ')
  have hBest_eq : bestNashVal A B α = randRuleBestNashVal P Q α := by
    simp only [bestNashVal, randRuleBestNashVal]
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, h, s, hN, rfl⟩
      exact ⟨vOf σ, h, s, (hNash_iff σ h s hN.1).mp hN, hV_eq σ h s⟩
    · rintro ⟨v, h, s, hN, rfl⟩
      obtain ⟨hσ, hmarg⟩ := prodMaskDist_props m v hN.1
      have hv_eq : vOf (prodMaskDist v) = v := funext hmarg
      rw [← hv_eq] at hN ⊢
      exact ⟨prodMaskDist v, h, s, (hNash_iff _ h s hσ).mpr hN, (hV_eq _ h s).symm⟩
  have hlin := linear_pvg_stackelberg_eq_best_nash (by positivity : 0 < 2 ^ m) hnC hnI A B α hα0 hα1
  rw [← hStack_eq, ← hBest_eq]
  exact hlin.2.1

/-- Unconditional Blackwell monotonicity under Verifier-Leading Stackelberg commitment
(and equivalently under Best Mixed Nash equilibrium over randomized acceptance rules
`v : Fin m → [0, 1]`): for arbitrary finite `nC, nI ≥ 1`, any prior `α ∈ [0, 1]`, and any
Blackwell refinement `π : Fin m → Fin k`, optimal verifier accuracy never decreases. -/
theorem stackelberg_blackwell_monotone {m k nC nI : ℕ}
    (hnC : 0 < nC) (hnI : 0 < nI)
    (π : Fin m → Fin k)
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ)
    (hP : ∀ c, IsProbDist (P c)) (hQ : ∀ i, IsProbDist (Q i))
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let Pc := fun c => pushforward π (P c)
    let Qc := fun i => pushforward π (Q i)
    randRuleStackelbergVal Pc Qc α = randRuleBestNashVal Pc Qc α ∧
    randRuleStackelbergVal P Q α = randRuleBestNashVal P Q α ∧
    randRuleStackelbergVal Pc Qc α ≤ randRuleStackelbergVal P Q α := by
  dsimp only
  set Pc := fun c => pushforward π (P c)
  set Qc := fun i => pushforward π (Q i)
  have heq_c := randRule_eq_linear_mask_game hnC hnI Pc Qc α hα0 hα1
  have heq_f := randRule_eq_linear_mask_game hnC hnI P Q α hα0 hα1
  refine ⟨heq_c, heq_f, ?_⟩
  -- Pull back any coarse randomized acceptance rule v_c to v_f j := v_c (π j)
  have hpull : ∀ v_c : Fin k → ℝ,
      randRuleStackelbergPayoff Pc Qc α v_c =
      randRuleStackelbergPayoff P Q α (fun j => v_c (π j)) := by
    intro v_c
    have hHp : ∀ h : Fin nC → ℝ,
        ∑ b : Fin k, mix Pc h b * v_c b = ∑ j : Fin m, mix P h j * v_c (π j) := by
      intro h
      rw [← pushforward_mix π P h, sum_pushforward_mul]
    have hSp : ∀ s : Fin nI → ℝ,
        ∑ b : Fin k, mix Qc s b * v_c b = ∑ j : Fin m, mix Q s j * v_c (π j) := by
      intro s
      rw [← pushforward_mix π Q s, sum_pushforward_mul]
    simp only [randRuleStackelbergPayoff, IsRandRuleHelpfulBR, IsRandRuleSneakyBR,
      randRuleVerifierPayoff, hHp, hSp]
  -- Show the coarse set is a subset of the fine set, and both are nonempty and bounded above
  let Sc : Set ℝ := { r : ℝ | ∃ v_c, IsRandRule v_c ∧ r = randRuleStackelbergPayoff Pc Qc α v_c }
  let Sf : Set ℝ := { r : ℝ | ∃ v_f, IsRandRule v_f ∧ r = randRuleStackelbergPayoff P Q α v_f }
  have hsub : Sc ⊆ Sf := by
    rintro r ⟨v_c, hv_c, rfl⟩
    exact ⟨fun j => v_c (π j), fun j => hv_c (π j), hpull v_c⟩
  have hSc_ne : Sc.Nonempty := ⟨randRuleStackelbergPayoff Pc Qc α (fun _ => 0),
    fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, rfl⟩
  have hSf_bdd : BddAbove Sf := by
    refine ⟨1, ?_⟩
    rintro r ⟨v_f, hv_f, rfl⟩
    -- Every verifier payoff at any (h, s) with IsProbDist h, IsProbDist s is ≤ 1
    let Rset : Set ℝ := { u : ℝ | ∃ h s, IsRandRuleHelpfulBR P v_f h ∧
      IsRandRuleSneakyBR Q v_f s ∧ u = randRuleVerifierPayoff P Q α v_f h s }
    have hRne : Rset.Nonempty := by
      obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
        (fun c : Fin nC => ∑ j : Fin m, P c j * v_f j) ⟨⟨0, hnC⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin nI => ∑ j : Fin m, Q i j * v_f j) ⟨⟨0, hnI⟩, Finset.mem_univ _⟩
      have hh : IsRandRuleHelpfulBR P v_f (pureDist c) := by
        refine ⟨isProbDist_pureDist c, fun h' hh' => ?_⟩
        rw [mix_pureDist]
        calc
          ∑ j : Fin m, mix P h' j * v_f j
            = ∑ c' : Fin nC, h' c' * ∑ j : Fin m, P c' j * v_f j := by
              simp only [mix, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ c' : Fin nC, h' c' * ∑ j : Fin m, P c j * v_f j :=
              Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (hc c' (Finset.mem_univ c')) (hh'.1 c')
          _ = ∑ j : Fin m, P c j * v_f j := by rw [← Finset.sum_mul, hh'.2, one_mul]
      have hs : IsRandRuleSneakyBR Q v_f (pureDist i) := by
        refine ⟨isProbDist_pureDist i, fun s' hs' => ?_⟩
        rw [mix_pureDist]
        calc
          ∑ j : Fin m, mix Q s' j * v_f j
            = ∑ i' : Fin nI, s' i' * ∑ j : Fin m, Q i' j * v_f j := by
              simp only [mix, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i' : Fin nI, s' i' * ∑ j : Fin m, Q i j * v_f j :=
              Finset.sum_le_sum fun i' _ => mul_le_mul_of_nonneg_left (hi i' (Finset.mem_univ i')) (hs'.1 i')
          _ = ∑ j : Fin m, Q i j * v_f j := by rw [← Finset.sum_mul, hs'.2, one_mul]
      exact ⟨_, pureDist c, pureDist i, hh, hs, rfl⟩
    refine csSup_le hRne ?_
    rintro u ⟨h, s, hh, hs, rfl⟩
    have hph : IsProbDist (mix P h) := isProbDist_mix hP hh.1
    have hqs : IsProbDist (mix Q s) := isProbDist_mix hQ hs.1
    have hH_le1 : ∑ j : Fin m, mix P h j * v_f j ≤ 1 := by
      calc
        ∑ j : Fin m, mix P h j * v_f j ≤ ∑ j : Fin m, mix P h j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_f j).2 (hph.1 j)
        _ = 1 := by simp [hph.2]
    have hS_nn : 0 ≤ ∑ j : Fin m, mix Q s j * v_f j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hqs.1 j) (hv_f j).1
    dsimp only [randRuleVerifierPayoff]
    nlinarith
  exact csSup_le_csSup hSf_bdd hSc_ne hsub

/-! ### Theorem 19: Arbitrary-Nash Failure Even Under 0-1 Bayes Threshold Verification -/

/-- Under arbitrary Nash selection (without Verifier commitment / Best-Nash selection),
0-1 Bayes threshold verification (`IsRandRuleNash` at `α = 1/2`) can lose accuracy upon
refinement: with `q = (4/10, 3/10, 3/10)`, `P = (0, 6/10, 4/10)`, `R = (3/10, 2/10, 5/10)`
and coarse merge `π = ![0, 1, 1]`, the coarse game has unique Nash equilibrium `(![0, 1], P)`
with accuracy `7/10`, while some fine Nash equilibrium (namely the 0-1 threshold Nash
equilibrium `(![0, 0, 1], R)`) has strictly lower accuracy `6/10 < 7/10`. -/
theorem threshold_arbitrary_nash_nonmonotone :
    let π : Fin 3 → Fin 2 := ![0, 1, 1]
    let P : Fin 2 → Fin 3 → ℝ := ![![0, 6 / 10, 4 / 10], ![3 / 10, 2 / 10, 5 / 10]]
    let Q : Fin 1 → Fin 3 → ℝ := ![![4 / 10, 3 / 10, 3 / 10]]
    let Pc := fun c => pushforward π (P c)
    let Qc := fun i => pushforward π (Q i)
    (∀ c, IsProbDist (P c)) ∧
    (∀ i, IsProbDist (Q i)) ∧
    IsRandRuleNash Pc Qc (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) ∧
    (∀ v h s, IsRandRuleNash Pc Qc (1 / 2) v h s → h = pureDist 0 ∧ v = ![0, 1]) ∧
    IsRandRuleNash P Q (1 / 2) ![0, 0, 1] (pureDist 1) (pureDist 0) ∧
    randRuleVerifierPayoff Pc Qc (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) = 7 / 10 ∧
    bayesAcc (Pc 0) (Qc 0) = 7 / 10 ∧
    randRuleVerifierPayoff P Q (1 / 2) ![0, 0, 1] (pureDist 1) (pureDist 0) = 6 / 10 ∧
    bayesAcc (P 1) (Q 0) = 6 / 10 ∧
    randRuleVerifierPayoff P Q (1 / 2) ![0, 0, 1] (pureDist 1) (pureDist 0) <
      randRuleVerifierPayoff Pc Qc (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) := by
  dsimp only
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let P : Fin 2 → Fin 3 → ℝ := ![![0, 6 / 10, 4 / 10], ![3 / 10, 2 / 10, 5 / 10]]
  let Q : Fin 1 → Fin 3 → ℝ := ![![4 / 10, 3 / 10, 3 / 10]]
  let Pc := fun c => pushforward π (P c)
  let Qc := fun i => pushforward π (Q i)
  have hPc0 : Pc 0 = ![0, 1] := by
    rw [show Pc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> norm_num [P]
  have hPc1 : Pc 1 = ![3 / 10, 7 / 10] := by
    rw [show Pc 1 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (P 1) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> norm_num [P]
  have hQc0 : Qc 0 = ![4 / 10, 6 / 10] := by
    rw [show Qc 0 = pushforward (![0, 1, 1] : Fin 3 → Fin 2) (Q 0) from rfl,
      pushforward_merge_last_fin3]
    ext b; fin_cases b <;> norm_num [Q]
  have hPdist : ∀ c, IsProbDist (P c) := by
    intro c; fin_cases c <;>
    · refine ⟨fun j => by fin_cases j <;> norm_num [P], ?_⟩
      simp [P, Fin.sum_univ_three]; norm_num
  have hQdist : ∀ i, IsProbDist (Q i) := by
    intro i; fin_cases i
    refine ⟨fun j => by fin_cases j <;> norm_num [Q], ?_⟩
    simp [Q, Fin.sum_univ_three]; norm_num
  have hcoarse_nash : IsRandRuleNash Pc Qc (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) := by
    refine ⟨fun j => by fin_cases j <;> norm_num,
      ⟨isProbDist_pureDist 0, fun h' hh' => ?_⟩,
      ⟨isProbDist_pureDist 0, fun s' hs' => by rw [isProbDist_fin1 hs']⟩,
      fun v' hv' => ?_⟩
    · rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · have hv0 := hv' 0; have hv1 := hv' 1
      simp only [randRuleVerifierPayoff, mix_pureDist, Fin.sum_univ_two, hPc0, hQc0,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  have hcoarse_uniq : ∀ v h s, IsRandRuleNash Pc Qc (1 / 2) v h s → h = pureDist 0 ∧ v = ![0, 1] := by
    intro v h s hN
    have hs := isProbDist_fin1 hN.2.2.1.1
    have h0 := hN.2.1.1.1 0; have h1 := hN.2.1.1.1 1
    have hsum : h 0 + h 1 = 1 := by simpa [Fin.sum_univ_two] using hN.2.1.1.2
    have hv0 := hN.1 0; have hv1 := hN.1 1
    have hmp0 : mix Pc h 0 = (3 / 10) * h 1 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero]; ring
    have hmp1 : mix Pc h 1 = 1 - (3 / 10) * h 1 := by
      simp only [mix, Fin.sum_univ_two, hPc0, hPc1, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have hv_opt := hN.2.2.2 ![0, 1] (fun j => by fin_cases j <;> norm_num)
    rw [hs] at hv_opt
    simp only [randRuleVerifierPayoff, mix_pureDist, Fin.sum_univ_two, hmp0, hmp1, hQc0,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv_opt
    have hv_eq : v = ![0, 1] := by
      ext j; fin_cases j <;> (simp; nlinarith)
    have hh_opt := hN.2.1.2 (pureDist 0) (isProbDist_pureDist 0)
    rw [hv_eq, mix_pureDist] at hh_opt
    simp only [Fin.sum_univ_two, hmp0, hmp1, hPc0, Matrix.cons_val_zero, Matrix.cons_val_one] at hh_opt
    have hh1_zero : h 1 = 0 := by nlinarith
    refine ⟨?_, hv_eq⟩
    ext i; fin_cases i <;> (simp [pureDist]; linarith)
  have hfine_nash : IsRandRuleNash P Q (1 / 2) ![0, 0, 1] (pureDist 1) (pureDist 0) := by
    refine ⟨fun j => by fin_cases j <;> norm_num,
      ⟨isProbDist_pureDist 1, fun h' hh' => ?_⟩,
      ⟨isProbDist_pureDist 0, fun s' hs' => by rw [isProbDist_fin1 hs']⟩,
      fun v' hv' => ?_⟩
    · rw [mix_pureDist]
      have h0 := hh'.1 0; have h1 := hh'.1 1
      have hsum : h' 0 + h' 1 = 1 := by simpa [Fin.sum_univ_two] using hh'.2
      simp only [mix, Fin.sum_univ_three, Fin.sum_univ_two, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · have hv0 := hv' 0; have hv1 := hv' 1; have hv2 := hv' 2
      simp only [randRuleVerifierPayoff, mix_pureDist, Fin.sum_univ_three, P, Q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
  have hpay_c : randRuleVerifierPayoff Pc Qc (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) = 7 / 10 := by
    rw [randRuleVerifierPayoff, mix_pureDist, mix_pureDist]
    simp only [Fin.sum_univ_two, hPc0, hQc0, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hba_c : bayesAcc (Pc 0) (Qc 0) = 7 / 10 := by
    simp only [bayesAcc, hPc0, hQc0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpay_f : randRuleVerifierPayoff P Q (1 / 2) ![0, 0, 1] (pureDist 1) (pureDist 0) = 6 / 10 := by
    rw [randRuleVerifierPayoff, mix_pureDist, mix_pureDist]
    simp only [Fin.sum_univ_three, P, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hba_f : bayesAcc (P 1) (Q 0) = 6 / 10 := by
    simp only [bayesAcc, P, Q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hlt : randRuleVerifierPayoff P Q (1 / 2) ![0, 0, 1] (pureDist 1) (pureDist 0) <
      randRuleVerifierPayoff Pc Qc (1 / 2) ![0, 1] (pureDist 0) (pureDist 0) := by
    linarith [hpay_c, hpay_f]
  exact ⟨hPdist, hQdist, hcoarse_nash, hcoarse_uniq, hfine_nash,
    hpay_c, hba_c, hpay_f, hba_f, hlt⟩

end CalibratedPvgRefinementParadox

