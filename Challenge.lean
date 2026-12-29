/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Palomar Challenge: Calibrated Verifier Refinement Paradox, Sharp Two-Action Constants, Cascade Amplification, and Commitment Resolution in Prover-Verifier Games

Definitions verbatim as in `CalibratedPvgRefinementParadox/Defs.lean`; fifteen compared
theorems matched by `Solution.lean` via `comparator.json`.
-/

@[expose] public section

namespace CalibratedPvgRefinementParadox

open scoped Classical

/-- A real vector on `Fin m` is a probability distribution if every entry is nonnegative
and the entries sum to `1`. -/
def IsProbDist {m : ℕ} (p : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

/-- The pure (point-mass) distribution placing probability `1` on index `i : Fin n`
and `0` elsewhere. -/
def pureDist {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

/-- Convex mixture of a family of distributions `F : Fin n → Fin m → ℝ` weighted by
`w : Fin n → ℝ`. -/
def mix {n m : ℕ} (F : Fin n → Fin m → ℝ) (w : Fin n → ℝ) : Fin m → ℝ :=
  fun j => ∑ i, w i * F i j

/-- Pushforward (Blackwell coarsening) of a distribution `p : Fin m → ℝ` along a map
`π : Fin m → Fin k`, summing probabilities over each fiber `π⁻¹(b)`. -/
def pushforward {m k : ℕ} (π : Fin m → Fin k) (p : Fin m → ℝ) : Fin k → ℝ :=
  fun b => ∑ j ∈ Finset.univ.filter (fun j => π j = b), p j

/-- A verifier acceptance rule `v : Fin m → ℝ` is a calibrated Bayesian posterior for `(p, q)`
under equal prior `1/2` if `v j ∈ [0, 1]` for all `j` and `v j = p j / (p j + q j)` whenever
`p j + q j > 0`. On common nulls (`p j + q j = 0`), any belief in `[0, 1]` is permitted. -/
def IsCalibratedPosterior {m : ℕ} (p q v : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ v j ∧ v j ≤ 1) ∧ ∀ j, p j + q j > 0 → v j = p j / (p j + q j)

/-- A strategy profile `(h, s, v)` is a simultaneous calibrated Nash equilibrium for Helpful
rows `P` and Sneaky rows `Q` if `h` and `s` are probability distributions, `v` is a calibrated
posterior for the induced distributions `(mix P h, mix Q s)`, and both provers maximize
expected acceptance against `v`. -/
def IsCalibratedNash {m nC nI : ℕ}
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ)
    (h : Fin nC → ℝ) (s : Fin nI → ℝ) (v : Fin m → ℝ) : Prop :=
  IsProbDist h ∧
  IsProbDist s ∧
  IsCalibratedPosterior (mix P h) (mix Q s) v ∧
  (∀ h', IsProbDist h' → ∑ j, mix P h' j * v j ≤ ∑ j, mix P h j * v j) ∧
  (∀ s', IsProbDist s' → ∑ j, mix Q s' j * v j ≤ ∑ j, mix Q s j * v j)

/-- Bayes 0-1 classification accuracy under equal prior `1/2`:
`(1/2) * ∑ j, max (p j) (q j)`. -/
noncomputable def bayesAcc {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, max (p j) (q j)

/-- One-coordinate binary Brier loss under equal prior `1/2` at the calibrated posterior:
`(1/2) * ∑_{p j + q j ≠ 0} (p j * q j) / (p j + q j)`. -/
noncomputable def brierLoss {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, if p j + q j = 0 then 0 else (p j * q j) / (p j + q j)

/-- Cross-entropy log-loss in nats under equal prior `1/2` at the calibrated posterior,
using the continuous convention `0 * log 0 = 0`. Differs from log-loss in bits by the
strictly positive constant factor `Real.log 2`. -/
noncomputable def logLossNats {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ j,
    ((if p j = 0 then 0 else p j * Real.log (p j / (p j + q j))) +
     (if q j = 0 then 0 else q j * Real.log (q j / (p j + q j))))

/-- Calibrated Helpful acceptance probability:
`∑_{p j + q j ≠ 0} p j * (p j / (p j + q j))`. -/
noncomputable def helpfulAcc {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ j, if p j + q j = 0 then 0 else p j * (p j / (p j + q j))

/-- Calibrated Sneaky acceptance (deception) probability:
`∑_{p j + q j ≠ 0} q j * (p j / (p j + q j))`. -/
noncomputable def sneakyAcc {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ j, if p j + q j = 0 then 0 else q j * (p j / (p j + q j))

/-- Expected Helpful payoff `σᵀ A h` in a finite linear PVG. -/
def linHelpfulPayoff {nV nC : ℕ}
    (A : Fin nV → Fin nC → ℝ) (σ : Fin nV → ℝ) (h : Fin nC → ℝ) : ℝ :=
  ∑ v, ∑ c, σ v * A v c * h c

/-- Expected Sneaky payoff `σᵀ B s` in a finite linear PVG. -/
def linSneakyPayoff {nV nI : ℕ}
    (B : Fin nV → Fin nI → ℝ) (σ : Fin nV → ℝ) (s : Fin nI → ℝ) : ℝ :=
  ∑ v, ∑ i, σ v * B v i * s i

/-- Expected Verifier payoff `α * (σᵀ A h) + (1 - α) * (1 - σᵀ B s)` in a finite linear PVG. -/
def linVerifierPayoff {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ)
    (σ : Fin nV → ℝ) (h : Fin nC → ℝ) (s : Fin nI → ℝ) : ℝ :=
  α * linHelpfulPayoff A σ h + (1 - α) * (1 - linSneakyPayoff B σ s)

/-- `h` is a Helpful best response to verifier mixed strategy `σ` in a finite linear PVG. -/
def IsHelpfulBR {nV nC : ℕ}
    (A : Fin nV → Fin nC → ℝ) (σ : Fin nV → ℝ) (h : Fin nC → ℝ) : Prop :=
  IsProbDist h ∧ ∀ h', IsProbDist h' → linHelpfulPayoff A σ h' ≤ linHelpfulPayoff A σ h

/-- `s` is a Sneaky best response to verifier mixed strategy `σ` in a finite linear PVG. -/
def IsSneakyBR {nV nI : ℕ}
    (B : Fin nV → Fin nI → ℝ) (σ : Fin nV → ℝ) (s : Fin nI → ℝ) : Prop :=
  IsProbDist s ∧ ∀ s', IsProbDist s' → linSneakyPayoff B σ s' ≤ linSneakyPayoff B σ s

/-- Simultaneous Mixed Nash Equilibrium of a finite linear PVG `(A, B, α)`. -/
def IsLinearPvgNash {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ)
    (σ : Fin nV → ℝ) (h : Fin nC → ℝ) (s : Fin nI → ℝ) : Prop :=
  IsProbDist σ ∧
  IsHelpfulBR A σ h ∧
  IsSneakyBR B σ s ∧
  ∀ σ', IsProbDist σ' →
    linVerifierPayoff A B α σ' h s ≤ linVerifierPayoff A B α σ h s

/-- Optimistic Stackelberg payoff of verifier commitment `σ`: supremum of verifier payoff
over all follower best-response pairs `(h, s)`. -/
noncomputable def stackelbergOptPayoff {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ)
    (σ : Fin nV → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ h s, IsHelpfulBR A σ h ∧ IsSneakyBR B σ s ∧
    r = linVerifierPayoff A B α σ h s }

/-- Pessimistic Stackelberg payoff of verifier commitment `σ`: infimum of verifier payoff
over all follower best-response pairs `(h, s)`. -/
noncomputable def stackelbergPessPayoff {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ)
    (σ : Fin nV → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ h s, IsHelpfulBR A σ h ∧ IsSneakyBR B σ s ∧
    r = linVerifierPayoff A B α σ h s }

/-- Optimistic Verifier-Leading Stackelberg value of `(A, B, α)`. -/
noncomputable def stackelbergOptVal {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ σ, IsProbDist σ ∧ r = stackelbergOptPayoff A B α σ }

/-- Pessimistic Verifier-Leading Stackelberg value of `(A, B, α)`. -/
noncomputable def stackelbergPessVal {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ σ, IsProbDist σ ∧ r = stackelbergPessPayoff A B α σ }

/-- Best Mixed Nash Equilibrium value of `(A, B, α)`. -/
noncomputable def bestNashVal {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ σ h s, IsLinearPvgNash A B α σ h s ∧
    r = linVerifierPayoff A B α σ h s }

/-- Explicit minimax value formula:
`sup_c inf_{s ∈ Δ(I)} sup_v (α * A v c + (1 - α) * (1 - ∑ i, B v i * s i))`. -/
noncomputable def minimaxPvgVal {nV nC nI : ℕ}
    (A : Fin nV → Fin nC → ℝ) (B : Fin nV → Fin nI → ℝ) (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ c : Fin nC,
    r = sInf { t : ℝ | ∃ s, IsProbDist s ∧
      t = sSup { u : ℝ | ∃ v : Fin nV,
        u = α * A v c + (1 - α) * (1 - ∑ i, B v i * s i) } } }

/-- A randomized verifier acceptance rule on `Fin m` maps every observable to `[0, 1]`. -/
def IsRandRule {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ j, 0 ≤ v j ∧ v j ≤ 1

/-- Expected verifier accuracy under prior `α` for randomized acceptance rule `v`,
Helpful mixture `h`, and Sneaky mixture `s`. -/
def randRuleVerifierPayoff {m nC nI : ℕ}
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ) (α : ℝ)
    (v : Fin m → ℝ) (h : Fin nC → ℝ) (s : Fin nI → ℝ) : ℝ :=
  α * (∑ j, mix P h j * v j) + (1 - α) * (1 - ∑ j, mix Q s j * v j)

/-- `h` is a Helpful best response to randomized acceptance rule `v`. -/
def IsRandRuleHelpfulBR {m nC : ℕ}
    (P : Fin nC → Fin m → ℝ) (v : Fin m → ℝ) (h : Fin nC → ℝ) : Prop :=
  IsProbDist h ∧ ∀ h', IsProbDist h' → ∑ j, mix P h' j * v j ≤ ∑ j, mix P h j * v j

/-- `s` is a Sneaky best response to randomized acceptance rule `v`. -/
def IsRandRuleSneakyBR {m nI : ℕ}
    (Q : Fin nI → Fin m → ℝ) (v : Fin m → ℝ) (s : Fin nI → ℝ) : Prop :=
  IsProbDist s ∧ ∀ s', IsProbDist s' → ∑ j, mix Q s' j * v j ≤ ∑ j, mix Q s j * v j

/-- Simultaneous Nash equilibrium of a randomized acceptance-rule PVG `(P, Q, α)`.
At `α = 1/2`, verifier optimality over all `v' : Fin m → [0, 1]` is equivalent to
0-1 Bayes threshold classification (accepting strictly where `p j > q j`, rejecting strictly
where `p j < q j`, and allowing arbitrary acceptance probabilities in `[0, 1]` on ties). -/
def IsRandRuleNash {m nC nI : ℕ}
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ) (α : ℝ)
    (v : Fin m → ℝ) (h : Fin nC → ℝ) (s : Fin nI → ℝ) : Prop :=
  IsRandRule v ∧
  IsRandRuleHelpfulBR P v h ∧
  IsRandRuleSneakyBR Q v s ∧
  ∀ v', IsRandRule v' →
    randRuleVerifierPayoff P Q α v' h s ≤ randRuleVerifierPayoff P Q α v h s

/-- Verifier-Leading Stackelberg payoff of randomized acceptance rule `v`. -/
noncomputable def randRuleStackelbergPayoff {m nC nI : ℕ}
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ) (α : ℝ)
    (v : Fin m → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ h s, IsRandRuleHelpfulBR P v h ∧ IsRandRuleSneakyBR Q v s ∧
    r = randRuleVerifierPayoff P Q α v h s }

/-- Optimal Verifier-Leading Stackelberg accuracy over all randomized acceptance rules
`v : Fin m → [0, 1]`. -/
noncomputable def randRuleStackelbergVal {m nC nI : ℕ}
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ) (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v, IsRandRule v ∧ r = randRuleStackelbergPayoff P Q α v }

/-- Best Mixed Nash Equilibrium accuracy over all randomized acceptance rules
`v : Fin m → [0, 1]`. -/
noncomputable def randRuleBestNashVal {m nC nI : ℕ}
    (P : Fin nC → Fin m → ℝ) (Q : Fin nI → Fin m → ℝ) (α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v h s, IsRandRuleNash P Q α v h s ∧
    r = randRuleVerifierPayoff P Q α v h s }

/-! ### Compared Theorems (15 Theorems) -/

/-- At any pair of probability distributions `(p, q)`, one-coordinate binary Brier loss
equals half of calibrated Sneaky acceptance, and calibrated Helpful and Sneaky acceptances
sum to `1`. -/
theorem calibrated_metric_identities {m : ℕ} (p q : Fin m → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    brierLoss p q = (1 / 2 : ℝ) * sneakyAcc p q ∧
    helpfulAcc p q + sneakyAcc p q = 1 := by
  sorry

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
  sorry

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
  sorry

/-- With a single Helpful strategy (`nC = 1`) and a binary coarse alphabet (`k = 2`),
arbitrary Sneaky strategy sets (`nI ≥ 1`) and arbitrary mixed calibrated Nash equilibria
never worsen Bayes 0-1 accuracy, Brier loss, log-loss, Helpful acceptance, or Sneaky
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
  sorry

/-- Minimal Helpful-side calibrated refinement paradox `(nC = 2, nI = 1, m: 2 -> 3)`. -/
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
  sorry

/-- Minimal Sneaky-side calibrated refinement paradox `(nC = 1, nI = 2, m: 3 -> 4)`. -/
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
  sorry

/-- Universal direct-switch accuracy drop upper bound `(Real.sqrt 2 - 1) / 4`. -/
theorem direct_switch_accuracy_drop_le {m k : ℕ} (π : Fin m → Fin k)
    (p p' q v : Fin m → ℝ)
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j) :
    bayesAcc p q - bayesAcc p' q ≤ (Real.sqrt 2 - 1) / 4 ∧
    bayesAcc (pushforward π p) (pushforward π q) - bayesAcc p' q ≤ (Real.sqrt 2 - 1) / 4 := by
  sorry

/-- Exact sharpness of `(Real.sqrt 2 - 1) / 4` on `m: 3 -> 4`. -/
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
  sorry

/-- Minimal binary-to-ternary (`m: 2 -> 3`) direct-switch accuracy drop upper bound
`phi^{-5} = (5 * Real.sqrt 5 - 11) / 2`. -/
theorem direct_switch_two_to_three_le_phi_neg_five (π : Fin 3 → Fin 2)
    (p p' q v : Fin 3 → ℝ)
    (hp : IsProbDist p) (hp' : IsProbDist p') (hq : IsProbDist q)
    (hcal : IsCalibratedPosterior p q v)
    (hdev : ∑ j, p j * v j ≤ ∑ j, p' j * v j) :
    bayesAcc (pushforward π p) (pushforward π q) - bayesAcc p' q ≤
      (5 * Real.sqrt 5 - 11) / 2 := by
  sorry

/-- Exact sharpness of `phi^{-5} = (5 * Real.sqrt 5 - 11) / 2` on `m: 2 -> 3`. -/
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
  sorry

/-- Explicit 3-Helpful full-support calibrated PVG on `m: 2 -> 3` breaking `(sqrt 2 - 1) / 4`. -/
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
  sorry

/-- Explicit 4-Helpful calibrated PVG on `m: 2 -> 3` dropping accuracy by `229/2000` while
strictly worsening all five oversight metrics. -/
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
  sorry

/-- Finite Aligned Linear PVG Value Identity: optimistic Stackelberg = pessimistic Stackelberg
= Best Mixed Nash = explicit minimax value, with an attaining pure-Helpful Nash equilibrium. -/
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
  sorry

/-- Unconditional Blackwell monotonicity under Verifier-Leading Stackelberg commitment
and Best Mixed Nash equilibrium over randomized acceptance rules. -/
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
  sorry

/-- Under arbitrary Nash selection, some fine Nash equilibrium under 0-1 Bayes threshold
verification has strictly lower accuracy than the unique coarse equilibrium (`7/10 -> 6/10`). -/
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
  sorry

end CalibratedPvgRefinementParadox
