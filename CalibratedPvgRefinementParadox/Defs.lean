/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Core Definitions (`CalibratedPvgRefinementParadox.Defs`)

Foundational definitions for Calibrated Prover-Verifier Games (PVGs), Blackwell refinements,
proper-scoring-rule oversight metrics, linear Verifier-Leading Stackelberg / Nash games,
and randomized acceptance-rule PVGs. Copied verbatim into `Challenge.lean`.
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

/-! ### Finite Aligned Linear Prover-Verifier Games -/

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

/-! ### Randomized Acceptance-Rule Prover-Verifier Games -/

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

end CalibratedPvgRefinementParadox
