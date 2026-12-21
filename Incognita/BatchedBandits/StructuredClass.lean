/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.StochasticBandits.GravesLai

/-! # Structured classes under imposed batches

The objects of [INC-P012, Section 2] for a class `Θ` of instances known to the learner. An
instance is an LML bandit `θ : Kernel α ℝ` (arm `b` has the reward law `θ b`), the mean of a law
`Q` is `Q[id]`, the gap of an arm is LML's `gap θ b = m⋆(θ) - m_b(θ)`, the optimal arm `a⋆(θ)` is
LML's `bestArm θ` (the unique optimal arm under `IsStructuredClass`), and `KL` is Mathlib's
`klDiv`, in `ℝ≥0∞`. Real constants are compared in `ℝ≥0∞` (the paper's conventions
`0 · ∞ = 0` and `inf ∅ = ∞` are those of `ℝ≥0∞`).

## Main definitions

* `IsStructuredClass Θ`: Assumption `ass:class`: `Θ ⊆ 𝒫` and every `θ ∈ Θ` has a unique optimal
  arm.
* `sameOptLaw Θ θ`: the instances of `Θ` that give the optimal arm of `θ` the law of `θ`.
* `confusing Θ θ`: the confusing instances `Λ(θ)` [Definition `def:gl`], P007's alternatives
  `StochasticBandits.alt` in `sameOptLaw Θ θ`.
* `structuredConstant Θ θ`: the structured constant `C(θ)` [Definition `def:gl`], P007's
  Graves–Lai constant `StochasticBandits.gravesLai` of the class `sameOptLaw Θ θ`.
* `boundaryAlternatives Θ θ`, `boundaryConstant Θ θ`: the alternatives at the boundary `∂Λ(θ)` and
  the boundary constant `C_∂(θ)` [Definition `def:boundary`].
* `twoLevelConstant Θ x θ`: the two-level constant `C_x(θ)` [Definition `def:twolevel`].
* `allLawsConstant θ`: the constant `C_𝒫(θ) = ∑_{Δ_b > 0} Δ_b / 𝒦_inf(θ_b, m⋆)` of the class of all
  laws [Definition `def:cp`].
* `chernoffCoeff s P Q`: the Chernoff coefficient `Ch_s(P, Q)` [Definition `def:chernoff`].
* `IsCovering Θ w`, `allocationCost w θ`: covering allocations and their cost
  [Definition `def:covering`].
* `batchEndConstant Θ g θ`: the optimal batch-end constant `κ(θ)` [Definition `def:kappa`].

The checks of these definitions (AGENTS.md §6.4) are in `Incognita/P012/Checks.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter

open scoped ENNReal NNReal

namespace Incognita.BatchedBandits

variable {α : Type*} [MeasurableSpace α]

/-- **A class with unique optimal arms** [INC-P012, Assumption `ass:class`]: `Θ` is included in
the class `𝒫` (laws on `[0, 1]`, `m⋆ < 1`) and every instance of `Θ` has a unique optimal arm
`a`: `m_b(θ) < m⋆(θ)`, that is `0 < gap θ b`, for every `b ≠ a`. -/
def IsStructuredClass (Θ : Set (Kernel α ℝ)) : Prop :=
  Θ ⊆ unitBandits α ∧ ∀ θ ∈ Θ, ∃ a, ∀ b ≠ a, 0 < gap θ b

variable [Fintype α] [Nonempty α]

/-- The optimal arm `bestArm θ` of an instance with a unique optimal arm `a` is `a`. -/
lemma bestArm_eq_of_forall_gap_pos {θ : Kernel α ℝ} {a : α} (h : ∀ b ≠ a, 0 < gap θ b) :
    bestArm θ = a := by
  by_contra hne
  exact (h _ hne).ne' gap_bestArm

/-- The instances of `Θ` that give the optimal arm `a⋆(θ) = bestArm θ` of `θ` the law of `θ`:
`{λ ∈ Θ : λ_{a⋆(θ)} = θ_{a⋆(θ)}}` [INC-P012, Definition `def:gl`]. -/
def sameOptLaw (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : Set (Kernel α ℝ) :=
  {l | l ∈ Θ ∧ l (bestArm θ) = θ (bestArm θ)}

/-- The **confusing instances** `Λ(θ)` [INC-P012, Definition `def:gl`]: the instances `λ ∈ Θ` with
`λ_{a⋆(θ)} = θ_{a⋆(θ)}` and `a⋆(λ) ≠ a⋆(θ)`. Written as P007's alternatives
`StochasticBandits.alt` in the class `sameOptLaw Θ θ`: the instances of that class in which no
optimal arm of `θ` is optimal; when `θ` and the instances of `Θ` have unique optimal arms
(Assumption `ass:class`), this is `a⋆(λ) ≠ a⋆(θ)`. -/
def confusing (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : Set (Kernel α ℝ) :=
  StochasticBandits.alt (sameOptLaw Θ θ) θ

/-- The **structured constant** `C(θ)` [INC-P012, Definition `def:gl`]: the value of the linear
program `inf {∑_b η_b Δ_b(θ) : η ≥ 0, ∑_b η_b KL(θ_b, λ_b) ≥ 1 for every λ ∈ Λ(θ)}`, in `ℝ≥0∞`
(`inf ∅ = ∞`). Written as P007's Graves–Lai constant of the class `sameOptLaw Θ θ`, whose
alternatives are `confusing Θ θ`. P007's constant lets the weights take the value `∞`; under
Assumption `ass:class` this does not change the value: every confusing instance gives `a⋆(θ)` the
law of `θ`, so the weight of `a⋆(θ)` meets no constraint, and an infinite weight on another arm
costs `∞` (P007's `Incognita.P007.gravesLai_reduction` is the finite-weight formula). -/
noncomputable def structuredConstant (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : ℝ≥0∞ :=
  StochasticBandits.gravesLai (sameOptLaw Θ θ) θ

/-- The **alternatives at the boundary** `∂Λ(θ)` [INC-P012, Definition `def:boundary`]: the
families `λ⁰ = (λ⁰_b)_b` of laws of `𝓜` (laws on `[0, 1]`) such that, with `a = a⋆(θ)`,
(a) `λ⁰_a = θ_a` and `KL(θ_b, λ⁰_b) < ∞` for every arm `b`;
(b) for every `δ > 0` there are `λ⁻, λ⁺ ∈ Θ` with `λ⁻_a = λ⁺_a = θ_a`, `a⋆(λ⁻) = a`,
`a⋆(λ⁺) ≠ a`, and, for both `ρ ∈ {λ⁻, λ⁺}` and every arm `b`, `KL(λ⁰_b, ρ_b) ≤ δ` and
`KL(θ_b, ρ_b) ≤ KL(θ_b, λ⁰_b) + δ`.
A family of laws indexed by the arms is a kernel `Kernel α ℝ` (the arms are discrete); `λ⁰` need
not belong to `Θ`. -/
def boundaryAlternatives (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : Set (Kernel α ℝ) :=
  {l0 | (∀ b, l0 b ∈ unitLaws) ∧ l0 (bestArm θ) = θ (bestArm θ) ∧
    (∀ b, klDiv (θ b) (l0 b) ≠ ∞) ∧
    ∀ δ : ℝ, 0 < δ → ∃ lm ∈ Θ, ∃ lp ∈ Θ,
      lm (bestArm θ) = θ (bestArm θ) ∧ lp (bestArm θ) = θ (bestArm θ) ∧
      bestArm lm = bestArm θ ∧ bestArm lp ≠ bestArm θ ∧
      ∀ ρ ∈ ({lm, lp} : Set (Kernel α ℝ)), ∀ b,
        klDiv (l0 b) (ρ b) ≤ ENNReal.ofReal δ ∧
          klDiv (θ b) (ρ b) ≤ klDiv (θ b) (l0 b) + ENNReal.ofReal δ}

/-- The **boundary constant** `C_∂(θ)` [INC-P012, Definition `def:boundary`]:
`inf {∑_b η_b Δ_b(θ) : η ∈ [0, ∞)^α, ∑_b η_b KL(θ_b, λ⁰_b) ≥ 1 for every λ⁰ ∈ ∂Λ(θ)}`, in `ℝ≥0∞`
(finite weights `η : α → ℝ≥0`, as in the paper; `0 · ∞ = 0`). It is `0` when `∂Λ(θ)` is empty. -/
noncomputable def boundaryConstant (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : ℝ≥0∞ :=
  ⨅ η ∈ {η : α → ℝ≥0 | ∀ l0 ∈ boundaryAlternatives Θ θ,
      1 ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b)},
    ∑ b, (η b : ℝ≥0∞) * ENNReal.ofReal (gap θ b)

/-- The **two-level constant** `C_x(θ)` [INC-P012, Definition `def:twolevel`]: the infimum of
`∑_b η_b Δ_b(θ)` over the finite weights `η ∈ [0, ∞)^α` with `∑_b η_b KL(θ_b, λ_b) ≥ x` for every
confusing `λ ∈ Λ(θ)` and `∑_b η_b KL(θ_b, λ⁰_b) ≥ x²` for every `λ⁰ ∈ ∂Λ(θ)`, in `ℝ≥0∞`
(`inf ∅ = ∞`). The paper takes `x ∈ [1, ∞)`. -/
noncomputable def twoLevelConstant (Θ : Set (Kernel α ℝ)) (x : ℝ) (θ : Kernel α ℝ) : ℝ≥0∞ :=
  ⨅ η ∈ {η : α → ℝ≥0 |
      (∀ l ∈ confusing Θ θ, ENNReal.ofReal x ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l b)) ∧
      ∀ l0 ∈ boundaryAlternatives Θ θ,
        ENNReal.ofReal (x ^ 2) ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b)},
    ∑ b, (η b : ℝ≥0∞) * ENNReal.ofReal (gap θ b)

omit [Nonempty α] in
/-- The **constant of the class of all laws** `C_𝒫(θ)` [INC-P012, Definition `def:cp`]:
`∑_{b : Δ_b(θ) > 0} Δ_b(θ) / 𝒦_inf(θ_b, m⋆(θ))`, in `ℝ≥0∞`, with `𝒦_inf` LMLExplore's
`dInf unitLaws` [INC-P006, Definition `def:kinf`]. -/
noncomputable def allLawsConstant (θ : Kernel α ℝ) : ℝ≥0∞ :=
  ∑ b ∈ Finset.univ.filter (fun b ↦ 0 < gap θ b),
    ENNReal.ofReal (gap θ b) / LMLExplore.Bandits.dInf unitLaws (θ b) (⨆ c, (θ c)[id])

omit [Fintype α] [Nonempty α] in
/-- The **Chernoff coefficient** `Ch_s(P, Q)` [INC-P012, Definition `def:chernoff`]: with `p` and
`q` the densities of `P` and `Q` with respect to `P + Q`,
`Ch_s(P, Q) = -log ∫_{p > 0, q > 0} p^{1-s} q^s d(P + Q) ∈ [0, ∞]`, with `-log 0 = ∞`. The
densities are Mathlib's `rnDeriv` (in `ℝ≥0∞`), the integral a lower integral. For two probability
measures the integral is in `[0, 1]` (Hölder), so `-log` of it is in `[0, ∞]`; `ENNReal.ofReal`
only clamps values that do not occur. The paper takes `P, Q ∈ 𝓜` and `s ∈ [0, 1]`. For
probability measures it is `(1 - s) R_s(Q, P)` on `[0, 1)` and `s R_{1-s}(P, Q)` on `(0, 1]`, with
Statlib's Rényi divergence `renyiDiv` (`Incognita.P012.chernoffCoeff_eq_mul_renyiDiv`); a single
definition covers both endpoints. -/
noncomputable def chernoffCoeff {𝓧 : Type*} [MeasurableSpace 𝓧] (s : ℝ) (P Q : Measure 𝓧) :
    ℝ≥0∞ :=
  let I := ∫⁻ y in {y | 0 < P.rnDeriv (P + Q) y ∧ 0 < Q.rnDeriv (P + Q) y},
    P.rnDeriv (P + Q) y ^ (1 - s) * Q.rnDeriv (P + Q) y ^ s ∂(P + Q)
  if I = 0 then ∞ else ENNReal.ofReal (-Real.log I.toReal)

/-- A **covering allocation** for `Θ` [INC-P012, Definition `def:covering`]: `w ∈ [0, ∞)^α` (here
`w : α → ℝ≥0`) such that, for every ordered pair `(θ, λ) ∈ Θ²` with `a⋆(θ) ≠ a⋆(λ)`, some
`s ∈ [0, 1]` has `∑_b w_b Ch_s(θ_b, λ_b) ≥ 1`. -/
def IsCovering (Θ : Set (Kernel α ℝ)) (w : α → ℝ≥0) : Prop :=
  ∀ θ ∈ Θ, ∀ l ∈ Θ, bestArm θ ≠ bestArm l →
    ∃ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ∑ b, (w b : ℝ≥0∞) * chernoffCoeff s (θ b) (l b)

omit [Nonempty α] in
/-- The **cost** `c_w(θ) = ∑_b w_b Δ_b(θ)` of an allocation `w` at `θ` [INC-P012, Definition
`def:covering`]. -/
noncomputable def allocationCost (w : α → ℝ≥0) (θ : Kernel α ℝ) : ℝ :=
  ∑ b, (w b : ℝ) * gap θ b

omit [Nonempty α] in
/-- The **optimal batch-end constant** `κ(θ)` of the class `Θ` on the grid `g` [INC-P012,
Definition `def:kappa`]: the infimum, over the learners `alg` batched on `g` and consistent at the
batch ends of `g` on `Θ`, of `limsup_ℓ R_θ(t_ℓ) / log t_ℓ`, where
`R_θ(t) = ∑_b Δ_b(θ) E_θ[N_b(t)]` [INC-P006, Definition `def:counts`]. The ratio is taken in
`ℝ≥0∞` through `ENNReal.ofReal` (it is nonnegative for `t_ℓ ≥ 1`, and `t_0 = 0` does not matter
for a `limsup`), so that the `limsup` and the infimum exist without junk values. -/
noncomputable def batchEndConstant [DecidableEq α] {K : ℕ} (Θ : Set (Kernel α ℝ)) (g : Grid K)
    (θ : Kernel α ℝ) [IsMarkovKernel θ] : ℝ≥0∞ :=
  ⨅ (alg : Algorithm Unit α ℝ) (_ : IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ),
    limsup (fun ℓ ↦ ENNReal.ofReal ((∑ b, gap θ b *
      ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
        Real.log (g.t ℓ))) atTop

end Incognita.BatchedBandits
