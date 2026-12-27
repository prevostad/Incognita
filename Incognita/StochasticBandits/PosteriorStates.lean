/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import LMLExplore.EValues.Merging.Exchangeable

/-! # Invariant policies, posterior states and leaders of the limit game

The objects of [INC-P017, Definitions `def:invariant`, `def:bayes`, `def:state`, `def:leaders` and
`def:excursion`]: what a limit policy knows when the average of the means is unknown, the posterior
means of the arms for a prior on the centred instances, and the arms that lead.

## Main definitions

* `IsInvariantPolicy α Q`, `invariantFiltration α`: the set `𝒲^inv` of the limit policies that are
  invariant by translation, and the σ-algebras `𝒥_u` of the invariant events.
* `empiricalMean u ω`, `invariantLikelihood g u ω`: `X̄(u)` and the likelihood `Λ_g(u)` when the
  average of the means is unknown.
* `IsExchangeablePrior ρ`, `invariantBayesValue α ρ`, `scaledPrior t ρ`: exchangeable measures on
  `S = {g | ∑_k g_k = 0}`, the Bayes value `b(ρ)`, and `ρ_t`.
* `stateSpace α`, `pathState u ω`, `clockMean g s`, `stateLikelihood g s`: the states `(y, a)`, the
  state `st(u)` of a path, `ḡ`, and `Λ_g(s)`.
* `postMean ρ t s k`, `postDispersion ρ t s k`, `leaders ρ s`, `oneLeaderTimes ρ ω`: `m_k(t, s)`,
  `q_k(t, s)`, the leaders at `s`, and the set `𝒪` whose components are the excursions.

The checks of AGENTS.md §6.4 are in `Incognita.StochasticBandits.PosteriorStatesChecks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

/-! ### Invariant policies, events and likelihoods -/

section Invariant

variable (α : Type*) [Fintype α]

/-- An **invariant policy**, an element of `𝒲^inv` [INC-P017, Definition `def:invariant`]: a limit
policy `Q` with `𝒯_c Q = Q` for every `c`. It does not change when a constant is subtracted from
all the rewards. -/
structure IsInvariantPolicy [DecidableEq α] (Q : Measure (Omega α)) : Prop where
  isLimitPolicy : IsLimitPolicy α Q
  translate_eq : ∀ c : ℝ, translate α c Q = Q

/-- The **invariant σ-algebras** `(𝒥_u)_u` [INC-P017, Definition `def:invariant`]: `𝒥_u` is the
σ-algebra of the events `F ∈ 𝓕_u` with `Φ_c⁻¹(F) = F` for all `c ∈ ℝ`. The paper's events are
subsets of `Ω = C₀([0, 1], ℝ^K) × 𝒜`, so the invariance is asked at the points of `Ω` only:
`Φ_c ω ∈ F ↔ ω ∈ F` when `X(0) = 0` and `τ` is a clock. Asked at every pair of paths, it would
exclude events of `Λ_g(u)` and `st(u)`, which are not invariant where `∑_k τ_k(u) ≠ u`. The paper
uses `𝒥_u` for `u ∈ (0, 1]`. -/
def invariantFiltration : Filtration I (inferInstance : MeasurableSpace (Omega α)) where
  seq u :=
    { MeasurableSet' := fun F ↦ MeasurableSet[filtration α u] F ∧
        ∀ (c : ℝ) (ω : Omega α), ω.1 0 = 0 → ω.2 ∈ allocations α → (shiftMap α c ω ∈ F ↔ ω ∈ F)
      measurableSet_empty := ⟨@MeasurableSet.empty _ (filtration α u), fun _ _ _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun F hF ↦ ⟨@MeasurableSet.compl _ F (filtration α u) hF.1,
        fun c ω h0 hω ↦ not_congr (hF.2 c ω h0 hω)⟩
      measurableSet_iUnion := fun F hF ↦
        ⟨@MeasurableSet.iUnion _ _ (filtration α u) _ F fun i ↦ (hF i).1, fun c ω h0 hω ↦ by
          simp only [Set.mem_iUnion, (hF _).2 c ω h0 hω]⟩ }
  mono' _ _ huv _ hF := ⟨(filtration α).mono huv _ hF.1, hF.2⟩
  le' u _ hF := (filtration α).le u _ hF.1

variable {α}

/-- The **empirical mean of all the rewards**, `X̄(u) = u⁻¹ ∑_k X_k(u)` [INC-P017, Definition
`def:invariant`], for `u ∈ (0, 1]`. -/
noncomputable def empiricalMean (u : I) (ω : Omega α) : ℝ := (u : ℝ)⁻¹ * ∑ k, ω.1 u k

/-- The **likelihood when the average of the means is unknown** [INC-P017, Definition
`def:invariant`, `(eq:Lambda)`]: `Λ_g(u) = exp(∑_k g_k (X_k - τ_k X̄) - ½ [∑_k τ_k g_k² -
u⁻¹ (∑_k τ_k g_k)²])(u)`, for `u ∈ (0, 1]`. -/
noncomputable def invariantLikelihood (g : α → ℝ) (u : I) (ω : Omega α) : ℝ :=
  Real.exp (∑ k, g k * (ω.1 u k - ω.2 u k * empiricalMean u ω) -
    (∑ k, ω.2 u k * g k ^ 2 - (u : ℝ)⁻¹ * (∑ k, ω.2 u k * g k) ^ 2) / 2)

end Invariant

/-! ### Priors -/

section Priors

variable {α : Type*} [Fintype α]

/-- An **exchangeable measure on `S = {g | ∑_k g_k = 0}`** [INC-P017, Definition `def:bayes`]: a
measure `ρ` on `ℝ^K` carried by `S` and invariant by the permutations of the coordinates, that is
in LMLExplore's `ProbabilityTheory.exchangeableLaws`. -/
structure IsExchangeablePrior (ρ : Measure (α → ℝ)) : Prop where
  ae_sum_eq_zero : ∀ᵐ g ∂ρ, ∑ k, g k = 0
  mem_exchangeableLaws : ρ ∈ exchangeableLaws

/-- The permutations of the coordinates preserve an exchangeable measure on `S`. -/
lemma IsExchangeablePrior.map_perm {ρ : Measure (α → ℝ)} (hρ : IsExchangeablePrior ρ)
    (e : Equiv.Perm α) : ρ.map (fun g k ↦ g (e k)) = ρ :=
  ProbabilityTheory.mem_exchangeableLaws.1 hρ.mem_exchangeableLaws e

variable (α) in
/-- The **Bayes value over the invariant policies**, `b(ρ) = min_{Q ∈ 𝒲^inv} ∫ r_1(Q, g) ρ(dg)`
[INC-P017, Definition `def:bayes`], in `ℝ≥0∞`, written as an infimum. -/
noncomputable def invariantBayesValue [DecidableEq α] (ρ : Measure (α → ℝ)) : ℝ≥0∞ :=
  ⨅ (Q : Measure (Omega α)) (_ : IsInvariantPolicy α Q), ∫⁻ g, risk α Q g ∂ρ

omit [Fintype α] in
/-- The **prior at the scale of the time `t`** [INC-P017, Definition `def:bayes`]: `ρ_t` is the
image of `ρ` by `g ↦ g / √t`, for `t > 0`. -/
noncomputable def scaledPrior (t : ℝ) (ρ : Measure (α → ℝ)) : Measure (α → ℝ) :=
  ρ.map fun g ↦ (√t)⁻¹ • g

end Priors

/-! ### States, posterior means and leaders -/

section States

variable {α : Type*} [Fintype α]

variable (α) in
/-- The **states** [INC-P017, Definition `def:state`]: the pairs `s = (y, a)` with `∑_k y_k = 0`,
`a_k > 0` for every `k`, and `|a| = ∑_k a_k ≤ 1`. -/
def stateSpace : Set ((α → ℝ) × (α → ℝ)) :=
  {s | ∑ k, s.1 k = 0 ∧ (∀ k, 0 < s.2 k) ∧ ∑ k, s.2 k ≤ 1}

/-- The **state at time `u`** of a path, `st(u) = ((X_k - τ_k X̄)_k, τ)(u)` [INC-P017, Definition
`def:state`]. It is a state when `u > 0` and all the clocks are positive at `u`
(`pathState_mem_stateSpace`). -/
noncomputable def pathState (u : I) (ω : Omega α) : (α → ℝ) × (α → ℝ) :=
  (fun k ↦ ω.1 u k - ω.2 u k * empiricalMean u ω, ω.2 u)

/-- The mean `ḡ = |a|⁻¹ ∑_k a_k g_k` of `g` for the clocks of the state `s = (y, a)` [INC-P017,
Definition `def:state`]. -/
noncomputable def clockMean (g : α → ℝ) (s : (α → ℝ) × (α → ℝ)) : ℝ :=
  (∑ k, s.2 k)⁻¹ * ∑ k, s.2 k * g k

/-- The **likelihood at a state** `s = (y, a)` [INC-P017, Definition `def:state`,
`(eq:state-lik)`]: `Λ_g(s) = exp(∑_k g_k y_k - ½ ∑_k a_k (g_k - ḡ)²)`. -/
noncomputable def stateLikelihood (g : α → ℝ) (s : (α → ℝ) × (α → ℝ)) : ℝ :=
  Real.exp (∑ k, g k * s.1 k - (∑ k, s.2 k * (g k - clockMean g s) ^ 2) / 2)

/-- The **posterior mean** of the arm `k` at the state `s`, for the prior `ρ_t`, up to a positive
factor common to the arms [INC-P017, Definition `def:state`]: `m_k(t, s) = ∫ g_k Λ_g(s) ρ_t(dg)`.
The paper takes for `ρ` the limit of the least favourable priors [INC-P017, Lemma `lem:prior`],
which is finite; the integral then converges at every state [INC-P017, Lemma `lem:gauss`]. -/
noncomputable def postMean (ρ : Measure (α → ℝ)) (t : ℝ) (s : (α → ℝ) × (α → ℝ)) (k : α) : ℝ :=
  ∫ g, g k * stateLikelihood g s ∂scaledPrior t ρ

/-- The **posterior dispersion** of the arm `k` around `ḡ` at the state `s`, for the prior `ρ_t`,
up to the same factor [INC-P017, Definition `def:state`]:
`q_k(t, s) = ∫ (g_k - ḡ)² Λ_g(s) ρ_t(dg)`. -/
noncomputable def postDispersion (ρ : Measure (α → ℝ)) (t : ℝ) (s : (α → ℝ) × (α → ℝ)) (k : α) :
    ℝ :=
  ∫ g, (g k - clockMean g s) ^ 2 * stateLikelihood g s ∂scaledPrior t ρ

/-- The **leaders** at a state `s = (y, a)` [INC-P017, Definition `def:leaders`]: the arms `k` that
maximise the posterior mean `m_k(|a|, s)`. They are LMLExplore's leaders for the losses
`-m_k(|a|, s)` (`coe_leaders_neg_postMean`). The state is a **tie** when there are at least two
leaders, `(leaders ρ s).Nontrivial`. -/
def leaders (ρ : Measure (α → ℝ)) (s : (α → ℝ) × (α → ℝ)) : Set α :=
  {k | ∀ j, postMean ρ (∑ i, s.2 i) s j ≤ postMean ρ (∑ i, s.2 i) s k}

/-- The set `𝒪` of the times `u ∈ (0, 1)` at which the path has exactly one leader [INC-P017,
Definition `def:excursion`]. When it is open, its connected components are the **excursions**. -/
def oneLeaderTimes (ρ : Measure (α → ℝ)) (ω : Omega α) : Set I :=
  {u | 0 < u ∧ u < 1 ∧ ∃ k, leaders ρ (pathState u ω) = {k}}

end States

end Incognita.StochasticBandits.LimitGame
