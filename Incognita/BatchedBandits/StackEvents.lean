/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf

/-! # The events on the reward stacks when `x > 1`

The events of [INC-P000, Definition `def:evA`], as sets of **outcomes of the reward stacks**
[INC-P000, Definition `def:stacks`]. An outcome is a family `X : α → ℕ → ℝ`: `X c k` is the reward
of the `(k + 1)`-th pull of the arm `c` (indices from `0`, so the paper's `X_(c,k)` is
`X c (k - 1)`). For `n ≥ 1`, the empirical mean of the first `n` values of the stack of `c` is
`m̂_(c,n) = (∑_(i < n) X c i) / n`, and their empirical law is
`ν̂_(c,n) = n⁻¹ ∑_(i < n) δ_(X c i)`, written `(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, δ_(X c i)` (as
in the frozen statements of P000). `𝒦_inf(G, μ)` is LMLExplore's primal
`dInf unitLaws G μ` (the infimum of `KL(G, H)` over the laws `H` on `[0, 1]` of mean `> μ`), as
in every frozen statement of P000.

The thresholds of the events (net sizes `U_ℓ`, levels `z_ℓ`, count thresholds `u_ℓ(ε)`, the
estimates `D_ε` and `𝒦_inf(ν_a, m⋆ + ε) + ε`) are deterministic: they are parameters here, and
the statements that use the events give them their values.

## Main definitions

* `EvA.accurate ν ε U`: `𝒜 = {∀ c, ∀ n ≥ U/2 : |m̂_(c,n) - m_c| ≤ ε}`.
* `EvA.rejectedOpt a r z U`: `𝒱 = {∃ n ∈ [1, U/2) : n 𝒦_inf(ν̂_(a,n), r) ≥ z}` (for the optimal
  arm `a⋆` and the level `m₂ + ε`).
* `EvA.climbs ν m ε z U`: `Π = ⋃_(c : m_c < m⋆) {∃ 1 ≤ n ≤ n' < U/2 : n 𝒦_inf(ν̂_(c,n), m⋆ + ε) ≥ z,
  m̂_(c,n') ≥ m⋆ - 3ε}`.
* `EvA.lowDiv a μ D u`: `ℒ = {∃ N ≥ u : 𝒦_inf(ν̂_(a,N), μ) < D}` (with `μ = m⋆ - 2ε`, `D = D_ε`).
* `EvA.highDiv a μ K u`: `𝒰 = {∃ n ≥ u : 𝒦_inf(ν̂_(a,n), μ) > K}` (with `μ = m⋆ + ε`,
  `K = 𝒦_inf(ν_a, m⋆ + ε) + ε`).
* `EvA.good`, `EvA.fail`: the good event `𝒢_ℓ` and the failure `ℱ_ℓ` built from them.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.BatchedBandits.EvA

variable {α : Type*}

/-- The event `𝒜` of [INC-P000, Definition `def:evA`] (accurate means of the well-sampled counts):
the stacks `X` such that every arm `c` and every count `n ≥ 1` with `n ≥ U / 2` have
`|m̂_(c,n) - m_c| ≤ ε`, where `m̂_(c,n) = (∑_(i < n) X c i) / n` and `m_c` is the mean of `ν c`.
The paper's `𝒜_ℓ` is `accurate ν ε U_ℓ`. -/
def accurate [MeasurableSpace α] (ν : ProbabilityTheory.Kernel α ℝ) (ε U : ℝ) :
    Set (α → ℕ → ℝ) :=
  {X | ∀ c, ∀ n : ℕ, 1 ≤ n → U ≤ 2 * n →
    |(∑ i ∈ Finset.range n, X c i) / n - ∫ y, id y ∂(ν c)| ≤ ε}

/-- The event `𝒱` of [INC-P000, Definition `def:evA`] (an optimal arm wrongly rejected against a
sub-optimal level): the stacks `X` such that some count `n ∈ [1, U/2)` of the arm `a` has
`n 𝒦_inf(ν̂_(a,n), r) ≥ z`, the empirical law `ν̂_(a,n)` of the first `n` values of its stack. The
paper's `𝒱_ℓ` is `rejectedOpt a⋆ (m₂ + ε) z_ℓ U_ℓ`. -/
def rejectedOpt (a : α) (r z U : ℝ) : Set (α → ℕ → ℝ) :=
  {X | ∃ n : ℕ, 1 ≤ n ∧ 2 * (n : ℝ) < U ∧
    ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X a i)) r}

/-- The event `Π` of [INC-P000, Definition `def:evA`] (a rejected sub-optimal arm whose mean
climbs): the stacks `X` such that some arm `c` of mean `m_c < m` and some counts
`1 ≤ n ≤ n' < U/2` have `n 𝒦_inf(ν̂_(c,n), m + ε) ≥ z` and `m̂_(c,n') ≥ m - 3ε`. The paper's `Π_ℓ`
is `climbs ν m⋆ ε z_ℓ U_ℓ`. -/
def climbs [MeasurableSpace α] (ν : ProbabilityTheory.Kernel α ℝ) (m ε z U : ℝ) :
    Set (α → ℕ → ℝ) :=
  {X | ∃ c, ∫ y, id y ∂(ν c) < m ∧ ∃ n n' : ℕ, 1 ≤ n ∧ n ≤ n' ∧ 2 * (n' : ℝ) < U ∧
    ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X c i)) (m + ε) ∧
    m - 3 * ε ≤ (∑ i ∈ Finset.range n', X c i) / n'}

/-- The event `ℒ` of [INC-P000, Definition `def:evA`] (low empirical divergence of `a`): the
stacks `X` such that some count `N ≥ u` has `𝒦_inf(ν̂_(a,N), μ) < D`. The paper's `ℒ_ℓ` is
`lowDiv a (m⋆ - 2ε) D_ε u_ℓ(ε)`. -/
def lowDiv (a : α) (μ D u : ℝ) : Set (α → ℕ → ℝ) :=
  {X | ∃ N : ℕ, u ≤ N ∧ LMLExplore.Bandits.dInf unitLaws
    ((N : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range N, Measure.dirac (X a i)) μ < ENNReal.ofReal D}

/-- The event `𝒰` of [INC-P000, Definition `def:evA`] (high empirical divergence of `a`): the
stacks `X` such that some count `n ≥ u` has `𝒦_inf(ν̂_(a,n), μ) > K`. The paper's `𝒰_ℓ` is
`highDiv a (m⋆ + ε) (𝒦_inf(ν_a, m⋆ + ε) + ε) u_ℓ(ε)`. -/
def highDiv (a : α) (μ : ℝ) (K : ℝ≥0∞) (u : ℝ) : Set (α → ℕ → ℝ) :=
  {X | ∃ n : ℕ, u ≤ n ∧ K < LMLExplore.Bandits.dInf unitLaws
    ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X a i)) μ}

/-- The good event `𝒢_ℓ(ε)` of [INC-P000, Definition `def:evA`]:
`𝒜_(ℓ-2) ∩ 𝒜_(ℓ-1) ∩ 𝒜_ℓ ∩ 𝒱_(ℓ-1)ᶜ ∩ 𝒱_ℓᶜ ∩ Π_(ℓ-1)ᶜ ∩ Π_ℓᶜ ∩ ℒ_ℓᶜ ∩ 𝒰_ℓᶜ`, for an instance `ν`
with largest mean `m⋆` and second mean `m₂`, an optimal arm `a⋆`, the arm `a`, the accuracy `ε`,
the estimate `D = D_ε`, the count threshold `u = u_ℓ(ε)`, the net sizes `U k = U_k` and the levels
`z k = z_k`. -/
noncomputable def good [MeasurableSpace α] (ν : ProbabilityTheory.Kernel α ℝ) (as a : α)
    (ms m₂ ε D u : ℝ) (U z : ℕ → ℝ) (ℓ : ℕ) : Set (α → ℕ → ℝ) :=
  accurate ν ε (U (ℓ - 2)) ∩ accurate ν ε (U (ℓ - 1)) ∩ accurate ν ε (U ℓ) ∩
    (rejectedOpt as (m₂ + ε) (z (ℓ - 1)) (U (ℓ - 1)))ᶜ ∩ (rejectedOpt as (m₂ + ε) (z ℓ) (U ℓ))ᶜ ∩
    (climbs ν ms ε (z (ℓ - 1)) (U (ℓ - 1)))ᶜ ∩ (climbs ν ms ε (z ℓ) (U ℓ))ᶜ ∩
    (lowDiv a (ms - 2 * ε) D u)ᶜ ∩
    (highDiv a (ms + ε)
      (LMLExplore.Bandits.dInf unitLaws (ν a) (ms + ε) + ENNReal.ofReal ε) u)ᶜ

/-- The failure event `ℱ_ℓ(ε) = 𝒜_(ℓ-1)ᶜ ∪ 𝒜_ℓᶜ ∪ 𝒱_ℓ ∪ Π_ℓ` of [INC-P000, Definition `def:evA`],
with the notation of `EvA.good`. -/
def fail [MeasurableSpace α] (ν : ProbabilityTheory.Kernel α ℝ) (as : α) (ms m₂ ε : ℝ)
    (U z : ℕ → ℝ) (ℓ : ℕ) : Set (α → ℕ → ℝ) :=
  (accurate ν ε (U (ℓ - 1)))ᶜ ∪ (accurate ν ε (U ℓ))ᶜ ∪ rejectedOpt as (m₂ + ε) (z ℓ) (U ℓ) ∪
    climbs ν ms ε (z ℓ) (U ℓ)

end Incognita.BatchedBandits.EvA
