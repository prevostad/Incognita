/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEvents

/-! # P000, `lem:goodhigh`: good high batches when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:goodhigh`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constC`]: let `ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)`. Let `S_hi,j` be the set of
the `(δ, j)`-high batches of `{2, …, j - 1}`, and
`S_go,j = {i ∈ S_hi,j : N_(ĉ_(i-1))(t_(i-1)) ≥ u_j}` the high batches whose leader was already well
observed. Then:
* `|S_hi,j| ≥ M_ε + K + 2`, and every `i ∈ S_hi,j` has `N_(ĉ_(i-1))(t_i) ≥ t_j^(1-δ) ≥ u_j`;
* `|S_go,j| ≥ M_ε + 2`;
* outside `𝒟_j`, `m̃⋆_(i-1) ≤ m_(ĉ_(i-1)) + ε` for every `i ∈ S_go,j`.
Here `ĉ_k` is the leader of HY at `t_k` and `m̃⋆_k` its pseudo-mean (Definition `def:hy`); batch
`i` is `(δ, j)`-high if `Λ_i ≥ (1 - δ) log t_j` (Definition `def:high`), with the water level
`Λ_i = min_c (N_c(t_i) K̃_(i-1)(c) / x_(i-1)² + log N_c(t_i))` (Definition `def:water`);
`u_j = (1 + η₀) log t_j / (2ε²)` and `M_ε` are those of Definition `def:constC`;
`𝒟_j = {∃ c, ∃ n ≥ u_j : |m̂_(c,n) - m_c| > ε}` is the event of [INC-P000, Definition `def:evC`]
on the reward stacks; and `ℓ₀(ε) = max(ℓ₀'(ε), ℓ_(1,0)(ε), ℓ_y(ε), ℓ_W)` is the rank of
[INC-P000, Definition `def:ranksC`].

Differences of form with the paper:
* Arms, grid, parameters and runs as in `Incognita.Statements.P000.low_batches_mass`; the instance,
  `m⋆` (`ms`), `Δ` (so `m₂ = ms - Δ`), `d_a` (`da`), the tilt `θ` of Lemma `lem:theta` for `ν_a`
  and the constants `c_θ`, `ε_θ`, `c⋆` (`cs`), `ε₀`, `η₀`, `δ` as in
  `Incognita.Statements.P000.constants_xone` (every choice of the tilt, the constants given by
  their defining equations). `M_ε` is the natural number `Me` with its defining equation (`hMe`,
  the paper's `max(1, ⌈…⌉)`, which is `≥ 1`).
* The reward stacks and the run of HY on them as in `Incognita.Statements.P000.leader_xsup`: one
  outcome `X : α → ℕ → ℝ` with values in `[0, 1]` (`X c k` the reward of the `(k+1)`-th pull of
  `c`), and a run whose reward at the round `n` is the next value of the stack of the pulled arm
  (`hXY`). The lemma is deterministic ("outside `𝒟_j`" is a statement about the outcome), so it
  is stated for every outcome and every run on it.
* `𝒟_j` is the complement of `Incognita.BatchedBandits.EvA.accurate ν ε (2 u_j)`: the counts
  `n ≥ 1` with `2 u_j ≤ 2n`. The paper's `n` ranges over the counts at which `m̂_(c,n)` is defined
  (`n ≥ 1`); `u_j ≥ 1` anyway here (Lemma `lem:constC`(a)).
* "`j ≥ ℓ₀(ε)`" is written with the four ranks unfolded. `j ≥ ℓ₀'(ε)` is the condition of
  Lemma `lem:constC`(a) on `log t_j` (`hj₀`; `ℓ₀'(ε)` is the first rank where it holds, and it
  holds from there on). `j ≥ ℓ_y(ε)` is `(1 + ω_(j'-1)) x_(j'-1)² ≤ 1 + ε` for every `j' ≥ j`
  (`hjy`; `j ≥ 2` follows from `j ≥ ℓ_W ≥ 2`). `j ≥ ℓ_W` is written, as in `low_batches_mass`, for
  every `lW ≥ 2` from which the three conditions of Definition `def:water` hold (`hW`) and
  `lW ≤ j`. `j ≥ ℓ_(1,0)(ε)` is written for every rank `l10` with the property that Lemma
  `lem:levelC` gives for `g = δ` and `m' = M_ε + K + 2` (`hl10`: for every `w₀' ≥ 0`, every
  margins in the setting, every run of HY on `Ω` and every `L ≥ l10`, at least `M_ε + K + 2`
  batches of `{2, …, L - 1}` are `(δ, L)`-high, written as in
  `Incognita.Statements.P000.many_high_batches`) and `l10 ≤ j`. Each is equivalent to the paper's
  condition, the paper's ranks being the least ones with these properties.
* The water level is written as in `Incognita.Statements.P000.water_level_lift` (an infimum over
  the arms in `EReal`); `S_hi,j` and `S_go,j` are the finite sets `Shi`, `Sgo` with their defining
  equations (filters of `Finset.Ico 2 j`). The statistics at `t_k` are those of HY on the history
  of the rounds before `t_k`, with the cutoff `g.t k`: the leader `HY.leader`, the pseudo-mean
  `HY.pseudoMean`; `m_c` is `∫ y, id y ∂(ν c)`; `t_j^(1-δ)` is a real power. -/
theorem Incognita.Statements.P000.good_high_batches_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j)
    (Shi Sgo : Finset ℕ)
    (hShi : Shi = (Finset.Ico 2 j).filter fun i ↦
      (((1 - δ) * Real.log (g.t j) : ℝ) : EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
              (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal)))
    (hSgo : Sgo = Shi.filter fun i ↦ (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤
      Learning.pullCount A (Incognita.BatchedBandits.HY.leader w₀
        (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) (g.t (i - 1)) ω) :
    -- `|S_hi,j| ≥ M_ε + K + 2`, and the leaders of the high batches are well observed
    (Me + Fintype.card α + 2 ≤ Shi.card ∧
      (∀ i ∈ Shi, (g.t j : ℝ) ^ (1 - δ) ≤
        Learning.pullCount A (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) (g.t i) ω) ∧
      (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.t j : ℝ) ^ (1 - δ)) ∧
    -- `|S_go,j| ≥ M_ε + 2`
    Me + 2 ≤ Sgo.card ∧
    -- outside `𝒟_j`, the leaders of the good high batches are accurate
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      ∀ i ∈ Sgo, Incognita.BatchedBandits.HY.pseudoMean w₀
          (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
          (Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1))) ≤
        ∫ y, id y ∂(ν (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1)))) + ε) := by
  sorry
