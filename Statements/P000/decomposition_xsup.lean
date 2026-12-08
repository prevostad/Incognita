/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEvents

/-! # P000, `lem:decompA`: the decomposition when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:decompA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`; margins `ω_ℓ ∈ (0, 1]`
non-increasing), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constA`]: let `ε, ε' ∈ (0, ε̄]`. For a pair `(ε, ℓ)` and a round `t`,
the plan of `a` is `m_ℓ(ε, t) = K + (1 + ω_ℓ) x_ℓ² log t / D_ε`.
(a) (One batch.) Let `(ε, ℓ)` satisfy the assumptions of Lemma `lem:goodA` (`D_ε > 0`,
`(1 + ω_(ℓ-1)) D_ε ≥ K⁺_ε`), with `ℓ ≥ ℓ₁(ε, ε')`. For every outcome and every
`t ∈ (t_ℓ, t_(ℓ+1)]`,
`N_a(t) ≤ max(N_a(t_ℓ), m_ℓ(ε, t), 2 U_(ℓ+1) 1(𝒢_ℓ(ε)ᶜ)) + (t - t_ℓ) 1(ℱ_ℓ(ε'))`.
(b) (Iteration.) Let `i₀ ≤ j` and accuracies `ε_i ∈ (0, ε̄]`, `i₀ ≤ i ≤ j`, such that each
`(ε_i, i)` satisfies the assumptions of (a). Let `M̄ ≥ m_i(ε_i, t_(i+1))` for `i₀ ≤ i < j`, and
`Y_j = max_(i₀ ≤ i ≤ j) 2 U_(i+1) 1(𝒢_i(ε_i)ᶜ)`. Then for every `t ∈ (t_j, t_(j+1)]`,
`N_a(t) ≤ t_(i₀) + max(M̄, m_j(ε_j, t)) + Y_j + ∑_(i=i₀)^j B_(i+1) 1(ℱ_i(ε'))`.
Here `D_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`, `K⁺_ε = 𝒦_inf(ν_a, m⋆ + ε) + 2ε`, `B_k = t_k - t_(k-1)`,
`ℓ₁(ε, ε')` is the rank of [INC-P000, Definition `def:ranksA`], and `𝒢_ℓ(ε)`, `ℱ_ℓ(ε)` are the good
and failure events of [INC-P000, Definition `def:evA`] on the reward stacks.

Differences of form with the paper:
* Arms, grid, instance, the constants, the rank `ℓ_A`, the levels `z_k` (`hz`), the reward stacks
  and the run of HY on them as in `Incognita.Statements.P000.leader_xsup`; `D_ε` is the function
  `Dε` with its defining equation (`hDε`); `K⁺_ε` is written out; `𝒢_ℓ(ε)` and `ℱ_ℓ(ε)` are
  `Incognita.BatchedBandits.EvA.good` and `EvA.fail` with `m₂ = m⋆ - Δ`, the net sizes `U_k`, the
  levels `z_k` and the count threshold `u_ℓ(ε) = log t_(ℓ-2) / κ(m⋆ + ε)` written out.
* `ε'` is a hypothesis of the statement; `ε` and `ℓ` (item (a)), `i₀`, `j`, the accuracies
  `ε_i` (`εs i`), `M̄` and `Y_j` (item (b)) are quantified in each item, after the outcome.
* "`ℓ ≥ ℓ₁(ε, ε')`" is "some `l1 ≥ lA + 3` from which (T1)–(T4) hold at `(ε, ε')` has `l1 ≤ ℓ`"
  (equivalent: `ℓ₁` is the least such `l1` for `lA = ℓ_A`, and the conditions at every `ℓ' ≥ l1`
  are upward closed in `l1`); (T1)–(T4) are written out as in
  `Incognita.Statements.P000.counts_xsup`.
* The indicators are `Set.indicator` of the events (sets of outcomes of the stacks) at the outcome
  `X`; `Y_j` is any upper bound `Yb` of the terms `2 U_(i+1) 1(𝒢_i(ε_i)ᶜ)`, `i₀ ≤ i ≤ j`
  (equivalent to `Y_j` being their maximum: the maximum is such a bound, and a larger bound gives a
  weaker conclusion), as `M̄` is any bound of the plans. The paper's rounds are kept (`N_a(t)` is
  `pullCount A a t ω`), the sums are over `Finset.Icc i₀ j`, `K = Fintype.card α`, and the
  inequalities are in `ℝ`. -/
theorem Incognita.Statements.P000.decomposition_xsup {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    (Dε : ℝ → ℝ) (hDε : ∀ e, Dε e = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
      (ν a) (ms - 2 * e)).toReal - e)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε' : ℝ} (hε' : 0 < ε') (hε'b_le : ε' ≤ εb) :
    -- (a) one batch
    (∀ ε ∈ Set.Ioc (0 : ℝ) εb, 0 < Dε ε → ∀ ℓ : ℕ,
      (∃ l1 : ℕ, lA + 3 ≤ l1 ∧ l1 ≤ ℓ ∧ ∀ ℓ' : ℕ, l1 ≤ ℓ' →
        -- (T1)
        1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
        -- (T2)
        2 * (2 * x) ^ 3 ≤ Dε ε * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
        -- (T3)
        2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
        w₀ * Real.log (1 / (1 - (ms + εb))) ≤
          ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
        -- (T4)
        (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
          g.netSize β (ℓ' + 1)) →
      (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε)).toReal +
          2 * ε ≤ (1 + ωs (ℓ - 1)) * Dε ε →
      ∀ t : ℕ, g.t ℓ < t → t ≤ g.t (ℓ + 1) →
        (Learning.pullCount A a t ω : ℝ) ≤
          max (max (Learning.pullCount A a (g.t ℓ) ω : ℝ)
              (Fintype.card α + (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log t / Dε ε))
            ((Incognita.BatchedBandits.EvA.good ν as a ms (ms - Δ) ε (Dε ε)
              (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))
              (fun k ↦ (g.netSize β k : ℝ)) z ℓ)ᶜ.indicator
                (fun _ ↦ (2 * g.netSize β (ℓ + 1) : ℝ)) X) +
          (Incognita.BatchedBandits.EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ))
            z ℓ).indicator (fun _ ↦ (t : ℝ) - g.t ℓ) X) ∧
    -- (b) iteration
    (∀ (i₀ j : ℕ) (εs : ℕ → ℝ), i₀ ≤ j →
      (∀ i ∈ Finset.Icc i₀ j, εs i ∈ Set.Ioc (0 : ℝ) εb ∧ 0 < Dε (εs i) ∧
        (∃ l1 : ℕ, lA + 3 ≤ l1 ∧ l1 ≤ i ∧ ∀ ℓ' : ℕ, l1 ≤ ℓ' →
          -- (T1)
          1 ≤ Real.log (1 / (1 - (ms + εs i))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
          -- (T2)
          2 * (2 * x) ^ 3 ≤ Dε (εs i) * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
          -- (T3)
          2 * w₀ ≤ min (εs i) ε' * g.netSize β (ℓ' - 2) ∧
          w₀ * Real.log (1 / (1 - (ms + εb))) ≤
            εs i * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
          -- (T4)
          (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
            g.netSize β (ℓ' + 1)) ∧
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + εs i)).toReal +
          2 * εs i ≤ (1 + ωs (i - 1)) * Dε (εs i)) →
      ∀ Mb : ℝ, (∀ i ∈ Finset.Ico i₀ j,
        Fintype.card α + (1 + ωs i) * g.ratio i ^ 2 * Real.log (g.t (i + 1)) / Dε (εs i) ≤ Mb) →
      ∀ Yb : ℝ, (∀ i ∈ Finset.Icc i₀ j,
        (Incognita.BatchedBandits.EvA.good ν as a ms (ms - Δ) (εs i) (Dε (εs i))
          (Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + εs i))))
          (fun k ↦ (g.netSize β k : ℝ)) z i)ᶜ.indicator
            (fun _ ↦ (2 * g.netSize β (i + 1) : ℝ)) X ≤ Yb) →
      ∀ t : ℕ, g.t j < t → t ≤ g.t (j + 1) →
        (Learning.pullCount A a t ω : ℝ) ≤ g.t i₀ +
          max Mb (Fintype.card α + (1 + ωs j) * g.ratio j ^ 2 * Real.log t / Dε (εs j)) + Yb +
          ∑ i ∈ Finset.Icc i₀ j,
            (Incognita.BatchedBandits.EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ))
              z i).indicator (fun _ ↦ ((g.t (i + 1) : ℝ) - g.t i)) X) := by
  sorry
