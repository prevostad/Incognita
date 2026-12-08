/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEvents

/-! # P000, `lem:leaderA`: the leader when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:leaderA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`; margins `ω_ℓ ∈ (0, 1]`
non-increasing), with `ν ∈ 𝒫`, an optimal arm `a⋆` and the constants `ε̄`, `η_g` of
[INC-P000, Definition `def:constA`]: let `ε ∈ (0, ε̄]` and `ℓ ≥ ℓ_A` with `2w₀ ≤ ε U_ℓ`. On
`𝒜_(ℓ-1) ∩ 𝒜_ℓ ∩ 𝒱_ℓᶜ ∩ Π_ℓᶜ`:
(i) some optimal arm lies in `W_ℓ`, the reference `r_ℓ` is optimal, and
`m⋆ - 2ε ≤ μ̂_ℓ ≤ m⋆ + ε`;
(ii) every sub-optimal `c` has `m̂_c(t_ℓ) < m⋆ - 3ε`, hence `K̃_ℓ(c) ≥ K̂_ℓ(c) ≥ ε²/8`;
(iii) the leader `ĉ_ℓ` is optimal.
Moreover, on `𝒜_(ℓ-1)` alone, `μ̂_(ℓ-1) ≤ m⋆ + ε`.
Here `𝒜`, `𝒱`, `Π` are the events of [INC-P000, Definition `def:evA`] on the reward stacks, with
`z_ℓ = h̄_(ℓ-1) - w₀ κ(m⋆ + ε̄)`, `h̄_k = (1 - γ_k) x_(k-1)² log t_k` and `m₂ = m⋆ - Δ`;
`W_ℓ = {c : N_c(t_ℓ) ≥ U_ℓ / 2}`, and `r_ℓ`, `μ̂_ℓ`, `K̂_ℓ`, `ĉ_ℓ`, `K̃_ℓ` are the reference, the
test level, the test divergences, the leader and the IMED divergences of HY at `t_ℓ`
(Definition `def:hy`); `m̂_c(t_ℓ) = m̂_(c, N_c(t_ℓ))` (Definition `def:stacks`).

Differences of form with the paper:
* Arms, grid, instance, `m⋆` (`ms`), `Δ`, the tilts `θc` of Lemma `lem:theta` for the sub-optimal
  arms, the constants `ε̄` (`εb`), `η_g` (`ηg`) and the rank `ℓ_A` as in
  `Incognita.Statements.P000.threshold_xsup` (every choice of the tilts; the statement is made for
  every `lA ≥ 5` with the property of `ℓ_A` and every `ℓ ≥ lA`, equivalent since `ℓ_A` is the
  least such `lA`). An optimal arm `a⋆` is `as` with `Bandits.gap ν as = 0`; "optimal" is
  `Bandits.gap ν c = 0` and "sub-optimal" `0 < Bandits.gap ν c`.
* The reward stacks (Definition `def:stacks`; Lemma `lem:stacks`: the bandit is built from them) are
  one outcome `X : α → ℕ → ℝ` with values in `[0, 1]`, `X c k` the reward of the `(k+1)`-th pull of
  `c`; the run of HY on them is a trajectory `(O, A, Y)` at `ω` as in
  `Incognita.Statements.P000.threshold_xsup`, whose reward at the round `n` (from `0`) is the next
  value of the stack of the pulled arm: `Y n ω = X (A n ω) (N_(A n ω)(n))` with `N` LML's
  `pullCount` (`hXY`; then `Y n ω ∈ [0, 1]`). The paper fixes such an outcome and argues on it ("on
  the event"), so the lemma is stated for every outcome and every run on it, with the events as
  sets of outcomes (`Incognita.BatchedBandits.EvA`); `𝒱^c`, `Π^c` are complements.
* The level `z_ℓ` is the sequence `z` with its defining equation (`hz`), `U_k` is
  `g.netSize β k` (cast to `ℝ`). The statistics at `t_k` are those of HY on the history of the
  rounds before `t_k`, `Learning.history O A Y (g.t k) ω`, with the cutoff `g.t k`, as in
  `Incognita.Statements.P000.batch_structure_xsup`; `c ∈ W_ℓ` is `U_ℓ ≤ 2 N_c(t_ℓ)`;
  `m̂_c(t_ℓ)` is the mean of the first `N_c(t_ℓ)` values of the stack of `c`; the divergences
  `K̃_ℓ(c)` (`HY.imedKinf`), `K̂_ℓ(c)` (`HY.testKinf` with `U_ℓ`) are in `ℝ≥0∞`, and `ε²/8` is its
  `ENNReal.ofReal`. -/
theorem Incognita.Statements.P000.leader_xsup {α : Type*} [Fintype α] [DecidableEq α]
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
    {as : α} (has : Bandits.gap ν as = 0)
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
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb)
    {ℓ : ℕ} (hℓ : lA ≤ ℓ) (hw : 2 * w₀ ≤ ε * g.netSize β ℓ) :
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 1)) ∩
        Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β ℓ) ∩
        (Incognita.BatchedBandits.EvA.rejectedOpt as (ms - Δ + ε) (z ℓ) (g.netSize β ℓ))ᶜ ∩
        (Incognita.BatchedBandits.EvA.climbs ν ms ε (z ℓ) (g.netSize β ℓ))ᶜ →
      -- (i)
      ((∃ c, Bandits.gap ν c = 0 ∧ g.netSize β ℓ ≤ 2 * Learning.pullCount A c (g.t ℓ) ω) ∧
        Bandits.gap ν (Incognita.BatchedBandits.HY.reference w₀
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)) = 0 ∧
        ms - 2 * ε ≤ Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t ℓ) ω)
          (g.t ℓ) (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω)
            (g.t ℓ) (g.netSize β ℓ)) ∧
        Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ)) ≤ ms + ε) ∧
      -- (ii)
      (∀ c, 0 < Bandits.gap ν c →
        (∑ i ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω), X c i) /
            Learning.pullCount A c (g.t ℓ) ω < ms - 3 * ε ∧
          ENNReal.ofReal (ε ^ 2 / 8) ≤ Incognita.BatchedBandits.HY.testKinf w₀
            (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) c ∧
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
              (g.netSize β ℓ) c ≤
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
              c) ∧
      -- (iii)
      Bandits.gap ν (Incognita.BatchedBandits.HY.leader w₀
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)) = 0) ∧
    -- the last claim
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 1)) →
      Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (ℓ - 1)) ω)
          (g.t (ℓ - 1)) (Incognita.BatchedBandits.HY.reference w₀
            (Learning.history O A Y (g.t (ℓ - 1)) ω) (g.t (ℓ - 1)) (g.netSize β (ℓ - 1))) ≤
        ms + ε) := by
  sorry
