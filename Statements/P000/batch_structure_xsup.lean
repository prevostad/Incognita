/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:structA`: the structure of a batch when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:structA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`; margins `ω_ℓ ∈ (0, 1]`
non-increasing), with `ν ∈ 𝒫` having a sub-optimal arm and the constants `ε̄`, `η_g` of
[INC-P000, Definition `def:constA`]: let `ℓ ≥ ℓ_A - 4`, so that (R2) holds at `ℓ + 1`. For every
run of HY:
(S1) (service) for `c ≠ ĉ_ℓ` and `t ∈ (s_ℓ, t_(ℓ+1)]`, `N_c(t) ≤ max(N_c(s_ℓ), n_{ℓ,c}(t))`; and
`N_c(t_(ℓ+1)) ≥ n_{ℓ,c}(t_(ℓ+1)) - (K - 1)`;
(S2) (the leader is well sampled) `ĉ_ℓ` is pulled at least `U_(ℓ+1)` times in the paced phase, so
`ĉ_ℓ ∈ W_(ℓ+1)`;
(S3) (a poorly sampled arm was rejected) if `c ∉ W_(ℓ+1)`, then `c ≠ ĉ_ℓ`, `c` is rejected at
`t_ℓ`, and `N_c(t_(ℓ+1)) K̂_ℓ(c) ≥ (1 + ω_ℓ) x_ℓ² log t_(ℓ+1)`; in particular `r_ℓ ∈ W_(ℓ+1)`;
(S4) (every arm is explored) if `μ̂_ℓ < 1`, every arm satisfies
`N_c(t_(ℓ+1)) ≥ min(U_(ℓ+1), x_ℓ² log t_(ℓ+1) / κ(μ̂_ℓ))`.
Here `ℓ_A` is the rank of [INC-P000, Definition `def:ranksA`] (written out as in
`Incognita.Statements.P000.ranks_xsup`), `W_j = {c : N_c(t_j) ≥ U_j / 2}` the well-sampled arms,
`ĉ_ℓ`, `r_ℓ`, `μ̂_ℓ`, `K̂_ℓ`, `h_ℓ` and `n_{ℓ,c}` the leader, the reference, the test level, the
test divergences, the threshold and the paced targets at `t_ℓ` (Definition `def:hy`), "rejected"
means `K̂_ℓ(c) > 0` and `N_c(t_ℓ) K̂_ℓ(c) ≥ h_ℓ`, and `κ(μ) = log (1/(1-μ))`.

Differences of form with the paper:
* Arms, grid, instance, the constants and the rank `ℓ_A` as in
  `Incognita.Statements.P000.threshold_xsup`: the statement is made for every `lA ≥ 5` with the
  property of `ℓ_A` (`hlA`) and every `ℓ ≥ lA - 4` (equivalent, since `ℓ_A` is the least such
  `lA`). Runs as in `Incognita.Statements.P000.paced_service` (every sequence of rewards in
  `[0, 1]`, modelling decision 13).
* The leader, the threshold and the targets at `t_ℓ` are given as `L`, `thr`, `tgt` with their
  defining equations (`hL`, `hthr`, `htgt`), as in `paced_service`; the paper's rounds `t` are kept
  (`N_c(t)` is `pullCount A c t ω`, the pulls in the paper's rounds `1, …, t`), the pulls in the
  paced phase `(s_ℓ, t_(ℓ+1)]` are `N(t_(ℓ+1)) - N(s_ℓ)`, and the counts and targets are natural
  numbers (`n - (K - 1)` is the truncated subtraction, equal to the real one since every target is
  at least `K - 1`).
* `c ∈ W_j` is written `U_j ≤ 2 N_c(t_j)`. The reference, the test level and the test divergences
  are `HY.reference w₀ h t_ℓ U_ℓ`, its pseudo-mean and `HY.testKinf w₀ h t_ℓ U_ℓ c` on the history
  `h` of the rounds before `t_ℓ` (in `ℝ≥0∞`); the inequality of (S3) is written in `ℝ≥0∞`.
* (S4) is written without division: `U_(ℓ+1) ≤ N_c(t_(ℓ+1))` or
  `x_ℓ² log t_(ℓ+1) ≤ N_c(t_(ℓ+1)) κ(μ̂_ℓ)`. For `κ(μ̂_ℓ) > 0` this is the paper's inequality; for
  `κ(μ̂_ℓ) = 0` (`μ̂_ℓ = 0`) the paper's quotient `x_ℓ² log t_(ℓ+1) / 0` is `+∞` and its claim is
  `N_c(t_(ℓ+1)) ≥ U_(ℓ+1)`, which is what this form says there, as `x_ℓ² log t_(ℓ+1) > 0` (Lean's
  `y / 0 = 0` would make the paper's form say nothing). -/
theorem Incognita.Statements.P000.batch_structure_xsup {α : Type*} [Fintype α] [DecidableEq α]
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
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : lA - 4 ≤ ℓ)
    (L : α) (hL : L = Incognita.BatchedBandits.HY.leader w₀
      (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ))
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1))))
    (tgt : α → ℕ → ℕ) (htgt : ∀ c t, tgt c t = Incognita.BatchedBandits.HY.target w₀ thr (ωs ℓ)
      (g.ratio ℓ ^ 2) (Real.log t) (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)
      (g.netSize β (ℓ + 1)) c) :
    -- (S1)
    (∀ c, c ≠ L →
      (∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
        Learning.pullCount A c t ω ≤ max (Learning.pullCount A c (g.imedEnd θ ℓ) ω) (tgt c t)) ∧
      tgt c (g.t (ℓ + 1)) - (Fintype.card α - 1) ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω) ∧
    -- (S2)
    (g.netSize β (ℓ + 1) ≤
        Learning.pullCount A L (g.t (ℓ + 1)) ω - Learning.pullCount A L (g.imedEnd θ ℓ) ω ∧
      g.netSize β (ℓ + 1) ≤ 2 * Learning.pullCount A L (g.t (ℓ + 1)) ω) ∧
    -- (S3)
    (∀ c, ¬ g.netSize β (ℓ + 1) ≤ 2 * Learning.pullCount A c (g.t (ℓ + 1)) ω →
      c ≠ L ∧
      (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) c ∧
        ENNReal.ofReal thr ≤ (Learning.pullCount A c (g.t ℓ) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) c) ∧
      ENNReal.ofReal ((1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1))) ≤
        (Learning.pullCount A c (g.t (ℓ + 1)) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) c) ∧
    g.netSize β (ℓ + 1) ≤ 2 * Learning.pullCount A
      (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
        (g.netSize β ℓ)) (g.t (ℓ + 1)) ω ∧
    -- (S4)
    (Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
        (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ)) < 1 →
      ∀ c, (g.netSize β (ℓ + 1) : ℝ) ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω ∨
        g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω *
          Real.log (1 / (1 - Incognita.BatchedBandits.HY.pseudoMean w₀
            (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
              (g.netSize β ℓ))))) := by
  sorry
