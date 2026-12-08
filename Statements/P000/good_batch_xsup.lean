/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEvents

/-! # P000, `lem:goodA`: a good batch when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:goodA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`; margins `ω_ℓ ∈ (0, 1]`
non-increasing), with `ν ∈ 𝒫`, an optimal arm `a⋆`, a sub-optimal arm `a` and the constants of
[INC-P000, Definition `def:constA`]: let `ε ∈ (0, ε̄]` with `D_ε > 0`, let `ℓ ≥ ℓ₁(ε, ε')` for
some `ε' ∈ (0, ε̄]`, and assume `(1 + ω_(ℓ-1)) D_ε ≥ K⁺_ε`. On `𝒢_ℓ(ε)`:
* `ĉ_(ℓ-1)` and `ĉ_ℓ` are optimal;
* `a` is rejected at `t_ℓ`, and `K̂_ℓ(a) ≥ D_ε`;
* for every round `t ∈ (t_ℓ, t_(ℓ+1)]`,
  `N_a(t) ≤ max(N_a(t_ℓ), K + (1 + ω_ℓ) x_ℓ² log t / D_ε)`.
Here `D_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`, `K⁺_ε = 𝒦_inf(ν_a, m⋆ + ε) + 2ε`, `ĉ_k` is the leader of HY
at `t_k`, `K̂_ℓ` the test divergences at `t_ℓ`, "rejected" means `K̂_ℓ(a) > 0` and
`N_a(t_ℓ) K̂_ℓ(a) ≥ h_ℓ` with the threshold `h_ℓ` (Definition `def:hy`), and `𝒢_ℓ(ε)` is the good
event of [INC-P000, Definition `def:evA`] on the reward stacks.

Differences of form with the paper:
* Arms, grid, instance, the constants, the rank `ℓ_A`, the reward stacks and the run of HY on them
  as in `Incognita.Statements.P000.leader_xsup`; the rank `ℓ₁(ε, ε')` unfolded as in
  `Incognita.Statements.P000.counts_xsup` (every `l1 ≥ lA + 3` from which (T1)–(T4) hold, every
  `ℓ ≥ l1`).
* `D_ε` is the variable `D` with its defining equation (`hDdef`, the `toReal` of the primal
  `dInf unitLaws (ν a) (m⋆ - 2ε)`); `K⁺_ε` is written out. `𝒢_ℓ(ε)` is
  `Incognita.BatchedBandits.EvA.good` with `m₂ = m⋆ - Δ`, the count threshold
  `u_ℓ(ε) = log t_(ℓ-2) / κ(m⋆ + ε)` written out, the net sizes `U_k` and the levels `z_k` (with its
  defining equation `hz`, as in `leader_xsup`).
* The leader at `t_k` is `HY.leader` on the history of the rounds before `t_k`, the test divergence
  `HY.testKinf` with `U_ℓ` (in `ℝ≥0∞`); the threshold `h_ℓ` is `thr` with its defining equation
  (`hthr`, as in `Incognita.Statements.P000.batch_structure_xsup`). "`a` is rejected" is written
  `0 < K̂_ℓ(a) ∧ ofReal h_ℓ ≤ N_a(t_ℓ) K̂_ℓ(a)` (it is a statement about `a ≠ ĉ_ℓ`, which the first
  point gives).
* The paper's rounds are kept: `N_a(t)` is `pullCount A a t ω`, the pulls in the paper's rounds
  `1, …, t`, and the bound is in `ℝ` with `K = Fintype.card α`. -/
theorem Incognita.Statements.P000.good_batch_xsup {α : Type*} [Fintype α] [DecidableEq α]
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
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε ε' : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb) (hε' : 0 < ε') (hε'b_le : ε' ≤ εb)
    {D : ℝ} (hDdef : D = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε) (hD : 0 < D)
    {l1 : ℕ} (hl1A : lA + 3 ≤ l1)
    (hl1 : ∀ ℓ' : ℕ, l1 ≤ ℓ' →
      -- (T1)
      1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
      -- (T2)
      2 * (2 * x) ^ 3 ≤ D * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
      -- (T3)
      2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
      w₀ * Real.log (1 / (1 - (ms + εb))) ≤
        ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
      -- (T4)
      (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
        g.netSize β (ℓ' + 1))
    {ℓ : ℕ} (hℓ : l1 ≤ ℓ)
    (hmargin : (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms + ε)).toReal + 2 * ε ≤ (1 + ωs (ℓ - 1)) * D)
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1)))) :
    X ∈ Incognita.BatchedBandits.EvA.good ν as a ms (ms - Δ) ε D
        (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε)))) (fun k ↦ (g.netSize β k : ℝ))
        z ℓ →
      -- the leaders at `t_(ℓ-1)` and `t_ℓ` are optimal
      (Bandits.gap ν (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t (ℓ - 1)) ω) (g.t (ℓ - 1))) = 0 ∧
        Bandits.gap ν (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)) = 0) ∧
      -- `a` is rejected at `t_ℓ`, and `K̂_ℓ(a) ≥ D_ε`
      (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) a ∧
        ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t ℓ) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) a) ∧
      ENNReal.ofReal D ≤ Incognita.BatchedBandits.HY.testKinf w₀
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a ∧
      -- the counts of `a` in batch `ℓ + 1`
      ∀ t : ℕ, g.t ℓ < t → t ≤ g.t (ℓ + 1) →
        (Learning.pullCount A a t ω : ℝ) ≤ max (Learning.pullCount A a (g.t ℓ) ω : ℝ)
          (Fintype.card α + (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log t / D) := by
  sorry
