/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `lem:embed`: `T`-round Gaussian policies are batched policies with grid `i/T`

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:embed`, batched policy `π^♭`] Let `T ≥ 1`, `μ₀ ∈ ℝ`, `σ > 0`, and for
`h ∈ ℝ^K` let `ν^{T,h} := (𝒩(μ₀ + σ h_k / √T, σ²))_k`. For every `T`-round policy `π` there is a
batched policy `π^♭` with grid `t_i = i / T` such that `Q_π := Q^{π^♭}` is a limit policy and
satisfies, for every `h ∈ ℝ^K`: (i) the law of `N(T)/T` under `π` and `ν^{T,h}` is the law of
`τ(1)` under `ℓ_h · Q_π`; (ii) `R_T(π, ν^{T,h}) = σ √T r(Q_π, h)`.

Differences of form with the paper:

* Arms, `T`-round policies (`Algorithm Unit α ℝ`), Gaussian instances `gaussianBandit`, `N(T)/T`,
  and `R_T` are encoded as in `embed_gaussian`.
* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y` (Definition `def:g-pol`);
  `π^♭` is a `DiscretePolicy α` with `π^♭.IsBatched`, `π^♭.grid = TimeGrid.uniform T (by omega)`,
  and `Q_π = π^♭.law P U Y`.
* This completes `embed_gaussian`, which asserted only the existence of a limit policy `Q_π` with
  (i), (ii) and the two lower bounds before `def:g-pol` was defined in Lean. -/
theorem Incognita.Statements.P001.embed_gaussian_batched
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (T : ℕ) (hT : 1 ≤ T) (μ₀ σ : ℝ) (hσ : 0 < σ) :
    ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ πb : Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
        πb.IsBatched ∧
        πb.grid = Incognita.StochasticBandits.LimitGame.TimeGrid.uniform T
          (lt_of_lt_of_le Nat.zero_lt_one hT) ∧
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (πb.law P U Y) ∧
        ∀ h : α → ℝ,
          (Learning.trajMeasure alg (Learning.Environment.bandit
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal))).map
              (fun ω k ↦ (Learning.pullCount Learning.IT.action k T ω : ℝ) / T) =
            ((πb.law P U Y).withDensity fun ω ↦ ENNReal.ofReal
              (Incognita.StochasticBandits.LimitGame.likelihood α h ω)).map (fun ω ↦ ω.2 1) ∧
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) =
            ENNReal.ofReal (σ * Real.sqrt T) *
              Incognita.StochasticBandits.LimitGame.risk α (πb.law P U Y) h := by
  sorry
