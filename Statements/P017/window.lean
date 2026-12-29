/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import Incognita.StochasticBandits.TieWindows

/-! # P017, `lem:window`: optimality on short windows -/

@[expose] public section

/-- [INC-P017, Lemma `lem:window`] Under Assumption `ass:good`, let `𝒦` be a compact set of states,
let `η > 0` be at most a quarter of the smallest clock in `𝒦`, and let `𝒦'` be the set of the states
at distance at most `η` from `𝒦`. There is a constant `C`, which depends on `𝒦` and `η` (and on
`Q` and `ρ`, which are fixed before the lemma, as in the paper), such that the following holds.
Let `0 < u < t ≤ 1` and `ζ := t - u`, let `F ∈ 𝒥_u` with `F ⊆ {st(u) ∈ 𝒦}`, let
`Q' ∈ 𝒲^inv` be such that the paths stopped at `u` have the same law under `Q` and `Q'`, and the
paths outside `F` too, and let `κ := t ∧ inf {v ≥ u : st(v) ∉ 𝒦'}`. For every measurable `c` with
`|c| ≤ sup_{k, t, 𝒦} |m_k|`, and `c_u := c(st(u))`, `(eq:window)`: `E_{Q'}[1_F ∫_u^κ ∑_k (m_k(t,
st(v)) - c_u) dτ_k(v)] ≤ E_Q[the same] + C ζ³ Q(F)`. Moreover, for `R ∈ {Q, Q'}`, `R(F ∩ {κ < t}) ≤
C ζ² Q(F)` (`(eq:exit)`) and `E_R[1_F sup_{u ≤ v ≤ κ} |st(v) - st(u)|] ≤ C √ζ Q(F)` (`(eq:move)`).

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* `𝒦'` is `LimitGame.closeStates 𝒦 η`, for the Euclidean distance `LimitGame.stateDist` of
  `ℝ^K × ℝ^K`; `st(v)` is `LimitGame.pathState v`; `𝒥_u` is `LimitGame.invariantFiltration α u`.
* The law of the paths stopped at `u` is the restriction of the measure to
  `𝓕_u = LimitGame.filtration α u` (`Measure.trim`), and that of the paths outside `F` is the
  restriction of the measure to the complement of `F`.
* `κ` is Mathlib's `hittingBtwn`: the infimum of the times `v ∈ [u, t]` with `st(v) ∉ 𝒦'`, and `t`
  if there is none.
* `sup_{k, t, 𝒦} |m_k|` is the supremum over the arms `k`, the horizons `r ∈ (0, 1]` and the states
  of `𝒦`, a finite number by Lemma `lem:gauss`. The integral against `dτ_k` is that over `(u, κ]`
  for `LimitGame.clockMeasure`, which has no atom.
* The expectation of `(eq:move)` is a lower Lebesgue integral, with a supremum in `[0, ∞]`. -/
theorem Incognita.Statements.P017.window
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ)
    {𝒦 : Set ((α → ℝ) × (α → ℝ))}
    (h𝒦 : 𝒦 ⊆ Incognita.StochasticBandits.LimitGame.stateSpace α) (hcomp : IsCompact 𝒦)
    {η : ℝ} (hη : 0 < η) (hη' : ∀ s ∈ 𝒦, ∀ k, η ≤ s.2 k / 4) :
    ∃ C : ℝ, ∀ u t : unitInterval, 0 < u → u < t →
      ∀ F : Set (Incognita.StochasticBandits.LimitGame.Omega α),
      @MeasurableSet _ (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) F →
      (∀ ω ∈ F, Incognita.StochasticBandits.LimitGame.pathState u ω ∈ 𝒦) →
      ∀ Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q' →
      Q'.trim ((Incognita.StochasticBandits.LimitGame.filtration α).le u) =
        Q.trim ((Incognita.StochasticBandits.LimitGame.filtration α).le u) →
      Q'.restrict Fᶜ = Q.restrict Fᶜ →
      ∀ κ : Incognita.StochasticBandits.LimitGame.Omega α → unitInterval,
      κ = MeasureTheory.hittingBtwn Incognita.StochasticBandits.LimitGame.pathState
        (Incognita.StochasticBandits.LimitGame.closeStates 𝒦 η)ᶜ u t →
      (∀ c : (α → ℝ) × (α → ℝ) → ℝ, Measurable c →
        (∀ s, |c s| ≤ sSup {x | ∃ k, ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ s' ∈ 𝒦,
          x = |Incognita.StochasticBandits.LimitGame.postMean ρ r s' k|}) →
            ∫ ω in F, ∑ k, ∫ v in Set.Ioc u (κ ω),
                (Incognita.StochasticBandits.LimitGame.postMean ρ t
                    (Incognita.StochasticBandits.LimitGame.pathState v ω) k -
                  c (Incognita.StochasticBandits.LimitGame.pathState u ω))
                ∂Incognita.StochasticBandits.LimitGame.clockMeasure ω.2 k ∂Q' ≤
            ∫ ω in F, ∑ k, ∫ v in Set.Ioc u (κ ω),
                (Incognita.StochasticBandits.LimitGame.postMean ρ t
                    (Incognita.StochasticBandits.LimitGame.pathState v ω) k -
                  c (Incognita.StochasticBandits.LimitGame.pathState u ω))
                ∂Incognita.StochasticBandits.LimitGame.clockMeasure ω.2 k ∂Q +
              C * ((t : ℝ) - u) ^ 3 * Q.real F) ∧
      ∀ R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        R = Q ∨ R = Q' →
        R.real (F ∩ {ω | κ ω < t}) ≤ C * ((t : ℝ) - u) ^ 2 * Q.real F ∧
        ∫⁻ ω in F, ⨆ v ∈ Set.Icc u (κ ω),
            ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.stateDist
              (Incognita.StochasticBandits.LimitGame.pathState v ω)
              (Incognita.StochasticBandits.LimitGame.pathState u ω)) ∂R ≤
          ENNReal.ofReal (C * Real.sqrt ((t : ℝ) - u) * Q.real F) := by
  sorry
