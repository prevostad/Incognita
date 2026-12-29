/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows

/-! # P017, `lem:blowup`: near a tie, the policy converges to the local game -/

@[expose] public section

/-- [INC-P017, Lemma `lem:blowup`] Under Assumption `ass:good`, let `s₀ = (y⁰, a⁰)` be a tie with
`|a⁰| < 1`, `J := L(s₀)`, and let `ζ_i`, `u_i`, `F_i` and `R_i` be as in Definition `def:windows`.
(i) Under `Q(· | F_i)`, uniformly in `r ∈ [0, 1]` and in probability as `i → ∞`, `st(u_i + ζ_i r) →
s₀`, and for all `j, k ∈ J`, `ζ_i^{-1/2} (m_j - m_k)(u_i + ζ_i r, st(u_i + ζ_i r)) = ⟨v_j - v_k,
∑_{l=1}^K χ^i_l(r) v_l⟩ + o(1)`, with the vectors of Definition `def:vectors`. (ii) Every limit
point `R` of `(R_i)` pulls no arm outside `J`; as an element of `𝒲_J`, it satisfies `Γ_r(R) =
max_{𝒲_J} Γ_r` for every `r ∈ (0, 1]`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* `J` is a `Finset` whose elements are the leaders at `s₀`; that `s₀` is a tie is
  `(LimitGame.leaders ρ s₀).Nontrivial`. The windows are `LimitGame.IsTieWindows Q ρ s₀ J ζ u F`.
* Uniform convergence in probability is: for every `ε > 0`, the conditional probability that the
  quantity is at least `ε` for some `r` tends to `0`. The time `u_i + ζ_i r` is
  `LimitGame.windowTime (u i) (ζ i) r`, `χ^i` is the first component of
  `LimitGame.windowMap (u i) (ζ i)`, and `v_l` is `LimitGame.stateVector ρ s₀ l`.
* A limit point `R` is `LimitGame.IsWindowLimit Q ζ u F R`. "Pulls no arm outside `J`" is: almost
  surely the clocks of these arms are `0`. `R` as an element of `𝒲_J` is its image by
  `LimitGame.restrictArms J`, which forgets the other arms. The maximum is said by its meaning, as
  in Lemma `lem:optspider`: no `R' ∈ 𝒲_J` has a larger payoff `Γ_r` (`LimitGame.localPayoff`). -/
theorem Incognita.Statements.P017.blowup
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ)
    {s₀ : (α → ℝ) × (α → ℝ)} (hs₀ : s₀ ∈ Incognita.StochasticBandits.LimitGame.stateSpace α)
    (hs₀' : ∑ k, s₀.2 k < 1)
    (htie : (Incognita.StochasticBandits.LimitGame.leaders ρ s₀).Nontrivial)
    {J : Finset α} (hJ : (J : Set α) = Incognita.StochasticBandits.LimitGame.leaders ρ s₀)
    {ζ : ℕ → ℝ} {u : ℕ → unitInterval}
    {F : ℕ → Set (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hwin : Incognita.StochasticBandits.LimitGame.IsTieWindows Q ρ s₀ J ζ u F) :
    ((∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i)
          {ω | ∃ r : unitInterval, ε ≤ Incognita.StochasticBandits.LimitGame.stateDist
            (Incognita.StochasticBandits.LimitGame.pathState
              (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r) ω) s₀})
        Filter.atTop (nhds 0)) ∧
      ∀ j ∈ J, ∀ k ∈ J, ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i)
          {ω | ∃ r : unitInterval, ε ≤ |(Real.sqrt (ζ i))⁻¹ *
              (Incognita.StochasticBandits.LimitGame.postMean ρ
                  (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r)
                  (Incognita.StochasticBandits.LimitGame.pathState
                    (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r) ω) j -
                Incognita.StochasticBandits.LimitGame.postMean ρ
                  (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r)
                  (Incognita.StochasticBandits.LimitGame.pathState
                    (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r) ω) k) -
              inner ℝ (Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j -
                  Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ k)
                (∑ l, (Incognita.StochasticBandits.LimitGame.windowMap (u i) (ζ i) ω).1 r l •
                  Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ l)|})
          Filter.atTop (nhds 0)) ∧
    ∀ R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsWindowLimit Q ζ u F R →
      (∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : unitInterval, p.2 r k = 0) ∧
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy J
        (R.map (Incognita.StochasticBandits.LimitGame.restrictArms J)) ∧
      ∀ r : unitInterval, 0 < r →
        ∀ R' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega J),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy J R' →
        Incognita.StochasticBandits.LimitGame.localPayoff
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) r R' ≤
          Incognita.StochasticBandits.LimitGame.localPayoff
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) r
            (R.map (Incognita.StochasticBandits.LimitGame.restrictArms J)) := by
  sorry
