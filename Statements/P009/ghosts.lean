/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P009, `lem:ghosts`: the ghost arms

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:ghosts`] Setting of `thm:lower` (`𝒜₀ = [ϑ₀ - 4w₀, ϑ₀ + w₀] ⊆ 𝒜`, `w₀ > 0`,
`v₋`, `v₊` the minimum and the maximum of `ψ''` on `𝒜₀`, `r = v₊ / v₋`), `K ≥ 3`, `T ≥ 3`, a learner
with `K` arms and a round `t ≤ T`. With `X_T` and `δ'` as in `lem:explosion`, consider the instances
`ν_x = (ϑ₀, ϑ₀ - x, ϑ₀ - 4w₀, …)`, `ν_{x,u} = (ϑ₀ - x - u, ϑ₀ - x, ϑ₀ - 4w₀, …)` and
`ν' = (ϑ₀, ϑ₀ + δ', ϑ₀ - 4w₀, …)`, for `x ∈ X_T` and `u ∈ [2x log T, w₀]`; the arms `j ≥ 3` are the
ghosts. Let `R̄ = (K - 2)(1 + 2 log T / (9 v₋ w₀²))` and
`K̄ = (K - 2)(v₊ w₀² / (8e²) + r / (36e²))`. Then, on each of these instances:
(i) the best arm is the arm `1` or the arm `2`, `θ⋆ ∈ [ϑ₀ - w₀/(2e log T), ϑ₀ + δ']`, and every
ghost has `𝒦_j ≥ 9 v₋ w₀² / 2`; (ii) if `𝒦_j (E N_j(t) - 1) ≤ log T` for every ghost `j`, then
`E ∑_{j ≥ 3} N_j(t) ≤ R̄`; (iv) `N_1(t) + N_2(t) = t - ∑_{j ≥ 3} N_j(t)`, and the stacks of the
ghosts have the same law under all these instances. Moreover (iii) for `x ∈ X_T`,
`I(ϑ₀ - x, ϑ₀) R̄ ≤ K̄ / log T` and `I(ϑ₀, ϑ₀ + δ') R̄ ≤ K̄ / (log T)³`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 33, 35 and 36):
* `K` is `Fintype.card α`; the arms `1` and `2` are two distinct arms `i₁`, `i₂`; `inst y z` has
  the parameters `y` at `i₁`, `z` at `i₂` and `ϑ₀ - 4w₀` at the ghosts, and the three instances are
  the pairs `(y, z)` of the set `S`. `v₋`, `v₊` are written `vm`, `vp`.
* Expectations are under the run `trajMeasure alg (Environment.bandit …)`, `𝒦_j` is
  `(expFamilyKinf 𝔪 θ j).toReal` and `I` the real `klDiv`; "the best arm is `1` or `2`" is: every
  arm `k` with `θ k = θ⋆` is `i₁` or `i₂`.
* (iv): the identity on the counts holds for every trajectory. "The same law": the law of the
  stacks `(X_{j,s})`, `j ≥ 3`, `s ≥ 1`, of the enlarged run is `⨂ P_{ϑ₀ - 4w₀}` on each instance,
  an expression that does not depend on the instance. The consequence "they belong to the
  randomization" is the use of `counts_stopping_time`, whose last part gives the joint law of the
  randomization and of the stacks of all the other arms. -/
theorem Incognita.Statements.P009.ghosts (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) {ϑ₀ w₀ vm vp : ℝ}
    (hw₀ : 0 < w₀) (hseg : Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    (hvm : sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
    (hvp : sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 3 ≤ Fintype.card α) {i₁ i₂ : α} (hi : i₁ ≠ i₂) {T : ℕ} (hT : 3 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) {t : ℕ} (ht : t ≤ T) :
    let r := vp / vm
    let XT := Set.Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T))
    let δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2)
    let Rbar := ((Fintype.card α : ℝ) - 2) * (1 + 2 * Real.log T / (9 * vm * w₀ ^ 2))
    let Kbar := ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2))
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let inst : ℝ → ℝ → α → ℝ :=
      fun y z k ↦ if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀
    let S : Set (ℝ × ℝ) := {p | (∃ x ∈ XT, p = (ϑ₀, ϑ₀ - x) ∨
      ∃ u ∈ Set.Icc (2 * x * Real.log T) w₀, p = (ϑ₀ - x - u, ϑ₀ - x)) ∨ p = (ϑ₀, ϑ₀ + δ')}
    let N : α → (ℕ → Learning.Round Unit α ℝ) → ℝ :=
      fun k ω ↦ Learning.pullCount Learning.IT.action k t ω
    (∀ y z : ℝ, (y, z) ∈ S →
      (∀ k, inst y z k = (⨆ j, inst y z j) → k = i₁ ∨ k = i₂) ∧
      (⨆ j, inst y z j) ∈ Set.Icc (ϑ₀ - w₀ / (2 * Real.exp 1 * Real.log T)) (ϑ₀ + δ') ∧
      (∀ j, j ≠ i₁ → j ≠ i₂ → 9 * vm * w₀ ^ 2 / 2 ≤
        (Incognita.StochasticBandits.expFamilyKinf 𝔪 (inst y z) j).toReal) ∧
      ∀ [ProbabilityTheory.IsMarkovKernel
          (Incognita.StochasticBandits.expFamilyBandit 𝔪 (inst y z))],
        let ν := Incognita.StochasticBandits.expFamilyBandit 𝔪 (inst y z)
        let P := Learning.trajMeasure alg (Learning.Environment.bandit ν)
        ((∀ j, j ≠ i₁ → j ≠ i₂ →
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 (inst y z) j).toReal *
              (∫ ω, N j ω ∂P - 1) ≤ Real.log T) →
          ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω ∂P ≤ Rbar) ∧
        ProbabilityTheory.HasLaw
          (fun ω (p : {j // j ≠ i₁ ∧ j ≠ i₂} × ℕ) ↦ Learning.rewardByCount Learning.IT.action
            Learning.IT.feedback (p.1 : α) (p.2 + 1) ω)
          (MeasureTheory.Measure.infinitePi
            fun _ : {j // j ≠ i₁ ∧ j ≠ i₂} × ℕ ↦ 𝔪.expFamily id (ϑ₀ - 4 * w₀))
          (P.prod (Bandits.streamMeasure ν))) ∧
      (∀ x ∈ XT, I (ϑ₀ - x) ϑ₀ * Rbar ≤ Kbar / Real.log T) ∧
      I ϑ₀ (ϑ₀ + δ') * Rbar ≤ Kbar / Real.log T ^ 3 ∧
      ∀ ω, N i₁ ω + N i₂ ω = t - ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω := by
  sorry
