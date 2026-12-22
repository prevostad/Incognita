/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `lem:2b-decomp`: the normal cost plus the failure cost of `MA-3`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2b-decomp`] In the setting of Appendix `sec:pf-ma3` (the Gaussian family;
`k_M > 0`, `c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`, `ϑ ∈ [0, 1]`, `e^y < 2 √π`), run `MA-3` with `K` arms at
the horizon `T ≥ K` with `T ≥ 3`. Let `θ ∈ ℝ^K`, `a` a sub-optimal arm, `Δ = θ⋆ - θ_a` and
`η ∈ (0, 1)`; let `Ψ` be the cost function of `lem:ma3-normal`(ii) and
`D = max_{1 ≤ k ≤ T} (-S'_k / k - b_k / √k)` the fall of the index of an optimal arm (`S'_k` the
centred sum of its first `k` samples, `b_k = √(2 Λ_T(k))`). Then
`𝒦_inf (E N_a(T) - 1) ≤ Ψ(Δ) (1 + (2 / η³) E[D_+ ∧ Δ] / Δ) + (Δ²/2) T P(D > (1 - η) Δ)`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 2, 4, 8, 11, 21, 27,
30):
* `MA-3` at the horizon `T`, with any tie rule, is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun _ N ↦ ma3Level kM cM γ Y₀ y ϑ K T N)`,
  `K = Fintype.card α` (Algorithm `alg:ma3`); the arms are a type `α` (`[Fintype α]
  [Nontrivial α]`, decidable and measurable singletons). `ℓ_T` is `ma3Plateau cM y T`.
* The Gaussian instance is `expFamilyBandit (gaussianReal 0 1) θ`; `E N_a(T)` is the integral of
  LML's `pullCount IT.action a T` (rounds `0, …, T - 1`) under the run; "`a` sub-optimal" is
  `θ a < ⨆ k, θ k`, `Δ = (⨆ k, θ k) - θ a`; `𝒦_inf` is
  `(expFamilyKinf (gaussianReal 0 1) θ a).toReal` (`= Δ² / 2`); the bound is the paper's product
  form, in `ℝ` (decision 27).
* `D` depends only on the samples of the optimal arm, whose centred sums form a random walk with
  `𝒩(0, 1)` steps: its law is that of `D` computed from any such walk. The expectation and the
  probability of `D` are taken on a walk `S'_k = ∑_{i < k} ξ i`, `ξ : ℕ → Ω → ℝ` independent of law
  `𝒩(0, 1)` under a probability measure `ℙ` (decision 21), as in `decomposition`; `D` is the real
  supremum of the finite family over `k ∈ [1, T]`, `E[D_+ ∧ Δ]` the integral of
  `min (max D 0) Δ` and `P(D > (1 - η) Δ)` the real measure `ℙ.real` of the event.
* `Ψ` is written out (`let`) as in `ma3_normal_cost`, with `Φ̄(x) = cdf (gaussianReal 0 1) (-x)`
  and `k̃(w)` the cardinal `Set.ncard` of its (finite) set.
* The hypothesis `T ≥ 3` (`hT3`) is added to the paper's `T ≥ K` (erratum `E1`): at `K = T = 2`,
  `Ψ(Δ)` contains `√(2 log log 2)`, which is not real (Mathlib's junk value is `0`); `T ≥ 3` is
  the horizon of `ma3_normal_cost`, which the proof applies. -/
theorem Incognita.Statements.P009.ma3_decomp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {kM cM γ Y₀ y ϑ : ℝ}
    (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) {T : ℕ} (hT : Fintype.card α ≤ T) (hT3 : 3 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex
        (fun _ N ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N)))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) {η : ℝ} (hη : η ∈ Set.Ioo 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let K := Fintype.card α
    let Δ := (⨆ k, θ k) - θ a
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λ : ℕ → ℝ := fun n ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ K T n
    let b : ℕ → ℝ := fun n ↦ √(2 * Λ n)
    let cbar := cM + γ * Real.log (1 + Y₀)
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let kt : ℝ → ℕ := fun w ↦
      {s : ℕ | 1 ≤ s ∧ w * √(s : ℝ) - b s < -√(2 * Real.log (Real.log T))}.ncard
    let Ψ : ℝ → ℝ := fun w ↦ min (min (ℓT + 5.2)
      (1 / 2 + Λ (max (kt w) 1) + Λ 1 * Φbar (√(2 * Real.log (Real.log T)))))
      (1 + cbar + Real.log (1 + T * w ^ 2 / (kM * K)))
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T, (-(S k ω / k) - b k / √(k : ℝ))
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      Ψ Δ * (1 + 2 / η ^ 3 * (∫ ω, min (max (D ω) 0) Δ ∂ℙ) / Δ) +
        Δ ^ 2 / 2 * T * ℙ.real {ω | (1 - η) * Δ < D ω} := by
  sorry
