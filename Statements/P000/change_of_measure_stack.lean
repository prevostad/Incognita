/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.PriorGame
public import LMLExplore.Bandits.LaiRobbins

/-! # P000, `lem:com`: the change of measure on the stack

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:com`] Let the learner be batched and consistent on `𝒫`, realized on the
reward stacks and on an internal randomization `U` [INC-P000, Lemma `lem:stacks`(iii)], let
`ν ∈ 𝒫`, let `a` be a sub-optimal arm, let `G` be a boundary tilt of `ν_a`
[INC-P000, Definition `def:tilt`], `s ∈ (0, 1)`, `ρ⁻ = (1 - s) G + s δ_0`,
`ρ⁺ = (1 - s) G + s δ_1`, `ℓ ≥ 2`, and let `𝐐 = 𝐐^G_ℓ` be the tilted measure and
`𝓛^ρ = 𝓛_1^ρ + 𝓛_2^ρ` the log-likelihood ratios of [INC-P000, Definition `def:Q`]. Let
`ρ ∈ {ρ⁻, ρ⁺}`. Then
* (i) for every `F ∈ 𝓗_ℓ`, `P_ρ(F) ≥ E_𝐐[1_F e^(-𝓛^ρ)]`;
* (ii) for every `F ∈ 𝓗_(ℓ-1)`, `𝐐(F) = P_ν(F)`.

Differences of form with the paper:
* Arms, grid, instance, the batched consistent learner `alg`, `m⋆` and the boundary tilt `G`
  (`hG`, `hGmean`, `hGtilt`) as in `Incognita.Statements.P000.two_batches_ahead` and
  `Incognita.Statements.P000.boundary_tilts_mix`; `ρ⁻`, `ρ⁺` written out as there.
* **The realization on the stacks.** The point of the probability space is
  `ω = (U, X) ∈ Incognita.TransferBandits.SourceSpace α = (ℕ → [0, 1]) × (α → ℕ → ℝ)`: the
  randomization and the stacks, indexed from `0` (`X c k` is the paper's `X_(c,k+1)`). The learner
  is realized by `σ : Incognita.TransferBandits.PriorStrategy α` (reused from P003): at the round
  `r` (0-based) it pulls `σ.act r (U, h)`, `h` the pairs (arm, reward) of the rounds `< r`, and the
  pull of `c` that is its `(k+1)`-th receives `X c k` (`PriorStrategy.state`). `hσ` says that `σ`
  realizes `alg`: the action of the round `r` is `f(U_r)` for a map `f` (depending on `r` and on
  `h`) that sends the uniform law to the policy `alg.policy r h`. The paper's realization (the
  proof of `lem:stacks`(iii): the inverse distribution function of the policy at a coordinate of
  `U`) is one of them; the statement holds for every such `σ`, and the measurability properties
  that `lem:stacks`(iii) adds about the paper's realization are not assumed (they are not used).
* `P_ρ` is the law of `(U, X)` on the instance `ν^ρ`: `Incognita.TransferBandits.sourceMeasure`
  of `ν` with the law of `a` replaced by `ρ` (`Kernel.ofFunOfCountable (Function.update …)`), on
  which the run is `σ` read on the point; `P_ν` is `sourceMeasure ν`.
* `𝓗_ℓ`, the σ-field of `U` and of the observations up to round `t_ℓ`, is
  `σ.histSigma (g.t ℓ)` (`U` and the pairs (action, reward) of the rounds `< t_ℓ`, 0-based).
* `𝐐` is given by its defining equation `hQ`, as the law of the point `(U, X')` where `X'` is the
  stacks with the stack of `a` replaced by `(X_(a,1), …, X_(a,n₀), Y_1, Y_2, …)`, under the law
  `P_ν ⊗ G^⊗ℕ` of `((U, X), Y)` (`Y` i.i.d. of law `G`, independent of everything else). Here
  `n₀ = N_a(t_(ℓ-1))` is read on the run on `(U, X)`, which up to `t_(ℓ-1)` reads only the first
  `n₀` values of `a` and so coincides with the run on `(U, X')` (the paper's "This is well
  defined"); the map is measurable (`Incognita.P000.measurable_tilt`), so `Measure.map` is the
  image measure.
* `𝓛_1^ρ`, `𝓛_2^ρ` are the functions `S₁ ρ`, `S₂ ρ` of the point, given by their defining equations
  `hS₁`, `hS₂`: on the realized run the `(j+1)`-th reward of `a` is the stack value `ω.2 a j`, so
  `𝓛_1^ρ = ∑_(j < n₀) log (dν_a/dρ)(ω.2 a j)` and
  `𝓛_2^ρ = ∑_(n₀ ≤ j < N_a(t_ℓ)) log (dG/dρ)(ω.2 a j)`, with `n₀`, `N_a(t_ℓ)` the counts
  `σ.counts` of the run on `ω`. The densities are `Measure.rnDeriv` and their logarithms are
  taken of the `toReal`, as in `boundary_tilts_mix`.
* `E_𝐐[1_F e^(-𝓛^ρ)]` is the lower integral `∫⁻ ω in F, ofReal (exp (-𝓛^ρ ω)) ∂𝐐` in `ℝ≥0∞`. -/
theorem Incognita.Statements.P000.change_of_measure_stack {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α))
    (σ : Incognita.TransferBandits.PriorStrategy α)
    (hσ : ∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f : unitInterval → α,
      (∀ u : ℕ → unitInterval, σ.act r (u, h) = f (u r)) ∧
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval).map f =
        alg.policy r (Incognita.TransferBandits.pairsHist h, ()))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (G : MeasureTheory.Measure ℝ) (hG : G ∈ Incognita.BatchedBandits.unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
      G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (Q : MeasureTheory.Measure (Incognita.TransferBandits.SourceSpace α))
    (hQ : Q = ((Incognita.TransferBandits.sourceMeasure ν).prod
        (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ G)).map
      fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
        if k < σ.counts (g.t (ℓ - 1)) p.1 a then p.1.2 a k
        else p.2 (k - σ.counts (g.t (ℓ - 1)) p.1 a)))
    (S₁ S₂ : MeasureTheory.Measure ℝ → Incognita.TransferBandits.SourceSpace α → ℝ)
    (hS₁ : ∀ ρ ω, S₁ ρ ω = ∑ j ∈ Finset.range (σ.counts (g.t (ℓ - 1)) ω a),
      Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal)
    (hS₂ : ∀ ρ ω, S₂ ρ ω =
      ∑ j ∈ Finset.Ico (σ.counts (g.t (ℓ - 1)) ω a) (σ.counts (g.t ℓ) ω a),
        Real.log (G.rnDeriv ρ (ω.2 a j)).toReal) :
    -- (i) for `ρ ∈ {ρ⁻, ρ⁺}` and `F ∈ 𝓗_ℓ`, `E_𝐐[1_F e^(-𝓛^ρ)] ≤ P_ρ(F)`
    (∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      ∀ F : Set (Incognita.TransferBandits.SourceSpace α),
        @MeasurableSet _ (σ.histSigma (g.t ℓ)) F →
        ∫⁻ ω in F, ENNReal.ofReal (Real.exp (-(S₁ ρ ω + S₂ ρ ω))) ∂Q ≤
          Incognita.TransferBandits.sourceMeasure
            (ProbabilityTheory.Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ)) F) ∧
    -- (ii) for `F ∈ 𝓗_(ℓ-1)`, `𝐐(F) = P_ν(F)`
    ∀ F : Set (Incognita.TransferBandits.SourceSpace α),
      @MeasurableSet _ (σ.histSigma (g.t (ℓ - 1))) F →
      Q F = Incognita.TransferBandits.sourceMeasure ν F := by
  sorry
