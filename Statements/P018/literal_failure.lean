/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `prop:literal`: the realised value fails for infinite classes -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Proposition `prop:literal`, claims (i) and (ii)] There is a model with `K = 2` and
one source, satisfying `ass:model`, and a regular `θ ∈ Θ_1`, such that, for the constant sizes
`N'(T) = ⌈c log T⌉` with `c > 0`:
(i) `v_T(Z_T) = ∞` for every `T ≥ 2`, `ℙ_θ`-almost surely, where `λ_T(ϑ)` is the sum over the source
samples of the logarithms of the version of `dν'_{θ,1}/dν'_{ϑ,1}` that is continuous on `[0, 1]`;
(ii) `Plan-Test-Commit` is consistent and `R_T / log T` converges in `L¹(ℙ_θ)` to
`V_θ(c) < V_θ(0) < ∞`.

Form: the arms are `Bool` and the source is `Unit`; the model and `θ` do not depend on `c`. "The
version that is continuous" is: there is a family `q` of continuous versions, `q ϑ` for each `ϑ`,
and (i) holds for every such family. The samples are `s.2 () i`, `i < N'(T)`, the logarithm is that
of `[0, ∞]`, with `log 0 = -∞`, and the null set of (i) is one of the law of the source data. In
(ii) the learner has the evidence of the source data and the tolerance `0`, and the claims hold for
every slow schedule `S` and every order `e` of the arms. The value at `c` is finite, so its `toReal`
is exact. -/
theorem literal_failure :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : CompactSpace Θ) (_ : Nonempty Θ)
      (M : StructuredModel Θ Bool Unit) (θ : Θ),
      M.HasContinuousDivergences ∧ M.IsRegular θ ∧
      (∃ q : Θ → ℝ → ℝ≥0∞, ∀ ϑ, ContinuousOn (q ϑ) (Set.Icc 0 1) ∧
        q ϑ =ᵐ[M.source ϑ ()] (M.source θ ()).rnDeriv (M.source ϑ ())) ∧
      ∀ c : ℝ, 0 < c →
        (∀ q : Θ → ℝ → ℝ≥0∞, (∀ ϑ, ContinuousOn (q ϑ) (Set.Icc 0 1) ∧
            q ϑ =ᵐ[M.source ϑ ()] (M.source θ ()).rnDeriv (M.source ϑ ())) →
          ∀ T : ℕ, 2 ≤ T →
            ∀ᵐ s ∂(M.sourcePrior (fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊) T θ),
              M.realisedValue θ T (fun ϑ ↦ ∑ i ∈ Finset.range (sourceCount () s),
                ENNReal.log (q ϑ (s.2 () i))) = ∞) ∧
        (∀ S : Schedule Bool, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card Bool) ≃ Bool,
          M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊)
            (M.sourcePlanTestCommit e S 0) ∧
          Tendsto (fun T : ℕ ↦
            ∫⁻ x, ENNReal.ofReal |onlineRegret (M.target θ) x.2 / Real.log T -
                (M.value θ fun _ ↦ ENNReal.ofReal c).toReal|
              ∂(priorGame (M.sourcePrior (fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊) T θ)
                (M.target θ) (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0)) ∧
        (M.value θ fun _ ↦ ENNReal.ofReal c) < M.value θ 0 ∧ M.value θ 0 < ∞ := by
  sorry

end Incognita.Statements.P018
