/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransfer
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, thm:tight: one learner for all instances and any rate

[INC-P016, Theorem (thm:tight)]. Let `d` be one of the four distances, `K ≥ 2`, `L ∈ (0, ∞)^K`, and
fix a schedule. Let `(ν, ν') ∈ Θ` and let `a` be a suboptimal arm. For every source strategy `N'`
(not necessarily made of size rules), Capped-Transfer satisfies the following.
(i) `limsup_T (E[N_a(T)]/log T - E[D_a(N'_a(T)/log T)]) ≤ 0`.
(ii) If `b_a ≤ μ⋆`, in particular if `a` is critical, there is a constant `C`, which does not depend
on `T` nor on the source strategy, such that `E[N_a(T) 𝟙(N'_a(T) ≥ g(T) log T)] ≤ C` for every
`T ≥ 3`. Moreover,
`limsup_T (E[N_a(T)]/log T - E[D_a(N'_a(T)/log T) 𝟙(N'_a(T) < g(T) log T)]) ≤ 0`.

Form: the conventions are those of `Incognita.Statements.P016.sample_path_lower_bound`. The learner
is `cappedTransfer h𝓕 L S`, for a schedule `S : CappedSchedule` with the rate `g = S.rate`; it is
the same at every horizon. A source strategy is a sequence of measurable size maps. "Not depending
on `T` nor on the source strategy" is the order of the quantifiers. An upper limit `≤ 0` of a
difference is written "for every `ε > 0`, for all large `T`, `E[N_a(T)]/log T ≤ E[…] + ε`", and an
expectation with an indicator is an integral over the event. The ceiling `b_a` is
`unitCeiling 𝓕 (L a) (ν' a)`; a critical arm has `b_a = μ⋆` by definition (`IsCriticalArm`), so "in
particular" needs no claim of its own.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Theorem `thm:tight`(i); Theorem `thm:tight`(ii)] On the closed class `Θ` and for
every source strategy, Capped-Transfer pulls a suboptimal arm at most `E[D_a(N'_a(T)/log T)] log T`
times to first order; if the ceiling of the arm is at most `μ⋆`, it pulls it a bounded number of
times on the runs with `N'_a(T) ≥ g(T) log T`, and only the other runs count to first order. -/
theorem capped_upper_bound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    let P : (ℕ → SourceSpace α → α → ℕ) → (T : ℕ) → Measure (Source α × (Fin T → α × ℝ)) :=
      fun ρ T ↦ sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T
    let E : (ℕ → SourceSpace α → α → ℕ) → ℕ → ℝ≥0∞ := fun ρ T ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(P ρ T)) / ENNReal.ofReal (Real.log T)
    (∀ ρ : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (ρ T)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, E ρ T ≤
        ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
          ∂(P ρ T) + ENNReal.ofReal ε) ∧
    (unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν →
      (∃ C : ℝ, ∀ ρ : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (ρ T)) → ∀ T : ℕ, 3 ≤ T →
        ∫⁻ x in {x | S.rate T * Real.log T ≤ sourceCount a x.1}, (onlineCount a x.2 : ℝ≥0∞)
          ∂(P ρ T) ≤ ENNReal.ofReal C) ∧
      ∀ ρ : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (ρ T)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, E ρ T ≤
          ∫⁻ x in {x | (sourceCount a x.1 : ℝ) < S.rate T * Real.log T},
            ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
              ∂(P ρ T) + ENNReal.ofReal ε) := by
  sorry

end Incognita.Statements.P016
