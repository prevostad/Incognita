/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import TauCeti.Probability.Martingale.NullAugmentation
public import TauCeti.Probability.Martingale.RightContinuousFiltration

/-! # P001, `lem:g-UA`: usual augmentation of the canonical filtration

The proof of the frozen statement `Incognita.Statements.P001.usual_augmentation`: an adapted
integrable process with continuous paths is a martingale for the canonical filtration if and only
if it is one for its usual augmentation.

* From `(𝓕_t)` to `(𝓕_{t+})`: Tau Ceti's `Martingale.rightCont` (Lévy's downward theorem, for
  right-continuous paths), then to its `Q`-completion: Tau Ceti's `Martingale.nullAugment`.
* Back: Tau Ceti's `StronglyAdapted.martingale_nullAugment_iff` (the process is adapted to
  `(𝓕_{t+})`), then the tower property from `𝓕_t ≤ 𝓕_{t+}` (`martingale_of_rightCont`).

## Main statements

* `Incognita.P001.usual_augmentation` [INC-P001, Lemma `lem:g-UA`].
-/

@[expose] public section

open MeasureTheory

open scoped unitInterval

namespace Incognita.P001

/-- A process adapted to a filtration that is a martingale for its right-continuous hull is a
martingale for the filtration (the tower property). -/
lemma martingale_of_rightCont {ι Ω : Type*} [PartialOrder ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {M : ι → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (h : Martingale M ℱ.rightCont μ) :
    Martingale M ℱ μ := by
  refine ⟨hM, fun s t hst ↦ ?_⟩
  calc μ[M t | ℱ s] =ᵐ[μ] μ[μ[M t | ℱ.rightCont s] | ℱ s] :=
        (condExp_condExp_of_le (ℱ.le_rightCont s) (ℱ.rightCont.le s)).symm
    _ =ᵐ[μ] μ[M s | ℱ s] := condExp_congr_ae (h.condExp_ae_eq hst)
    _ = M s := condExp_of_stronglyMeasurable (ℱ.le s) (hM s) (h.integrable s)

/-- [INC-P001, Lemma `lem:g-UA`] For a probability `Q` on `Ω`, let `(𝓕^Q_t)_{t ∈ [0, 1]}` be the
`Q`-completion of `(⋂_{s > t} 𝓕_s)_{t < 1}`, with `𝓕^Q_1` the `Q`-completion of `𝓕_1`. An
`(𝓕_t)`-adapted integrable process `M` with continuous paths is an `(𝓕_t, Q)`-martingale if and
only if it is an `(𝓕^Q_t, Q)`-martingale. The hypotheses `Nontrivial α` and the integrability of
`M` are not used (a martingale is integrable; `nolint unusedArguments`: the signature is fixed by
the frozen statement). -/
@[nolint unusedArguments]
theorem usual_augmentation
    {α : Type*} [Fintype α] [Nontrivial α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    [MeasureTheory.IsProbabilityMeasure Q]
    (M : unitInterval → Incognita.StochasticBandits.LimitGame.Omega α → ℝ)
    (hMa : MeasureTheory.Adapted (Incognita.StochasticBandits.LimitGame.filtration α) M)
    (_hMi : ∀ t, MeasureTheory.Integrable (M t) Q)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) :
    MeasureTheory.Martingale M (Incognita.StochasticBandits.LimitGame.filtration α) Q ↔
      MeasureTheory.Martingale
        (Ω := MeasureTheory.NullMeasurableSpace (Incognita.StochasticBandits.LimitGame.Omega α) Q)
        M ((Incognita.StochasticBandits.LimitGame.filtration α).rightCont.nullAugment Q)
        Q.completion := by
  set ℱ := Incognita.StochasticBandits.LimitGame.filtration α
  have hMs : StronglyAdapted ℱ M := hMa.stronglyAdapted
  have hMs' : StronglyAdapted ℱ.rightCont M := fun t ↦ (hMs t).mono (ℱ.le_rightCont t)
  constructor
  · intro h
    exact (h.rightCont fun s ↦ Filter.Eventually.of_forall fun ω ↦
      (hMc ω).continuousAt.continuousWithinAt).nullAugment
  · intro h
    exact martingale_of_rightCont hMs (hMs'.martingale_nullAugment_iff.1 h)

end Incognita.P001
