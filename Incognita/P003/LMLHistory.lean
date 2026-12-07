/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.LMLHistory
public import Mathlib.Probability.HasCondDistrib

/-! # P003, lem:lml-history: LML histories and the online law

Proofs of the two paragraphs of [INC-P003, lem:lml-history].

* First paragraph, following the paper's proof: by induction on `T`, the two conditional laws give
  the joint law of `H_T` and of the round `T` as `law(H_T) ⊗ (σ_T ⊗ ν)`
  (`Measure.compProd_assoc'`), and `σ_T ⊗ ν` is the step kernel of the source-ignoring learner at
  any source data; the random variables are only assumed a.e. measurable, as in `HasCondDistrib`.
* Second paragraph: for an LML algorithm-environment sequence `(O, A, Y)` of `σ` against
  `Environment.bandit ν`, the observations are trivial, so the LML history
  `(O_i, A_i, Y_i)_{i < t}` is `pairsHist` of the pairs `(A_i, Y_i)_{i < t}`, and LML's conditional
  laws of `A_t` and `Y_t` are those of the frozen statement after this change of variables
  (`HasCondDistrib.comp_right`). The law of the history is
  `Incognita.TransferBandits.onlineKernel_ofAlgorithm_apply`.

## Main statements

* `lml_history_condDistrib`: the frozen statement of the first paragraph of lem:lml-history.
* `lml_history_isAlgEnvSeq`: the frozen statement of the second paragraph of lem:lml-history.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

namespace Incognita.P003

/-- [INC-P003, lem:lml-history, first paragraph] If `(A_t, Y_t)_{t ≥ 0}` has conditional law
`σ_t(H_t)` for `A_t` given `H_t = (A_i, Y_i)_{i < t}` and `ν_{A_t}` for `Y_t` given `(H_t, A_t)`,
then for every `T` the law of `H_T` equals `Q^T_{σ,ν}`
(`onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s`). -/
theorem lml_history_condDistrib {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (σ : Algorithm Unit α ℝ) {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hA : ∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
      ((σ.policy t).comap (fun h ↦ (pairsHist h, ()))
        ((measurable_pairsHist t).prodMk measurable_const)) P)
    (hY : ∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
      (ν.prodMkLeft (Fin t → α × ℝ)) P) :
    ∀ (T : ℕ) (s : Source α),
      P.map (fun ω (i : Fin T) ↦ (A i ω, Y i ω)) =
        onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s := by
  have : IsMarkovKernel ν := hν.1
  intro T s
  induction T with
  | zero =>
    rw [onlineKernel, Kernel.deterministic_apply]
    have : (fun ω (i : Fin 0) ↦ (A i ω, Y i ω)) = fun _ ↦ (Fin.elim0 : Fin 0 → α × ℝ) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [this, Measure.map_const, measure_univ, one_smul]
  | succ T ih =>
    set H : Ω → Fin T → α × ℝ := fun ω i ↦ (A i ω, Y i ω) with hH_def
    set κA := (σ.policy T).comap (fun h ↦ (pairsHist h, ()))
      ((measurable_pairsHist T).prodMk measurable_const)
    have hHm : AEMeasurable H P := (hA T).aemeasurable_fst
    have hAm : AEMeasurable (A T) P := (hA T).aemeasurable_snd
    have hYm : AEMeasurable (Y T) P := (hY T).aemeasurable_snd
    -- The joint law of `H_T` and of the round `T`.
    have hjoint : P.map (fun ω ↦ (H ω, (A T ω, Y T ω))) =
        P.map H ⊗ₘ (κA ⊗ₖ ν.prodMkLeft (Fin T → α × ℝ)) := by
      rw [← Measure.compProd_assoc', ← (hA T).map_eq, ← (hY T).map_eq,
        AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable
          ((hHm.prodMk hAm).prodMk hYm)]
      rfl
    -- The step kernel of the source-ignoring learner, at the source data `s`.
    have hstep : Kernel.sectR (stepKernel (TransferAlgorithm.ofAlgorithm σ) ν T) s =
        κA ⊗ₖ ν.prodMkLeft (Fin T → α × ℝ) := by
      ext h S hS
      rw [Kernel.sectR_apply, Incognita.TransferBandits.stepKernel, Kernel.compProd_apply hS,
        Kernel.compProd_apply hS]
      rfl
    have hsucc : (fun ω (i : Fin (T + 1)) ↦ (A i ω, Y i ω)) =
        (MeasurableEquiv.finSuccProd (α × ℝ) T).symm ∘ fun ω ↦ (H ω, (A T ω, Y T ω)) := by
      funext ω i
      simp only [Function.comp_apply, MeasurableEquiv.finSuccProd_symm_apply, hH_def]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp
    rw [hsucc, ← AEMeasurable.map_map_of_aemeasurable
        (MeasurableEquiv.measurable _).aemeasurable (hHm.prodMk (hAm.prodMk hYm)),
      hjoint, onlineKernel, Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.compProd_apply_eq_compProd_sectR, ih, hstep]

/-- [INC-P003, lem:lml-history, second paragraph] For an LML algorithm-environment sequence
`(O, A, Y)` of `σ` against `Environment.bandit ν`, the actions and rewards satisfy the
conditional-law conditions of the first paragraph, and for every `T` the law of `history O A Y T`
is the image of `Q^T_{σ,ν}` by `pairsHist` (`j_T⁻¹`). -/
theorem lml_history_isAlgEnvSeq {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (σ : Algorithm Unit α ℝ) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (_hν : ∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A Y σ (Environment.bandit ν) P) :
    (∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
      ((σ.policy t).comap (fun h ↦ (pairsHist h, ()))
        ((measurable_pairsHist t).prodMk measurable_const)) P) ∧
    (∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
      (ν.prodMkLeft (Fin t → α × ℝ)) P) ∧
    ∀ (T : ℕ) (s : Source α),
      P.map (history O A Y T) =
        (onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s).map pairsHist := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun T s ↦ ?_⟩
  · -- The LML history and the trivial observation are read back from the pairs.
    have hg : Measurable fun p : Hist Unit α ℝ t × Unit ↦ histPairs p.1 :=
      (measurable_histPairs t).comp measurable_fst
    refine HasCondDistrib.comp_right (hf := hg)
      (Z := fun ω ↦ (history O A Y t ω, O t ω)) ?_
    convert h.hasCondDistrib_action t using 1
    ext p : 1
    rfl
  · have hg : Measurable fun p : (Hist Unit α ℝ t × Unit) × α ↦ (histPairs p.1.1, p.2) :=
      ((measurable_histPairs t).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    refine HasCondDistrib.comp_right (hf := hg)
      (Z := fun ω ↦ ((history O A Y t ω, O t ω), A t ω)) ?_
    convert h.hasCondDistrib_feedback t using 1
    ext p : 1
    rfl
  · rw [onlineKernel_ofAlgorithm_apply h T s]
    change _ = (P.map (histPairs ∘ history O A Y T)).map pairsHist
    rw [Measure.map_map (measurable_pairsHist T)
      ((measurable_histPairs T).comp (h.measurable_history T))]
    rfl

end Incognita.P003
