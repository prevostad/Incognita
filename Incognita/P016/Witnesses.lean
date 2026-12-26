/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Witnesses
public import Incognita.TransferBandits.CappedTransferChecks
public import Incognita.TransferBandits.CappedTransferEvents
public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.OnlineKL
public import Incognita.TransferBandits.SeveralSources
public import Incognita.TransferBandits.SourceStrategy
public import Incognita.TransferBandits.UnitStacks

/-! # Joint satisfiability of the hypotheses of the frozen statements of P016

For each frozen statement `Incognita.Statements.P016.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4). The instance is
`nuHalf`: `δ_0` on the arm `false` and `Ber(1/2)` on the arm `true`, so that `μ⋆ = 1/2 < 1` and the
arm `false` is suboptimal; the alternative `nuAlt` has the law `Ber(3/4)` on the arm `false`. The
learner is the source-ignoring KL-UCB of LMLExplore, which is consistent on all pairs of instances
and for every source strategy, with one stack per arm or with any set of stacks
(`klucbLearner_isConsistentUnder_any`).

`isCriticalArm_nuHalf` is a witness of `IsCriticalArm`: with `L ≡ 1/2`, the mean gap and the source
laws `nuHalf`, the ceiling of the arm `false` is `1/2 = μ⋆`. `isCriticalArm_nuQuarter` is another
one, whose source law `Ber(1/4)` has a positive variance: `L ≡ 1/4` and the source laws `nuQuarter`.
The schedule of Capped-Transfer is that of `exists_cappedSchedule_log`. For
`pull_consequences`, `nuDirac` has the laws `δ_0` and `δ_{1/2}`, whose samples are almost surely
typical.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

/-! ### The instances -/

/-- The instance `δ_0` on the arm `false`, `Ber(1/2)` on the arm `true`. -/
noncomputable def nuHalf : Kernel Bool ℝ where
  toFun b := if b then P013.lawHalf else P013.lawZero
  measurable' := measurable_of_countable _

/-- The law `Ber(3/4)`. -/
noncomputable abbrev lawAlt : ProbabilityMeasure ℝ :=
  ⟨Ber((1 : ℝ), 0, (⟨3 / 4, by norm_num, by norm_num⟩ : unitInterval)), inferInstance⟩

/-- The alternative: `Ber(3/4)` on the arm `false`, `Ber(1/2)` on the arm `true`. -/
noncomputable def nuAlt : Kernel Bool ℝ where
  toFun b := if b then P013.lawHalf else lawAlt
  measurable' := measurable_of_countable _

lemma nuHalf_false : nuHalf false = P013.lawZero := rfl
lemma nuHalf_true : nuHalf true = P013.lawHalf := rfl
lemma nuAlt_false : nuAlt false = lawAlt := rfl
lemma nuAlt_true : nuAlt true = P013.lawHalf := rfl

lemma lawAlt_mem : lawAlt ∈ unitIntervalLaws := bernoulliMeasure_mem_unitIntervalLaws _

lemma mean_lawAlt : (lawAlt : Measure ℝ)[id] = 3 / 4 :=
  TauCeti.Probability.integral_id_bernoulliMeasure _

lemma nuHalf_mem : nuHalf ∈ unitBandits Bool :=
  ⟨⟨Bool.forall_bool.2 ⟨P013.lawZero.property, P013.lawHalf.property⟩⟩, Bool.forall_bool.2
    ⟨mem_unitIntervalLaws_iff.1 P013.lawZero_mem, mem_unitIntervalLaws_iff.1 P013.lawHalf_mem⟩⟩

lemma nuAlt_mem : nuAlt ∈ unitBandits Bool :=
  ⟨⟨Bool.forall_bool.2 ⟨lawAlt.property, P013.lawHalf.property⟩⟩, Bool.forall_bool.2
    ⟨mem_unitIntervalLaws_iff.1 lawAlt_mem, mem_unitIntervalLaws_iff.1 P013.lawHalf_mem⟩⟩

instance : IsMarkovKernel nuHalf := nuHalf_mem.1

lemma bestMean_nuHalf : bestMean nuHalf = 1 / 2 := by
  unfold bestMean
  exact le_antisymm (ciSup_le (Bool.forall_bool.2
    ⟨P013.mean_lawZero.trans_le (by norm_num), P013.mean_lawHalf.le⟩))
    (le_ciSup_of_le (Set.finite_range _).bddAbove true P013.mean_lawHalf.ge)

lemma false_suboptimal : (nuHalf false)[id] < bestMean nuHalf :=
  P013.mean_lawZero_lt.trans_eq bestMean_nuHalf.symm

lemma bestMean_lt_nuAlt : bestMean nuHalf < (nuAlt false)[id] :=
  bestMean_nuHalf.trans_lt (lt_of_lt_of_eq (by norm_num) mean_lawAlt.symm)

lemma nuAlt_eq_of_ne {k : Bool} (hk : k ≠ false) : nuAlt k = nuHalf k := by
  rw [Bool.eq_true_of_not_eq_false hk, nuAlt_true, nuHalf_true]

lemma klDiv_nuHalf_nuAlt : klDiv (nuHalf false) (nuAlt false) = ENNReal.ofReal (Real.log 4) := by
  refine (klDiv_bernoulliMeasure one_ne_zero _ _).trans ?_
  rw [Set.Icc.coe_zero, klBer_zero_left (by norm_num), ← Real.log_inv]
  norm_num

lemma klDiv_nuHalf_nuAlt_pos : 0 < klDiv (nuHalf false) (nuAlt false) :=
  (ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num))).trans_eq klDiv_nuHalf_nuAlt.symm

lemma klDiv_nuHalf_nuAlt_lt_top : klDiv (nuHalf false) (nuAlt false) < ∞ :=
  klDiv_nuHalf_nuAlt.trans_lt ENNReal.ofReal_lt_top

lemma nuHalf_false_eq_dirac : nuHalf false = Measure.dirac (0 : ℝ) := by simp [nuHalf_false]

/-- For the mean gap and `L ≡ 1`, the ceiling of the arm `false` is `1 > μ⋆`: it is not critical. -/
lemma not_isCriticalArm_nuHalf :
    ¬ IsCriticalArm unitMeanClass (fun _ : Bool ↦ 1) nuHalf nuHalf false := by
  rintro ⟨h, -⟩
  norm_num [bestMean_nuHalf, nuHalf_false_eq_dirac, unitCeiling_unitMeanClass_dirac_zero] at h

/-- Witness of `IsCriticalArm`: the mean gap, `L ≡ 1/2`, `ν = ν' = nuHalf` and the arm `false`. -/
lemma isCriticalArm_nuHalf :
    IsCriticalArm unitMeanClass (fun _ : Bool ↦ 1 / 2) nuHalf nuHalf false := by
  refine ⟨?_, by rw [bestMean_nuHalf]; norm_num, ?_⟩
  · rw [bestMean_nuHalf, nuHalf_false_eq_dirac]
    exact unitCeiling_unitMeanClass_dirac_zero (by norm_num)
  · refine lt_of_le_of_lt (biInf_le _ (i := P013.lawHalf) ⟨P013.lawHalf_mem, ?_, ?_⟩)
      (P013.klDiv_lawZero_lawHalf.trans_lt ENNReal.ofReal_lt_top)
    · rw [unitIpm_unitMeanClass, nuHalf_false, P013.mean_lawHalf, P013.mean_lawZero]
      norm_num
    · rw [bestMean_nuHalf, P013.mean_lawHalf]

/-! ### The learner -/

/-- The learner that ignores its source data and plays KL-UCB, at every horizon. -/
noncomputable abbrev klucbLearner (ι : Type*) : ℕ → PriorDataAlgorithm (Source ι) Bool :=
  fun _ ↦ PriorDataAlgorithm.ofAlgorithm (Source ι) Bandits.klucb

/-- The source-ignoring KL-UCB is consistent on all pairs of instances with one stack per arm, for
every source strategy. -/
lemma klucbLearner_isConsistentUnder (ρ : ℕ → SourceSpace Bool → Bool → ℕ)
    (hρ : IsSourceStrategy ρ) :
    IsConsistentUnder (unitBandits Bool ×ˢ unitBandits Bool) ρ (klucbLearner Bool) := by
  intro ν ν' hνν' k hk c hc
  have := hνν'.1.1
  have hgame (T : ℕ) : sourceGame ν' ρ ν (klucbLearner Bool) T =
      gameMeasure ν' (ρ T) ν (TransferAlgorithm.ofAlgorithm Bandits.klucb) T := by
    rw [sourceGame, priorGame, gameMeasure]
    exact congrArg _ (Kernel.ext fun s ↦ PriorDataAlgorithm.onlineKernel_ofAlgorithm _ ν T s s)
  simp only [hgame]
  exact P008.ofAlgorithm_isConsistentOn_unitBandits P002.card_bool
    Relations.isConsistentOnUnit_klucb ν ν' hνν' ρ hρ k ((lt_bestMean_iff ν k).1 hk) c hc

/-- `𝒞(I₂, N') ⊆ 𝒞(I₁, N')` when `I₁ ⊆ I₂`. -/
lemma isConsistentUnder_anti {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    {I₁ I₂ : Set (Kernel α ℝ × Kernel ι ℝ)} (h : I₁ ⊆ I₂) {ρ : ℕ → SourceSpace ι → ι → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : IsConsistentUnder I₂ ρ π) :
    IsConsistentUnder I₁ ρ π :=
  fun ν ν' hνν' ↦ hπ ν ν' (h hνν')

/-- Witness of `IsConsistentOnAllSizes` and of `SourceAssumption`: KL-UCB on any class of pairs of
instances. -/
lemma klucbLearner_isConsistentOnAllSizes {I : Set (Kernel Bool ℝ × Kernel Bool ℝ)}
    (hI : I ⊆ unitBandits Bool ×ˢ unitBandits Bool) :
    IsConsistentOnAllSizes I (klucbLearner Bool) :=
  fun n ↦ isConsistentUnder_anti hI
    (klucbLearner_isConsistentUnder _ fun T ↦ isSizeRule_constSize (n T))

/-! ### The statements -/

/-- Hypotheses of `change_of_measure` (lem:change): trivial prior data and randomisation, and the
learner that always pulls the arm `false`. -/
lemma change_of_measure_satisfiable :
    ∃ (P P' : Measure Unit) (Q : Measure Unit) (ν νt : Kernel Bool ℝ) (a : Bool)
      (f : (n : ℕ) → Unit × Unit × (Fin n → Bool × ℝ) → Bool)
      (E : Set (Unit × Unit × (Fin 0 → Bool × ℝ))),
      2 ≤ Fintype.card Bool ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      IsProbabilityMeasure Q ∧ ν ∈ unitBandits Bool ∧ νt ∈ unitBandits Bool ∧
      (∀ k, k ≠ a → νt k = ν k) ∧ 0 < klDiv (ν a) (νt a) ∧ klDiv (ν a) (νt a) < ∞ ∧
      (∀ n, Measurable (f n)) ∧ MeasurableSet E :=
  ⟨Measure.dirac (), Measure.dirac (), Measure.dirac (), nuHalf, nuAlt, false, fun _ _ ↦ false,
    Set.univ, P002.card_bool, inferInstance, inferInstance, inferInstance, nuHalf_mem, nuAlt_mem,
    fun _ ↦ nuAlt_eq_of_ne, klDiv_nuHalf_nuAlt_pos, klDiv_nuHalf_nuAlt_lt_top,
    fun _ ↦ measurable_const, MeasurableSet.univ⟩

/-- Hypotheses of `exchange_rate_prior_data` (prop:general), those of its second claim included
(`T = 2`, since `log 2 ≤ κ` for `κ = log 4`). -/
lemma exchange_rate_prior_data_satisfiable :
    ∃ (P P' : Measure Unit) (Q : Measure Unit) (ν νt : Kernel Bool ℝ) (a : Bool) (κ δ : ℝ)
      (G : ℕ → Set (Unit × Unit × (Bool → ℕ → ℝ)))
      (f : (n : ℕ) → Unit × Unit × (Fin n → Bool × ℝ) → Bool) (T : ℕ),
      2 ≤ Fintype.card Bool ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      IsProbabilityMeasure Q ∧ ν ∈ unitBandits Bool ∧ νt ∈ unitBandits Bool ∧
      (∀ k, k ≠ a → νt k = ν k) ∧ 0 < klDiv (ν a) (νt a) ∧ klDiv (ν a) (νt a) < ∞ ∧
      κ = (klDiv (ν a) (νt a)).toReal ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ T, G T = {x | ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ Real.log T / κ →
        ∑ i ∈ Finset.range s, llr (ν a) (νt a) (x.2.2 a i) ≤ κ * s + δ / 2 * Real.log T}) ∧
      (∀ n, Measurable (f n)) ∧ 2 ≤ T ∧ Real.log T ≤ κ * T / 2 := by
  refine ⟨Measure.dirac (), Measure.dirac (), Measure.dirac (), nuHalf, nuAlt, false, _, 1 / 2,
    _, fun _ _ ↦ false, 2, P002.card_bool, inferInstance, inferInstance, inferInstance, nuHalf_mem,
    nuAlt_mem, fun _ ↦ nuAlt_eq_of_ne, klDiv_nuHalf_nuAlt_pos, klDiv_nuHalf_nuAlt_lt_top, rfl,
    by norm_num, fun _ ↦ rfl, fun _ ↦ measurable_const, le_rfl, ?_⟩
  rw [klDiv_nuHalf_nuAlt, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
  push_cast
  linarith

/-- Hypotheses of `source_likelihood_ratio` (lem:source-lr): equal laws and constant sizes. -/
lemma source_likelihood_ratio_satisfiable :
    ∃ (ν' νt' : Kernel Bool ℝ) (N : SourceSpace Bool → Bool → ℕ), ν' ∈ unitBandits Bool ∧
      νt' ∈ unitBandits Bool ∧ (∀ j, ν' j ≪ νt' j) ∧ IsSizeRule N :=
  ⟨nuHalf, nuHalf, constSize fun _ ↦ 1, nuHalf_mem, nuHalf_mem,
    fun _ ↦ Measure.AbsolutelyContinuous.rfl, isSizeRule_constSize _⟩

/-- Hypotheses of `uniform_lln` (lem:lln): `P = Ber(0)`, `Q = Ber(1/2)`, `B = η = 1`. -/
lemma uniform_lln_satisfiable :
    ∃ (P Q : ProbabilityMeasure ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ℕ → Ω → ℝ) (B η : ℝ), P ∈ unitIntervalLaws ∧ Q ∈ unitIntervalLaws ∧
      klDiv (P : Measure ℝ) Q < ∞ ∧ IsProbabilityMeasure μ ∧ (∀ i, Measurable (ξ i)) ∧
      (∀ i, μ.map (ξ i) = P) ∧ iIndepFun ξ μ ∧ 0 < B ∧ 0 < η :=
  ⟨P013.lawZero, P013.lawHalf, ℕ → ℝ, inferInstance,
    Measure.infinitePi fun _ ↦ (P013.lawZero : Measure ℝ), fun i ω ↦ ω i, 1, 1, P013.lawZero_mem,
    P013.lawHalf_mem, P013.klDiv_lawZero_lawHalf.trans_lt ENNReal.ofReal_lt_top, inferInstance,
    fun i ↦ measurable_pi_apply i, fun i ↦ Measure.infinitePi_map_eval _ i,
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id, one_pos, one_pos⟩

/-- Hypotheses of `exchange_rate_source` (prop:exchange): the class of all pairs of instances, no
source samples and KL-UCB; the alternative changes the target law of the arm `false` only. -/
lemma exchange_rate_source_satisfiable :
    ∃ (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (ν ν' : Kernel Bool ℝ)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool)
      (a : Bool) (νt νt' : Kernel Bool ℝ) (δ : ℝ), 2 ≤ Fintype.card Bool ∧
      I ⊆ unitBandits Bool ×ˢ unitBandits Bool ∧ (ν, ν') ∈ I ∧ SourceAssumption I ν' ρ π ∧
      (ν a)[id] < bestMean ν ∧ (νt, νt') ∈ I ∧ (∀ k, k ≠ a → νt k = ν k) ∧
      bestMean ν < (νt a)[id] ∧ klDiv (ν a) (νt a) < ∞ ∧ (∀ j, klDiv (ν' j) (νt' j) < ∞) ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨unitBandits Bool ×ˢ unitBandits Bool, nuHalf, nuHalf, _, klucbLearner Bool, false, nuAlt, nuHalf,
    1 / 2, P002.card_bool, subset_rfl, ⟨nuHalf_mem, nuHalf_mem⟩,
    (klucbLearner_isConsistentOnAllSizes subset_rfl).sourceAssumption _ fun _ ↦ 0,
    false_suboptimal, ⟨nuAlt_mem, nuHalf_mem⟩, fun _ ↦ nuAlt_eq_of_ne, bestMean_lt_nuAlt,
    klDiv_nuHalf_nuAlt_lt_top, fun j ↦ by rw [klDiv_self]; exact ENNReal.zero_lt_top,
    by norm_num⟩

/-- Hypotheses of `offline_same_laws` (cor:same-laws): `𝒬` is the set of all laws on `[0, 1]`. -/
lemma offline_same_laws_satisfiable :
    ∃ (𝓠 : Set (ProbabilityMeasure ℝ)) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ))
      (ν : Kernel Bool ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ)
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool) (a : Bool) (κ : ℝ≥0∞),
      2 ≤ Fintype.card Bool ∧ 𝓠 ⊆ unitIntervalLaws ∧
      I = {p | p.1 = p.2 ∧ ∀ k, ∃ Q ∈ 𝓠, (Q : Measure ℝ) = p.1 k} ∧ (ν, ν) ∈ I ∧
      SourceAssumption I ν ρ π ∧ (ν a)[id] < bestMean ν ∧
      κ = ⨅ Q ∈ {Q ∈ 𝓠 | bestMean ν < (Q : Measure ℝ)[id]}, klDiv (ν a) Q ∧ κ < ∞ := by
  refine ⟨unitIntervalLaws, _, nuHalf, _, klucbLearner Bool, false, _, P002.card_bool, subset_rfl,
    rfl, ⟨rfl, fun k ↦ ?_⟩,
    (klucbLearner_isConsistentOnAllSizes ?_).sourceAssumption _ fun _ ↦ 0, false_suboptimal, rfl,
    ?_⟩
  · cases k
    · exact ⟨P013.lawZero, P013.lawZero_mem, rfl⟩
    · exact ⟨P013.lawHalf, P013.lawHalf_mem, rfl⟩
  · rintro ⟨ν₁, ν₂⟩ ⟨(rfl : ν₁ = ν₂), hQ⟩
    refine (and_self_iff (a := ν₁ ∈ unitBandits Bool)).2 ⟨⟨fun k ↦ ?_⟩, fun k ↦ ?_⟩ <;>
      obtain ⟨Q, hQm, hQk⟩ := hQ k <;> rw [← hQk]
    exacts [inferInstance, mem_unitIntervalLaws_iff.1 hQm]
  · exact lt_of_le_of_lt (biInf_le _ (i := lawAlt) ⟨lawAlt_mem, bestMean_lt_nuAlt⟩)
      klDiv_nuHalf_nuAlt_lt_top

/-- Hypotheses of `strict_alternatives` (lem:perturb): `P = P' = Ber(0)`, `Q = Q' = Ber(1/2)`. -/
lemma strict_alternatives_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : ProbabilityMeasure ℝ) (μ : ℝ)
      (Q Q' : ProbabilityMeasure ℝ) (η : ℝ), 𝓕 ∈ unitDistanceClasses ∧ 0 < l ∧
      P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ unitIpm 𝓕 P P' ≤ l ∧
      (P : Measure ℝ)[id] < μ ∧ μ < 1 ∧ Q ∈ unitIntervalLaws ∧ Q' ∈ unitIntervalLaws ∧
      μ ≤ (Q : Measure ℝ)[id] ∧ unitIpm 𝓕 Q Q' ≤ l ∧ klDiv (P : Measure ℝ) Q < ∞ ∧
      klDiv (P' : Measure ℝ) Q' < ∞ ∧ 0 < η :=
  have h : klDiv (P013.lawZero : Measure ℝ) P013.lawHalf < ∞ :=
    P013.klDiv_lawZero_lawHalf.trans_lt ENNReal.ofReal_lt_top
  ⟨unitMeanClass, 1, P013.lawZero, P013.lawZero, 1 / 2, P013.lawHalf, P013.lawHalf, 1,
    P013.unitMeanClass_mem, one_pos, P013.lawZero_mem, P013.lawZero_mem,
    by rw [unitIpm_self]; exact zero_le_one, P013.mean_lawZero_lt, by norm_num, P013.lawHalf_mem,
    P013.lawHalf_mem, P013.mean_lawHalf.ge, by rw [unitIpm_self]; exact zero_le_one, h, h, one_pos⟩

/-- Hypotheses of `sample_path_lower_bound` (thm:main), those of its three claims included: the mean
gap, `L ≡ 1`, no source samples and KL-UCB. The arm is not critical and the ratios are tight. -/
lemma sample_path_lower_bound_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ))
      (ν ν' : Kernel Bool ℝ) (ρ : ℕ → SourceSpace Bool → Bool → ℕ)
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool) (a : Bool), 2 ≤ Fintype.card Bool ∧
      𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) ∧ (ν, ν') ∈ I ∧
      SourceAssumption I ν' ρ π ∧ (ν a)[id] < bestMean ν ∧ ¬ IsCriticalArm 𝓕 L ν ν' a ∧
      HasTightRatio ν' ρ a :=
  ⟨unitMeanClass, fun _ ↦ 1, unitClosedDriftClass unitMeanClass fun _ ↦ 1, nuHalf, nuHalf, _,
    klucbLearner Bool, false, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ one_pos, Or.inl rfl,
    unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ one_pos) nuHalf_mem),
    (klucbLearner_isConsistentOnAllSizes (I := unitClosedDriftClass unitMeanClass fun _ ↦ 1)
      fun _ hp ↦ ⟨hp.1, hp.2.1⟩).sourceAssumption _ fun _ ↦ 0,
    false_suboptimal, not_isCriticalArm_nuHalf, hasTightRatio_constSize_zero nuHalf false⟩

/-- Hypotheses of `constant_convex` (lem:convex): the mean gap, `L ≡ 1` and `ν = ν' = nuHalf`. -/
lemma constant_convex_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧ ν ∈ unitBandits Bool ∧
      ν' ∈ unitBandits Bool ∧ (ν a)[id] < bestMean ν :=
  ⟨unitMeanClass, fun _ ↦ 1, nuHalf, nuHalf, false, P002.card_bool, P013.unitMeanClass_mem,
    fun _ ↦ one_pos, nuHalf_mem, nuHalf_mem, false_suboptimal⟩

/-- Hypotheses of `ceiling_formula` (lem:ceiling), those of its three claims included. -/
lemma ceiling_formula_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (P P' : ProbabilityMeasure ℝ) (l : ℝ), 𝓕 ∈ unitDistanceClasses ∧
      P ∈ unitIntervalLaws ∧ P' ∈ unitIntervalLaws ∧ 0 ≤ l :=
  ⟨unitMeanClass, P013.lawZero, P013.lawHalf, 1, P013.unitMeanClass_mem, P013.lawZero_mem,
    P013.lawHalf_mem, zero_le_one⟩

/-! ### Several sources -/

/-- The laws of one source, equal to the target laws `nuHalf`, indexed by `Bool × Fin 1`. -/
noncomputable abbrev nuHalfSource : Kernel (Bool × Fin 1) ℝ := nuHalf.comap Prod.fst measurable_fst

/-- The pair `(nuHalf, nuHalfSource)` is in `Θ_m` for `m = 1` and `L ≡ 1/2`. -/
lemma nuHalf_mem_severalSourceClass :
    (nuHalf, nuHalfSource) ∈ severalSourceClass meanBand fun _ : Bool × Fin 1 ↦ 1 / 2 :=
  mem_severalSourceClass_meanBand.2 ⟨nuHalf_mem, ⟨inferInstance, fun j ↦ nuHalf_mem.2 j.1⟩,
    fun k i ↦ by simp [Kernel.comap_apply]⟩

/-- The expected numbers of pulls of the source-ignoring KL-UCB do not depend on the prior data. -/
lemma integral_onlineCount_klucbLearner {ι : Type*} (Q : Measure (Source ι))
    [IsProbabilityMeasure Q] (ν : Kernel Bool ℝ) [IsMarkovKernel ν] (k : Bool) (T : ℕ) :
    ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame Q ν (klucbLearner ι T) T) = ∫ h, (onlineCount k h : ℝ)
      ∂(onlineKernel (TransferAlgorithm.ofAlgorithm Bandits.klucb) ν T (0 : Source Bool)) := by
  have h : (klucbLearner ι T).onlineKernel ν T = Kernel.const _
      (onlineKernel (TransferAlgorithm.ofAlgorithm Bandits.klucb) ν T (0 : Source Bool)) :=
    Kernel.ext fun z ↦ PriorDataAlgorithm.onlineKernel_ofAlgorithm _ ν T z _
  rw [priorGame, h, Measure.compProd_const,
    integral_fun_snd fun h : Fin T → Bool × ℝ ↦ (onlineCount k h : ℝ)]
  simp

/-- The source-ignoring KL-UCB is consistent for any source stacks and any sizes. -/
lemma klucbLearner_isConsistentUnder_any {ι : Type*} [MeasurableSpace ι]
    {I : Set (Kernel Bool ℝ × Kernel ι ℝ)}
    (hI : ∀ p ∈ I, p.1 ∈ unitBandits Bool ∧ p.2 ∈ unitBandits ι)
    (ρ : ℕ → SourceSpace ι → ι → ℕ) : IsConsistentUnder I ρ (klucbLearner ι) := by
  intro ν ν' hνν' k hk c hc
  obtain ⟨hν, hν'⟩ := hI _ hνν'
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  refine (klucbLearner_isConsistentUnder (fun _ ↦ constSize 0) (fun _ ↦ isSizeRule_constSize 0)
    ν nuHalf ⟨hν, nuHalf_mem⟩ k hk c hc).congr fun T ↦ ?_
  rw [sourceGame, sourceGame, integral_onlineCount_klucbLearner, integral_onlineCount_klucbLearner]

/-- Hypotheses of `several_sources_alternative` (lem:alt-several): one source with the target laws
`nuHalf` and `L ≡ 1/2`, so that the source of the arm `false` is at its boundary. -/
lemma several_sources_alternative_satisfiable :
    ∃ (m : ℕ) (L : Bool × Fin m → ℝ) (I : Set (Kernel Bool ℝ × Kernel (Bool × Fin m) ℝ))
      (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin m) ℝ) (a : Bool) (P : ProbabilityMeasure ℝ)
      (P' : Fin m → ProbabilityMeasure ℝ) (η : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ m ∧
      (∀ j, 0 < L j) ∧ (I = severalSourceClass meanBand L ∨
        I = severalSourceClass strictMeanBand L ∨ I = severalSourceClass oneSidedMeanBand L ∨
        I = severalSourceClass strictOneSidedMeanBand L) ∧ (ν, ν') ∈ I ∧
      (ν a)[id] < bestMean ν ∧ (P : Measure ℝ) = ν a ∧ (∀ i, (P' i : Measure ℝ) = ν' (a, i)) ∧
      bestMean ν < 1 ∧ 0 < η :=
  ⟨1, fun _ ↦ 1 / 2, _, nuHalf, nuHalfSource, false, P013.lawZero, fun _ ↦ P013.lawZero, 1,
    P002.card_bool, le_rfl, fun _ ↦ by norm_num, Or.inl rfl, nuHalf_mem_severalSourceClass,
    false_suboptimal, rfl, fun _ ↦ rfl, by rw [bestMean_nuHalf]; norm_num, one_pos⟩

/-- Hypotheses of `several_sources_lower_bound` (thm:several): the instance of
`several_sources_alternative_satisfiable`, no source samples and KL-UCB. The source of the arm
`false` is at its boundary, and its ratios are tight. -/
lemma several_sources_lower_bound_satisfiable :
    ∃ (m : ℕ) (L : Bool × Fin m → ℝ) (I : Set (Kernel Bool ℝ × Kernel (Bool × Fin m) ℝ))
      (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin m) ℝ)
      (ρ : ℕ → SourceSpace (Bool × Fin m) → Bool × Fin m → ℕ)
      (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin m)) Bool) (a : Bool)
      (P : ProbabilityMeasure ℝ) (P' : Fin m → ProbabilityMeasure ℝ), 2 ≤ Fintype.card Bool ∧
      1 ≤ m ∧ (∀ j, 0 < L j) ∧ (I = severalSourceClass meanBand L ∨
        I = severalSourceClass strictMeanBand L ∨ I = severalSourceClass oneSidedMeanBand L ∨
        I = severalSourceClass strictOneSidedMeanBand L) ∧ (ν, ν') ∈ I ∧
      SourceAssumption I ν' ρ π ∧ (ν a)[id] < bestMean ν ∧ (P : Measure ℝ) = ν a ∧
      (∀ i, (P' i : Measure ℝ) = ν' (a, i)) ∧ (∃ i, (ν' (a, i))[id] = bestMean ν - L (a, i)) ∧
      ∀ i, (ν' (a, i))[id] = bestMean ν - L (a, i) → HasTightRatio ν' ρ (a, i) := by
  refine ⟨1, fun _ ↦ 1 / 2, _, nuHalf, nuHalfSource, fun _ ↦ constSize 0, klucbLearner _, false,
    P013.lawZero, fun _ ↦ P013.lawZero, P002.card_bool, le_rfl, fun _ ↦ by norm_num, Or.inl rfl,
    nuHalf_mem_severalSourceClass, Or.inl ⟨fun _ ↦ isSizeRule_constSize 0,
      klucbLearner_isConsistentUnder_any (fun p hp ↦ ?_) _⟩,
    false_suboptimal, rfl, fun _ ↦ rfl, ⟨0, ?_⟩,
    fun i _ ↦ hasTightRatio_constSize_zero nuHalfSource (false, i)⟩
  · have h := mem_severalSourceClass_meanBand.1 hp
    exact ⟨h.1, h.2.1⟩
  · rw [bestMean_nuHalf, sub_self]
    exact P013.mean_lawZero

/-! ### The boundary and the stopping property -/

/-- Hypotheses of `learner_rate` (prop:scale), with sizes `n` that satisfy the condition of its
conclusion for every rate `g ≥ 1`. -/
lemma learner_rate_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ))
      (ν ν' : Kernel Bool ℝ) (a : Bool) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool)
      (n : ℕ → Bool → ℕ), 2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) ∧ (ν, ν') ∈ I ∧
      (ν a)[id] < bestMean ν ∧ IsConsistentOnAllSizes I π ∧
      ∀ T : ℕ, 2 ≤ T → (n T a : ℝ) ≤ 1 * Real.log T :=
  ⟨unitMeanClass, fun _ ↦ 1, unitClosedDriftClass unitMeanClass fun _ ↦ 1, nuHalf, nuHalf, false,
    klucbLearner Bool, fun _ _ ↦ 0, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ one_pos,
    Or.inl rfl, unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ one_pos) nuHalf_mem), false_suboptimal,
    klucbLearner_isConsistentOnAllSizes fun _ hp ↦ ⟨hp.1, hp.2.1⟩,
    fun T _ ↦ by simpa using Real.log_natCast_nonneg T⟩

/-- Hypotheses of `no_best_learner` (cor:nobest): the critical arm of `isCriticalArm_nuHalf`. -/
lemma no_best_learner_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ))
      (ν ν' : Kernel Bool ℝ) (a : Bool) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool),
      2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) ∧ (ν, ν') ∈ I ∧
      (ν a)[id] < bestMean ν ∧ IsCriticalArm 𝓕 L ν ν' a ∧ IsConsistentOnAllSizes I π :=
  ⟨unitMeanClass, fun _ ↦ 1 / 2, unitClosedDriftClass unitMeanClass fun _ ↦ 1 / 2, nuHalf, nuHalf,
    false, klucbLearner Bool, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ by norm_num,
    Or.inl rfl, unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), false_suboptimal,
    isCriticalArm_nuHalf, klucbLearner_isConsistentOnAllSizes fun _ hp ↦ ⟨hp.1, hp.2.1⟩⟩

/-- Hypotheses of `stopping_property_needed` (prop:peek), those on the instance in its conclusion
included: the mean gap, `L ≡ 1/4` and `ν = ν' = nuHalf`, with `m(ν'_a) + L_a = 1/4 < 1/2 = μ⋆`. -/
lemma stopping_property_needed_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (ν ν' : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧
      (ν' a)[id] + L a < bestMean ν :=
  ⟨unitMeanClass, fun _ ↦ 1 / 4, nuHalf, nuHalf, false, P002.card_bool, P013.unitMeanClass_mem,
    fun _ ↦ by norm_num, unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), false_suboptimal, by
    rw [bestMean_nuHalf, nuHalf_false, P013.mean_lawZero]; norm_num⟩

/-! ### Capped-Transfer and the price of a rate -/

/-- Hypotheses of `capped_upper_bound` (thm:tight), those of its second item included: the critical
arm of `isCriticalArm_nuHalf`, the schedule of the rate `log (t ∨ 3)` and no source samples. -/
lemma capped_upper_bound_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (_ : CappedSchedule) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ), 2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧
      (∀ k, 0 < L k) ∧ (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧
      (∀ T, Measurable (ρ T)) ∧ unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν :=
  ⟨unitMeanClass, fun _ ↦ 1 / 2, exists_cappedSchedule_log.choose, nuHalf, nuHalf, false,
    fun _ ↦ constSize 0, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ by norm_num,
    unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), false_suboptimal,
    fun _ ↦ measurable_const, isCriticalArm_nuHalf.1.le⟩

/-- Hypotheses of `exact_asymptotics` (cor:exact), with a learner `π` as in its last claim: the arm
of `not_isCriticalArm_nuHalf`, no source samples (so the ratios are also tight) and KL-UCB. -/
lemma exact_asymptotics_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (_ : CappedSchedule)
      (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (ν ν' : Kernel Bool ℝ)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (a : Bool)
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool), 2 ≤ Fintype.card Bool ∧
      𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) ∧ (ν, ν') ∈ I ∧
      IsSourceStrategy ρ ∧ (ν a)[id] < bestMean ν ∧ ¬ IsCriticalArm 𝓕 L ν ν' a ∧
      HasTightRatio ν' ρ a ∧ IsConsistentUnder I ρ π :=
  ⟨unitMeanClass, fun _ ↦ 1, exists_cappedSchedule_log.choose,
    unitClosedDriftClass unitMeanClass fun _ ↦ 1, nuHalf, nuHalf, fun _ ↦ constSize 0, false,
    klucbLearner Bool, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ one_pos, Or.inl rfl,
    unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ one_pos) nuHalf_mem), fun _ ↦ isSizeRule_constSize 0,
    false_suboptimal, not_isCriticalArm_nuHalf, hasTightRatio_constSize_zero nuHalf false,
    klucbLearner_isConsistentUnder_any
      (I := unitClosedDriftClass unitMeanClass fun _ ↦ 1) (fun _ hp ↦ ⟨hp.1, hp.2.1⟩) _⟩

/-- Hypotheses of `deterministic_sizes_best` (cor:budget), with a learner `π` as in its second
claim: the instance of `exact_asymptotics_satisfiable`, no source samples and `C = 1`. -/
lemma deterministic_sizes_best_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (_ : CappedSchedule)
      (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (ν ν' : Kernel Bool ℝ) (C : ℝ)
      (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (π : ℕ → PriorDataAlgorithm (Source Bool) Bool),
      2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) ∧ (ν, ν') ∈ I ∧ 0 < C ∧
      IsSourceStrategy ρ ∧ (∀ T : ℕ, 2 ≤ T → ∑ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') ≤
        ENNReal.ofReal (C * Real.log T)) ∧ IsConsistentUnder I ρ π :=
  ⟨unitMeanClass, fun _ ↦ 1, exists_cappedSchedule_log.choose,
    unitClosedDriftClass unitMeanClass fun _ ↦ 1, nuHalf, nuHalf, 1, fun _ ↦ constSize 0,
    klucbLearner Bool, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ one_pos, Or.inl rfl,
    unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ one_pos) nuHalf_mem), one_pos,
    fun _ ↦ isSizeRule_constSize 0, fun T _ ↦ by simp [constSize],
    klucbLearner_isConsistentUnder_any
      (I := unitClosedDriftClass unitMeanClass fun _ ↦ 1) (fun _ hp ↦ ⟨hp.1, hp.2.1⟩) _⟩

/-- The law `Ber(1/4)`. -/
noncomputable abbrev lawQuarter : ProbabilityMeasure ℝ :=
  ⟨Ber((1 : ℝ), 0, (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval)), inferInstance⟩

/-- The source laws `Ber(1/4)` on the arm `false`, `Ber(1/2)` on the arm `true`. -/
noncomputable def nuQuarter : Kernel Bool ℝ where
  toFun b := if b then P013.lawHalf else lawQuarter
  measurable' := measurable_of_countable _

lemma mean_lawQuarter : (lawQuarter : Measure ℝ)[id] = 1 / 4 :=
  TauCeti.Probability.integral_id_bernoulliMeasure _

lemma nuQuarter_false : nuQuarter false = lawQuarter := rfl
lemma nuQuarter_true : nuQuarter true = P013.lawHalf := rfl

lemma nuQuarter_mem : nuQuarter ∈ unitBandits Bool :=
  ⟨⟨Bool.forall_bool.2 ⟨lawQuarter.property, P013.lawHalf.property⟩⟩, Bool.forall_bool.2
    ⟨mem_unitIntervalLaws_iff.1 (bernoulliMeasure_mem_unitIntervalLaws _),
      mem_unitIntervalLaws_iff.1 P013.lawHalf_mem⟩⟩

lemma variance_lawQuarter_pos : 0 < Var[id; (lawQuarter : Measure ℝ)] := by
  have h : Var[id; (lawQuarter : Measure ℝ)] = 1 / 4 * (1 - 1 / 4) :=
    TauCeti.Probability.variance_id_bernoulliMeasure _
  rw [h]
  norm_num

lemma nuHalf_nuQuarter_mem :
    (nuHalf, nuQuarter) ∈ unitClosedDriftClass unitMeanClass fun _ ↦ 1 / 4 := by
  refine ⟨nuHalf_mem, nuQuarter_mem, Bool.forall_bool.2 ⟨?_, ?_⟩⟩
  · rw [unitIpm_unitMeanClass, nuHalf_false, nuQuarter_false, P013.mean_lawZero, mean_lawQuarter]
    norm_num
  · rw [nuHalf_true, nuQuarter_true, unitIpm_self]
    norm_num

/-- Witness of `IsCriticalArm` with a source law of positive variance: the mean gap, `L ≡ 1/4`,
`ν = nuHalf`, `ν' = nuQuarter` and the arm `false`, whose ceiling is `1/4 + 1/4 = μ⋆`. -/
lemma isCriticalArm_nuQuarter :
    IsCriticalArm unitMeanClass (fun _ : Bool ↦ 1 / 4) nuHalf nuQuarter false := by
  have hd : unitIpm unitMeanClass P013.lawHalf (lawQuarter : Measure ℝ) ≤ 1 / 4 := by
    rw [unitIpm_unitMeanClass, P013.mean_lawHalf, mean_lawQuarter]
    norm_num
  refine ⟨?_, by rw [bestMean_nuHalf]; norm_num, ?_⟩
  · rw [bestMean_nuHalf, nuQuarter_false]
    refine le_antisymm (csSup_le ⟨_, P013.lawHalf, ⟨P013.lawHalf_mem, hd⟩, rfl⟩ ?_)
      (le_csSup ⟨1, mem_upperBounds_unitCeiling _ _ _⟩
        ⟨P013.lawHalf, ⟨P013.lawHalf_mem, hd⟩, P013.mean_lawHalf⟩)
    rintro _ ⟨Q, ⟨-, hQ⟩, rfl⟩
    rw [unitIpm_unitMeanClass, mean_lawQuarter] at hQ
    have := (le_abs_self _).trans hQ
    simp only
    linarith
  · refine lt_of_le_of_lt (biInf_le _ (i := P013.lawHalf) ⟨P013.lawHalf_mem, hd, ?_⟩)
      (P013.klDiv_lawZero_lawHalf.trans_lt ENNReal.ofReal_lt_top)
    rw [bestMean_nuHalf, P013.mean_lawHalf]

/-- The learner `constArm true` never pulls the arm `false`. -/
lemma integral_onlineCount_constArm_true (ν' ν : Kernel Bool ℝ)
    (ρ : ℕ → SourceSpace Bool → Bool → ℕ) (T : ℕ) :
    ∫ x, (onlineCount false x.2 : ℝ)
      ∂(sourceGame ν' ρ ν (fun _ ↦ (TransferAlgorithm.constArm true).toPriorData) T) = 0 := by
  rw [sourceGame_toPriorData, gameMeasure]
  refine integral_eq_zero_of_ae (Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (measurable_from_nat.comp
      ((measurable_onlineCount _).comp measurable_snd)) measurable_const)
    (ae_of_all _ fun s ↦ ?_))
  filter_upwards [ae_onlineKernel_constArm true ν T s] with h hh
  simp [onlineCount, hh]

/-- Hypotheses of `price_every_learner` (prop:price (i)): the critical arm of
`isCriticalArm_nuQuarter`, `T` source samples of each arm and the learner that never pulls it. -/
lemma price_every_learner_satisfiable :
    ∃ (L : Bool → ℝ) (I : Set (Kernel Bool ℝ × Kernel Bool ℝ)) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (π : ℕ → PriorDataAlgorithm (Source Bool) Bool) (n : ℕ → Bool → ℕ) (c ε : ℝ),
      2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      (I = unitClosedDriftClass unitMeanClass L ∨ I = unitDriftClass unitMeanClass L) ∧
      (ν, ν') ∈ I ∧ (ν a)[id] < bestMean ν ∧ IsCriticalArm unitMeanClass L ν ν' a ∧
      0 < Var[id; ν' a] ∧ Tendsto (fun T : ℕ ↦ (n T a : ℝ) / Real.log T) atTop atTop ∧
      Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount a x.2 : ℝ)
        ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) / Real.log T) atTop (𝓝 0) ∧
      0 < c ∧ 0 < ε := by
  refine ⟨fun _ ↦ 1 / 4, _, nuHalf, nuQuarter, false,
    fun _ ↦ (TransferAlgorithm.constArm true).toPriorData, fun T _ ↦ T, 1, 1,
    P002.card_bool, fun _ ↦ by norm_num, Or.inl rfl, nuHalf_nuQuarter_mem, false_suboptimal,
    isCriticalArm_nuQuarter, variance_lawQuarter_pos, ?_, ?_, one_pos, one_pos⟩
  · have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, by
        filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)⟩
    refine (h.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr fun T ↦ ?_
    simp [inv_div]
  · simp only [integral_onlineCount_constArm_true, zero_div]
    exact tendsto_const_nhds

/-- Hypotheses of `price_capped` (prop:price (ii)), for every candidate `u₀`: the mean gap,
`L ≡ 1/2`, `ν = ν' = nuHalf`, no source samples and `T = u` large enough for the condition on the
gaps, since `τ_t`, `σ_t` and `1/M_t` tend to `0`. -/
lemma price_capped_satisfiable :
    ∃ S : CappedSchedule, ∀ u₀ : ℕ, ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (T u : ℕ)
      (N : SourceSpace Bool → Bool → ℕ) (ν ν' : Kernel Bool ℝ) (k : Bool), Fintype.card Bool = 2 ∧
      𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧ u₀ ≤ u ∧ u ≤ T ∧ Measurable N ∧
      (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ (∀ k, (ν k)[id] < bestMean ν → ∀ t, u ≤ t →
        max (3 * S.margin t) (8 * S.width t + 8 / S.grid t) ≤ bestMean ν - (ν k)[id]) ∧
      (ν k)[id] < bestMean ν := by
  obtain ⟨S, -⟩ := exists_cappedSchedule_log
  have h1 : Tendsto (fun t ↦ 3 * S.margin t) atTop (𝓝 0) := by
    simpa using S.tendsto_margin.const_mul 3
  have h2 : Tendsto (fun t ↦ 8 * S.width t + 8 / (S.grid t : ℝ)) atTop (𝓝 0) := by
    simpa using (S.tendsto_width.const_mul 8).add ((tendsto_natCast_atTop_atTop.comp
      S.isFastGridSchedule.tendsto_atTop).const_div_atTop 8)
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 ((h1.eventually_le_const (u := 1 / 2) (by norm_num)).and
    (h2.eventually_le_const (u := 1 / 2) (by norm_num)))
  refine ⟨S, fun u₀ ↦ ⟨unitMeanClass, fun _ ↦ 1 / 2, max u₀ u₁, max u₀ u₁, constSize 0, nuHalf,
    nuHalf, false, Fintype.card_bool, P013.unitMeanClass_mem, fun _ ↦ by norm_num, le_max_left _ _,
    le_rfl, measurable_const, unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), fun k hk t ht ↦ ?_,
    false_suboptimal⟩⟩
  have hu := hu₁ t ((le_max_right _ _).trans ht)
  cases k
  · rw [bestMean_nuHalf, nuHalf_false, P013.mean_lawZero, sub_zero]
    exact max_le hu.1 hu.2
  · rw [bestMean_nuHalf, nuHalf_true, P013.mean_lawHalf] at hk
    exact absurd hk (lt_irrefl _)

/-! ### The lemmas on Capped-Transfer -/

/-- Hypotheses of `typical_samples` (lem:cap-event), the condition `g(t) ≥ 8` of its second claim
included: `ν = ν' = nuHalf`, the schedule of the rate `log (t ∨ 3)` and `t` large. -/
lemma typical_samples_satisfiable :
    ∃ (S : CappedSchedule) (ν ν' : Kernel Bool ℝ) (t : ℕ), 2 ≤ Fintype.card Bool ∧
      ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits Bool ∧ 3 ≤ t ∧ 8 ≤ S.rate t := by
  obtain ⟨S, -⟩ := exists_cappedSchedule_log
  obtain ⟨t, ht, h3⟩ := ((S.tendsto_rate.eventually_ge_atTop 8).and (eventually_ge_atTop 3)).exists
  exact ⟨S, nuHalf, nuHalf, t, P002.card_bool, nuHalf_mem, nuHalf_mem, h3, ht⟩

/-- Hypotheses of `optimal_index_block` (lem:opt), with sizes `N` as in its conclusion: the mean
gap, `L ≡ 1/2`, `ν = ν' = nuHalf` and one source sample of each arm. -/
lemma optimal_index_block_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (_ : CappedSchedule) (ν ν' : Kernel Bool ℝ)
      (N : SourceSpace Bool → Bool → ℕ), 2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧
      (∀ k, 0 < L k) ∧ (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ Measurable N :=
  ⟨unitMeanClass, fun _ ↦ 1 / 2, exists_cappedSchedule_log.choose, nuHalf, nuHalf, constSize 1,
    P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ by norm_num,
    unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), measurable_const⟩

/-- The instance `δ_0` on the arm `false`, `δ_{1/2}` on the arm `true`. -/
noncomputable def nuDirac : Kernel Bool ℝ :=
  Kernel.deterministic (fun b ↦ if b then 1 / 2 else 0) (measurable_of_countable _)

lemma nuDirac_apply (k : Bool) : nuDirac k = Measure.dirac (if k then 1 / 2 else 0) :=
  Kernel.deterministic_apply _ _

instance : IsMarkovKernel nuDirac := by unfold nuDirac; infer_instance

lemma nuDirac_mem : nuDirac ∈ unitBandits Bool := by
  refine ⟨inferInstance, fun k ↦ ?_⟩
  rw [nuDirac_apply]
  refine (ae_dirac_iff measurableSet_Icc).2 ?_
  cases k <;> norm_num

lemma bestMean_nuDirac : bestMean nuDirac = 1 / 2 := by
  unfold bestMean
  refine le_antisymm (ciSup_le (Bool.forall_bool.2 ⟨?_, ?_⟩))
    (le_ciSup_of_le (Set.finite_range _).bddAbove true ?_) <;> simp [nuDirac_apply]

/-- Under the array model of `nuDirac`, the samples are almost surely typical at every round
`t ≥ 2`, for source stacks constant equal to the means. -/
lemma ae_typicalSamples_nuDirac (S : CappedSchedule) {t : ℕ} (ht : 2 ≤ t) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure nuDirac),
      TypicalSamples S.rate nuDirac nuDirac t ω.2 fun k _ ↦ if k then 1 / 2 else 0 := by
  have h (j : ℕ) (k : Bool) : ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure nuDirac),
      ω.2 j k = if k then 1 / 2 else 0 := by
    have h1 : ∀ᵐ x ∂((Bandits.ArrayModel.arrayMeasure nuDirac).map fun ω ↦ ω.2 j k),
        x = if k then 1 / 2 else 0 := by
      rw [Bandits.ArrayModel.map_snd_apply_arrayMeasure, nuDirac_apply,
        ae_dirac_iff (measurableSet_singleton _)]
    exact ae_of_ae_map (by fun_prop) h1
  filter_upwards [ae_all_iff.2 fun j ↦ ae_all_iff.2 (h j)] with ω hω
  exact typicalSamples_of_eq nuDirac_apply nuDirac_apply ht
    (zero_lt_one.trans_le (S.one_le_rate t)) hω fun _ _ ↦ rfl

/-- Hypotheses of `pull_consequences` (lem:cap-opt), those of its conclusion included, at rounds `t`
as large as wanted: the mean gap, `L ≡ 1/2`, `ν = ν' = nuDirac`, for which the samples are almost
surely typical and the ceiling of the arm `false` is `1/2 = μ⋆`, and a large source. -/
lemma pull_consequences_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : Bool → ℝ) (S : CappedSchedule)
      (ν ν' : Kernel Bool ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ (∀ k, 0 < L k) ∧
      (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧
      unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν ∧
      ∀ t₀ : ℕ, ∃ (t : ℕ) (N : SourceSpace Bool → Bool → ℕ) (ω' : SourceSpace Bool)
        (w : RoundingSeed Bool) (alg : Learning.Algorithm Unit Bool ℝ), t₀ ≤ t ∧ Measurable N ∧
        ω' ∈ unitSourceSpace Bool ∧
        (∀ n (x : Fin n → Bool × ℝ), alg.policy n (pairsHist x, ()) =
          (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) ∧
        (∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), TypicalSamples S.rate ν ν' t ω.2 ω'.2) ∧
        S.rate t * Real.log t ≤ N ω' a := by
  obtain ⟨S, -⟩ := exists_cappedSchedule_log
  refine ⟨unitMeanClass, P013.unitMeanClass_mem, fun _ ↦ 1 / 2, S, nuDirac, nuDirac, false,
    P002.card_bool, fun _ ↦ by norm_num, unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuDirac_mem), ?_, ?_, fun t₀ ↦ ?_⟩
  · rw [bestMean_nuDirac, nuDirac_apply]
    simp
  · rw [bestMean_nuDirac, nuDirac_apply]
    exact (unitCeiling_unitMeanClass_dirac_zero (by norm_num)).le
  · obtain ⟨alg, halg⟩ := exists_algorithm_section
      (seededCapped P013.unitMeanClass_mem (fun _ : Bool ↦ 1 / 2) S (fun _ _ ↦ 0, fun _ _ ↦ 0))
      (sourceData (constSize fun _ ↦ ⌈S.rate (max t₀ 2) * Real.log (max t₀ 2 : ℕ)⌉₊)
        (fun _ ↦ 0, fun k _ ↦ if k then 1 / 2 else 0))
    exact ⟨max t₀ 2, _, _, _, alg, le_max_left _ _, measurable_const,
      fun k _ ↦ by cases k <;> norm_num, halg, ae_typicalSamples_nuDirac S (le_max_right _ _),
      Nat.le_ceil _⟩

/-- Hypotheses of `high_index_count` (lem:sub (a)): the mean gap, `L ≡ 1/2`, `ν = ν' = nuHalf`, one
source sample of each arm, equal to `0`, and the section of the learner at these data. -/
lemma high_index_count_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : Bool → ℝ) (S : CappedSchedule)
      (ν ν' : Kernel Bool ℝ) (a : Bool) (N : SourceSpace Bool → Bool → ℕ) (ω' : SourceSpace Bool)
      (w : RoundingSeed Bool) (alg : Learning.Algorithm Unit Bool ℝ), 2 ≤ Fintype.card Bool ∧
      (∀ k, 0 < L k) ∧ (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧
      Measurable N ∧ ω' ∈ unitSourceSpace Bool ∧
      ∀ n (x : Fin n → Bool × ℝ), alg.policy n (pairsHist x, ()) =
        (seededCapped h𝓕 L S w).policy n (sourceData N ω', x) := by
  obtain ⟨S, -⟩ := exists_cappedSchedule_log
  obtain ⟨alg, halg⟩ := exists_algorithm_section
    (seededCapped P013.unitMeanClass_mem (fun _ : Bool ↦ 1 / 2) S (fun _ _ ↦ 0, fun _ _ ↦ 0))
    (sourceData (constSize 1) (fun _ ↦ 0, fun _ _ ↦ 0))
  exact ⟨unitMeanClass, P013.unitMeanClass_mem, fun _ ↦ 1 / 2, S, nuHalf, nuHalf, false, _, _, _,
    alg, P002.card_bool, fun _ ↦ by norm_num, unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), false_suboptimal,
    measurable_const, fun _ _ ↦ by norm_num, halg⟩

/-- Hypotheses of `high_index_count_mean` (lem:sub (b)), with sizes and an event as in its
conclusion: the mean gap, `L ≡ 1/2`, `ν = ν' = nuHalf`, `γ = 1`, one source sample of each arm and
the whole source space. -/
lemma high_index_count_mean_satisfiable :
    ∃ (𝓕 : Set (ℝ → ℝ)) (L : Bool → ℝ) (_ : CappedSchedule) (ν ν' : Kernel Bool ℝ) (a : Bool)
      (γ : ℝ) (N : SourceSpace Bool → Bool → ℕ) (E : Set (SourceSpace Bool)),
      2 ≤ Fintype.card Bool ∧ 𝓕 ∈ unitDistanceClasses ∧ (∀ k, 0 < L k) ∧
      (ν, ν') ∈ unitClosedDriftClass 𝓕 L ∧ (ν a)[id] < bestMean ν ∧ 0 < γ ∧ Measurable N ∧
      MeasurableSet E ∧ sourceMeasure ν' E ≠ 0 := by
  have : IsProbabilityMeasure (sourceMeasure nuHalf) := by unfold sourceMeasure; infer_instance
  exact ⟨unitMeanClass, fun _ ↦ 1 / 2, exists_cappedSchedule_log.choose, nuHalf, nuHalf, false, 1,
    constSize 1, Set.univ, P002.card_bool, P013.unitMeanClass_mem, fun _ ↦ by norm_num,
    unitDriftClass_subset_unitClosedDriftClass
      (mem_unitDriftClass_self (fun _ ↦ by norm_num) nuHalf_mem), false_suboptimal, one_pos,
    measurable_const, MeasurableSet.univ, by simp⟩

end Incognita.P016
