/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Elementary

/-! # P004, Lemmas `lem:sup`, `lem:decomp`, `lem:termA`, `lem:termB` and `lem:termC`

Proofs of the frozen statements of the lemmas of Appendix `sec:proof-main`, in LML's array model,
almost surely:

* `imed_count_index_le` ([INC-P004, Lemma `lem:sup`(a)]): `|{t ≥ K : A_t = i, I⋆(t) ≤ x}| ≤ e^x`;
* `imed_count_bestMean_le` ([INC-P004, Lemma `lem:sup`(b)]):
  `|{t ≥ K : A_t = i, m̂⋆(t) ≤ μ}| ≤ sup_{s ≥ 1} w_s(X_{j,·}; μ)`;
* `imed_decomp` ([INC-P004, Lemma `lem:decomp`]);
* `imed_termA`, `imed_termB`, `imed_termC` ([INC-P004, Lemmas `lem:termA`, `lem:termB`,
  `lem:termC`]).

The finite-horizon pathwise bounds are those of the proof of `imed_pullCount_le`
(`Incognita/P004/UpperBound.lean`); a count over all rounds, or over all `s ≥ 1`, is a `Set.encard`,
bounded through its finite subsets (`encard_le_of_forall_finset_le`) or written as a sum of
indicators (`ENNReal.tsum_set_one`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Bandits.ArrayModel
  LMLExplore.Bandits Incognita.StochasticBandits

open scoped ENNReal

namespace Incognita.P004

/-- A set of natural numbers all of whose finite subsets have at most `c` elements has at most `c`
elements. -/
private lemma encard_le_of_forall_finset_le {S : Set ℕ} {c : ℝ≥0∞}
    (h : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → (F.card : ℝ≥0∞) ≤ c) :
    (S.encard : ℝ≥0∞) ≤ c := by
  classical
  rw [← ENNReal.tsum_set_one, _root_.tsum_subtype S (fun _ ↦ (1 : ℝ≥0∞)), ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun T ↦
    (le_of_eq ?_).trans (h ((range T).filter (· ∈ S)) fun t ht ↦ (mem_filter.1 ht).2)
  rw [Finset.card_filter, Nat.cast_sum]
  exact sum_congr rfl fun t _ ↦ by by_cases ht : t ∈ S <;> simp [ht]

/-- [INC-P004, Lemma `lem:sup`(a)] Let `ν ∈ 𝒮^α` and consider IMED with any tie rule. Then, for
every outcome, every arm `i` and every `x ∈ ℝ`, `|{t ≥ K : A_t = i, I⋆(t) ≤ x}| ≤ e^x`.
At such a round, `log N_i(t) ≤ I_i(t) = I⋆(t) ≤ x`, and `t ↦ N_i(t)` is injective on the rounds
where `i` is pulled, with values in `{1, …, ⌊e^x⌋}`. -/
theorem imed_count_index_le {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), ∀ (i : α) (x : ℝ),
      (({t : ℕ | Fintype.card α ≤ t ∧ Bandits.ArrayModel.action alg t ω = i ∧
          (⨅ a, Incognita.StochasticBandits.imedIndex t (Bandits.ArrayModel.hist alg ω t) a) ≤
            (x : EReal)}.encard : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (Real.exp x) := by
  have : StandardBorelSpace α := inferInstance
  filter_upwards [ae_imedIndex_le_arrayMeasure halg ν] with ω hω i x
  refine encard_le_of_forall_finset_le fun F hF ↦ ?_
  have hmem : ∀ t ∈ F, 1 ≤ pullCount (action alg) i t ω ∧
      (pullCount (action alg) i t ω : ℝ) ≤ Real.exp x := fun t ht ↦ by
    obtain ⟨htK, hA, hx⟩ := hF ht
    set n := pullCount (action alg) i t ω with hn
    have hn1 : 1 ≤ n := (pullCount_card_eq_one hω i).symm.trans_le (pullCount_mono _ htK ω)
    refine ⟨hn1, ?_⟩
    have hidx : imedIndex t (hist alg ω t) i ≤ (x : EReal) :=
      (hA ▸ le_iInf (hω t)).trans hx
    rw [imedIndex, ← pullCount_action_eq, ← hn] at hidx
    simp only [show n ≠ 0 by omega, ↓reduceIte] at hidx
    have hlog : ((Real.log n : ℝ) : EReal) ≤ (x : EReal) :=
      (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)).trans hidx
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (Real.log_le_iff_le_exp hnR).1 (EReal.coe_le_coe_iff.1 hlog)
  have hinj : Set.InjOn (fun t ↦ pullCount (action alg) i t ω) (F : Set ℕ) :=
    fun t₁ ht₁ t₂ ht₂ h ↦ LMLExplore.injective_pullCount_action (action alg) ω <| by
      have h1 := (hF ht₁).2.1
      have h2 := (hF ht₂).2.1
      exact Prod.ext (by dsimp only; rwa [h1, h2]) (h1.trans h2.symm)
  have hsub : F.image (fun t ↦ pullCount (action alg) i t ω) ⊆
      Icc 1 (Nat.floor (Real.exp x)) := fun n hn ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
    exact mem_Icc.2 ⟨(hmem t ht).1, Nat.le_floor (hmem t ht).2⟩
  calc (F.card : ℝ≥0∞) = ((F.image fun t ↦ pullCount (action alg) i t ω).card : ℝ≥0∞) := by
        rw [Finset.card_image_of_injOn hinj]
    _ ≤ ((Icc 1 (Nat.floor (Real.exp x))).card : ℝ≥0∞) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
    _ = ENNReal.ofReal (Nat.floor (Real.exp x) : ℝ) := by simp
    _ ≤ ENNReal.ofReal (Real.exp x) :=
        ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_pos x).le)

/-- [INC-P004, Lemma `lem:sup`(b)] Let `ν ∈ 𝒮^α` and consider IMED with any tie rule. Then, for
every outcome, all arms `i, j` and every `μ ∈ ℝ`,
`|{t ≥ K : A_t = i, m̂⋆(t) ≤ μ}| ≤ sup_{s ≥ 1} w_s(X_{j,·}; μ)`. Every finite subset of the rounds
lies in `[K, T)` for some `T`, where `card_filter_bestMean_le_le_iSup_devWeight` applies. -/
theorem imed_count_bestMean_le {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν), ∀ (i j : α) (μ : ℝ),
      (({t : ℕ | Fintype.card α ≤ t ∧ Bandits.ArrayModel.action alg t ω = i ∧
          Incognita.StochasticBandits.imedBestMean t (Bandits.ArrayModel.hist alg ω t) ≤ μ}.encard :
            ℕ∞) : ENNReal) ≤
        ⨆ s : ℕ, Incognita.StochasticBandits.devWeight μ (s + 1) (fun l ↦ ω.2 l j) := by
  have : StandardBorelSpace α := inferInstance
  filter_upwards [ae_imedIndex_le_arrayMeasure halg ν, ae_rewards_le_one_arrayMeasure hν]
    with ω hω hle1 i j μ
  refine encard_le_of_forall_finset_le fun F hF ↦ ?_
  refine le_trans ?_ (card_filter_bestMean_le_le_iSup_devWeight hω hle1 i j μ (F.sup id + 1))
  refine Nat.cast_le.2 (Finset.card_le_card fun t ht ↦ ?_)
  obtain ⟨htK, hA, hμ⟩ := hF ht
  exact mem_filter.2 ⟨mem_Ico.2 ⟨htK, Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)⟩, hA, hμ⟩

/-- [INC-P004, Lemma `lem:decomp`] Let `ν ∈ 𝒮^α`, let `i` be an arm, `μ ∈ ℝ` and `T ≥ 1`, and
consider IMED with any tie rule. Then almost surely
`N_i(T) ≤ 1 + ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) ≤ μ} + ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) > μ}`: this is
`pullCount_le_one_add_card_add_card` on the event where the arm drawn minimises the index
(`T ≥ 1` is not used). -/
theorem imed_decomp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (i : α) (μ : ℝ) {T : ℕ} (_hT : 1 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      Learning.pullCount (Bandits.ArrayModel.action alg) i T ω ≤
        1 + ((Finset.Ico (Fintype.card α) T).filter fun t ↦
              Bandits.ArrayModel.action alg t ω = i ∧
                Incognita.StochasticBandits.imedBestMean t
                  (Bandits.ArrayModel.hist alg ω t) ≤ μ).card +
          ((Finset.Ico (Fintype.card α) T).filter fun t ↦
              Bandits.ArrayModel.action alg t ω = i ∧
                μ < Incognita.StochasticBandits.imedBestMean t
                  (Bandits.ArrayModel.hist alg ω t)).card := by
  have : StandardBorelSpace α := inferInstance
  filter_upwards [ae_imedIndex_le_arrayMeasure halg ν] with ω hω
  exact pullCount_le_one_add_card_add_card hω i μ T

/-- The expectation of `sup_{s ≥ 1} w_s(X_{j,·}; μ)` under the array measure is `Γ(ν_j, μ)`: the
row `X_{j,·}` has the law `ν_j^ℕ`. -/
lemma lintegral_iSup_devWeight_arrayMeasure {α : Type*} [MeasurableSpace α]
    {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ∀ a, ν a ∈ semiBoundedLaws) (j : α) (μ : ℝ) :
    ∫⁻ ω, (⨆ s : ℕ, devWeight μ (s + 1) (fun l ↦ ω.2 l j)) ∂(arrayMeasure ν) =
      devFunctional (ν j) μ := by
  have hmp : MeasurePreserving (fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l j)
      (arrayMeasure ν) (Measure.infinitePi fun _ : ℕ ↦ ν j) :=
    ⟨by fun_prop, (hasLaw_row_arrayMeasure ν j).map_eq⟩
  have hae : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν j), ∀ l, x l ≤ 1 :=
    ae_all_iff.2 fun l ↦ by
      have hlaw := hasLaw_eval_infinitePi (fun _ : ℕ ↦ ν j) l
      exact ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ (hν j).2.1)
  have hmeas : AEMeasurable (fun x : ℕ → ℝ ↦ ⨆ s : ℕ, devWeight μ (s + 1) x)
      (Measure.infinitePi fun _ : ℕ ↦ ν j) :=
    AEMeasurable.iSup fun s ↦ aemeasurable_devWeight (Nat.succ_pos s) μ
      (hae.mono fun x hx l _ ↦ hx l)
  rw [devFunctional, ← hmp.map_eq]
  exact (lintegral_map' (hmp.map_eq.symm ▸ hmeas) (by fun_prop)).symm

/-- [INC-P004, Lemma `lem:termA`] Let `ν ∈ 𝒮^α`, let `i, j` be arms, `μ ∈ ℝ` and `T ≥ 1`, and
consider IMED with any tie rule. Then, with `T_A = ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) ≤ μ}`, almost
surely `T_A ≤ sup_{s ≥ 1} w_s(X_{j,·}; μ)` (`card_filter_bestMean_le_le_iSup_devWeight`), hence
`E T_A ≤ Γ(ν_j, μ)`; if moreover `ν_j ∈ 𝒮_2` and `μ < m_j`, then `Γ(ν_j, μ) < ∞`
(`gamma_lt_top`). `T ≥ 1` is not used. -/
theorem imed_termA {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (i j : α) (μ : ℝ) {T : ℕ} (_hT : 1 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    (∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = i ∧
            Incognita.StochasticBandits.imedBestMean t
              (Bandits.ArrayModel.hist alg ω t) ≤ μ).card : ℕ) : ENNReal) ≤
        ⨆ s : ℕ, Incognita.StochasticBandits.devWeight μ (s + 1) (fun l ↦ ω.2 l j)) ∧
    ∫⁻ ω, ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = i ∧
            Incognita.StochasticBandits.imedBestMean t
              (Bandits.ArrayModel.hist alg ω t) ≤ μ).card : ℕ) : ENNReal)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      Incognita.StochasticBandits.devFunctional (ν j) μ ∧
    (ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2 → μ < ∫ x, id x ∂(ν j) →
      Incognita.StochasticBandits.devFunctional (ν j) μ < ⊤) := by
  have : StandardBorelSpace α := inferInstance
  have hae : ∀ᵐ ω ∂(arrayMeasure ν),
      ((((Ico (Fintype.card α) T).filter fun t ↦
          action alg t ω = i ∧ imedBestMean t (hist alg ω t) ≤ μ).card : ℕ) : ℝ≥0∞) ≤
        ⨆ s : ℕ, devWeight μ (s + 1) (fun l ↦ ω.2 l j) := by
    filter_upwards [ae_imedIndex_le_arrayMeasure halg ν, ae_rewards_le_one_arrayMeasure hν]
      with ω hω hle1
    exact card_filter_bestMean_le_le_iSup_devWeight hω hle1 i j μ T
  refine ⟨hae, ?_, fun hj hμ ↦ gamma_lt_top hj hμ⟩
  exact (lintegral_mono_ae hae).trans_eq (lintegral_iSup_devWeight_arrayMeasure hν j μ)

/-- [INC-P004, Lemma `lem:termB`] Let `ν ∈ 𝒮^α` with `m⋆ < 1`, let `i` be an arm,
`δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`, `μ = m⋆ - δ` and `T ≥ 1`, `u_i = 𝒦_i - δ/(1 - m⋆)` and
`M_T = log T / (𝒦_i - 2δ/(1 - m⋆))`. Consider IMED with any tie rule. Then, with
`T_B = ∑_{t=K}^{T-1} 1{A_t = i, m̂⋆(t) > μ}`, almost surely
`T_B ≤ ∑_{s ≥ 1} 1{s 𝒦_inf(ν̂_{i,s}, μ) ≤ log T} ≤ M_T + T_C`, where
`T_C = ∑_{s ≥ 1} 1{𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i}`. The first inequality: `t ↦ N_i(t)` injects the
rounds of `T_B` into the first set (`mul_dInf_le_ofReal_log_of_lt_bestMean`); the second: the
`s ≥ M_T` of the first set are in the second (`dInf_le_of_mul_dInf_le_log`). The suboptimality of
`i` (`0 < gap ν i`) is not used. -/
theorem imed_termB {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {i : α} (_hi : 0 < Bandits.gap ν i) {δ : ℝ} (hδ : 0 < δ)
    (hδK : δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
      (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2)
    {T : ℕ} (hT : 1 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      ((((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = i ∧
            (⨆ a, ∫ x, id x ∂(ν a)) - δ <
              Incognita.StochasticBandits.imedBestMean t (Bandits.ArrayModel.hist alg ω t)).card :
                ℕ) : ENNReal) ≤
        (({s : ℕ | 1 ≤ s ∧ (s : ENNReal) *
            LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
              ((⨆ a, ∫ x, id x ∂(ν a)) - δ) ≤
            ENNReal.ofReal (Real.log T)}.encard : ℕ∞) : ENNReal) ∧
      (({s : ℕ | 1 ≤ s ∧ (s : ENNReal) *
            LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
              ((⨆ a, ∫ x, id x ∂(ν a)) - δ) ≤
            ENNReal.ofReal (Real.log T)}.encard : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (Real.log T /
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - 2 * δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)))) +
        (({s : ℕ | 1 ≤ s ∧
            ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
              (⨆ a, ∫ x, id x ∂(ν a)) : ENNReal) : EReal) ≤
            (((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
              (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)) : ℝ) :
                EReal)}.encard : ℕ∞) : ENNReal) := by
  have : StandardBorelSpace α := inferInstance
  filter_upwards [ae_imedIndex_le_arrayMeasure halg ν, ae_rewards_le_one_arrayMeasure hν]
    with ω hω hle1
  set mStar := ⨆ a, ∫ x, id x ∂(ν a)
  set Kval := (dInf semiBoundedLaws (ν i) mStar).toReal
  set M_T := Real.log T / (Kval - 2 * δ / (1 - mStar)) with hMT
  set S₁ := {s : ℕ | 1 ≤ s ∧ (s : ℝ≥0∞) * dInf semiBoundedLaws
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) (mStar - δ) ≤
    ENNReal.ofReal (Real.log T)}
  set S₂ := {s : ℕ | 1 ≤ s ∧ ((dInf semiBoundedLaws
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal) ≤
    ((Kval - δ / (1 - mStar) : ℝ) : EReal)}
  constructor
  · set F := (Ico (Fintype.card α) T).filter fun t ↦
      action alg t ω = i ∧ mStar - δ < imedBestMean t (hist alg ω t)
    have hinj : Set.InjOn (fun t ↦ pullCount (action alg) i t ω) (F : Set ℕ) :=
      fun t₁ ht₁ t₂ ht₂ h ↦ LMLExplore.injective_pullCount_action (action alg) ω <| by
        have h1 := (mem_filter.1 (Finset.mem_coe.1 ht₁)).2.1
        have h2 := (mem_filter.1 (Finset.mem_coe.1 ht₂)).2.1
        exact Prod.ext (by dsimp only; rwa [h1, h2]) (h1.trans h2.symm)
    have hsub : ((F.image fun t ↦ pullCount (action alg) i t ω : Finset ℕ) : Set ℕ) ⊆ S₁ := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
      obtain ⟨htIco, hA, hμ⟩ := mem_filter.1 ht
      have htK := (mem_Ico.1 htIco).1
      exact ⟨(pullCount_card_eq_one hω i).symm.trans_le (pullCount_mono _ htK ω),
        mul_dInf_le_ofReal_log_of_lt_bestMean hω hle1 htK (mem_Ico.1 htIco).2 hA hμ⟩
    rw [← Finset.card_image_of_injOn hinj]
    simpa using ENat.toENNReal_le.2 (Finset.card_le_encard fun a ha ↦ hsub (Finset.mem_coe.2 ha))
  · have h1m : 0 < 1 - mStar := by linarith
    have hden : 0 < Kval - 2 * δ / (1 - mStar) := by
      have : 2 * δ / (1 - mStar) < Kval := by rw [div_lt_iff₀ h1m]; linarith
      linarith
    have hMT0 : 0 ≤ M_T := div_nonneg (Real.log_nonneg (by exact_mod_cast hT)) hden.le
    have hsub : S₁ ⊆ ((Icc 1 (Nat.floor M_T) : Finset ℕ) : Set ℕ) ∪ S₂ := by
      rintro s ⟨hs1, hmul⟩
      rcases le_or_gt (s : ℝ) M_T with hsM | hsM
      · exact Or.inl (Finset.mem_coe.2 (mem_Icc.2 ⟨hs1, Nat.le_floor hsM⟩))
      · exact Or.inr ⟨hs1, dInf_le_of_mul_dInf_le_log hs1 (fun l _ ↦ hle1 l i) hm hδ hδK hT
          hmul hsM.le⟩
    calc ((S₁.encard : ℕ∞) : ℝ≥0∞)
        ≤ (((((Icc 1 (Nat.floor M_T) : Finset ℕ) : Set ℕ) ∪ S₂).encard : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_le.2 (Set.encard_le_encard hsub)
      _ ≤ ((((Icc 1 (Nat.floor M_T) : Finset ℕ) : Set ℕ).encard : ℕ∞) : ℝ≥0∞) +
            ((S₂.encard : ℕ∞) : ℝ≥0∞) := by
          rw [← ENat.toENNReal_add]
          exact ENat.toENNReal_le.2 (Set.encard_union_le _ _)
      _ ≤ ENNReal.ofReal M_T + ((S₂.encard : ℕ∞) : ℝ≥0∞) := by
          gcongr
          rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Nat.card_Icc,
            Nat.add_sub_cancel, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.floor_le hMT0)

/-- [INC-P004, Lemma `lem:termC`] Under the hypotheses of Lemma `lem:termB` (`ν ∈ 𝒮^α` with
`m⋆ < 1`, `i` a suboptimal arm, `δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`), `Λ̃_i(δ) > 0` and
`E T_C ≤ 1 / (1 - e^{-Λ̃_i(δ)})`, where `T_C = ∑_{s ≥ 1} 1{𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i}`,
`u_i = 𝒦_i - δ/(1 - m⋆)` and `Λ̃_i(δ) = Λ̃(ν_i, m⋆, u_i)`. The positivity is `subopt_chernoff`;
`T_C` is a sum of indicators (`ENNReal.tsum_set_one`), whose expectation is the supremum over `T`
of the sums over `1 ≤ s < T` bounded in `sum_measure_dInf_le_le`. Only `δ > 0` is used, not
`δ < (1 - m⋆) 𝒦_i / 2`, nor the finiteness of the arms and `K ≥ 2`. -/
@[nolint unusedArguments]
theorem imed_termC {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {i : α} (hi : 0 < Bandits.gap ν i) {δ : ℝ} (hδ : 0 < δ)
    (_hδK : δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
      (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2) :
    0 < Incognita.StochasticBandits.chernoffRate (ν i) (⨆ a, ∫ x, id x ∂(ν a))
        ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))) ∧
    ∫⁻ ω, (({s : ℕ | 1 ≤ s ∧
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l i))
            (⨆ a, ∫ x, id x ∂(ν a)) : ENNReal) : EReal) ≤
          (((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)) : ℝ) :
              EReal)}.encard : ℕ∞) : ENNReal) ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      ENNReal.ofReal (1 / (1 - Real.exp (-Incognita.StochasticBandits.chernoffRate (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))
        ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a)))))) := by
  set mStar := ⨆ a, ∫ x, id x ∂(ν a)
  set Kval := (dInf semiBoundedLaws (ν i) mStar).toReal
  set u := Kval - δ / (1 - mStar)
  have h1m : 0 < 1 - mStar := by linarith
  have hmi : ∫ x, id x ∂(ν i) < mStar := by rw [Bandits.gap] at hi; linarith
  have hu : u < Kval := sub_lt_self Kval (div_pos hδ h1m)
  have hlaw : ∀ l, HasLaw (fun ω : ProbSpace α ℝ ↦ ω.2 l i) (ν i) (arrayMeasure ν) :=
    fun l ↦ hasLaw_snd_apply_arrayMeasure ν l i
  have hind : iIndepFun (fun l (ω : ProbSpace α ℝ) ↦ ω.2 l i) (arrayMeasure ν) :=
    (iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp
      (show Function.Injective (fun l : ℕ ↦ (l, i)) from fun _ _ h ↦ (Prod.mk.inj h).1)
  refine ⟨(subopt_chernoff (hν i) hlaw hind hmi hm le_rfl).2 u hu, ?_⟩
  -- `T_C` as a sum of indicators of events
  set D : ℕ → ProbSpace α ℝ → EReal := fun s ω ↦ ((dInf semiBoundedLaws
    ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal)
  set E : ℕ → Set (ProbSpace α ℝ) := fun s ↦ {ω | 1 ≤ s ∧ D s ω ≤ (u : EReal)}
  have hpt : ∀ ω : ProbSpace α ℝ, ((({s : ℕ | 1 ≤ s ∧ D s ω ≤ (u : EReal)}.encard : ℕ∞)) :
      ℝ≥0∞) = ∑' s, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    rw [← ENNReal.tsum_set_one, _root_.tsum_subtype _ (fun _ ↦ (1 : ℝ≥0∞))]
    congr 1
  -- each event is null-measurable: the row `i` has the law `ν_i^ℕ`
  have hmp : MeasurePreserving (fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l i)
      (arrayMeasure ν) (Measure.infinitePi fun _ : ℕ ↦ ν i) :=
    ⟨by fun_prop, (hasLaw_row_arrayMeasure ν i).map_eq⟩
  have hae : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν i), ∀ l, x l ≤ 1 :=
    ae_all_iff.2 fun l ↦ by
      have hlaw := hasLaw_eval_infinitePi (fun _ : ℕ ↦ ν i) l
      exact ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ (hν i).2.1)
  have hE : ∀ s, NullMeasurableSet (E s) (arrayMeasure ν) := fun s ↦ by
    by_cases hs : 1 ≤ s
    · have hd₀ := aemeasurable_dInf_empirical hs mStar (hae.mono fun x hx l _ ↦ hx l)
      have hd : AEMeasurable (D s) (arrayMeasure ν) :=
        measurable_coe_ennreal_ereal.comp_aemeasurable
          (hd₀.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
      have hEs : E s = {ω | D s ω ≤ (u : EReal)} := by ext ω; simp [E, hs]
      rw [hEs]
      exact hd.nullMeasurable measurableSet_Iic
    · have hEs : E s = ∅ := by ext ω; simp [E, hs]
      rw [hEs]
      exact nullMeasurableSet_empty
  refine (lintegral_congr hpt).trans_le ?_
  rw [lintegral_tsum fun s ↦ aemeasurable_const.indicator₀ (hE s)]
  rw [tsum_congr fun s ↦ lintegral_indicator_const₀ (hE s) 1, ENNReal.tsum_eq_iSup_nat]
  simp_rw [one_mul]
  refine iSup_le fun T ↦ le_trans ?_ (sum_measure_dInf_le_le (hν i) hmi hm hu T)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hT]
  have hE0 : E 0 = ∅ := by ext ω; simp [E]
  rw [hE0, measure_empty, zero_add]
  exact sum_le_sum fun s hs ↦ measure_mono fun ω hω ↦ hω.2

end Incognita.P004
