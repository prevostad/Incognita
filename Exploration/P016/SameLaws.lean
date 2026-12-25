/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P016.ExchangeRateSource
public import Incognita.P013.Gain

/-! # P016, cor:same-laws: offline data from the target laws (draft)

It waits here for `ExchangeRateSource`, and a later proof pull request moves it to
`Incognita/P016/`.

Proof of `Incognita.Statements.P016.offline_same_laws` [INC-P016, Corollary `cor:same-laws`],
following the paper. Two lemmas are shared with [INC-P016, Theorem `thm:main`].

* `tendsto_measure_zero_of_exchange`: `exchange_rate_source` for an alternative that changes the
  pair of laws of the arm `a` only.
* `eventually_lintegral_ofReal_le`: from a lower bound in probability to one in expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Identification
open Incognita.TransferBandits Incognita.P016

open scoped ENNReal Topology

namespace Incognita.Exploration.P016

/-- `exchange_rate_source` for an alternative that replaces the pair of laws of the arm `a` by
`(R, R')`, and any events `S T` on which `κ N_a(T) + κ' N'_a(T) ≤ (1 - δ) log T`. -/
lemma tendsto_measure_zero_of_exchange {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I ⊆ unitBandits α ×ˢ unitBandits α) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} {π : ℕ → PriorDataAlgorithm (Source α) α}
    (hρπ : SourceAssumption I ν' ρ π) {a : α} (ha : (ν a)[id] < bestMean ν)
    {R R' : ProbabilityMeasure ℝ} (hR : R ∈ unitIntervalLaws) (hR' : R' ∈ unitIntervalLaws)
    (hmem : ∀ νt νt' : Kernel α ℝ, νt ∈ unitBandits α → νt' ∈ unitBandits α → νt a = R →
      νt' a = R' → (∀ k, k ≠ a → νt k = ν k) → (∀ k, k ≠ a → νt' k = ν' k) → (νt, νt') ∈ I)
    (hRμ : bestMean ν < (R : Measure ℝ)[id]) (hκ : klDiv (ν a) R < ∞)
    (hκ' : klDiv (ν' a) R' < ∞) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {S : (T : ℕ) → Set (Source α × (Fin T → α × ℝ))}
    (hS : ∀ᶠ T : ℕ in atTop, ∀ x ∈ S T, (klDiv (ν a) R).toReal * onlineCount a x.2 +
      (klDiv (ν' a) R').toReal * sourceCount a x.1 ≤ (1 - δ) * Real.log T) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T (S T)) atTop (𝓝 0) := by
  classical
  have hν'1 : IsMarkovKernel ν' := (hI hνν').2.1
  obtain ⟨νt, hνt, hνta, hνtk⟩ := P008.exists_update (hI hνν').1 a
    (Q := R) ⟨inferInstance, mem_unitIntervalLaws_iff.1 hR⟩
  obtain ⟨νt', hνt', hνt'a, hνt'k⟩ := P008.exists_update (hI hνν').2 a
    (Q := R') ⟨inferInstance, mem_unitIntervalLaws_iff.1 hR'⟩
  have hzero : ∀ j, j ≠ a → klDiv (ν' j) (νt' j) = 0 := fun j hj ↦ by
    rw [hνt'k j hj, klDiv_self]
  have h := exchange_rate_source hK hI hνν' hρπ ha
    (hmem νt νt' hνt hνt' hνta hνt'a hνtk hνt'k) hνtk (by rwa [hνta]) (by rwa [hνta])
    (fun j ↦ by
      by_cases hj : j = a
      · rwa [hj, hνt'a]
      · rw [hzero j hj]
        exact ENNReal.zero_lt_top) hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hS] with T hT
  refine measure_mono fun x hx ↦ ?_
  change (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
    ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - δ) * Real.log T
  rw [Finset.sum_eq_single a (fun j _ hj ↦ by rw [hzero j hj]; simp) (by simp), hνta, hνt'a]
  exact hT x hx

/-- From a lower bound outside an event `E` to one in expectation, for one probability space. -/
lemma lintegral_ofReal_le_add_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℕ} (hN : Measurable N) {Z : Ω → ℝ} {C L ε : ℝ} (hL : 0 < L)
    (hZ : ∀ x, Z x ≤ C) {E : Set Ω} (hE : ∀ x, x ∉ E → (Z x - ε) * L ≤ N x) :
    ∫⁻ x, ENNReal.ofReal (Z x) ∂μ ≤ (∫⁻ x, (N x : ℝ≥0∞) ∂μ) / ENNReal.ofReal L +
      ENNReal.ofReal ε + ENNReal.ofReal C * μ E := by
  have hNm' : Measurable fun x ↦ (N x : ℝ≥0∞) := measurable_from_top.comp hN
  have hNm : Measurable fun x ↦ (N x : ℝ≥0∞) / ENNReal.ofReal L := hNm'.div_const _
  calc ∫⁻ x, ENNReal.ofReal (Z x) ∂μ
      ≤ ∫⁻ x, ((N x : ℝ≥0∞) / ENNReal.ofReal L + ENNReal.ofReal ε) +
          E.indicator (fun _ ↦ ENNReal.ofReal C) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]
          exact (ENNReal.ofReal_le_ofReal (hZ x)).trans le_add_self
        · rw [Set.indicator_of_notMem hx, add_zero, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_div_of_pos hL]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          have := (le_div_iff₀ hL).2 (hE x hx)
          linarith
    _ = ((∫⁻ x, (N x : ℝ≥0∞) ∂μ) / ENNReal.ofReal L + ENNReal.ofReal ε) +
          ∫⁻ x, E.indicator (fun _ ↦ ENNReal.ofReal C) x ∂μ := by
        rw [lintegral_add_left (hNm.add_const _), lintegral_add_left hNm, lintegral_const,
          measure_univ, mul_one]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ hNm']
    _ ≤ _ := by
        gcongr
        exact lintegral_indicator_const_le _ _

/-- **From probability to expectation** [INC-P016, proofs of Corollary `cor:same-laws`, Step 4, and
of Theorem `thm:main`, Step 5]: if `Z_T ≤ C` and, for all `ε, η > 0`, `N_a(T) ≥ (Z_T - ε) log T`
outside events of probability at most `η` for large `T`, then
`liminf_T (E[N_a(T)]/log T - E[(Z_T)_+]) ≥ 0`. -/
lemma eventually_lintegral_ofReal_le {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {μ : (T : ℕ) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)] {N : (T : ℕ) → Ω T → ℕ}
    (hN : ∀ T, Measurable (N T)) {Z : (T : ℕ) → Ω T → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hZ : ∀ T x, Z T x ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ E : (T : ℕ) → Set (Ω T),
      (∀ᶠ T in atTop, μ T (E T) ≤ ENNReal.ofReal η) ∧
      ∀ T, ∀ x, x ∉ E T → (Z T x - ε) * Real.log T ≤ N T x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∫⁻ x, ENNReal.ofReal (Z T x) ∂(μ T) ≤
      (∫⁻ x, (N T x : ℝ≥0∞) ∂(μ T)) / ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := by
  obtain ⟨E, hE, hN'⟩ := h (ε / 2) (by positivity) (ε / 2 / (C + 1)) (by positivity)
  filter_upwards [hE, eventually_gt_atTop 1] with T hT hT1
  refine (lintegral_ofReal_le_add_measure (hN T) (Real.log_pos (by exact_mod_cast hT1)) (hZ T)
    (hN' T)).trans ?_
  rw [add_assoc]
  gcongr
  calc ENNReal.ofReal (ε / 2) + ENNReal.ofReal C * μ T (E T)
      ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal C * ENNReal.ofReal (ε / 2 / (C + 1)) := by gcongr
    _ = ENNReal.ofReal (ε / 2 + C * (ε / 2 / (C + 1))) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C * (ε / 2 / (C + 1)) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith

/-- [INC-P016, Corollary `cor:same-laws`] When the source laws are the target laws, each source
sample of a suboptimal arm saves one pull, on the sample path and inside the positive part. -/
theorem offline_same_laws {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓠 : Set (ProbabilityMeasure ℝ)} (h𝓠 : 𝓠 ⊆ unitIntervalLaws)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = {p | p.1 = p.2 ∧ ∀ k, ∃ Q ∈ 𝓠, (Q : Measure ℝ) = p.1 k}) {ν : Kernel α ℝ}
    (hν : (ν, ν) ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ} {π : ℕ → PriorDataAlgorithm (Source α) α}
    (hρπ : SourceAssumption I ν ρ π) {a : α} (ha : (ν a)[id] < bestMean ν) {κ : ℝ≥0∞}
    (hκdef : κ = ⨅ Q ∈ {Q ∈ 𝓠 | bestMean ν < (Q : Measure ℝ)[id]}, klDiv (ν a) Q)
    (hκ : κ < ∞) :
    0 < κ ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
          (1 / κ.toReal - sourceCount a x.1 / Real.log T - ε) * Real.log T}) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      ∫⁻ x, ENNReal.ofReal (1 / κ.toReal - sourceCount a x.1 / Real.log T)
          ∂(sourceGame ν ρ ν π T) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := by
  have hunit : ∀ {ν₁ : Kernel α ℝ}, (∀ k, ∃ Q ∈ 𝓠, (Q : Measure ℝ) = ν₁ k) →
      ν₁ ∈ unitBandits α := fun {ν₁} h ↦ by
    refine ⟨⟨fun k ↦ ?_⟩, fun k ↦ ?_⟩ <;> obtain ⟨Q, hQ, hQk⟩ := h k <;> rw [← hQk]
    exacts [inferInstance, mem_unitIntervalLaws_iff.1 (h𝓠 hQ)]
  have hIsub : I ⊆ unitBandits α ×ˢ unitBandits α := by
    rw [hI]
    rintro ⟨ν₁, ν₂⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1
    exact ⟨hunit h2, hunit h2⟩
  have hν𝓠 : ∀ k, ∃ Q ∈ 𝓠, (Q : Measure ℝ) = ν k := by
    rw [hI] at hν
    exact hν.2
  have hν1 : IsMarkovKernel ν := (hIsub hν).1.1
  have hne : Nonempty α := ⟨a⟩
  have hbest : bestMean ν ≤ 1 := ciSup_le fun k ↦
    (integral_id_mem_Icc_of_ae_mem_Icc ((hIsub hν).1.2 k)).2
  -- Step 1
  have hκ0 : 0 < κ := by
    obtain ⟨P, hP⟩ : ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a :=
      ⟨⟨ν a, inferInstance⟩, rfl⟩
    refine (P013.kInfUpper_unitIntervalLaws_pos (P := P) (μ := bestMean ν)
      (mem_unitIntervalLaws_iff.2 (hP ▸ (hIsub hν).1.2 a)) (hP ▸ ha) hbest).trans_le ?_
    rw [hκdef, ← hP]
    exact le_iInf₂ fun Q hQ ↦ kInfUpper_le (h𝓠 hQ.1) hQ.2.le
  have hκr : 0 < κ.toReal := ENNReal.toReal_pos hκ0.ne' hκ.ne
  -- Steps 2 and 3
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν ρ ν π T
      {x | (onlineCount a x.2 : ℝ) <
        (1 / κ.toReal - sourceCount a x.1 / Real.log T - ε) * Real.log T}) atTop (𝓝 0) := by
    intro ε hε
    rcases le_or_gt (1 / κ.toReal - ε) 0 with hy | hy
    · refine tendsto_const_nhds.congr fun T ↦ ?_
      refine ((congrArg _ ?_).trans measure_empty).symm
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have hx' : (onlineCount a x.2 : ℝ) <
        (1 / κ.toReal - sourceCount a x.1 / Real.log T - ε) * Real.log T := hx
      have hl := Real.log_natCast_nonneg T
      have h1 : (0 : ℝ) ≤ sourceCount a x.1 / Real.log T := by positivity
      have h2 : (0 : ℝ) ≤ onlineCount a x.2 := by positivity
      nlinarith
    -- an alternative law `Q` with `(1/κ_a - ε) KL(ν_a, Q) < 1`
    have hlt : κ < ENNReal.ofReal (1 / (1 / κ.toReal - ε)) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hκ.ne, lt_one_div hκr hy]
      linarith
    obtain ⟨Q, hQ, hQκ⟩ : ∃ Q ∈ {Q ∈ 𝓠 | bestMean ν < (Q : Measure ℝ)[id]},
        klDiv (ν a) Q < ENNReal.ofReal (1 / (1 / κ.toReal - ε)) := by
      simpa only [iInf_lt_iff, exists_prop] using hκdef.symm.trans_lt hlt
    have hQtop : klDiv (ν a) Q < ∞ := hQκ.trans ENNReal.ofReal_lt_top
    have hk0 : 0 ≤ (klDiv (ν a) Q).toReal := ENNReal.toReal_nonneg
    have hk : (1 / κ.toReal - ε) * (klDiv (ν a) Q).toReal < 1 := by
      have h := (ENNReal.lt_ofReal_iff_toReal_lt hQtop.ne).1 hQκ
      rw [lt_div_iff₀ hy] at h
      linarith
    have hprod := mul_nonneg hy.le hk0
    refine tendsto_measure_zero_of_exchange hK hIsub hν hρπ ha (h𝓠 hQ.1) (h𝓠 hQ.1) ?_ hQ.2 hQtop
      hQtop (δ := (1 - (1 / κ.toReal - ε) * (klDiv (ν a) Q).toReal) / 2)
      ⟨by linarith, by linarith⟩ ?_
    · intro νt νt' _ _ h1 h2 h3 h4
      rw [hI]
      refine ⟨Kernel.ext fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases hka : k = a
      · exact hka ▸ h1.trans h2.symm
      · exact (h3 k hka).trans (h4 k hka).symm
      · exact ⟨Q, hQ.1, hka ▸ h1.symm⟩
      · obtain ⟨Q', hQ', h⟩ := hν𝓠 k
        exact ⟨Q', hQ', h.trans (h3 k hka).symm⟩
    · filter_upwards [eventually_gt_atTop 1] with T hT x hx
      have hx' : (onlineCount a x.2 : ℝ) <
        (1 / κ.toReal - sourceCount a x.1 / Real.log T - ε) * Real.log T := hx
      have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
      have h1 : (onlineCount a x.2 : ℝ) + sourceCount a x.1 ≤ (1 / κ.toReal - ε) * Real.log T := by
        have h2 : (sourceCount a x.1 : ℝ) / Real.log T * Real.log T = sourceCount a x.1 :=
          div_mul_cancel₀ _ hl.ne'
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1 hk0
      nlinarith
  refine ⟨hκ0, hprob, fun ε hε ↦ ?_⟩
  -- Step 4
  have hgame : ∀ T, IsProbabilityMeasure (sourceGame ν ρ ν π T) := fun T ↦ by
    unfold sourceGame
    infer_instance
  refine eventually_lintegral_ofReal_le (μ := fun T ↦ sourceGame ν ρ ν π T)
    (N := fun T x ↦ onlineCount a x.2)
    (Z := fun T x ↦ 1 / κ.toReal - sourceCount a x.1 / Real.log T) (C := 1 / κ.toReal)
    (fun T ↦ (measurable_onlineCount a).comp measurable_snd) (by positivity) (fun T x ↦ ?_)
    (fun ε hε η hη ↦ ⟨_, (hprob ε hε).eventually_le_const (ENNReal.ofReal_pos.2 hη),
      fun T x hx ↦ not_lt.1 hx⟩) hε
  have := Real.log_natCast_nonneg T
  have h1 : (0 : ℝ) ≤ sourceCount a x.1 / Real.log T := by positivity
  linarith

end Incognita.Exploration.P016
