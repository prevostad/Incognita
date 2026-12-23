/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.GridLimit
public import Incognita.P013.Projection
public import Incognita.P013.Unrounding

/-! # P013: the price of the grid for `W₁` and the mean gap

[INC-P013, Proposition `prop:rate`]. For `W₁` and the mean gap, the constant on the grid `S_M`
exceeds `D_a(c)` by at most an explicit quantity of order `1/M`.

As in the paper: an alternative pair on the grid is un-rounded (Lemma `lem:unround`), then mixed
with the pair `(ν_a, ν'_a)` and with the Dirac mass at `1`, to repair the mean and the distance;
this gives `J_a(x, c) ≤ J^(M)_a(x, c) + (x + c) η_M` (`unitProgramme_le_unitGridProgramme_add`),
and the growth of the programme (Lemma `lem:growth`) gives the bound on the constants. The
un-rounding holds without a finite divergence, so the weights `x = 0` and `c = 0` need no separate
treatment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P013

variable {𝓕 : Set (ℝ → ℝ)} {P P' : ProbabilityMeasure ℝ}

/-- [INC-P013, proof of Proposition `prop:rate`, Step 2] The mixture `(1 - t - s) Q + t P + s δ_1`:
its integrals, and its divergence from any law. -/
lemma exists_repair {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws)
    (hP : P ∈ unitIntervalLaws) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hts : t + s < 1) :
    ∃ S ∈ unitIntervalLaws, (∀ f ∈ unitTvClass, ∫ x, f x ∂(S : Measure ℝ) =
        (1 - t - s) * ∫ x, f x ∂(Q : Measure ℝ) + t * ∫ x, f x ∂(P : Measure ℝ) + s * f 1) ∧
      ∀ R : ProbabilityMeasure ℝ, klDiv (R : Measure ℝ) S ≤
        klDiv (R : Measure ℝ) Q + ENNReal.ofReal (Real.log (1 / (1 - (t + s)))) := by
  have hε : 0 < t + s := by linarith
  have hint : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws → ∀ {f : ℝ → ℝ},
      f ∈ unitTvClass → Integrable f (R : Measure ℝ) := fun hR _ hf ↦
    .of_mem_Icc 0 1 hf.1.aemeasurable ((mem_unitIntervalLaws_iff.1 hR).mono hf.2)
  have hmix : ∀ {A B S : ProbabilityMeasure ℝ} {a b : ℝ≥0}, A ∈ unitIntervalLaws →
      B ∈ unitIntervalLaws → (S : Measure ℝ) = a • (A : Measure ℝ) + b • (B : Measure ℝ) →
      ∀ f ∈ unitTvClass, ∫ x, f x ∂(S : Measure ℝ) =
        a * ∫ x, f x ∂(A : Measure ℝ) + b * ∫ x, f x ∂(B : Measure ℝ) := by
    intro A B S a b hA hB h f hf
    rw [h, integral_add_measure ((hint hA hf).smul_measure_nnreal)
      ((hint hB hf).smul_measure_nnreal), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  -- `ε = t + s` is the total weight of the correction, `t / ε` the share of `P` in it
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ≥0, (ε : ℝ) = t + s := ⟨⟨t + s, hε.le⟩, rfl⟩
  have hε1 : ε < 1 := NNReal.coe_lt_coe.1 (hεdef.trans_lt hts)
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ≥0, (v : ℝ) = t / (t + s) := ⟨⟨t / (t + s), by positivity⟩, rfl⟩
  have hv1 : v ≤ 1 := NNReal.coe_le_coe.1 (hvdef.trans_le ((div_le_one hε).2 (by linarith)))
  obtain ⟨C, hC, hCeq, -⟩ := exists_mem_unitIntervalLaws_mix hP diracProba_one_mem_unitIntervalLaws
    (add_tsub_cancel_of_le hv1)
  obtain ⟨S, hS, hSeq, -⟩ := exists_mem_unitIntervalLaws_mix hQ hC (tsub_add_cancel_of_le hε1.le)
  refine ⟨S, hS, fun f hf ↦ ?_, fun R ↦ ?_⟩
  · have hvε : (t + s) * (t / (t + s)) = t := mul_div_cancel₀ _ hε.ne'
    have h1 : ∫ x, f x ∂((diracProba 1 : ProbabilityMeasure ℝ) : Measure ℝ) = f 1 := by
      simp [diracProba]
    rw [hmix hQ hC hSeq f hf, hmix hP diracProba_one_mem_unitIntervalLaws hCeq f hf, h1,
      NNReal.coe_sub hε1.le, NNReal.coe_sub hv1, NNReal.coe_one, hεdef, hvdef]
    linear_combination (∫ x, f x ∂(P : Measure ℝ) - f 1) * hvε
  · have h := klDiv_smul_add_smul_le_add (μ := (R : Measure ℝ)) (ν := (Q : Measure ℝ))
      (C : Measure ℝ) hε1
    rwa [← hSeq, NNReal.coe_sub hε1.le, NNReal.coe_one, ← Real.log_inv, ← one_div, hεdef] at h

/-- [INC-P013, proof of Proposition `prop:rate`, Steps 1 and 2]
`J_a(x, c) ≤ J^(M)_a(x, c) + (x + c) η_M`. -/
lemma unitProgramme_le_unitGridProgramme_add (h𝓕 : 𝓕 ⊆ unitW1Class) (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) {l μ : ℝ} (hμ1 : μ < 1) (hd : unitIpm 𝓕 P P' < l) {M : ℕ}
    (hM : 1 ≤ M) {g ε : ℝ} (hg : g = l - unitIpm 𝓕 P P')
    (hε : ε = 1 / (M : ℝ) * (2 / g + (1 + 2 / g) / (1 - μ))) (hε1 : ε < 1) {x c : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) :
    unitProgramme 𝓕 l P P' μ x c ≤ unitGridProgramme M 𝓕 l P P' μ x c +
      ENNReal.ofReal ((x + c) * Real.log (1 / (1 - ε))) := by
  have hTv : 𝓕 ⊆ unitTvClass := fun f hf ↦ ⟨(h𝓕 hf).1, (h𝓕 hf).2.1⟩
  have hW : unitW1Class ⊆ unitTvClass := fun f hf ↦ ⟨hf.1, hf.2.1⟩
  have hM' : (0 : ℝ) < 1 / M := by
    have : (0 : ℝ) < M := Nat.cast_pos.2 hM
    positivity
  have hg0 : 0 < g := by linarith
  have hμ' : 0 < 1 - μ := by linarith
  have hl : 0 ≤ l := (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans hd.le
  -- the weights `t` and `s`
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (M : ℝ) * (2 / g) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 / (M : ℝ) + t) / (1 - μ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have htg : t * g = 2 * (1 / (M : ℝ)) := by rw [ht]; field_simp
  have hsμ : s * (1 - μ) = 1 / (M : ℝ) + t := by rw [hs, div_mul_cancel₀ _ hμ'.ne']
  have hεts : ε = t + s := by rw [hε, hs, ht]; ring
  have hη : 0 ≤ Real.log (1 / (1 - ε)) :=
    Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  rw [unitGridProgramme_eq_iInf, ← tsub_le_iff_right]
  refine le_iInf₂ fun p ⟨hp, hp1, hp2⟩ ↦ tsub_le_iff_right.2 ?_
  -- Step 1: un-round the pair
  obtain ⟨Q, hQ, hQK, hQW⟩ := exists_unround hM hP hp1
  obtain ⟨Q', hQ', hQK', hQW'⟩ := exists_unround hM hP' hp2
  have hdQ := fun {f} (hf : f ∈ unitW1Class) ↦
    abs_le.1 ((abs_integral_sub_le_unitIpm hW hQ hp.1 hf).trans hQW)
  have hdQ' := fun {f} (hf : f ∈ unitW1Class) ↦
    abs_le.1 ((abs_integral_sub_le_unitIpm hW hQ' hp.2.1 hf).trans hQW')
  -- Step 2: repair the constraints
  obtain ⟨S, hS, hSi, hSK⟩ := exists_repair hQ hP ht0.le hs0 (by linarith)
  obtain ⟨S', hS', hSi', hSK'⟩ := exists_repair hQ' hP' ht0.le hs0 (by linarith)
  have hmem : (S, S') ∈ unitAltPairs 𝓕 l μ := by
    refine ⟨hS, hS', ?_, Real.iSup_le (fun ⟨f, hf⟩ ↦ ?_) hl⟩
    · have hm := (hdQ id_mem_unitW1Class).1
      have hP0 := (integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hP)
        id_mem_unitTvClass).1
      have hQμ : μ - 1 / (M : ℝ) ≤ (Q : Measure ℝ)[id] := by linarith [hp.2.2.1]
      dsimp only
      rw [hSi id id_mem_unitTvClass, id_eq]
      have h1 := mul_le_mul_of_nonneg_left hQμ (by linarith : 0 ≤ 1 - t - s)
      have h2 := mul_nonneg ht0.le hP0
      have h3 : 0 ≤ (t + s) * (1 / (M : ℝ)) := by positivity
      nlinarith
    · have h1 := hdQ (h𝓕 hf)
      have h2 := hdQ' (h𝓕 hf)
      have h3 := abs_le.1 ((abs_integral_sub_le_unitIpm hTv hp.1 hp.2.1 hf).trans hp.2.2.2)
      have h4 := abs_le.1 (abs_integral_sub_le_unitIpm hTv hP hP' hf)
      dsimp only
      rw [hSi f (hTv hf), hSi' f (hTv hf)]
      have h5 : |∫ x, f x ∂(Q : Measure ℝ) - ∫ x, f x ∂(Q' : Measure ℝ)| ≤ l + 2 * (1 / (M : ℝ)) :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have h6 : |∫ x, f x ∂(P : Measure ℝ) - ∫ x, f x ∂(P' : Measure ℝ)| ≤ l - g :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc _ = |(1 - t - s) * (∫ x, f x ∂(Q : Measure ℝ) - ∫ x, f x ∂(Q' : Measure ℝ)) +
            t * (∫ x, f x ∂(P : Measure ℝ) - ∫ x, f x ∂(P' : Measure ℝ))| := by
            congr 1
            ring
        _ ≤ (1 - t - s) * (l + 2 * (1 / (M : ℝ))) + t * (l - g) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t - s)]
              exact mul_le_mul_of_nonneg_left h5 (by linarith)
            · rw [abs_mul, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left h6 ht0.le
        _ ≤ l := by
            have h7 : 0 ≤ (t + s) * (2 * (1 / (M : ℝ))) := by positivity
            nlinarith [mul_nonneg hs0.le hl]
  -- the cost of the repaired pair
  rw [← hεts] at hSK hSK'
  calc unitProgramme 𝓕 l P P' μ x c
      ≤ ENNReal.ofReal x * klDiv (P : Measure ℝ) S + ENNReal.ofReal c * klDiv (P' : Measure ℝ) S' :=
        iInf₂_le (S, S') hmem
    _ ≤ ENNReal.ofReal x * (klDiv (roundLaw M (P : Measure ℝ)) p.1 +
          ENNReal.ofReal (Real.log (1 / (1 - ε)))) +
        ENNReal.ofReal c * (klDiv (roundLaw M (P' : Measure ℝ)) p.2 +
          ENNReal.ofReal (Real.log (1 / (1 - ε)))) := by
        gcongr
        · exact (hSK P).trans (by gcongr)
        · exact (hSK' P').trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hx hc]
        ring

/-- [INC-P013, Proposition `prop:rate`] For `W₁` and the mean gap, the constant on the grid exceeds
`D_a(c)` by at most an explicit quantity of order `1/M`. -/
theorem grid_rate {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass) {l : ℝ}
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) (hd : unitIpm 𝓕 P P' < l) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {M : ℕ} (hM : 1 ≤ M) {g ε η : ℝ} (hg : g = l - unitIpm 𝓕 P P')
    (hε : ε = 1 / (M : ℝ) * (2 / g + (1 + 2 / g) / (1 - μ))) (hη : η = Real.log (1 / (1 - ε)))
    (hε1 : ε < 1) (hηK : η < K.toReal) {c : ℝ} (hc : 0 ≤ c) :
    unitDriftConstant 𝓕 l P P' μ c ≤ unitGridDriftConstant M 𝓕 l P P' μ c ∧
      unitGridDriftConstant M 𝓕 l P P' μ c ≤ unitDriftConstant 𝓕 l P P' μ c +
        η * (unitDriftConstant 𝓕 l P P' μ c + c) / (K.toReal - η) := by
  have hdist : 𝓕 ∈ unitDistanceClasses := by
    rcases h𝓕 with rfl | rfl <;> simp [unitDistanceClasses]
  have hsub : 𝓕 ⊆ unitW1Class := by
    rcases h𝓕 with rfl | rfl
    · exact subset_rfl
    · rintro _ rfl
      exact id_mem_unitW1Class
  have hl : 0 < l := (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans_lt hd
  refine ⟨(((grid_constant_limit hdist hl hP hP' hμ hμ1.le hK).1 c hc).1 M M hM hM dvd_rfl).1, ?_⟩
  have hKtop : K ≠ ∞ := hK ▸ (kInfUpper_unitIntervalLaws_lt_top hP hμ1).ne
  set D := unitDriftConstant 𝓕 l P P' μ c with hD
  have hD0 : 0 ≤ D := Real.sInf_nonneg fun y hy ↦ hy.1.le
  have hη0 : 0 ≤ η := by
    have : 0 < g := by linarith
    have : 0 < 1 - μ := by linarith
    have : 0 ≤ ε := by rw [hε]; positivity
    rw [hη]
    exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  have hKη : 0 < K.toReal - η := by linarith
  -- Step 3: every `x` above the bound is crossed by the programme on the grid
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  have hxD : D < x := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hx
  have hx0 : 0 < x := hD0.trans_lt hxD
  have hJ := unitProgramme_le_unitGridProgramme_add hsub hP hP' hμ1 hd hM hg hε hε1 hx0.le hc
  rw [← hη] at hJ
  refine csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hx0, ?_⟩
  rcases (programme_shape hdist hl hP hP' hμ hμ1.le hc).1 with htop | ⟨hfin, -⟩
  · rw [htop x hx0, top_le_iff, ENNReal.add_eq_top, or_iff_left ENNReal.ofReal_ne_top] at hJ
    exact le_top.trans_eq hJ.symm
  · have hgrow := programme_growth hdist hl hP hP' hμ hμ1.le hc hfin hxD
    rw [← hK, ← ENNReal.ofReal_toReal hKtop, ← ENNReal.ofReal_mul (by linarith)] at hgrow
    have hlin : (x + c) * η ≤ (x - D) * K.toReal := by
      have h1 : η * (D + c) < (x - D) * (K.toReal - η) :=
        (div_lt_iff₀ hKη).1 (by linarith)
      nlinarith
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
      (((add_le_add_right (ENNReal.ofReal_le_ofReal hlin) 1).trans hgrow).trans hJ)

end Incognita.P013
