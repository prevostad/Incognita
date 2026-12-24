/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.HatFunctions
public import Incognita.P013.ProgrammeLSC
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # P013: the rounding of laws on `[0, 1]`

[INC-P013, Lemma `lem:rounding`]. The rounding `P ↦ P ρ_M` keeps the means, contracts the four
distances and the divergence, is compatible with nested grids, and moves a law by at most `1 / M`
in `W₁`.

For the total variation and the Kolmogorov distance, the contraction is proved for each value `w` of
the uniform variable (`abs_integral_roundLaw_sub_le`): `x ↦ f(r_M(x, w))` is a test function of the
same distance. For `W₁`, the interpolation of a `1`-Lipschitz function is `1`-Lipschitz because
`r_M(·, w)` is nondecreasing and keeps the means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {M : ℕ}

/-- The rounding of a law is a law of `[0, 1]`. -/
lemma roundLaw_mem_unitIntervalLaws (M : ℕ) (P : ProbabilityMeasure ℝ) :
    (⟨roundLaw M P, isProbabilityMeasure_roundLaw M P⟩ : ProbabilityMeasure ℝ) ∈
      unitIntervalLaws :=
  mem_unitIntervalLaws_of_compl_eq_zero (fun _ ↦ mem_Icc_of_mem_unitGrid M)
    (roundLaw_compl_unitGrid M P)

/-- [INC-P013, Lemma `lem:rounding`(b)] The rounding contracts the divergence. -/
lemma klDiv_roundLaw_le (M : ℕ) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : klDiv (roundLaw M P) (roundLaw M Q) ≤ klDiv P Q := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine (klDiv_map_le _ _ (measurable_roundPoint M)).trans_eq ?_
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

/-- [INC-P013, Lemma `lem:rounding`(a)] The rounding of `δ_x` has mean `x`. -/
lemma integral_roundLaw_dirac_id (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, y ∂(roundLaw M (Measure.dirac x)) = x := by
  obtain ⟨i, hi, θ, hθ, rfl⟩ := exists_eq_add_div hM hx
  rw [integral_roundLaw_dirac_div (f := fun y ↦ y) measurable_id hi hθ]
  ring

/-- [INC-P013, Lemma `lem:rounding`(a)] The rounding keeps the means. -/
lemma integral_id_roundLaw (hM : 1 ≤ M) {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) :
    (roundLaw M (P : Measure ℝ))[id] = (P : Measure ℝ)[id] := by
  rw [integral_roundLaw measurable_id]
  exact integral_congr_ae ((mem_unitIntervalLaws_iff.1 hP).mono fun x hx ↦
    integral_roundLaw_dirac_id hM hx)

/-- A bound that holds for each value of the uniform variable holds for the rounded laws. -/
lemma abs_integral_roundLaw_sub_le {f : ℝ → ℝ} (hf : Measurable f) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {d : ℝ}
    (h : ∀ w ∈ Set.Ico (0 : ℝ) 1,
      |∫ x, f (roundPoint M x w) ∂P - ∫ x, f (roundPoint M x w) ∂Q| ≤ d) :
    |∫ y, f y ∂(roundLaw M P) - ∫ y, f y ∂(roundLaw M Q)| ≤ d := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have key : ∀ (R : Measure ℝ) [IsProbabilityMeasure R], ∫ y, f y ∂(roundLaw M R) =
      ∫ w, ∫ x, f (roundPoint M x w) ∂R ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := fun R _ ↦ by
    rw [roundLaw, integral_map (measurable_roundPoint M).aemeasurable hf.aestronglyMeasurable,
      integral_prod_symm _ (integrable_comp_roundPoint hf R)]
  rw [key P, key Q, ← integral_sub (integrable_comp_roundPoint hf P).integral_prod_right
    (integrable_comp_roundPoint hf Q).integral_prod_right, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := d)
    (ae_mem_Ico_uniform.mono fun w hw ↦ h w hw)).trans_eq ?_
  rw [probReal_univ, mul_one]

lemma measurable_roundPoint_left (M : ℕ) (w : ℝ) : Measurable fun x ↦ roundPoint M x w :=
  (measurable_roundPoint M).comp (g := fun p : ℝ × ℝ ↦ roundPoint M p.1 p.2)
    (f := fun x ↦ (x, w)) (by fun_prop)

lemma measurable_roundPoint_right (M : ℕ) (x : ℝ) : Measurable (roundPoint M x) :=
  (measurable_roundPoint M).comp (g := fun p : ℝ × ℝ ↦ roundPoint M p.1 p.2)
    (f := fun w ↦ (x, w)) (by fun_prop)

/-- The interpolation of a measurable function is measurable. -/
lemma measurable_integral_roundLaw_dirac {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun x ↦ ∫ y, f y ∂(roundLaw M (Measure.dirac x)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  simp only [integral_roundLaw_dirac hf]
  exact (StronglyMeasurable.integral_prod_right (f := fun x w ↦ f (roundPoint M x w))
    (hf.comp (measurable_roundPoint M)).stronglyMeasurable).measurable

/-- With a fixed uniform variable, the rounding is nondecreasing on `[0, 1]`. -/
lemma roundPoint_mono (hM : 1 ≤ M) {x y w : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Ico (0 : ℝ) 1) (hxy : x ≤ y) :
    roundPoint M x w ≤ roundPoint M y w := by
  have h0 := (mem_Icc_of_mem_unitGrid M (roundPoint_mem_unitGrid M y w)).1
  exact (roundPoint_le_iff hM hx hw h0).2 (hxy.trans ((roundPoint_le_iff hM hy hw h0).1 le_rfl))

/-- [INC-P013, proof of Lemma `lem:rounding`(b)] The interpolation of a test function of `W₁` is a
test function of `W₁`. -/
lemma integral_roundLaw_dirac_mem_unitW1Class (hM : 1 ≤ M) {f : ℝ → ℝ} (hf : f ∈ unitW1Class) :
    (fun x ↦ ∫ y, f y ∂(roundLaw M (Measure.dirac x))) ∈ unitW1Class := by
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hgrid : ∀ x w, roundPoint M x w ∈ Set.Icc (0 : ℝ) 1 := fun x w ↦
    mem_Icc_of_mem_unitGrid M (roundPoint_mem_unitGrid M x w)
  have hint : ∀ {g : ℝ → ℝ}, g ∈ unitTvClass → ∀ x, Integrable (fun w ↦ g (roundPoint M x w))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun hg x ↦
    .of_mem_Icc 0 1 (hg.1.comp (measurable_roundPoint_right M x)).aemeasurable
      (ae_of_all _ fun w ↦ hg.2 _ (hgrid x w))
  have hf' : f ∈ unitTvClass := ⟨hf.1, hf.2.1⟩
  refine ⟨measurable_integral_roundLaw_dirac hf.1, fun x _ ↦ ?_,
    LipschitzOnWith.of_le_add_mul 1 fun x hx y hy ↦ ?_⟩
  · have := isProbabilityMeasure_roundLaw M (Measure.dirac x)
    refine integral_mem_Icc_of_mem_unitTvClass (P := roundLaw M (Measure.dirac x)) ?_ hf'
    exact mem_unitIntervalLaws_iff.1
      (roundLaw_mem_unitIntervalLaws M ⟨Measure.dirac x, inferInstance⟩)
  · -- the two roundings with the same uniform variable are ordered
    have hid : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        ∫ w, roundPoint M z w ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = z := fun z hz ↦
      (integral_roundLaw_dirac (f := fun y ↦ y) measurable_id z).symm.trans
        (integral_roundLaw_dirac_id hM hz)
    have hidi := fun z ↦ hint id_mem_unitTvClass z
    simp only [id_eq] at hidi
    have habs : ∫ w, |roundPoint M x w - roundPoint M y w|
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = |x - y| := by
      rcases le_total x y with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
        conv_rhs => rw [← hid x hx, ← hid y hy, ← integral_sub (hidi y) (hidi x)]
        refine integral_congr_ae (ae_mem_Ico_uniform.mono fun w hw ↦ ?_)
        dsimp only
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (roundPoint_mono hM hx hy hw h))]
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        conv_rhs => rw [← hid x hx, ← hid y hy, ← integral_sub (hidi x) (hidi y)]
        refine integral_congr_ae (ae_mem_Ico_uniform.mono fun w hw ↦ ?_)
        exact abs_of_nonneg (sub_nonneg.2 (roundPoint_mono hM hy hx hw h))
    simp only [integral_roundLaw_dirac hf.1]
    have habsi : Integrable (fun w ↦ |roundPoint M x w - roundPoint M y w|)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := ((hidi x).sub (hidi y)).abs
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← habs, ← integral_add (hint hf' y) habsi]
    refine integral_mono (hint hf' x) ((hint hf' y).add habsi) fun w ↦ ?_
    have h := hf.2.2.dist_le_mul _ (hgrid x w) _ (hgrid y w)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact sub_le_iff_le_add'.1 ((le_abs_self _).trans h)

/-- [INC-P013, Lemma `lem:rounding`(b)] The rounding contracts each of the four distances. -/
lemma unitIpm_roundLaw_le (hM : 1 ≤ M) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {P Q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws) :
    unitIpm 𝓕 (roundLaw M P) (roundLaw M Q) ≤ unitIpm 𝓕 P Q := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hsub := subset_unitTvClass h𝓕
  have hle := fun {f : ℝ → ℝ} (hf : f ∈ 𝓕) ↦ abs_integral_sub_le_unitIpm hsub hP hQ hf
  refine Real.iSup_le (fun ⟨f, hf⟩ ↦ ?_) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  have hfm := (hsub hf).1
  rcases h𝓕 with rfl | rfl | rfl | rfl
  · refine abs_integral_roundLaw_sub_le hfm _ _ fun w _ ↦ hle
      (f := fun x ↦ f (roundPoint M x w)) ⟨hfm.comp (measurable_roundPoint_left M w), fun x _ ↦
        hf.2 _ (mem_Icc_of_mem_unitGrid M (roundPoint_mem_unitGrid M x w))⟩
  · obtain ⟨⟨s, hs⟩, rfl⟩ := hf
    refine abs_integral_roundLaw_sub_le hfm _ _ fun w hw ↦ ?_
    set t : ℝ := min (((⌊(M : ℝ) * s⌋₊ : ℝ) + w) / M) 1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (div_nonneg (add_nonneg (Nat.cast_nonneg _) hw.1) hM'.le) zero_le_one,
        min_le_right _ _⟩
    have heq : ∀ {R : ProbabilityMeasure ℝ}, R ∈ unitIntervalLaws →
        ∫ x, (Set.Iic s).indicator (1 : ℝ → ℝ) (roundPoint M x w) ∂(R : Measure ℝ) =
          ∫ x, (Set.Iic t).indicator (1 : ℝ → ℝ) x ∂(R : Measure ℝ) := fun hR ↦
      integral_congr_ae ((mem_unitIntervalLaws_iff.1 hR).mono fun x hx ↦ by
        have h : roundPoint M x w ∈ Set.Iic s ↔ x ∈ Set.Iic t := by
          rw [Set.mem_Iic, Set.mem_Iic, roundPoint_le_iff hM hx hw hs.1, le_min_iff,
            and_iff_left hx.2]
        simp only [Set.indicator_apply, h, Pi.one_apply])
    simp only [heq hP, heq hQ]
    exact hle ⟨⟨t, ht⟩, rfl⟩
  · rw [integral_roundLaw hfm, integral_roundLaw hfm]
    exact hle (integral_roundLaw_dirac_mem_unitW1Class hM hf)
  · obtain rfl := hf
    simp only [integral_id_roundLaw hM hP, integral_id_roundLaw hM hQ]
    exact hle rfl

/-- [INC-P013, Lemma `lem:rounding`(c)] Nested grids: if `M` divides `M'`, rounding on `S_{M'}` and
then on `S_M` is rounding on `S_M`. -/
lemma roundLaw_roundLaw {M' : ℕ} (hM' : 1 ≤ M') (hdvd : M ∣ M') {P : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) :
    roundLaw M (roundLaw M' (P : Measure ℝ)) = roundLaw M (P : Measure ℝ) := by
  obtain ⟨n, rfl⟩ := hdvd
  have hM : 0 < M := Nat.pos_of_mul_pos_right (by omega : 0 < M * n)
  have hn : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < M * n)
  have h1 := isProbabilityMeasure_roundLaw (M * n) (P : Measure ℝ)
  have h2 := isProbabilityMeasure_roundLaw M (roundLaw (M * n) (P : Measure ℝ))
  have h3 := isProbabilityMeasure_roundLaw M (P : Measure ℝ)
  refine Measure.ext fun s hs ↦ (measureReal_eq_measureReal_iff).1 ?_
  have hf : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
  set f := s.indicator (1 : ℝ → ℝ)
  have hTf := measurable_integral_roundLaw_dirac (M := M) hf
  rw [← integral_indicator_one hs, ← integral_indicator_one hs, integral_roundLaw hf,
    integral_roundLaw hTf, integral_roundLaw hf]
  refine integral_congr_ae ((mem_unitIntervalLaws_iff.1 hP).mono fun x hx ↦ ?_)
  -- the interpolation on the fine grid of a function affine on the coarse cells
  obtain ⟨i, hi, θ, hθ, rfl⟩ := exists_eq_add_div hM' hx
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hq : i / n < M := (Nat.div_lt_iff_lt_mul hn).2 hi
  have hr : ((i % n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.mod_lt i hn
  have hiq : (i : ℝ) = n * (i / n : ℕ) + (i % n : ℕ) := by exact_mod_cast (Nat.div_add_mod i n).symm
  have hcell : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((i : ℝ) + t) / (M * n : ℕ) =
      (((i / n : ℕ) : ℝ) + (((i % n : ℕ) : ℝ) + t) / n) / M ∧
      (((i % n : ℕ) : ℝ) + t) / n ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    refine ⟨?_, div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) hn'.le,
      (div_le_one hn').2 (by linarith [ht.2])⟩
    rw [hiq]
    push_cast
    field_simp
    ring
  dsimp only
  rw [integral_roundLaw_dirac_div hTf hi hθ]
  have e0 := hcell 0 (by simp)
  have e1 := hcell 1 (by simp)
  have eθ := hcell θ hθ
  rw [add_zero] at e0
  rw [e0.1, e1.1, eθ.1, integral_roundLaw_dirac_div hf hq (by simpa using e0.2),
    integral_roundLaw_dirac_div hf hq e1.2, integral_roundLaw_dirac_div hf hq eθ.2]
  ring

/-- [INC-P013, Lemma `lem:rounding`(d)] The rounding moves a law by at most `1 / M` in `W₁`. -/
lemma unitIpm_unitW1Class_roundLaw_le (hM : 1 ≤ M) {P : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) :
    unitIpm unitW1Class (roundLaw M (P : Measure ℝ)) P ≤ 1 / (M : ℝ) := by
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine Real.iSup_le (fun ⟨f, hf⟩ ↦ ?_) (by positivity)
  have hT := integral_roundLaw_dirac_mem_unitW1Class hM hf
  have hint : ∀ {g : ℝ → ℝ}, g ∈ unitW1Class → Integrable g (P : Measure ℝ) := fun hg ↦
    .of_mem_Icc 0 1 hg.1.aemeasurable ((mem_unitIntervalLaws_iff.1 hP).mono hg.2.1)
  rw [integral_roundLaw hf.1, ← integral_sub (hint hT) (hint hf), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1 / (M : ℝ))
    ((mem_unitIntervalLaws_iff.1 hP).mono fun x hx ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
  have hfi : Integrable (fun w ↦ f (roundPoint M x w)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    .of_mem_Icc 0 1 (hf.1.comp (measurable_roundPoint_right M x)).aemeasurable
      (ae_of_all _ fun w ↦ hf.2.1 _ (mem_Icc_of_mem_unitGrid M (roundPoint_mem_unitGrid M x w)))
  have hc : f x = ∫ _w, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_roundLaw_dirac hf.1, hc, ← integral_sub hfi (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := 1 / (M : ℝ))
    (ae_mem_Ico_uniform.mono fun w hw ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
  have h := hf.2.2.dist_le_mul _ (mem_Icc_of_mem_unitGrid M (roundPoint_mem_unitGrid M x w)) _ hx
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  exact h.trans (abs_roundPoint_sub_le hM hx hw)

/-- [INC-P013, Lemma `lem:rounding`(d)] The rounded laws tend weakly to the law. -/
lemma tendsto_roundLaw {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun M : ℕ ↦ ⟨roundLaw M P, isProbabilityMeasure_roundLaw M P⟩) atTop (𝓝 P) := by
  intro U hU
  obtain ⟨ϱ, hϱ, H⟩ := exists_forall_unitIpm_unitW1Class_le_mem hP hU
  have hlim : ∀ᶠ M : ℕ in atTop, 1 / (M : ℝ) ≤ ϱ :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hϱ
  refine mem_map.2 ?_
  filter_upwards [eventually_ge_atTop 1, hlim] with M hM hle
  exact H _ (roundLaw_mem_unitIntervalLaws M P) ((unitIpm_unitW1Class_roundLaw_le hM hP).trans hle)

/-- [INC-P013, Lemma `lem:rounding`(a); Lemma `lem:rounding`(b); Lemma `lem:rounding`(c);
Lemma `lem:rounding`(d)] The rounding keeps the means, contracts the four distances and the
divergence, is compatible with nested grids, and moves a law by at most `1/M` in `W₁`. -/
theorem rounding {P Q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hQ : Q ∈ unitIntervalLaws) :
    (∀ M : ℕ, 1 ≤ M →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y, y ∂(roundLaw M (Measure.dirac x)) = x) ∧
      (roundLaw M (P : Measure ℝ))[id] = (P : Measure ℝ)[id] ∧
      (∀ 𝓕 ∈ unitDistanceClasses, unitIpm 𝓕 (roundLaw M P) (roundLaw M Q) ≤ unitIpm 𝓕 P Q) ∧
      klDiv (roundLaw M P) (roundLaw M Q) ≤ klDiv (P : Measure ℝ) Q ∧
      (∀ M' : ℕ, 1 ≤ M' → M ∣ M' → roundLaw M (roundLaw M' P) = roundLaw M P) ∧
      unitIpm unitW1Class (roundLaw M P) P ≤ 1 / (M : ℝ)) ∧
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun M : ℕ ↦ ⟨roundLaw M P, isProbabilityMeasure_roundLaw M P⟩) atTop (𝓝 P) :=
  ⟨fun M hM ↦ ⟨fun _ hx ↦ integral_roundLaw_dirac_id hM hx, integral_id_roundLaw hM hP,
    fun _ h𝓕 ↦ unitIpm_roundLaw_le hM h𝓕 hP hQ, klDiv_roundLaw_le M _ _,
    fun _ hM' hdvd ↦ roundLaw_roundLaw hM' hdvd hP, unitIpm_unitW1Class_roundLaw_le hM hP⟩,
    tendsto_roundLaw hP⟩

end Incognita.P013
