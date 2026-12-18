/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.FiniteDuality
public import Incognita.P005.Strict

/-! # P005, `prop:dual`(vi) and `lem:index`(i): finitely supported and empirical laws

Proofs of two frozen statements that rest on `lem:finite` (`Incognita.P005.finite_duality`):

* `normalisedKinf_finite_support` ([INC-P005, Proposition `prop:dual`(vi)]): for a law `R` carried
  by a finite set, an optimal law of `𝒢` exists and is carried, outside the atoms of `R`, by at most
  two points. `lem:finite` is applied to the atoms of `R` (`finite_duality_finset`).
* `kinf_empirical_usc` ([INC-P005, Lemma `lem:index`(i), first claim]): `x ↦ 𝒦(P̂_x, μ)` is upper
  semicontinuous on `ℝⁿ`, hence Borel. As in the paper's proof (Steps 1 and 3), `𝒦_𝒢(P̂_x)` is the
  maximum over the compact `Λ` of `F(x, λ) = (1/n) ∑ log h_λ(x_i)` (`lem:finite`, equal points
  grouped into one atom: `isGreatest_empirical`); `F` is jointly continuous into `[-∞, ∞)`, so
  `x ↦ 𝒦_𝒢(P̂_x)` is upper semicontinuous (by the tube lemma instead of the paper's subsequence:
  `upperSemicontinuous_normalisedKinf_empirical`), and `𝒦(P̂_x, μ)` is an infimum over `(c, s)` of
  the upper semicontinuous `x ↦ 𝒦_𝒢(P̂_{(x - c)/s})` (`prop:dual`(i)). The paper's countable
  reduction of this infimum is not needed: an infimum of upper semicontinuous functions is upper
  semicontinuous, and an upper semicontinuous function is Borel.
-/

@[expose] public section

open MeasureTheory InformationTheory Set Filter Topology

open scoped ENNReal NNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `lem:finite` for a law `R = ∑_{b ∈ T} w_b δ_b` carried by a finite set `T` of reals (the points
listed by `T` itself, with `w_b > 0` and `∑ w_b = 1`): `𝒦_𝒢(R)` is the maximum on `Λ` of
`∑_{b ∈ T} w_b log h_λ(b)`, and some optimal law of `𝒢` is carried by `T` and a set of at most two
points. -/
lemma finite_duality_finset {κ : ℝ} (hκ : 1 < κ) (T : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ b ∈ T, 0 < w b) (hw1 : ∑ b ∈ T, w b = 1) (R : Measure ℝ)
    (hR : R = ∑ b ∈ T, ENNReal.ofReal (w b) • Measure.dirac b) :
    IsGreatest ((fun lam ↦ ∑ b ∈ T, ((w b : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam b then ((Real.log (kurtDualIntegrand κ lam b) : ℝ) : EReal)
          else ⊥)) '' kurtDualSet κ) ((normalisedKinf κ R : ℝ≥0∞) : EReal) ∧
      ∃ A : Finset ℝ, A.card ≤ 2 ∧ ∃ Q ∈ normalisedKurtosisLaws κ,
        klDiv R Q = normalisedKinf κ R ∧ Q (↑T ∪ ↑A)ᶜ = 0 := by
  set e := T.equivFin.symm
  set y : Fin T.card → ℝ := fun j ↦ (e j : ℝ) with hy_def
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : ℝ → M), ∑ b ∈ T, g b = ∑ j, g (y j) :=
    fun g ↦ (Finset.sum_coe_sort T g).symm.trans (e.sum_comp (fun b : T ↦ g b)).symm
  have hrange : Set.range y = ↑T := by
    rw [hy_def, show (fun j ↦ (e j : ℝ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp,
      Subtype.range_coe]
  set Φ : ℝ × ℝ → EReal := fun lam ↦ ∑ b ∈ T, ((w b : ℝ) : EReal) *
    (if 0 < kurtDualIntegrand κ lam b then ((Real.log (kurtDualIntegrand κ lam b) : ℝ) : EReal)
      else ⊥) with hΦ
  obtain ⟨hG, hmax⟩ := finite_duality hκ y hy (fun j ↦ w (y j)) (fun j ↦ hw _ (e j).property)
    (by rw [← hsum w]; exact hw1) R (by rw [hR, hsum]) Φ (fun lam ↦ hsum _)
  refine ⟨hG, ?_⟩
  obtain ⟨lamStar, hmem, hval⟩ := hG.1
  obtain ⟨henc, Q, hQ, hKL, hsupp⟩ := hmax lamStar hmem fun lam hlam ↦ by
    change Φ lam ≤ Φ lamStar
    rw [hval]
    exact hG.2 ⟨lam, hlam, rfl⟩
  have hfin : {u : ℝ | kurtDualIntegrand κ lamStar u = 0}.Finite :=
    Set.finite_of_encard_le_coe henc
  refine ⟨hfin.toFinset, ?_, Q, hQ, hKL, ?_⟩
  · rw [hfin.encard_eq_coe_toFinset_card] at henc
    exact_mod_cast henc
  · rwa [Set.Finite.coe_toFinset, ← hrange]

/-- [INC-P005, Proposition `prop:dual`(vi)] Let `κ > 1`. For a finitely supported law `R`, the
infimum defining `𝒦_𝒢(R)` is attained by a law with at most two atoms outside the support of `R`:
`lem:finite` (`finite_duality_finset`) applied to the atoms of `R`. -/
theorem normalisedKinf_finite_support {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R]
    (hR : ∃ S : Finset ℝ, R (↑S)ᶜ = 0) :
    ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
      InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R ∧
        ∃ A : Finset ℝ, A.card ≤ 2 ∧ Q ({y | R {y} = 0} \ ↑A) = 0 := by
  classical
  obtain ⟨S, hS⟩ := hR
  set T := S.filter (fun b ↦ R {b} ≠ 0) with hT_def
  have hT : R (↑T)ᶜ = 0 := by
    refine measure_mono_null (t := (↑S)ᶜ ∪ ↑(S.filter fun b ↦ R {b} = 0)) ?_
      (measure_union_null hS ?_)
    · intro u hu
      by_cases huS : u ∈ S
      · right
        simp only [hT_def, Finset.coe_filter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and,
          not_not] at hu
        simp [huS, hu huS]
      · exact Or.inl huS
    · rw [← sum_measure_singleton]
      exact Finset.sum_eq_zero fun b hb ↦ (Finset.mem_filter.1 hb).2
  have hRT : R = ∑ b ∈ T, ENNReal.ofReal (R {b}).toReal • Measure.dirac b := by
    ext s hs
    rw [← measure_inter_add_sdiff s T.measurableSet,
      measure_mono_null (Set.sdiff_subset_compl _ _) hT, add_zero,
      show s ∩ ↑T = ↑(T.filter (· ∈ s)) by ext; simp [and_comm], ← sum_measure_singleton,
      FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top R _), smul_apply, Measure.dirac_apply,
      smul_eq_mul]
    by_cases hb : b ∈ s <;> simp [hb]
  have hw : ∀ b ∈ T, 0 < (R {b}).toReal := fun b hb ↦
    ENNReal.toReal_pos (Finset.mem_filter.1 hb).2 (measure_ne_top R _)
  have hw1 : ∑ b ∈ T, (R {b}).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun b _ ↦ measure_ne_top R _, sum_measure_singleton,
      prob_compl_eq_zero_iff T.measurableSet |>.1 hT, ENNReal.toReal_one]
  obtain ⟨-, A, hA, Q, hQ, hKL, hsupp⟩ := finite_duality_finset hκ T _ hw hw1 R hRT
  refine ⟨Q, hQ, hKL, A, hA, measure_mono_null ?_ hsupp⟩
  rintro u ⟨hu0, huA⟩
  simp only [Set.mem_ofPred_eq] at hu0
  simp [hT_def, hu0, huA]

/-! ### The empirical `𝒦` (`lem:index`(i)) -/

/-- In `EReal`, `m • (r z) = (m r) z` for `m ≥ 1`, `r > 0` and `z < ∞`. -/
lemma nsmul_coe_mul_eq {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) {z : EReal} (hz : z ≠ ⊤) :
    m • ((r : EReal) * z) = ((m * r : ℝ) : EReal) * z := by
  induction z using EReal.rec with
  | bot =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [EReal.coe_mul_bot_of_pos hr, EReal.coe_mul_bot_of_pos (by positivity), succ_nsmul,
      EReal.add_bot]
  | coe t =>
    rw [← EReal.coe_mul, ← EReal.coe_nsmul, ← EReal.coe_mul, nsmul_eq_mul]
    congr 1
    ring
  | top => exact absurd rfl hz

/-- The empirical law `P̂_x = n⁻¹ ∑ δ_{x_i}` of `n ≥ 1` points is a law. -/
lemma isProbabilityMeasure_empirical {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)) := by
  constructor
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, measure_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n)

/-- [INC-P005, proof of Lemma `lem:index`, the setting] For `n ≥ 1` points `x`, `𝒦_𝒢(P̂_x)` is the
maximum on `Λ` of `F(x, λ) = ∑_i n⁻¹ log h_λ(x_i)`: `lem:finite` (`finite_duality_finset`), equal
points grouped into one atom. -/
lemma isGreatest_empirical {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    IsGreatest ((fun lam ↦ ∑ i, (((n : ℝ)⁻¹ : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam (x i) then
          ((Real.log (kurtDualIntegrand κ lam (x i)) : ℝ) : EReal) else ⊥)) '' kurtDualSet κ)
      ((normalisedKinf κ ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)) : ℝ≥0∞) : EReal) := by
  classical
  set T := Finset.univ.image x
  set c : ℝ → ℕ := fun b ↦ (Finset.univ.filter fun i ↦ x i = b).card with hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcpos : ∀ b ∈ T, 1 ≤ c b := fun b hb ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.card_pos.2 ⟨i, by simp⟩
  have hw : ∀ b ∈ T, 0 < (c b : ℝ) / n := fun b hb ↦
    div_pos (by exact_mod_cast hcpos b hb) hnpos
  have hw1 : ∑ b ∈ T, (c b : ℝ) / n = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image, Finset.card_univ,
      Fintype.card_fin, div_self hnpos.ne']
  have hR : (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i) =
      ∑ b ∈ T, ENNReal.ofReal ((c b : ℝ) / n) • Measure.dirac b := by
    rw [Finset.sum_comp (fun b ↦ Measure.dirac b) x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.ofReal_div_of_pos hnpos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  have hF : ∀ lam, ∑ i, (((n : ℝ)⁻¹ : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (x i) then
        ((Real.log (kurtDualIntegrand κ lam (x i)) : ℝ) : EReal) else ⊥) =
      ∑ b ∈ T, (((c b : ℝ) / n : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam b then
          ((Real.log (kurtDualIntegrand κ lam b) : ℝ) : EReal) else ⊥) := fun lam ↦ by
    rw [Finset.sum_comp (fun b ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam b then
        ((Real.log (kurtDualIntegrand κ lam b) : ℝ) : EReal) else ⊥)) x]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [nsmul_coe_mul_eq (hcpos b hb) (inv_pos.2 hnpos) (by split_ifs <;> simp), div_eq_mul_inv]
  have h := (finite_duality_finset hκ T _ hw hw1 _ hR).1
  convert h using 2
  exact hF _

/-- [INC-P005, proof of Lemma `lem:index`, Step 1] For `n ≥ 1`, `x ↦ 𝒦_𝒢(P̂_x)` is upper
semicontinuous on `ℝⁿ`: `F(x, λ)` (`isGreatest_empirical`) is jointly continuous into `[-∞, ∞)`,
`F(x, ·) < t` on the compact `Λ` persists near `x` (tube lemma), and `𝒦_𝒢(P̂_x)` is a value of
`F(x, ·)` on `Λ`. -/
lemma upperSemicontinuous_normalisedKinf_empirical {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (hn : 1 ≤ n) :
    UpperSemicontinuous (fun x : Fin n → ℝ ↦
      normalisedKinf κ ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i))) := by
  set F : (Fin n → ℝ) → ℝ × ℝ → EReal := fun x lam ↦ ∑ i, (((n : ℝ)⁻¹ : ℝ) : EReal) *
    (if 0 < kurtDualIntegrand κ lam (x i) then
      ((Real.log (kurtDualIntegrand κ lam (x i)) : ℝ) : EReal) else ⊥) with hF
  have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  have hform : (fun z : (Fin n → ℝ) × (ℝ × ℝ) ↦ F z.1 z.2) = fun z ↦ ENNReal.log
      ((∏ i, (Real.toNNReal (kurtDualIntegrand κ z.2 (z.1 i))) ^ ((n : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
    ext z
    rw [hF, show ((∏ i, (Real.toNNReal (kurtDualIntegrand κ z.2 (z.1 i))) ^ ((n : ℝ)⁻¹) : ℝ≥0) :
        ℝ≥0∞) = ∏ i, (((Real.toNNReal (kurtDualIntegrand κ z.2 (z.1 i))) ^ ((n : ℝ)⁻¹) : ℝ≥0) :
          ℝ≥0∞) by push_cast; rfl, ENNReal.log_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.coe_rpow_of_nonneg _ hnpos.le, ENNReal.log_rpow, ← ENNReal.ofReal,
      ENNReal.log_ofReal]
    by_cases h : 0 < kurtDualIntegrand κ z.2 (z.1 i)
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hcont : Continuous (fun z : (Fin n → ℝ) × (ℝ × ℝ) ↦ F z.1 z.2) := by
    rw [hform]
    refine ENNReal.continuous_log.comp (ENNReal.continuous_coe.comp
      (continuous_finsetProd _ fun i _ ↦ (NNReal.continuous_rpow_const hnpos.le).comp
        (continuous_real_toNNReal.comp ?_)))
    unfold kurtDualIntegrand kurtQuartic
    fun_prop
  intro x t ht
  have hx := isGreatest_empirical hκ hn x
  have hlt : ∀ lam ∈ kurtDualSet κ, ∀ᶠ z : (Fin n → ℝ) × (ℝ × ℝ) in 𝓝 (x, lam),
      F z.1 z.2 < (t : EReal) := fun lam hlam ↦
    hcont.continuousAt.eventually_lt continuousAt_const
      ((hx.2 ⟨lam, hlam, rfl⟩).trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.2 ht))
  filter_upwards [(dual_set hκ).1.eventually_forall_of_forall_eventually
    (P := fun x' lam ↦ F x' lam < (t : EReal)) hlt] with x' hx'
  obtain ⟨lam, hlam, heq⟩ := (isGreatest_empirical hκ hn x').1
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.1 (heq ▸ hx' lam hlam)

/-- [INC-P005, Lemma `lem:index`(i), the empirical information function] Let `κ > 1`, `n ≥ 1` and
`μ ∈ ℝ`. The map `(x_1, …, x_n) ↦ 𝒦((1/n) ∑_{i ≤ n} δ_{x_i}, μ)` is upper semicontinuous on `ℝⁿ`,
hence Borel: by `prop:dual`(i), `𝒦(P̂_x, μ) = inf_{c > μ, s > 0} 𝒦_𝒢(P̂_{(x - c)/s})`, an
infimum of upper semicontinuous functions (`upperSemicontinuous_normalisedKinf_empirical`). -/
theorem kinf_empirical_usc {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (hn : 1 ≤ n)
    (μ : ℝ) :
    UpperSemicontinuous (fun x : Fin n → ℝ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          ((n : ENNReal)⁻¹ • ∑ i, MeasureTheory.Measure.dirac (x i)) μ) ∧
      Measurable (fun x : Fin n → ℝ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
          ((n : ENNReal)⁻¹ • ∑ i, MeasureTheory.Measure.dirac (x i)) μ) := by
  have hmap : ∀ (x : Fin n → ℝ) (c s : ℝ),
      ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)).map (fun y ↦ (y - c) / s) =
        (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac ((fun i ↦ (x i - c) / s) i) := fun x c s ↦ by
    have hf : Measurable fun y : ℝ ↦ (y - c) / s := by fun_prop
    rw [← Measure.mapₗ_apply_of_measurable hf, map_smul, map_sum]
    simp_rw [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf]
  have heq : (fun x : Fin n → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)) μ) = fun x ↦
        ⨅ c ∈ Ioi μ, ⨅ s ∈ Ioi (0 : ℝ), normalisedKinf κ
          ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac ((fun i ↦ (x i - c) / s) i)) := by
    funext x
    have := isProbabilityMeasure_empirical hn x
    rw [(kinf_eq_normalised hκ _ μ).2.1]
    simp_rw [hmap]
  have husc : UpperSemicontinuous (fun x : Fin n → ℝ ↦
      ⨅ c ∈ Ioi μ, ⨅ s ∈ Ioi (0 : ℝ), normalisedKinf κ
        ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac ((fun i ↦ (x i - c) / s) i))) :=
    upperSemicontinuous_iInf fun c ↦ upperSemicontinuous_iInf fun _ ↦
      upperSemicontinuous_iInf fun s ↦ upperSemicontinuous_iInf fun _ ↦
        (upperSemicontinuous_normalisedKinf_empirical hκ hn).comp
          (f := fun x : Fin n → ℝ ↦ normalisedKinf κ ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)))
          (g := fun x : Fin n → ℝ ↦ fun i ↦ (x i - c) / s) (by fun_prop)
  rw [heq]
  exact ⟨husc, husc.measurable⟩

end Incognita.P005
