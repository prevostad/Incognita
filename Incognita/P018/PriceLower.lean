/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Exchange
public import Incognita.P018.PriceModel
import Incognita.P016.LearnerRate
import Incognita.P018.ExplorationRun
import Incognita.P018.ValuesAgree

/-! # P018, `thm:price`(ii): no factor smaller than `Γ_{K-1}`

Several horizons share the same source data, and the `i`-th one requires a purchase in `P_i`. An
anytime learner makes the same decisions at all of them, so its mean numbers of pulls are a path of
purchases that suffice, and its regret is at least the price of the path.

## Main statements

* `integral_onlineCount_mono`: the mean numbers of pulls of an anytime learner grow with the
  horizon.
* `eventually_le_integral_evidence_of_le_mul`, `eventually_le_integral_evidence`: the mean numbers
  of pulls of a consistent learner provide the evidence `log T` against every alternative (Step 8
  of the paper).
* `purchasePrice_le_of_monotone`: mean numbers of pulls that nearly suffice bound the price.
* `price_lower` [INC-P018, thm:price(ii)]. -/

@[expose] public section

open MeasureTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P018

section Game

/-- The mean number of pulls of an arm by an anytime learner is nondecreasing in the horizon, for
the same law of the prior data. -/
lemma integral_onlineCount_mono {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α] [Finite α]
    [Nonempty α] [MeasurableSingletonClass α] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (π : PriorDataAlgorithm 𝒵 α) (k : α) {T T' : ℕ} (h : T ≤ T') :
    ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame P ν π T) ≤
      ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame P ν π T') := by
  obtain ⟨f, hfm, hf⟩ := P016.exists_priorGame_eq_map_priorStackHist π
  have hm (T : ℕ) := (measurable_fst.prodMk (P016.measurable_priorStackHist hfm T)).aemeasurable
    (μ := priorStackMeasure P (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ν)
  have hi (T : ℕ) := integrable_onlineCount_snd k (priorGame P ν π T)
  simp only [hf] at hi ⊢
  rw [integral_map (hm T) (hi T).aestronglyMeasurable,
    integral_map (hm T') (hi T').aestronglyMeasurable]
  exact integral_mono ((integrable_map_measure (hi T).aestronglyMeasurable (hm T)).1 (hi T))
    ((integrable_map_measure (hi T').aestronglyMeasurable (hm T')).1 (hi T'))
    fun x ↦ Nat.cast_le.2 (onlineCount_stackHist_mono _ _ k h)

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι}

omit [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
  [Fintype ι] [MeasurableSingletonClass ι] in
/-- For deterministic sizes, the sizes read on the source data are these sizes. -/
lemma ae_sourceCount_eq [Finite ι] (n : ℕ → ι → ℕ) (π : PriorDataAlgorithm (Source ι) α)
    (T : ℕ) (θ : Θ) :
    ∀ᵐ x ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) π T),
      ∀ j, sourceCount j x.1 = n T j := by
  refine ae_all_iff.2 fun j ↦ ?_
  let f : ℕ → ℝ≥0∞ := fun i ↦ if i = n T j then 0 else 1
  have hf : Measurable fun s : Source ι ↦ f (sourceCount j s) :=
    (measurable_of_countable f).comp ((measurable_pi_apply j).comp measurable_fst)
  have h := (P016.lintegral_comp_sourceCount_constSize (M.target θ) (M.source θ) n (fun _ ↦ π) T j
    f).trans (ite_eq_left rfl)
  filter_upwards [(lintegral_eq_zero_iff (hf.comp measurable_fst)).1 h] with x hx
  by_contra hne
  simp [f, hne] at hx

open Classical in
/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 8, and of Proposition `prop:three`, Step 2]
For deterministic sizes, along horizons at which the sizes are at most `A log T` and the mean
numbers of pulls at most `C log T`, the evidence of a consistent learner against an alternative is
on average at least `(1 - δ) log T`. -/
lemma eventually_le_integral_evidence_of_le_mul (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) {θ ϑ : Θ} (hθ : θ ∈ M.uniqueOptimal)
    (hϑ : ϑ ∈ M.alternatives θ) {n : ℕ → ι → ℕ} {π : ℕ → PriorDataAlgorithm (Source ι) α}
    (hπ : M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize (n T)) π) {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) {A : ℝ} (hA0 : 0 ≤ A)
    (hn : ∀ᶠ r in atTop, ∀ j, (n (T r) j : ℝ) ≤ A * Real.log (T r)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᶠ r in atTop, ∀ k ≠ bestArm (M.target θ),
      ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) (T r) θ)
        (M.target θ) (π (T r)) (T r)) ≤ C * Real.log (T r)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ r in atTop, (1 - δ) * Real.log (T r) ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal *
        ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) (T r) θ)
          (M.target θ) (π (T r)) (T r)) +
      ∑ j, (M.sourceKL j θ ϑ).toReal * n (T r) j := by
  obtain ⟨η, hη⟩ : ∃ η, η = δ / 3 := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith [hδ.1]
  have hη1 : η < 1 / 3 := by linarith [hδ.2]
  set B : ℝ := 1 + A + Fintype.card α * C / η with hB
  have hB1 : 1 + A ≤ B := le_add_of_nonneg_right (by positivity)
  have hBη : Fintype.card α * C ≤ η * B := by
    rw [hB, mul_add, mul_div_cancel₀ _ hη0.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hex := (exchange_source hK hM hθ (fun T ↦ isSizeRule_constSize (n T)) hπ hϑ
    (δ := η) ⟨hη0, by linarith⟩ (by linarith : 0 < B) (S := ∅) (by simp)).comp hT
  filter_upwards [hn, hC, hT.eventually_ge_atTop 2,
    hex.eventually_le_const (ENNReal.ofReal_pos.2 hη0)] with r hn hC hT2 hE
  set Q := priorGame (M.sourcePrior (fun T ↦ constSize (n T)) (T r) θ) (M.target θ) (π (T r)) (T r)
  set K := Finset.univ.erase (bestArm (M.target θ)) with hKdef
  set ℓ := Real.log (T r)
  have hℓ : 0 < ℓ := Real.log_pos (by exact_mod_cast hT2)
  set S := ∑ j, (M.sourceKL j θ ϑ).toReal * n (T r) j with hS
  have hS0 : 0 ≤ S := by positivity
  have hBℓ : 0 < B * ℓ := mul_pos (by linarith) hℓ
  have hB0 : 0 < B := by linarith
  set E : Set (Source ι × (Fin (T r) → α × ℝ)) := {x | ∑ k ∈ K, (M.targetKL k θ ϑ).toReal *
        onlineCount k x.2 + ∑ j ∈ (∅ : Finset ι)ᶜ, (M.sourceKL j θ ϑ).toReal * sourceCount j x.1 ≤
      (1 - η) * ℓ ∧ (∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * ℓ) ∧
      ∀ j ∉ (∅ : Finset ι), (sourceCount j x.1 : ℝ) ≤ B * ℓ} with hE'
  change Q E ≤ _ at hE
  have hint (k : α) := integrable_onlineCount_snd k Q
  -- the bound, almost surely
  set g := (1 - η) * ℓ - S with hg
  have hX0 (x : Source ι × (Fin (T r) → α × ℝ)) :
      0 ≤ ∑ k ∈ K, (M.targetKL k θ ϑ).toReal * (onlineCount k x.2 : ℝ) := by positivity
  have hEX : ∫ x, ∑ k ∈ K, (M.targetKL k θ ϑ).toReal * (onlineCount k x.2 : ℝ) ∂Q =
      ∑ k ∈ K, (M.targetKL k θ ϑ).toReal * ∫ x, (onlineCount k x.2 : ℝ) ∂Q := by
    rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
    simp only [integral_const_mul]
  rw [← hEX]
  rcases le_or_gt g 0 with hg0 | hg0
  · have := integral_nonneg_of_ae (μ := Q) (.of_forall hX0)
    nlinarith
  set F : Source ι × (Fin (T r) → α × ℝ) → ℝ := (toMeasurable Q E).indicator 1 with hF
  have hind : Integrable F Q :=
    (integrable_const 1).indicator (measurableSet_toMeasurable Q E)
  have hsum : Integrable (fun x ↦ ∑ k ∈ K, (onlineCount k x.2 : ℝ) / (B * ℓ)) Q :=
    integrable_finsetSum _ fun k _ ↦ (hint k).div_const _
  have hae : (fun x ↦ g * (1 - F x -
      ∑ k ∈ K, (onlineCount k x.2 : ℝ) / (B * ℓ))) ≤ᵐ[Q]
      fun x ↦ ∑ k ∈ K, (M.targetKL k θ ϑ).toReal * (onlineCount k x.2 : ℝ) := by
    filter_upwards [ae_sourceCount_eq n (π (T r)) (T r) θ] with x hx
    have h1 : 0 ≤ F x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : 0 ≤ ∑ k ∈ K, (onlineCount k x.2 : ℝ) / (B * ℓ) := by positivity
    rcases le_or_gt g (∑ k ∈ K, (M.targetKL k θ ϑ).toReal * (onlineCount k x.2 : ℝ)) with h | h
    · nlinarith
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos hg0.le ?_) (hX0 x)
    by_cases h3 : ∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * ℓ
    · have hxA : x ∈ E := by
        refine ⟨?_, h3, fun j _ ↦ ?_⟩
        · simp only [Finset.compl_empty, hx]
          linarith
        · rw [hx]
          exact (hn j).trans (mul_le_mul_of_nonneg_right (by linarith) hℓ.le)
      rw [hF, Set.indicator_of_mem (subset_toMeasurable Q E hxA), Pi.one_apply]
      linarith
    · push Not at h3
      obtain ⟨k, hk, hlt⟩ := h3
      have h4 : (onlineCount k x.2 : ℝ) / (B * ℓ) ≤ ∑ k ∈ K, (onlineCount k x.2 : ℝ) / (B * ℓ) :=
        Finset.single_le_sum (f := fun k ↦ (onlineCount k x.2 : ℝ) / (B * ℓ))
          (fun k _ ↦ by positivity) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
      linarith [(one_lt_div hBℓ).2 hlt]
  -- its mean
  have h := integral_mono_ae (((integrable_const 1).sub hind |>.sub hsum).const_mul g)
    (integrable_finsetSum _ fun k _ ↦ (hint k).const_mul _) hae
  rw [integral_const_mul, integral_sub' ((integrable_const 1).sub hind) hsum,
    integral_sub' (integrable_const 1) hind, hF,
    integral_indicator_one (measurableSet_toMeasurable Q E),
    integral_finsetSum _ fun k _ ↦ (hint k).div_const _] at h
  simp only [integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  have h1 : Q.real (toMeasurable Q E) ≤ η := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη0.le hE
  have h2 : ∑ k ∈ K, (∫ x, (onlineCount k x.2 : ℝ) ∂Q) / (B * ℓ) ≤ η := by
    calc _ ≤ ∑ _k ∈ K, C / B := Finset.sum_le_sum fun k hk ↦ by
          rw [div_le_div_iff₀ hBℓ (by positivity)]
          have := hC k (Finset.ne_of_mem_erase hk)
          nlinarith
      _ ≤ Fintype.card α * C / B := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
          gcongr
          exact Finset.card_le_univ K
      _ ≤ η := by rwa [div_le_iff₀ (by positivity)]
  have h3 : g * (1 - 2 * η) ≤ g * (1 - Q.real (toMeasurable Q E) -
      ∑ k ∈ K, (∫ x, (onlineCount k x.2 : ℝ) ∂Q) / (B * ℓ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hg0.le
  have h4 : g ≤ ℓ := by nlinarith
  nlinarith

open Classical in
/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 8] For deterministic sizes, along horizons at
which the sizes are at most `log T` and the mean numbers of pulls at most `C log T`, the evidence
of a consistent learner against an alternative is on average at least `(1 - δ) log T`. -/
lemma eventually_le_integral_evidence (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    {θ ϑ : Θ} (hθ : θ ∈ M.uniqueOptimal) (hϑ : ϑ ∈ M.alternatives θ) {n : ℕ → ι → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source ι) α}
    (hπ : M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize (n T)) π) {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hn : ∀ᶠ r in atTop, ∀ j, (n (T r) j : ℝ) ≤ Real.log (T r))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᶠ r in atTop, ∀ k ≠ bestArm (M.target θ),
      ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) (T r) θ)
        (M.target θ) (π (T r)) (T r)) ≤ C * Real.log (T r)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ r in atTop, (1 - δ) * Real.log (T r) ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal *
        ∫ x, (onlineCount k x.2 : ℝ) ∂(priorGame (M.sourcePrior (fun T ↦ constSize (n T)) (T r) θ)
          (M.target θ) (π (T r)) (T r)) +
      ∑ j, (M.sourceKL j θ ϑ).toReal * n (T r) j :=
  eventually_le_integral_evidence_of_le_mul hK hM hθ hϑ hπ hT zero_le_one
    (by simpa only [one_mul] using hn) hC0 hC hδ

end Game

section Path

variable {m d : ℕ} {p : Fin m → Fin d → ℝ} {N : Fin m → Finset (Fin d → ℝ)}

/-- [INC-P018, proof of Theorem `thm:price`(ii), Steps 7 and 8] Purchases `z_i` that only grow,
satisfy the constraints up to the factor `1 - ε` and cost at most `G |p_i|` bound the price by
`G / (1 - ε)`. The points `p_i = 0` come first and need no purchase. -/
lemma purchasePrice_le_of_monotone (h0 : 0 ≤ p) (hp : Monotone fun i ↦ ∑ k, p i k)
    (hN : ∀ i x, x ∈ purchaseSet p i ↔ 0 ≤ x ∧ ∀ a ∈ N i, 1 ≤ ∑ k, a k * x k)
    {z : Fin m → Fin d → ℝ} (hz : Monotone z) (hz0 : 0 ≤ z) {ε G : ℝ} (hε : ε < 1)
    (hsuff : ∀ i, 0 < ∑ k, p i k → ∀ a ∈ N i, 1 - ε ≤ ∑ k, a k * z i k)
    (hcost : ∀ i, 0 < ∑ k, p i k → ∑ k, z i k ≤ G * ∑ k, p i k) (hne : ∃ i, 0 < ∑ k, p i k) :
    purchasePrice p ≤ ENNReal.ofReal (G / (1 - ε)) := by
  have hε' : 0 < 1 - ε := sub_pos.2 hε
  set y : Fin m → Fin d → ℝ := fun i ↦ if 0 < ∑ k, p i k then (1 - ε)⁻¹ • z i else 0 with hy
  have hypos (i) (hi : 0 < ∑ k, p i k) : y i = (1 - ε)⁻¹ • z i := ite_eq_left hi
  have hyneg (i) (hi : ¬ 0 < ∑ k, p i k) : y i = 0 := ite_eq_right hi
  have hmem (i) : y i ∈ purchaseSet p i := by
    by_cases hi : 0 < ∑ k, p i k
    · rw [hypos i hi, hN]
      refine ⟨smul_nonneg (inv_nonneg.2 hε'.le) (hz0 i), fun a ha ↦ ?_⟩
      have h : ∑ k, a k * ((1 - ε)⁻¹ • z i) k = (∑ k, a k * z i k) / (1 - ε) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h, one_le_div hε']
      exact hsuff i hi a ha
    · have h : p i = 0 := funext fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h0 i k).1
        (le_antisymm (not_lt.1 hi) (Finset.sum_nonneg fun k _ ↦ h0 i k)) k (Finset.mem_univ k)
      rw [hyneg i hi, ← h]
      exact self_mem_purchaseSet p i
  have hsum (i) : ∑ k, y i k ≤ G / (1 - ε) * ∑ k, p i k := by
    by_cases hi : 0 < ∑ k, p i k
    · rw [hypos i hi]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_eq_div, div_mul_eq_mul_div]
      gcongr
      exact hcost i hi
    · rw [hyneg i hi, le_antisymm (not_lt.1 hi) (Finset.sum_nonneg fun k _ ↦ h0 i k)]
      simp
  obtain ⟨i, hi⟩ := hne
  have h1 : 1 ≤ G / (1 - ε) := by
    have := (sum_le_sum_of_mem_purchaseSet hp (hmem i)).trans (hsum i)
    by_contra! h
    nlinarith
  refine iInf₂_le (G / (1 - ε)).toNNReal ⟨Real.one_le_toNNReal.2 h1, y, fun i j hij ↦ ?_, hmem,
    fun i ↦ ?_⟩
  · by_cases hi : 0 < ∑ k, p i k
    · rw [hypos i hi, hypos j (hi.trans_le (hp hij))]
      exact smul_le_smul_of_nonneg_left (hz hij) (inv_nonneg.2 hε'.le)
    · rw [hyneg i hi]
      by_cases hj : 0 < ∑ k, p j k
      · rw [hypos j hj]
        exact smul_nonneg (inv_nonneg.2 hε'.le) (hz0 j)
      · rw [hyneg j hj]
  · rw [Real.coe_toNNReal _ (zero_le_one.trans h1)]
    exact hsum i

/-! The numbers `s_i = 1 + D ∑_{l < i} ε^l` of the paper are written in closed form. -/

variable {D ε : ℝ} {s : ℕ → ℝ} (hD : 1 ≤ D) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
  (hs : ∀ i, s i = 1 + D * (1 - ε ^ i) / (1 - ε))

include hε hs in
lemma scale_succ (i : ℕ) : s (i + 1) = s i + D * ε ^ i := by
  have := (sub_pos.2 hε.2).ne'
  rw [hs, hs]
  field_simp
  ring

include hD hε hs in
lemma scale_mono : Monotone s := monotone_nat_of_le_succ fun i ↦ by
  have := hε.1
  rw [scale_succ hε hs]
  exact le_add_of_nonneg_right (by positivity)

include hD hε hs in
lemma two_le_scale_succ (i : ℕ) : 2 ≤ s (i + 1) := by
  have h := scale_mono hD hε hs (Nat.le_add_left 1 i)
  have h1 := scale_succ hε hs 0
  have h2 : s 0 = 1 := by rw [hs]; simp
  rw [zero_add, h2, pow_zero, mul_one] at h1
  linarith

include hD hε hs in
/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 6] A multiple of `p_i` satisfies all the
constraints at the sizes `c ≥ 1 / s_{i+1}`. -/
lemma one_le_information_mul (hN0 : ∀ i, ∀ a ∈ N i, 0 ≤ a) (h0 : 0 ≤ p)
    (hN : ∀ i x, x ∈ purchaseSet p i ↔ 0 ≤ x ∧ ∀ a ∈ N i, 1 ≤ ∑ k, a k * x k) (i l : Fin m)
    {a : Fin d → ℝ} (ha : a ∈ N l) {c : ℝ} (hc : 1 ≤ s (i + 1) * c) :
    1 ≤ ∑ k, D * ε ^ (l : ℕ) * a k * (((1 - ε) * s (i + 1))⁻¹ • p i) k + s l * c := by
  have hε' : 0 < 1 - ε := sub_pos.2 hε.2
  have hε0 := hε.1
  have hs2 := two_le_scale_succ hD hε hs i
  have hmono := scale_mono hD hε hs
  have hs0 : 1 ≤ s l := by have := hmono (Nat.zero_le l); rw [hs 0] at this; simpa using this
  have hc0 : 0 < c := pos_of_mul_pos_right (zero_lt_one.trans_le hc) (by linarith)
  have h : ∑ k, D * ε ^ (l : ℕ) * a k * (((1 - ε) * s (i + 1))⁻¹ • p i) k =
      D * ε ^ (l : ℕ) / (1 - ε) * (∑ k, a k * p i k) / s (i + 1) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h]
  have h1 : 0 ≤ ∑ k, a k * p i k := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hN0 l a ha k) (h0 i k)
  rcases lt_or_ge i l with hil | hli
  · have h2 : s (i + 1) * c ≤ s l * c := by gcongr; exact hmono hil
    have : 0 ≤ D * ε ^ (l : ℕ) / (1 - ε) * (∑ k, a k * p i k) / s (i + 1) := by positivity
    linarith
  · have h2 := ((hN l (p i)).1 (mem_purchaseSet_of_index_le hli)).2 a ha
    have h3 : s (i + 1) - s l ≤ D * ε ^ (l : ℕ) / (1 - ε) := by
      rw [hs, hs, add_sub_add_left_eq_sub, ← sub_div]
      gcongr
      have : 0 ≤ D * ε ^ ((i : ℕ) + 1) := by positivity
      linarith
    have h4 : (s (i + 1) - s l) / s (i + 1) ≤
        D * ε ^ (l : ℕ) / (1 - ε) * (∑ k, a k * p i k) / s (i + 1) := by
      gcongr
      exact h3.trans (le_mul_of_one_le_right (by positivity) h2)
    have h5 : s l / s (i + 1) ≤ s l * c := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [sub_div, div_self (by linarith)] at h4
    linarith

include hD hε hs in
/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 6] The constraints of the horizon `i` bound
the cost from below, at the sizes for which the source leaves half of the evidence `D_i`. -/
lemma le_sum_of_one_le_information (hp : Monotone fun i ↦ ∑ k, p i k)
    (hN : ∀ i x, x ∈ purchaseSet p i ↔ 0 ≤ x ∧ ∀ a ∈ N i, 1 ≤ ∑ k, a k * x k) (i : Fin m)
    {c : ℝ} (hc : s i * c ≤ 1 - D * ε ^ (i : ℕ) / (2 * s (i + 1))) {x : Fin d → ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ a ∈ N i, 1 ≤ ∑ k, D * ε ^ (i : ℕ) * a k * x k + s i * c) :
    (∑ k, p i k) / (2 * s (i + 1)) ≤ ∑ k, x k := by
  have hs2 := two_le_scale_succ hD hε hs i
  have hDi : 0 < D * ε ^ (i : ℕ) := mul_pos (by linarith) (pow_pos hε.1 _)
  have h : (2 * s (i + 1)) • x ∈ purchaseSet p i := by
    refine (hN i _).2 ⟨smul_nonneg (by linarith) hx0, fun a ha ↦ ?_⟩
    have h1 : D * ε ^ (i : ℕ) / (2 * s (i + 1)) ≤ D * ε ^ (i : ℕ) * ∑ k, a k * x k := by
      rw [Finset.mul_sum]
      simp only [← mul_assoc]
      linarith [hx a ha]
    rw [div_eq_mul_inv, mul_le_mul_iff_right₀ hDi, inv_le_iff_one_le_mul₀ (by linarith)] at h1
    refine h1.trans_eq ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [div_le_iff₀ (by linarith)]
  refine (sum_le_sum_of_mem_purchaseSet hp h).trans_eq ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

end Path

/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 5] The horizon `T = ⌊exp (s A^r)⌋`, for
`2 ≤ s < A`: its logarithm is close to `s A^r`, and `A^r` is the power of `A` just below it. -/
lemma log_floor_exp_mem {A r : ℕ} {s : ℝ} (hs : 2 ≤ s) (hsA : s < A) :
    Real.log ⌊Real.exp (s * A ^ r)⌋₊ ≤ s * A ^ r ∧
      s * A ^ r - 1 ≤ Real.log ⌊Real.exp (s * A ^ r)⌋₊ ∧
      A ^ Nat.log A ⌊Real.log ⌊Real.exp (s * A ^ r)⌋₊⌋₊ = A ^ r := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hA : (1 : ℝ) ≤ (A : ℝ) ^ r := one_le_pow₀ hA1
  set y := Real.exp (s * A ^ r) with hy
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  have hfl : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).2 hy1
  have hfl' : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hfl
  have h1 : Real.log ⌊y⌋₊ ≤ s * A ^ r := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (by linarith)
  have h2 : s * A ^ r - 1 ≤ Real.log ⌊y⌋₊ := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    have := Nat.lt_floor_add_one y
    nlinarith [Real.exp_one_gt_two]
  refine ⟨h1, h2, congrArg (A ^ ·) (Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_floor ?_) ?_)⟩
  · push_cast
    nlinarith
  · rw [Nat.floor_lt (by nlinarith)]
    push_cast
    rw [pow_succ']
    exact h1.trans_lt (by gcongr)

/-- [INC-P018, proof of Theorem `thm:price`(ii), Step 3] Points with a price above `β < Γ_d`, not
all equal to `0`. -/
lemma exists_lt_purchasePrice {d : ℕ} (hd : 0 < d) {β : ℝ≥0∞} (hβ : β < priceOfGoods d) :
    ∃ (n : ℕ) (p : Fin (n + 1) → Fin d → ℝ), 0 ≤ p ∧ (Monotone fun i ↦ ∑ k, p i k) ∧
      β < purchasePrice p ∧ ∃ i, 0 < ∑ k, p i k := by
  simp only [priceOfGoods, lt_iSup_iff] at hβ
  obtain ⟨n, p, ⟨h0, hp⟩, h⟩ := hβ
  by_cases hne : ∃ i, 0 < ∑ k, p i k
  · exact ⟨n, p, h0, hp, h, hne⟩
  -- if all the points are `0`, the price is `1`, as for a single point
  push Not at hne
  have hp0 (i k) : p i k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h0 i k).1
    (le_antisymm (hne i) (Finset.sum_nonneg fun k _ ↦ h0 i k)) k (Finset.mem_univ k)
  rw [purchasePrice_of_monotone fun i j _ k ↦ by rw [hp0, hp0]] at h
  exact ⟨0, 1, zero_le_one, fun _ _ _ ↦ le_rfl, h.trans_le (one_le_purchasePrice _), 0, by simpa⟩

/-- [INC-P018, Theorem `thm:price`(ii)] Let `K ≥ 2` and `β < Γ_{K-1}`. There are a finite model
with `K` arms, Bernoulli laws and one source, a parameter `θ ∈ Θ_1`, deterministic sizes and
`s > 0` (the paper's `σ`) such that every consistent anytime learner satisfies
`limsup_{T → ∞, V_θ(c_T) ≥ s} E_θ[R_T] / (V_θ(c_T) log T) ≥ β`.

Form: the `K` arms are any type `α` with `K` elements. The model is `bernoulliSourceModel p q`, of
means `p` for the arms and `q` for the source, with a finite metric space of parameters; it
satisfies `ass:model`, which holds in the whole paper. The sizes are `n T`, `v T` is `V_θ(c_T)`,
and an anytime learner is one learner `π` for all the horizons. The upper limit along the horizons
with `v T ≥ s` supposes that there are infinitely many of them: this is the claim `∃ᶠ T`. The
ratio is in `[0, ∞]`. -/
theorem price_lower {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {β : ℝ≥0∞}
    (hβ : β < priceOfGoods (Fintype.card α - 1)) :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : Finite Θ) (p : Θ → α → I) (q : Θ → Unit → I) (θ : Θ)
      (n : ℕ → ℕ) (s : ℝ) (v : ℕ → ℝ≥0∞),
      (bernoulliSourceModel p q).HasContinuousDivergences ∧
      θ ∈ (bernoulliSourceModel p q).uniqueOptimal ∧ 0 < s ∧
      (∀ T, v T = (bernoulliSourceModel p q).value θ fun _ ↦ ENNReal.ofReal (n T / Real.log T)) ∧
      (∃ᶠ T in atTop, ENNReal.ofReal s ≤ v T) ∧
      ∀ π : PriorDataAlgorithm (Source Unit) α, (bernoulliSourceModel p q).IsConsistentLearner
          ((bernoulliSourceModel p q).sourcePrior fun T ↦ constSize fun _ ↦ n T) (fun _ ↦ π) →
        β ≤ limsup (fun T : ℕ ↦ ENNReal.ofReal
            (∫ x, onlineRegret ((bernoulliSourceModel p q).target θ) x.2 ∂(priorGame
              ((bernoulliSourceModel p q).sourcePrior (fun T ↦ constSize fun _ ↦ n T) T θ)
              ((bernoulliSourceModel p q).target θ) π T)) / (v T * ENNReal.ofReal (Real.log T)))
          (atTop ⊓ 𝓟 {T | ENNReal.ofReal s ≤ v T}) := by
  classical
  obtain ⟨n, p, h0, hp, hpβ, hne⟩ := exists_lt_purchasePrice (by omega) hβ
  obtain ⟨ε, hεβ, hε⟩ : ∃ ε : ℝ, ENNReal.ofReal (β.toReal / (1 - ε) / (1 - ε)) < purchasePrice p ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 := by
    have h : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (β.toReal / (1 - ε) / (1 - ε))) (𝓝[>] 0)
        (𝓝 β) := by
      have h1 : ContinuousAt (fun ε : ℝ ↦ β.toReal / (1 - ε) / (1 - ε)) 0 := by
        fun_prop (disch := norm_num)
      simpa [ENNReal.ofReal_toReal hpβ.ne_top] using
        (ENNReal.tendsto_ofReal h1.tendsto).mono_left nhdsWithin_le_nhds
    exact ((h.eventually_lt_const hpβ).and (Ioo_mem_nhdsGT one_pos)).exists
  have hε0 := hε.1
  have hε' : 0 < 1 - ε := sub_pos.2 hε.2
  choose N hN0 hN using exists_finset_mem_purchaseSet_iff h0
  -- the model
  obtain ⟨b⟩ := ‹Nonempty α›
  have : Nonempty α := ⟨b⟩
  let e : Fin (Fintype.card α - 1) ≃ {k // k ≠ b} := (Fintype.equivFinOfCardEq (by simp)).symm
  let J := Σ i : Fin (n + 1), N i
  obtain ⟨D, hD, hDJ⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ j : J, ∃ l, 1 ≤ D * ε ^ (j.1 : ℕ) * j.2.val l := by
    have h (j : J) : ∃ l, 0 < j.2.val l := by
      by_contra! h
      have h1 := ((hN j.1 _).1 (self_mem_purchaseSet p j.1)).2 _ j.2.property
      have h2 : ∑ k, j.2.val k * p j.1 k ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (h k) (h0 _ k)
      linarith
    choose l hl using h
    obtain ⟨D, hD⟩ := (Set.finite_range fun j : J ↦ (ε ^ (j.1 : ℕ) * j.2.val (l j))⁻¹).bddAbove
    refine ⟨max 1 D, le_max_left _ _, fun j ↦ ⟨l j, ?_⟩⟩
    rw [mul_assoc, ← inv_le_iff_one_le_mul₀ (mul_pos (pow_pos hε0 _) (hl j))]
    exact (hD ⟨j, rfl⟩).trans (le_max_right _ _)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = 1 + D * (1 - ε ^ i) / (1 - ε) := ⟨_, fun _ ↦ rfl⟩
  have hs1 (i) : 1 ≤ s i := by have := scale_mono hD hε hs i.zero_le; simpa [hs 0] using this
  have hs2 := two_le_scale_succ hD hε hs
  have hw (j : J) (l) : 0 ≤ D * ε ^ (j.1 : ℕ) * j.2.val l :=
    mul_nonneg (by positivity) (hN0 _ _ j.2.property l)
  have hu (j : J) : 0 ≤ s j.1 := zero_le_one.trans (hs1 _)
  obtain ⟨_, P, q, hM, hθ, hb, hgap, halt, htgt, hsrc⟩ := exists_bernoulliSourceModel e hw hDJ hu
  set M := bernoulliSourceModel P q
  -- the horizons `T r i` and the sizes `n'`
  obtain ⟨A, hA⟩ := exists_nat_gt (s (n + 1))
  have hsA (i : Fin (n + 1)) : s (i + 1) < A :=
    (scale_mono hD hε hs (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))).trans_lt hA
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ → ℕ, ∀ T : ℕ, n' T = A ^ Nat.log A ⌊Real.log T⌋₊ := ⟨_, fun _ ↦ rfl⟩
  let T : ℕ → Fin (n + 1) → ℕ := fun r i ↦ ⌊Real.exp (s (i + 1) * A ^ r)⌋₊
  have hT (r i) : Real.log (T r i) ≤ s (i + 1) * A ^ r ∧
      s (i + 1) * A ^ r - 1 ≤ Real.log (T r i) ∧ n' (T r i) = A ^ r := by
    rw [hn']; exact log_floor_exp_mem (hs2 i) (hsA i)
  have hA1 : (1 : ℝ) < A := by linarith [hs1 (n + 1)]
  have hAr (r : ℕ) : (1 : ℝ) ≤ (A : ℝ) ^ r := one_le_pow₀ hA1.le
  have hpow : Tendsto (fun r : ℕ ↦ (A : ℝ) ^ r) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hA1
  have hTlim (i) : Tendsto (fun r ↦ T r i) atTop atTop := tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (hpow.const_mul_atTop (by linarith [hs2 i])))
  have hlog (r i) : (A : ℝ) ^ r ≤ Real.log (T r i) := by nlinarith [(hT r i).2.1, hAr r, hs2 i]
  -- the values
  let v : ℕ → ℝ≥0∞ := fun T ↦ M.value none fun _ ↦ ENNReal.ofReal (n' T / Real.log T)
  have hup (r i) : v (T r i) ≤ ENNReal.ofReal ((∑ k, p i k) / ((1 - ε) * s (i + 1)) / 4) := by
    have hl := zero_lt_one.trans_le ((hAr r).trans (hlog r i))
    refine (value_none_le e hb hgap halt hw hu htgt hsrc (by positivity)
      (x := ((1 - ε) * s (i + 1))⁻¹ • p i)
      (smul_nonneg (inv_nonneg.2 (mul_nonneg hε'.le (by linarith [hs2 i]))) (h0 i))
      fun j ↦ one_le_information_mul hD hε hs hN0 h0 hN i j.1 j.2.property ?_).trans_eq ?_
    · rw [(hT r i).2.2, ← mul_div_assoc, one_le_div hl]
      exact_mod_cast (hT r i).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_eq_div]
  obtain ⟨τ, hτ, hτ0⟩ : ∃ τ : ℝ, (∀ i, 0 < ∑ k, p i k → τ ≤ (∑ k, p i k) / (2 * s (i + 1)) / 4) ∧
      0 < τ := by
    refine ((eventually_all.2 fun i ↦ ?_).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    by_cases hi : 0 < ∑ k, p i k
    · have := hs2 i
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (∑ k, p i k) / (2 * s (i + 1)) / 4 by positivity)]
        with τ hτ _ using hτ.2.le
    · exact .of_forall fun _ h ↦ absurd h hi
  have hlarge (B : ℝ) : ∀ᶠ r in atTop, ∀ i : Fin (n + 1), B ≤ D * ε ^ (i : ℕ) * (A : ℝ) ^ r :=
    eventually_all.2 fun i ↦ (hpow.const_mul_atTop (by positivity)).eventually_ge_atTop B
  have hlow : ∀ᶠ r in atTop, ∀ i, 0 < ∑ k, p i k → ENNReal.ofReal τ ≤ v (T r i) := by
    filter_upwards [hlarge 2] with r hr i hi
    have hl := zero_lt_one.trans_le ((hAr r).trans (hlog r i))
    refine (ENNReal.ofReal_le_ofReal (hτ i hi)).trans (le_value_none e hb hgap halt hw hu htgt hsrc
      (by positivity) fun x hx0 hx ↦ le_sum_of_one_le_information hD hε hs hp hN i ?_ hx0
        fun a ha ↦ hx ⟨i, a, ha⟩)
    have h1 := scale_succ hε hs i
    have h2 := hs2 i
    rw [(hT r i).2.2, ← mul_div_assoc, div_le_iff₀ hl, one_sub_div (by linarith),
      div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    push_cast
    have h3 := mul_le_mul_of_nonneg_left (hT r i).2.1
      (show 0 ≤ 2 * s (i + 1) - D * ε ^ (i : ℕ) by linarith [hs1 i])
    have h4 := mul_nonneg (show 0 ≤ s (i + 1) by linarith) (sub_nonneg.2 (hr i))
    rw [h1] at h3 h4 ⊢
    linarith [show 0 ≤ D * ε ^ (i : ℕ) by positivity]
  refine ⟨Option J, inferInstance, inferInstance, P, q, none, n', τ, v, hM, hθ, hτ0, fun _ ↦ rfl,
    ?_, fun π hπ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hne
    exact (hTlim i).frequently (hlow.mono fun r h ↦ h i hi).frequently
  by_contra! hlt
  have hev := eventually_inf_principal.1 (eventually_lt_of_limsup_lt hlt)
  -- the mean numbers of pulls
  let x : ℕ → Fin (n + 1) → Fin (Fintype.card α - 1) → ℝ := fun r i l ↦
    ∫ x, (onlineCount (e l : α) x.2 : ℝ) ∂(priorGame (M.sourcePrior (fun T ↦ constSize fun _ ↦ n' T)
      (T r i) none) (M.target none) π (T r i))
  have hx0 (r i l) : 0 ≤ x r i l := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hcost : ∀ᶠ r in atTop, ∀ i, 0 < ∑ k, p i k →
      ∑ l, x r i l ≤ β.toReal / (1 - ε) * (∑ k, p i k) * A ^ r := by
    filter_upwards [hlow, eventually_all.2 fun i ↦ (hTlim i).eventually hev] with r hr1 hr2 i hi
    have hl := zero_lt_one.trans_le ((hAr r).trans (hlog r i))
    have h1 := hr2 i (hr1 i hi)
    have h2 := hs2 i
    rw [ENNReal.div_lt_iff (.inl (mul_ne_zero ((ENNReal.ofReal_pos.2 hτ0).trans_le (hr1 i hi)).ne'
      (ENNReal.ofReal_pos.2 hl).ne')) (.inl (ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup r i)) ENNReal.ofReal_ne_top)),
      integral_onlineRegret_none e hb hgap] at h1
    have h3 := h1.le.trans (mul_le_mul_right (mul_le_mul_left (hup r i) _) β)
    rw [← ENNReal.ofReal_toReal hpβ.ne_top, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have h4 : (∑ k, p i k) / ((1 - ε) * s (i + 1)) / 4 * Real.log (T r i) ≤
        (∑ k, p i k) / ((1 - ε) * s (i + 1)) / 4 * (s (i + 1) * A ^ r) := by
      gcongr; exact (hT r i).1
    have h5 : β.toReal * ((∑ k, p i k) / ((1 - ε) * s (i + 1)) / 4 * (s (i + 1) * A ^ r)) =
        β.toReal / (1 - ε) * (∑ k, p i k) * A ^ r / 4 := by field_simp
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg)
    rw [h5] at h6
    linarith
  have hsuff : ∀ᶠ r in atTop, ∀ i, 0 < ∑ k, p i k → ∀ a ∈ N i,
      (1 - ε) * A ^ r ≤ ∑ l, a l * x r i l := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : 0 < ∑ k, p i k
    swap
    · exact .of_forall fun _ h ↦ absurd h hi
    have hDi : 0 < D * ε ^ (i : ℕ) := by positivity
    have h1 := scale_succ hε hs i
    have h2 := hs2 i
    have hall (a : N i) : ∀ᶠ r in atTop, (1 - ε) * A ^ r ≤ ∑ l, a.val l * x r i l := by
      have h := eventually_le_integral_evidence hK hM hθ (ϑ := some ⟨i, a⟩) (halt ▸ ⟨_, rfl⟩)
        (n := fun T _ ↦ n' T) hπ (hTlim i) (.of_forall fun r _ ↦ by
          rw [(hT r i).2.2]; exact_mod_cast hlog r i)
        (C := β.toReal / (1 - ε) * ∑ k, p i k) (by positivity) ?_
        (δ := ε * (D * ε ^ (i : ℕ)) / (2 * s (i + 1))) ⟨by positivity, by
          rw [div_lt_one (by linarith)]; nlinarith [hs1 i, hε.2]⟩
      · filter_upwards [h, hlarge (2 / ε)] with r hr hr2
        rw [hb, sum_erase_eq_sum_fin e, Finset.univ_unique (α := Unit), Finset.sum_singleton] at hr
        have h3 : ∑ l, (M.targetKL (e l) none (some ⟨i, a⟩)).toReal * x r i l =
            D * ε ^ (i : ℕ) * ∑ l, a.val l * x r i l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [htgt, ENNReal.toReal_ofReal (hw _ l), mul_assoc]
        have h4 : (M.sourceKL default none (some ⟨i, a⟩)).toReal = s i := by
          rw [show M.sourceKL default none (some ⟨i, a⟩) = _ from hsrc _,
            ENNReal.toReal_ofReal (hu ⟨i, a⟩)]
        change _ ≤ ∑ l, (M.targetKL (e l) none (some ⟨i, a⟩)).toReal * x r i l + _ at hr
        rw [h3, h4, (hT r i).2.2] at hr
        push_cast at hr
        have h5 := hr2 i
        rw [div_le_iff₀ hε0] at h5
        have h6 : ε * (D * ε ^ (i : ℕ)) / (2 * s (i + 1)) * Real.log (T r i) ≤
            ε * (D * ε ^ (i : ℕ)) * A ^ r / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
          have := mul_le_mul_of_nonneg_left (hT r i).1 (mul_pos hε0 hDi).le
          linarith
        refine le_of_mul_le_mul_left ?_ hDi
        have h7 := (hT r i).2.1
        rw [h1] at h7
        linarith
      · filter_upwards [hcost] with r hr k hk
        rw [hb] at hk
        obtain ⟨l, hl⟩ := e.surjective ⟨k, hk⟩
        have h3 := Finset.single_le_sum (fun l _ ↦ hx0 r i l) (Finset.mem_univ l)
        simp only [x, hl] at h3
        refine h3.trans ((hr i hi).trans ?_)
        gcongr
        exact hlog r i
    filter_upwards [eventually_all.2 hall] with r hr _ a ha using hr ⟨a, ha⟩
  -- the path
  obtain ⟨r, hr1, hr2⟩ := (hcost.and hsuff).exists
  have hAr0 := zero_lt_one.trans_le (hAr r)
  refine (purchasePrice_le_of_monotone h0 hp hN (z := fun i l ↦ x r i l / A ^ r)
    (fun i j hij l ↦ ?_) (fun i l ↦ div_nonneg (hx0 r i l) hAr0.le) hε.2 (fun i hi a ha ↦ ?_)
    (fun i hi ↦ ?_) hne).not_gt hεβ
  · have h (i) : M.sourcePrior (fun T ↦ constSize fun _ ↦ n' T) (T r i) none =
        sourceLaw (M.source none) (constSize fun _ ↦ A ^ r) := by
      rw [StructuredModel.sourcePrior, (hT r i).2.2]
    simp only [x, h]
    gcongr
    refine integral_onlineCount_mono _ _ π _ (Nat.floor_mono (Real.exp_le_exp.2 ?_))
    gcongr
    exact scale_mono hD hε hs (Nat.succ_le_succ hij)
  · simp only [mul_div_assoc', ← Finset.sum_div]
    exact (le_div_iff₀ hAr0).2 (hr2 i hi a ha)
  · rw [← Finset.sum_div, div_le_iff₀ hAr0]
    exact hr1 i hi

end Incognita.P018
