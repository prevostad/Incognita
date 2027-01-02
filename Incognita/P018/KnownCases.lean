/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExpectedRegret
public import Incognita.P018.Goods
public import Incognita.P018.PriceUpper
public import Incognita.P018.ShiftValue
public import Incognita.P018.ValueAlmost
public import Incognita.P018.ValueContinuity
public import Incognita.P018.Witnesses
import Incognita.P006.KInf

/-! # Known cases of P018

Instances of the frozen statements of [INC-P018] (`papers/P018-structured-prior-data`) on known
cases and remarks of the paper, proved from the frozen proofs `Incognita.P018.*`.

## Main statements

* `purchasePrice_worstPair`: the pair `(1, 0)`, `(0, 2)` attains `Γ((1, 0), (0, 2)) = 4/3`
  [INC-P018, Section `sec:horizon`], combining `pair_price` and `fractional_bidding`.
* `price_upper_two_arms`: with two arms (`K = 2`), ignoring the horizon is free (`Γ_1 = 1`),
  attaining `V̄_θ(c_T)` with factor `1` [INC-P018, Section `sec:horizon`].
* `upperSemicontinuousOn_valueEnvelope`, `valueEnvelope_le_of_upperSemicontinuousOn`: on `Θ_1`,
  `V^♯_θ(c)` is the smallest upper semicontinuous majorant of `V_θ(c)` [INC-P018, `def:envelope`].
* `pairModel_expected_regret`, `pairModel_value_countable`: instantiation of `expected_regret` and
  `value_countable` on the finite Bernoulli model `pairModel` at `pairZero`.
* `shift_value_no_source_eq_dInf`: without source data, `prop:shift`(ii) agrees with the classical
  Lai–Robbins / Burnetas–Katehakis constant `∑_{k ≠ k⋆} Δ_k / 𝒦_inf(Ber(μ_k), μ⋆)` via [INC-P006].
-/

@[expose] public section

open MeasureTheory Bandits Filter Finset Incognita.TransferBandits
open LMLExplore (klBer)

open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Incognita.P018.KnownCases

/-- [INC-P018, Section `sec:horizon`] The worst pair `p_1 = (1, 0)` and `p_2 = (0, 2)` has exact
price `Γ(p_1, p_2) = 4/3`, where the upper bound `pair_price` and the online-bidding lower bound
`fractional_bidding` meet. -/
lemma purchasePrice_worstPair :
    purchasePrice (![![1, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) = 4 / 3 := by
  set p : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 2]]
  have h0 : 0 ≤ p := fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [p]
  have hp : ∑ k, p 0 k ≤ ∑ k, p 1 k := by simp [p]
  refine le_antisymm (pair_price one_le_two h0 hp).1 ?_
  refine le_iInf₂ fun β hβ ↦ ?_
  obtain ⟨hβ1, z, hz⟩ := hβ
  have hβpos : (0 : ℝ) < β := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hβ1)
  have hiota : (2 : ℝ) ≤ ⨅ n : ℕ+, (2 : ℝ) ^ (n : ℕ) / (n : ℝ) := by
    refine le_ciInf fun n ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
    rw [hk, le_div_iff₀ (by positivity)]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    rw [pow_succ']
    linarith
  have hq := fractional_bidding (d := 2) (γ := 2) (β := (β : ℝ)) one_le_two one_lt_two hβpos
    (q := fun k a ↦ ((2 : ℝ) ^ (k : ℕ))⁻¹ * z a k)
    (fun k a ↦ mul_nonneg (by positivity) (nonneg_of_mem_purchaseSet h0 (hz.mem a) k))
    (fun k a b hab ↦ mul_le_mul_of_nonneg_left (hz.monotone hab k) (by positivity))
    (fun a ↦ ?_) (fun a ↦ ?_)
  · have h43 : (4 / 3 : ℝ) ≤ (β : ℝ) := by
      have h1 : (4 / 3 : ℝ) ≤ (2 : ℕ) * (⨅ n : ℕ+, (2 : ℝ) ^ (n : ℕ) / (n : ℝ)) /
          (((2 : ℝ) - 1) * (2 : ℕ) + 1) := by
        norm_num
        linarith
      exact h1.trans hq
    have h43' : (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) := by
      rw [ENNReal.ofReal_div_of_pos three_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h43']
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using h43)
  · let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ∑ k ∈ Ici a, ((2 : ℝ) ^ (k : ℕ))⁻¹ • LinearMap.proj k
    have hL : ∀ x, L x = ∑ k ∈ Ici a, ((2 : ℝ) ^ (k : ℕ))⁻¹ * x k := fun x ↦ by simp [L]
    have hsub := purchaseSet_subset (S := {x | 1 ≤ L x}) (p := p) (i := a)
      (convex_halfSpace_ge L.isLinear 1) ?_ (fun j hj ↦ ?_) (hz.mem a)
    · simpa [hL] using hsub
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_ofPred_eq, map_add] at hx ⊢
      refine hx.trans (le_add_of_nonneg_right ?_)
      rw [hL]
      exact sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (Set.mem_Ici.1 hy k)
    · rw [Set.mem_ofPred_eq, hL]
      fin_cases a <;> fin_cases j
      · simp [show (Ici (0 : Fin 2)) = {0, 1} by decide, p]
      · simp [show (Ici (0 : Fin 2)) = {0, 1} by decide, p]
      · simp at hj
      · simp [show (Ici (1 : Fin 2)) = {1} by decide, p]
  · have hle := hz.sum_le a
    have hsum : ∑ k : Fin 2, p a k = (2 : ℝ) ^ (a : ℕ) := by fin_cases a <;> simp [p]
    rw [hsum] at hle
    calc ∑ k : Fin 2, (2 : ℝ) ^ ((k : ℕ) + 1) * (((2 : ℝ) ^ (k : ℕ))⁻¹ * z a k)
        = 2 * ∑ k : Fin 2, z a k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ', mul_assoc, mul_inv_cancel_left₀ (by positivity)]
      _ ≤ 2 * (β * (2 : ℝ) ^ (a : ℕ)) := by gcongr
      _ = β * (2 : ℝ) ^ ((a : ℕ) + 1) := by rw [pow_succ']; ring

/-- [INC-P018, Section `sec:horizon`] With two arms (`K = 2`), ignoring the horizon is free:
`Γ_{K-1} = Γ_1 = 1`, so `price_upper` gives an anytime learner attaining `V̄_θ(c_T)` with
factor `1`, matching the known-horizon bound of `thm:main`(ii). -/
lemma price_upper_two_arms {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : Fintype.card α = 2) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    ∃ π : PriorDataAlgorithm (Source ι) α,
      ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (fun _ ↦ π) ∧
        ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
          ∫⁻ x, (ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T) -
              M.closedValue θ (sizeRatio T x.1))
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) π T)) atTop (𝓝 0) := by
  obtain ⟨π, hπ⟩ := price_upper hK.ge hM
  refine ⟨π, fun ρ hρ ↦ ⟨(hπ ρ hρ).1, fun θ hθ ↦ ?_⟩⟩
  simpa [hK, goods_values.1] using (hπ ρ hρ).2 θ hθ

/-- [INC-P018, after `def:envelope`] The envelope `V^♯_θ(c)` is upper semicontinuous on `Θ_1`. -/
lemma upperSemicontinuousOn_valueEnvelope {Θ α ι : Type*} [TopologicalSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [Fintype ι] [MeasurableSpace ι]
    (M : StructuredModel Θ α ι) (c : ι → ℝ≥0∞) :
    UpperSemicontinuousOn (fun θ ↦ M.valueEnvelope θ c) M.uniqueOptimal := by
  intro θ _ a ha
  unfold StructuredModel.valueEnvelope at ha
  simp only [iInf_lt_iff] at ha
  obtain ⟨O, ⟨hO, hθO⟩, hsup⟩ := ha
  rw [Filter.Eventually, mem_nhdsWithin]
  refine ⟨O, hO, hθO, fun θ' ⟨hθ'O, _⟩ ↦ ?_⟩
  unfold StructuredModel.valueEnvelope
  simp only [iInf_lt_iff]
  exact ⟨O, ⟨hO, hθ'O⟩, hsup⟩

/-- [INC-P018, after `def:envelope`] The envelope `V^♯_θ(c)` is the smallest upper semicontinuous
function on `Θ_1` above `V_θ(c)`. -/
lemma valueEnvelope_le_of_upperSemicontinuousOn {Θ α ι : Type*} [TopologicalSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [Fintype ι] [MeasurableSpace ι]
    (M : StructuredModel Θ α ι) (c : ι → ℝ≥0∞) {f : Θ → ℝ≥0∞}
    (hf : UpperSemicontinuousOn f M.uniqueOptimal)
    (hle : ∀ θ ∈ M.uniqueOptimal, M.value θ c ≤ f θ) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    M.valueEnvelope θ c ≤ f θ := by
  refine le_of_forall_gt fun a ha ↦ ?_
  obtain ⟨b, hfb, hba⟩ := exists_between ha
  obtain ⟨O', hO', hθO', hO'b⟩ := mem_nhdsWithin.1 (hf θ hθ b hfb)
  unfold StructuredModel.valueEnvelope
  simp only [iInf_lt_iff]
  refine ⟨O', ⟨hO', hθO'⟩, ?_⟩
  exact (iSup₂_le fun θ' hθ' ↦ (hle θ' hθ'.2).trans (hO'b hθ').le).trans_lt hba

/-- Instantiation of `expected_regret` on the finite Bernoulli model `pairModel` at `pairZero`
for any source strategy `ρ`. -/
lemma pairModel_expected_regret {ρ : ℕ → SourceSpace Bool → Bool → ℕ} (hρ : IsSourceStrategy ρ) :
    (∀ π : ℕ → PriorDataAlgorithm (Source Bool) Bool,
      pairModel.IsConsistentLearner (pairModel.sourcePrior ρ) π →
        0 ≤ liminf (fun T : ℕ ↦
          (((∫ x, onlineRegret (pairModel.target pairZero) x.2
                ∂(priorGame (pairModel.sourcePrior ρ T pairZero) (pairModel.target pairZero)
                  (π T) T)) / Real.log T -
              ∫ x, (pairModel.value pairZero (sizeRatio T x.1)).toReal
                ∂(priorGame (pairModel.sourcePrior ρ T pairZero) (pairModel.target pairZero)
                  (π T) T) : ℝ) : EReal)) atTop) ∧
    (∀ S : Schedule Bool, pairModel.IsSlowSchedule S →
      ∀ e : Fin (Fintype.card Bool) ≃ Bool,
        Tendsto (fun T : ℕ ↦
          (∫ x, onlineRegret (pairModel.target pairZero) x.2
              ∂(priorGame (pairModel.sourcePrior ρ T pairZero) (pairModel.target pairZero)
                (pairModel.sourcePlanTestCommit e S 0 T) T)) / Real.log T -
            ∫ x, (pairModel.value pairZero (sizeRatio T x.1)).toReal
              ∂(priorGame (pairModel.sourcePrior ρ T pairZero) (pairModel.target pairZero)
                (pairModel.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0)) :=
  let h := expected_regret le_rfl pairModel_continuous pairModel_isRegular hρ
  ⟨h.1, h.2.1⟩

/-- Instantiation of `value_countable` on the finite Bernoulli model `pairModel`: one tolerance
sequence attains `V_θ(c_T)` simultaneously at every `θ ∈ Θ_1` and for every source strategy. -/
lemma pairModel_value_countable :
    ∃ (S : Schedule Bool) (g : ℕ → ℝ), pairModel.IsSlowSchedule S ∧
      (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ e : Fin (Fintype.card Bool) ≃ Bool,
        ∀ ρ : ℕ → SourceSpace Bool → Bool → ℕ, IsSourceStrategy ρ →
          pairModel.IsConsistentLearner (pairModel.sourcePrior ρ)
            (pairModel.sourcePlanTestCommit e S g) ∧
          ∀ θ ∈ pairModel.uniqueOptimal, Tendsto (fun T : ℕ ↦
            ∫⁻ x, ENNReal.ofReal (onlineRegret (pairModel.target θ) x.2 / Real.log T -
                (pairModel.value θ (sizeRatio T x.1)).toReal)
              ∂(priorGame (pairModel.sourcePrior ρ T θ) (pairModel.target θ)
                (pairModel.sourcePlanTestCommit e S g T) T)) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := slow_schedule le_rfl pairModel_continuous
  obtain ⟨g, hg, hg0, h⟩ := value_countable le_rfl pairModel_continuous (Set.to_countable _) hS
  exact ⟨S, g, hS, hg, hg0, h⟩

open Classical in
/-- [INC-P018, `prop:shift`(ii) and INC-P006, `prop:kinf`(iv)] In the common-shift model without
source data, `V_θ(0)` agrees with the classical Burnetas–Katehakis / Lai–Robbins constant
`∑_{k ≠ k⋆} Δ_k / 𝒦_inf(ν_{θ,k}, μ⋆)` over laws on `[0, 1]`. -/
lemma shift_value_no_source_eq_dInf {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {μlow bmax : ℝ}
    (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hbmax : 0 < bmax) (J : Set α) [Fintype J]
    {θ : CommonShiftParam α μlow bmax} (hθ : θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal)
    (hμ : ∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow))
    (hμb : ∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) (hb : |θ.val.2| < bmax) :
    (commonShiftModel J μlow bmax).value θ 0 =
      ∑ k ∈ Finset.univ.erase (bestArm ((commonShiftModel J μlow bmax).target θ)),
        ENNReal.ofReal (gap ((commonShiftModel J μlow bmax).target θ) k) /
          LMLExplore.Bandits.dInf BatchedBandits.unitLaws
            ((commonShiftModel J μlow bmax).target θ k)
            (((commonShiftModel J μlow bmax).target θ
              (bestArm ((commonShiftModel J μlow bmax).target θ)))[id]) := by
  set M := commonShiftModel J μlow bmax
  set kstar := bestArm (M.target θ)
  have h1 := (shift_value hK hμlow hbmax J hθ hμ hμb hb rfl rfl rfl).1
  rw [h1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ kstar := (Finset.mem_erase.1 hk).1
  have hmk : (M.target θ k)[id] = θ.val.1 k :=
    commonShiftModel_target_mean J hμlow.1.le θ k
  have hmstar : (M.target θ kstar)[id] = θ.val.1 kstar :=
    commonShiftModel_target_mean J hμlow.1.le θ kstar
  have hle : θ.val.1 k ≤ θ.val.1 kstar := by
    have hgap := (hθ k hne).le
    rw [Bandits.gap_eq_bestArm_sub] at hgap
    linarith
  have hpk : θ.val.1 k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(hμ k).1, hμlow.1],
    by linarith [(hμ k).2, hμlow.1]⟩
  have hm1 : θ.val.1 kstar < 1 := by linarith [(hμ kstar).2, hμlow.1]
  have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one (θ.val.1 k) : ℝ) = θ.val.1 k := by
    rw [Set.projIcc_of_mem zero_le_one hpk]
  have hlaw : M.target θ k =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (θ.val.1 k)) := by
    simp [M, commonShiftModel, bernoulliSourceModel, LMLExplore.Bandits.bernoulliBandit_apply]
  rw [hmstar, hlaw, P006.kinf_bernoulli (by rwa [hproj]) hm1, hproj]

end Incognita.P018.KnownCases
