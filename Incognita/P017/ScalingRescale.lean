/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.RiskContinuous
public import Incognita.StochasticBandits.AnytimeGameChecks

/-! # P017, `lem:scaling`(i): the rescaled policies

The proof of the frozen statement `Incognita.Statements.P017.scaling_rescale` [INC-P017, Lemma
`lem:scaling`(i)], and its converse on the half-line, used by the other items: a probability on the
paths on `[0, ∞)` is a policy of `𝒲_∞` as soon as its restrictions to `[0, n]`, brought to `[0, 1]`,
are policies of `𝒲` ("the martingale property is a property of each finite interval", in the proof
of (iv)).

## Main statements

* `isLimitPolicy_map_rescaleMap`: a monotone change of the unit of time sends the martingale
  conditions of a policy to those of `IsLimitPolicy`.
* `isLimitPolicy_rescaleHalfLine`, `isLimitPolicy_rescaleUnit`: `Q^{[t]} ∈ 𝒲`.
* `riskAt_eq_mul_risk_rescaleHalfLine`, `riskAt_eq_mul_risk_rescaleUnit`: the risks.
* `isHalfLinePolicy_of_rescaleHalfLine`: the converse.
* `Incognita.P017.scaling_rescale` [INC-P017, Lemma `lem:scaling`(i)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Rescale

variable {α : Type*} {T : Type*} [TopologicalSpace T]

/-- The function of the coordinates `(X(t), τ(t))` that gives the bracket condition of `X_k`, `X_j`
is continuous. -/
lemma continuous_bracket [DecidableEq α] (k j : α) :
    Continuous fun p : (α → ℝ) × (α → ℝ) ↦ p.1 k * p.1 j - if k = j then p.2 k else 0 := by
  split_ifs <;> fun_prop

/-- The change of the unit of time multiplies the bracket process by `r⁻¹`. -/
lemma bracket_smul [DecidableEq α] {r : ℝ} (hr : 0 < r) (k j : α) (p : (α → ℝ) × (α → ℝ)) :
    ((√r)⁻¹ • p.1) k * ((√r)⁻¹ • p.1) j - (if k = j then (r⁻¹ • p.2) k else 0) =
      r⁻¹ * (p.1 k * p.1 j - if k = j then p.2 k else 0) := by
  have hsq : r⁻¹ = (√r)⁻¹ * (√r)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hr.le]
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rw [hsq] <;> ring

variable [Fintype α] [DecidableEq α] [Preorder T]
  {𝒢 : Filtration T (inferInstance : MeasurableSpace (C(T, α → ℝ) × C(T, α → ℝ)))}
  {Q : Measure (C(T, α → ℝ) × C(T, α → ℝ))}

/-- A monotone change `f : [0, 1] → T` of the unit of time sends a law `Q` of paths indexed by `T`
that satisfies the martingale conditions of a policy, for a filtration `𝒢` that contains the
coordinates, to a limit policy on `[0, 1]`, if the rescaled paths are allocations. -/
lemma isLimitPolicy_map_rescaleMap [IsProbabilityMeasure Q]
    (h𝒢 : ∀ t, Measurable[𝒢 t] fun ω : C(T, α → ℝ) × C(T, α → ℝ) ↦ (ω.1 t, ω.2 t))
    {r : ℝ} (hr : 0 < r) {f : C(I, T)} (hf : Monotone f)
    (hae : ∀ᵐ ω ∂Q, (rescaleMap r f ω).1 0 = 0 ∧ (rescaleMap r f ω).2 ∈ allocations α)
    (h1 : ∀ k, Martingale (fun t ω ↦ ω.1 t k) 𝒢 Q)
    (h2 : ∀ k j, Martingale (fun t ω ↦ ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) 𝒢 Q) :
    IsLimitPolicy α (Q.map (rescaleMap r f)) := by
  have hΦ := measurable_rescaleMap (α := α) r f
  have hpre : ∀ s A, MeasurableSet[filtration α s] A →
      MeasurableSet[𝒢 (f s)] (rescaleMap r f ⁻¹' A) := fun s A hA ↦ by
    refine measurableSet_preimage_of_coord (fun q hq ↦ ?_) hA
    have hg : Measurable fun p : (α → ℝ) × (α → ℝ) ↦ ((√r)⁻¹ • p.1, r⁻¹ • p.2) := by fun_prop
    exact hg.comp ((h𝒢 (f q)).mono (𝒢.mono (hf hq)) le_rfl)
  refine ⟨inferInstance,
    (ae_map_iff hΦ.aemeasurable (measurableSet_setOf_mem_allocations α)).2 hae,
    fun k ↦ ?_, fun k j ↦ ?_⟩
  · refine martingale_map hΦ (stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop))
      (fun t ↦ ((h1 k).integrable (f t)).const_mul (√r)⁻¹) fun s t hst A hA ↦ ?_
    simp only [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Pi.smul_apply,
      smul_eq_mul, integral_const_mul]
    rw [← (h1 k).setIntegral_eq (hf hst) (hpre s A hA)]
  · have hb : ∀ t ω, (rescaleMap r f ω).1 t k * (rescaleMap r f ω).1 t j -
        (if k = j then (rescaleMap r f ω).2 t k else 0) =
          r⁻¹ * (ω.1 (f t) k * ω.1 (f t) j - if k = j then ω.2 (f t) k else 0) :=
      fun t ω ↦ bracket_smul hr k j (ω.1 (f t), ω.2 (f t))
    refine martingale_map hΦ (stronglyMeasurable_comp_coord (continuous_bracket k j))
      (fun t ↦ ?_) fun s t hst A hA ↦ ?_
    · simp only [hb]
      exact ((h2 k j).integrable (f t)).const_mul r⁻¹
    · simp only [hb, integral_const_mul]
      rw [← (h2 k j).setIntegral_eq (hf hst) (hpre s A hA)]

end Rescale

/-! ### The change of time `s ↦ t s` from `[0, 1]` to `[0, ∞)` -/

lemma coe_unitToHalfLine (t : ℝ≥0) (s : I) : ((unitToHalfLine t s : ℝ≥0) : ℝ) = t * s := rfl

lemma unitToHalfLine_zero (t : ℝ≥0) : unitToHalfLine t 0 = 0 :=
  NNReal.coe_injective (by simp [coe_unitToHalfLine])

lemma unitToHalfLine_one (t : ℝ≥0) : unitToHalfLine t 1 = t :=
  NNReal.coe_injective (by simp [coe_unitToHalfLine])

lemma monotone_unitToHalfLine (t : ℝ≥0) : Monotone (unitToHalfLine t) := fun u v huv ↦ by
  rw [← NNReal.coe_le_coe, coe_unitToHalfLine, coe_unitToHalfLine]
  exact mul_le_mul_of_nonneg_left huv t.coe_nonneg

lemma le_of_unitToHalfLine_le {t : ℝ≥0} (ht : 0 < t) {u v : I}
    (h : unitToHalfLine t u ≤ unitToHalfLine t v) : u ≤ v := by
  rw [← NNReal.coe_le_coe, coe_unitToHalfLine, coe_unitToHalfLine] at h
  exact Subtype.coe_le_coe.1 (le_of_mul_le_mul_left h (NNReal.coe_pos.2 ht))

/-- The time `s ≤ L` of a path on `[0, ∞)` is the time `s / L` of its rescaled restriction to
`[0, L]`. -/
lemma exists_unitToHalfLine_eq {L s : ℝ≥0} (hL : 0 < L) (hs : s ≤ L) :
    ∃ u : I, unitToHalfLine L u = s := by
  refine ⟨⟨s / L, by positivity, div_le_one_of_le₀ (NNReal.coe_le_coe.2 hs) L.coe_nonneg⟩,
    NNReal.coe_injective ?_⟩
  rw [coe_unitToHalfLine]
  exact mul_div_cancel₀ _ (NNReal.coe_pos.2 hL).ne'

section Policies

variable {α : Type*} [Fintype α]

/-- The rescaled path `(t^{-1/2} x(t ·), t⁻¹ a(t ·))` of a path on `[0, ∞)` with `x(0) = 0` and `a`
a clock is such a path on `[0, 1]`. -/
lemma rescaleMap_mem_allocations {t : ℝ≥0} (ht : 0 < t) {ω : OmegaHalfLine α}
    (hω : ω.1 0 = 0 ∧ ω.2 ∈ halfLineAllocations α) :
    (rescaleMap (t : ℝ) (unitToHalfLine t) ω).1 0 = 0 ∧
      (rescaleMap (t : ℝ) (unitToHalfLine t) ω).2 ∈ allocations α := by
  obtain ⟨hx, hmono, h0, hsum⟩ := hω
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  have hz := unitToHalfLine_zero t
  refine ⟨by simp [rescaleMap, hz, hx], fun k u v huv ↦ ?_, by simp [rescaleMap, hz, h0],
    fun u ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left (hmono k (monotone_unitToHalfLine t huv))
      (by positivity)
  · simp only [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, hsum, coe_unitToHalfLine, inv_mul_cancel_left₀ ht']

/-- The same for a path on `[0, 1]` and `t ∈ (0, 1]`. -/
lemma rescaleMap_unitDilation_mem_allocations {t : I} (ht : 0 < t) {ω : Omega α}
    (hω : ω.1 0 = 0 ∧ ω.2 ∈ allocations α) :
    (rescaleMap (t : ℝ) (unitDilation t) ω).1 0 = 0 ∧
      (rescaleMap (t : ℝ) (unitDilation t) ω).2 ∈ allocations α := by
  obtain ⟨hx, hmono, h0, hsum⟩ := hω
  have ht' : (t : ℝ) ≠ 0 := (unitInterval.coe_pos.2 ht).ne'
  have hz : unitDilation t 0 = 0 := by simp [unitDilation]
  refine ⟨by simp [rescaleMap, hz, hx], fun k u v huv ↦ ?_, by simp [rescaleMap, hz, h0],
    fun u ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left (hmono k (mul_le_mul_right huv t))
      (inv_nonneg.2 t.property.1)
  · simp only [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, hsum]
    simp [unitDilation, ht']

/-- [INC-P017, Lemma `lem:scaling`(i)] The risk at time `t` of `Q` on `[0, ∞)`:
`r_t(Q, h) = √t r_1(Q^{[t]}, √t h)`. -/
lemma riskAt_eq_mul_risk_rescaleHalfLine {t : ℝ≥0} (ht : 0 < t) (Q : Measure (OmegaHalfLine α))
    (h : α → ℝ) : riskAt Q h t = ENNReal.ofReal √t * risk α (rescaleHalfLine α t Q) (√t • h) := by
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 ht)
  rw [← riskAt_one, riskAt_rescaleHalfLine ht, ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
    mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul, smul_smul, inv_mul_cancel₀ hs.ne',
    one_smul]
  exact congrArg _ (unitToHalfLine_one t).symm

/-- [INC-P017, Lemma `lem:scaling`(i)] The risk at time `t ∈ (0, 1]` of `Q` on `[0, 1]`:
`r_t(Q, h) = √t r_1(Q^{[t]}, √t h)`. -/
lemma riskAt_eq_mul_risk_rescaleUnit {t : I} (ht : 0 < t) (Q : Measure (Omega α))
    (h : α → ℝ) :
    riskAt Q h t = ENNReal.ofReal √(t : ℝ) * risk α (rescaleUnit α t Q) (√(t : ℝ) • h) := by
  have ht' : 0 < (t : ℝ) := unitInterval.coe_pos.2 ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht'
  rw [← riskAt_one, rescaleUnit, riskAt_map_rescaleMap ht', ← mul_assoc,
    ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul]
  congr 1
  simp [unitDilation]

variable [DecidableEq α]

/-- [INC-P017, Lemma `lem:scaling`(i)] `Q^{[t]} ∈ 𝒲` for `Q ∈ 𝒲_∞` and `t > 0`. -/
lemma isLimitPolicy_rescaleHalfLine {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q)
    {t : ℝ≥0} (ht : 0 < t) : IsLimitPolicy α (rescaleHalfLine α t Q) := by
  have := hQ.isProbabilityMeasure
  exact isLimitPolicy_map_rescaleMap (fun s ↦ (Filtration.stronglyAdapted_natural
      (fun s ↦ (measurable_coord_halfLine α s).stronglyMeasurable) s).measurable)
    (NNReal.coe_pos.2 ht) (monotone_unitToHalfLine t)
    (hQ.ae_mem.mono fun _ ↦ rescaleMap_mem_allocations ht) hQ.martingale hQ.martingale_mul

/-- [INC-P017, Lemma `lem:scaling`(i)] `Q^{[t]} ∈ 𝒲` for `Q ∈ 𝒲` and `t ∈ (0, 1]`. -/
lemma isLimitPolicy_rescaleUnit {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    {t : I} (ht : 0 < t) : IsLimitPolicy α (rescaleUnit α t Q) := by
  have := hQ.isProbabilityMeasure
  exact isLimitPolicy_map_rescaleMap (fun s ↦ (Filtration.stronglyAdapted_natural
      (fun s ↦ (measurable_coord α s).stronglyMeasurable) s).measurable)
    (unitInterval.coe_pos.2 ht) (fun _ _ huv ↦ mul_le_mul_right huv t)
    (hQ.ae_mem.mono fun _ ↦ rescaleMap_unitDilation_mem_allocations ht) hQ.martingale
    hQ.martingale_mul

/-! ### A law on the half-line whose restrictions are limit policies -/

omit [DecidableEq α] in
/-- An event of `𝓕_s` on `[0, ∞)` is the preimage of an event of `𝓕_u` on `[0, 1]` by the change of
unit `L > 0`, if `s = L u`. -/
lemma exists_preimage_rescaleMap {L : ℝ≥0} (hL : 0 < L) {s : ℝ≥0} {u : I}
    (hu : unitToHalfLine L u = s) {A : Set (OmegaHalfLine α)}
    (hA : MeasurableSet[halfLineFiltration α s] A) :
    ∃ B, MeasurableSet[filtration α u] B ∧ rescaleMap (L : ℝ) (unitToHalfLine L) ⁻¹' B = A := by
  have hL' : 0 < (L : ℝ) := NNReal.coe_pos.2 hL
  have hs : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hL').ne'
  have hle : halfLineFiltration α s ≤
      (filtration α u).comap (rescaleMap (L : ℝ) (unitToHalfLine L)) := by
    change (⨆ q ≤ s, MeasurableSpace.comap (fun ω : OmegaHalfLine α ↦ (ω.1 q, ω.2 q))
      inferInstance) ≤ _
    refine iSup₂_le fun q hq ↦ ?_
    have hsL : s ≤ L := by
      rw [← hu, ← NNReal.coe_le_coe, coe_unitToHalfLine]
      exact mul_le_of_le_one_right L.coe_nonneg u.property.2
    obtain ⟨v, hv⟩ := exists_unitToHalfLine_eq hL (hq.trans hsL)
    have hvu : v ≤ u := le_of_unitToHalfLine_le hL (by rwa [hv, hu])
    have hg : Measurable fun p : (α → ℝ) × (α → ℝ) ↦ (√(L : ℝ) • p.1, (L : ℝ) • p.2) := by
      fun_prop
    have hcv : Measurable[filtration α u] fun ω : Omega α ↦ (ω.1 v, ω.2 v) :=
      ((Filtration.stronglyAdapted_natural
        (fun t ↦ (measurable_coord α t).stronglyMeasurable) v).measurable).mono
        ((filtration α).mono hvu) le_rfl
    have heq : (fun ω : OmegaHalfLine α ↦ (ω.1 q, ω.2 q)) =
        ((fun p : (α → ℝ) × (α → ℝ) ↦ (√(L : ℝ) • p.1, (L : ℝ) • p.2)) ∘
          fun ω : Omega α ↦ (ω.1 v, ω.2 v)) ∘ rescaleMap (L : ℝ) (unitToHalfLine L) := by
      funext ω
      simp [rescaleMap, hv, smul_smul, hs, hL'.ne']
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hg.comp hcv).comap_le
  exact hle A hA

omit [DecidableEq α] in
/-- A process `g(X(t), τ(t))` that is multiplied by `c ≠ 0` by the change of unit `L` satisfies the
set-integral identities of a martingale on `[0, L]`, under a law `Q` on `[0, ∞)`, if it is a
martingale under the rescaled restriction of `Q` to `[0, L]`. -/
lemma setIntegral_eq_of_martingale_rescaleHalfLine {Q : Measure (OmegaHalfLine α)}
    [IsFiniteMeasure Q] {L : ℝ≥0} (hL : 0 < L) {g : (α → ℝ) × (α → ℝ) → ℝ} (hg : Continuous g)
    {c : ℝ} (hc : c ≠ 0)
    (hgc : ∀ p, g ((√(L : ℝ))⁻¹ • p.1, (L : ℝ)⁻¹ • p.2) = c * g p)
    (hM : Martingale (fun t (ω : Omega α) ↦ g (ω.1 t, ω.2 t)) (filtration α)
      (rescaleHalfLine α L Q)) {s t : ℝ≥0} (hst : s ≤ t) (htL : t ≤ L) :
    Integrable (fun ω : OmegaHalfLine α ↦ g (ω.1 t, ω.2 t)) Q ∧
      ∀ A, MeasurableSet[halfLineFiltration α s] A →
        ∫ ω in A, g (ω.1 t, ω.2 t) ∂Q = ∫ ω in A, g (ω.1 s, ω.2 s) ∂Q := by
  have hΦ := measurable_rescaleMap (α := α) (L : ℝ) (unitToHalfLine L)
  have : IsFiniteMeasure (rescaleHalfLine α L Q) := by unfold rescaleHalfLine; infer_instance
  obtain ⟨v, hv⟩ := exists_unitToHalfLine_eq hL htL
  obtain ⟨u, hu⟩ := exists_unitToHalfLine_eq hL (hst.trans htL)
  have huv : u ≤ v := le_of_unitToHalfLine_le hL (by rwa [hv, hu])
  have hm : ∀ w : I, StronglyMeasurable fun ω : Omega α ↦ g (ω.1 w, ω.2 w) := fun w ↦
    (stronglyMeasurable_comp_coord hg w).mono ((filtration α).le w)
  have hcomp : ∀ w (ω : OmegaHalfLine α), g ((rescaleMap (L : ℝ) (unitToHalfLine L) ω).1 w,
      (rescaleMap (L : ℝ) (unitToHalfLine L) ω).2 w) =
        c * g (ω.1 (unitToHalfLine L w), ω.2 (unitToHalfLine L w)) := fun w ω ↦
    hgc (ω.1 (unitToHalfLine L w), ω.2 (unitToHalfLine L w))
  refine ⟨?_, fun A hA ↦ ?_⟩
  · have hi := (integrable_map_measure (hm v).aestronglyMeasurable hΦ.aemeasurable).1
      (hM.integrable v)
    have hi' := hi.const_mul c⁻¹
    simpa only [Function.comp_def, hcomp, inv_mul_cancel_left₀ hc, hv] using hi'
  · obtain ⟨B, hB, rfl⟩ := exists_preimage_rescaleMap hL hu hA
    have h := hM.setIntegral_eq huv hB
    have hB' := (filtration α).le u B hB
    rw [rescaleHalfLine, setIntegral_map hB' (hm u).aestronglyMeasurable hΦ.aemeasurable,
      setIntegral_map hB' (hm v).aestronglyMeasurable hΦ.aemeasurable] at h
    simp only [hcomp, integral_const_mul, hu, hv] at h
    exact (mul_left_cancel₀ hc h).symm

/-- A law on `[0, ∞)` whose restrictions to `[0, n]`, `n ≥ 1`, brought to `[0, 1]`, are limit
policies is a policy of `𝒲_∞` [INC-P017, proof of Lemma `lem:scaling`(iv)]. -/
lemma isHalfLinePolicy_of_rescaleHalfLine {Q : Measure (OmegaHalfLine α)}
    [IsProbabilityMeasure Q] (h : ∀ n : ℕ, IsLimitPolicy α (rescaleHalfLine α (n + 1 : ℝ≥0) Q)) :
    IsHalfLinePolicy α Q := by
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < n + 1 := fun n ↦ by positivity
  have hadapt : ∀ g : (α → ℝ) × (α → ℝ) → ℝ, Continuous g →
      StronglyAdapted (halfLineFiltration α) fun t (ω : OmegaHalfLine α) ↦ g (ω.1 t, ω.2 t) :=
    fun g hg t ↦ hg.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord_halfLine α t).stronglyMeasurable) t)
  -- a process that is a martingale under all the restrictions is a martingale
  have key : ∀ g : (α → ℝ) × (α → ℝ) → ℝ, Continuous g →
      (∀ L : ℝ≥0, 0 < L → ∃ c : ℝ, c ≠ 0 ∧
        ∀ p, g ((√(L : ℝ))⁻¹ • p.1, (L : ℝ)⁻¹ • p.2) = c * g p) →
      (∀ n : ℕ, Martingale (fun t (ω : Omega α) ↦ g (ω.1 t, ω.2 t)) (filtration α)
        (rescaleHalfLine α (n + 1 : ℝ≥0) Q)) →
      Martingale (fun t (ω : OmegaHalfLine α) ↦ g (ω.1 t, ω.2 t)) (halfLineFiltration α) Q := by
    intro g hg hc hM
    have hbase : ∀ s t : ℝ≥0, s ≤ t →
        Integrable (fun ω : OmegaHalfLine α ↦ g (ω.1 t, ω.2 t)) Q ∧
          ∀ A, MeasurableSet[halfLineFiltration α s] A →
            ∫ ω in A, g (ω.1 t, ω.2 t) ∂Q = ∫ ω in A, g (ω.1 s, ω.2 s) ∂Q := fun s t hst ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      obtain ⟨c, hc0, hgc⟩ := hc _ (hpos n)
      exact setIntegral_eq_of_martingale_rescaleHalfLine (hpos n) hg hc0 hgc (hM n) hst
        (hn.trans (le_add_of_nonneg_right zero_le_one))
    have hmap := martingale_map_of_setIntegral_eq (P := Q) measurable_id (hadapt g hg)
      (fun t ↦ (hbase t t le_rfl).1) fun s t hst A hA ↦ (hbase s t hst).2 A hA
    rwa [Measure.map_id] at hmap
  refine ⟨inferInstance, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · have hall : ∀ᵐ ω ∂Q, ∀ n : ℕ,
        (rescaleMap ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1)) ω).1 0 = 0 ∧
          (rescaleMap ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1)) ω).2 ∈ allocations α :=
      ae_all_iff.2 fun n ↦ ae_of_ae_map (measurable_rescaleMap _ _).aemeasurable (h n).ae_mem
    filter_upwards [hall] with ω hω
    have hn0 : ∀ n : ℕ, (((n + 1 : ℝ≥0) : ℝ)) ≠ 0 := fun n ↦ (NNReal.coe_pos.2 (hpos n)).ne'
    have hz := unitToHalfLine_zero ((0 : ℕ) + 1)
    -- the clock at `s ≤ n + 1` is read on the restriction to `[0, n + 1]`
    have hread : ∀ (n : ℕ) (u : I) k, ω.2 (unitToHalfLine (n + 1) u) k =
        ((n + 1 : ℝ≥0) : ℝ) *
          (rescaleMap ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1)) ω).2 u k := fun n u k ↦ by
      simp only [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Pi.smul_apply,
        smul_eq_mul, mul_inv_cancel_left₀ (hn0 n)]
    refine ⟨?_, fun k s t hst ↦ ?_, ?_, fun t ↦ ?_⟩
    · have := (hω 0).1
      rwa [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, hz,
        smul_eq_zero_iff_right (inv_ne_zero (Real.sqrt_pos.2 (NNReal.coe_pos.2 (hpos 0))).ne')]
        at this
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      have htn : t ≤ n + 1 := hn.trans (le_add_of_nonneg_right zero_le_one)
      obtain ⟨v, hv⟩ := exists_unitToHalfLine_eq (hpos n) htn
      obtain ⟨u, hu⟩ := exists_unitToHalfLine_eq (hpos n) (hst.trans htn)
      have huv : u ≤ v := le_of_unitToHalfLine_le (hpos n) (by rwa [hv, hu])
      change ω.2 s k ≤ ω.2 t k
      rw [← hv, ← hu, hread, hread]
      exact mul_le_mul_of_nonneg_left ((hω n).2.1 k huv) (NNReal.coe_nonneg _)
    · ext k
      rw [← hz, hread, (hω 0).2.2.1]
      simp
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      obtain ⟨v, hv⟩ := exists_unitToHalfLine_eq (hpos n)
        (hn.trans (le_add_of_nonneg_right zero_le_one))
      rw [← hv]
      simp only [hread, ← Finset.mul_sum, (hω n).2.2.2 v]
      rfl
  · exact key (fun p ↦ p.1 k) (by fun_prop)
      (fun L hL ↦ ⟨(√(L : ℝ))⁻¹, inv_ne_zero (Real.sqrt_pos.2 (NNReal.coe_pos.2 hL)).ne',
        fun p ↦ rfl⟩) fun n ↦ (h n).martingale k
  · exact key _ (continuous_bracket k j)
      (fun L hL ↦ ⟨(L : ℝ)⁻¹, inv_ne_zero (NNReal.coe_pos.2 hL).ne',
        fun p ↦ bracket_smul (NNReal.coe_pos.2 hL) k j p⟩) fun n ↦ (h n).martingale_mul k j

end Policies

/-- [INC-P017, Lemma `lem:scaling`(i)] If `Q ∈ 𝒲_∞` and `t > 0`, or `Q ∈ 𝒲` and `t ∈ (0, 1]`, then
`Q^{[t]} ∈ 𝒲`, and `r_t(Q, h) = √t r_1(Q^{[t]}, √t h)` for every `h ∈ ℝ^K`. The hypothesis
`[Nontrivial α]` of the frozen statement (`K ≥ 2`) is not used (`nolint unusedArguments`: the
signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem scaling_rescale
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α))
      (t : NNReal), Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q → 0 < t →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) ∧
        ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.riskAt Q h t =
          ENNReal.ofReal (Real.sqrt t) * Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q)
            (Real.sqrt t • h)) ∧
    ∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
      (t : unitInterval), Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q → 0 < t →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q) ∧
        ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.riskAt Q h t =
          ENNReal.ofReal (Real.sqrt (t : ℝ)) * Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q)
            (Real.sqrt (t : ℝ) • h) :=
  ⟨fun Q _ hQ ht ↦ ⟨isLimitPolicy_rescaleHalfLine hQ ht, riskAt_eq_mul_risk_rescaleHalfLine ht Q⟩,
    fun Q _ hQ ht ↦ ⟨isLimitPolicy_rescaleUnit hQ ht, riskAt_eq_mul_risk_rescaleUnit ht Q⟩⟩

end Incognita.P017
