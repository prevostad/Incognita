/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Martingale.Basic
public import Incognita.ForMathlib.Probability.Martingale.Prod
public import Incognita.P017.ScalingCompact

/-! # P017, `lem:scaling`(ii): every limit policy extends to the half-line

The proof of the frozen statement `Incognita.Statements.P017.scaling_extend` [INC-P017, Lemma
`lem:scaling`(ii)], as in the paper: undo the scaling on `[0, L]`, and after time `L` continue with
an independent policy. The paper continues by pulling one arm; here any policy of `𝒲_∞` does.

The two policies `Q` on `[0, 1]` and `R` on `[0, ∞)` run on their own clocks `a(t)` and `b(t)`, with
`L a(t) + b(t) = t`: the new path is the sum of the two rescaled paths. For the extension,
`a(t) = min(t / L, 1)` and `b(t) = (t - L)⁺`. The martingale conditions follow from the product of
martingales on the two factors of a product space (`MeasureTheory.Martingale.mul_prod`).

## Main statements

* `isHalfLinePolicy_map_add`: the sum of two independent policies run on two clocks is in `𝒲_∞`.
* `Incognita.P017.scaling_extend` [INC-P017, Lemma `lem:scaling`(ii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Sum

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- The sum of the two rescaled paths is measurable. -/
lemma measurable_rescaleMap_add [Finite α] (r : ℝ) (a : C(ℝ≥0, I)) (b : C(ℝ≥0, ℝ≥0)) :
    Measurable fun ω : Omega α × OmegaHalfLine α ↦
      rescaleMap (α := α) r a ω.1 + rescaleMap (α := α) 1 b ω.2 := by
  have := Fintype.ofFinite α
  exact Continuous.measurable (((continuous_rescaleMap r a).comp continuous_fst).add
    ((continuous_rescaleMap 1 b).comp continuous_snd))

omit [Fintype α] in
/-- The coordinates of the sum of the two rescaled paths. -/
lemma rescaleMap_add_apply {L : ℝ≥0} (a : C(ℝ≥0, I)) (b : C(ℝ≥0, ℝ≥0))
    (ω : Omega α × OmegaHalfLine α) (t : ℝ≥0) (k : α) :
    (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2).1 t k =
        √(L : ℝ) * ω.1.1 (a t) k + ω.2.1 (b t) k ∧
      (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2).2 t k =
        L * ω.1.2 (a t) k + ω.2.2 (b t) k := by
  simp [rescaleMap]

/-- The sum of the two rescaled paths starts at `0`, and its second component is a clock, if the
clocks `a` and `b` satisfy `L a(t) + b(t) = t`. -/
lemma rescaleMap_add_mem {L : ℝ≥0} {a : C(ℝ≥0, I)} {b : C(ℝ≥0, ℝ≥0)} (ha : Monotone a)
    (hb : Monotone b) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hab : ∀ t, (L : ℝ) * a t + b t = t) {ω : Omega α × OmegaHalfLine α}
    (h₁ : ω.1.1 0 = 0 ∧ ω.1.2 ∈ allocations α) (h₂ : ω.2.1 0 = 0 ∧ ω.2.2 ∈ halfLineAllocations α) :
    (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2).1 0 = 0 ∧
      (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2).2 ∈
        halfLineAllocations α := by
  obtain ⟨hx, hmono, h0, hsum⟩ := h₁
  obtain ⟨hx', hmono', h0', hsum'⟩ := h₂
  refine ⟨?_, fun k s t hst ↦ ?_, ?_, fun t ↦ ?_⟩
  · ext k
    rw [(rescaleMap_add_apply a b ω 0 k).1, ha0, hb0, hx, hx']
    simp
  · simp only [(rescaleMap_add_apply a b ω _ k).2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono k (ha hst)) L.coe_nonneg)
      (hmono' k (hb hst))
  · ext k
    rw [(rescaleMap_add_apply a b ω 0 k).2, ha0, hb0, h0, h0']
    simp
  · simp only [(rescaleMap_add_apply a b ω t _).2, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum, hsum', hab]

variable [DecidableEq α]

/-- **Two independent policies run on two clocks.** Let `Q ∈ 𝒲`, `R ∈ 𝒲_∞` and `L ≥ 0`, and let `a`
and `b` be nondecreasing with `L a(t) + b(t) = t`. If `(x, u)` and `(y, v)` are independent with
laws `Q` and `R`, the law of `(√L x(a(t)) + y(b(t)), L u(a(t)) + v(b(t)))_{t ≥ 0}` is in `𝒲_∞`. -/
lemma isHalfLinePolicy_map_add {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    {R : Measure (OmegaHalfLine α)} (hR : IsHalfLinePolicy α R) {L : ℝ≥0} {a : C(ℝ≥0, I)}
    {b : C(ℝ≥0, ℝ≥0)} (ha : Monotone a) (hb : Monotone b) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hab : ∀ t, (L : ℝ) * a t + b t = t) :
    IsHalfLinePolicy α ((Q.prod R).map fun ω ↦
      rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) := by
  have := hQ.isProbabilityMeasure
  have := hR.isProbabilityMeasure
  have hΦ := measurable_rescaleMap_add (α := α) (L : ℝ)⁻¹ a b
  -- the two filtrations, on their clocks, and the joined one
  let F₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Omega α)) :=
    ⟨fun t ↦ filtration α (a t), fun _ _ h ↦ (filtration α).mono (ha h),
      fun t ↦ (filtration α).le (a t)⟩
  let F₂ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (OmegaHalfLine α)) :=
    ⟨fun t ↦ halfLineFiltration α (b t), fun _ _ h ↦ (halfLineFiltration α).mono (hb h),
      fun t ↦ (halfLineFiltration α).le (b t)⟩
  let H : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Omega α × OmegaHalfLine α)) :=
    ⟨fun t ↦ (F₁ t).comap Prod.fst ⊔ (F₂ t).comap Prod.snd,
      fun _ _ h ↦ sup_le_sup (MeasurableSpace.comap_mono (F₁.mono h))
        (MeasurableSpace.comap_mono (F₂.mono h)),
      fun t ↦ sup_le_sup (MeasurableSpace.comap_mono (F₁.le t))
        (MeasurableSpace.comap_mono (F₂.le t))⟩
  have hprod : ∀ {M : I → Omega α → ℝ} {N : ℝ≥0 → OmegaHalfLine α → ℝ},
      Martingale M (filtration α) Q → Martingale N (halfLineFiltration α) R →
      Martingale (fun t (ω : Omega α × OmegaHalfLine α) ↦ M (a t) ω.1 * N (b t) ω.2) H
        (Q.prod R) := fun {M N} hM hN ↦
    Martingale.mul_prod (M₁ := fun t ↦ M (a t)) (M₂ := fun t ↦ N (b t)) (F₁ := F₁) (F₂ := F₂)
      (Martingale.comp_monotone hM ha F₁ fun _ ↦ rfl)
      (Martingale.comp_monotone hN hb F₂ fun _ ↦ rfl) H fun _ ↦ rfl
  have hone₁ : Martingale (fun _ _ ↦ (1 : ℝ)) (filtration α) Q := martingale_const _ _ _
  have hone₂ : Martingale (fun _ _ ↦ (1 : ℝ)) (halfLineFiltration α) R := martingale_const _ _ _
  -- the coordinates of the sum up to time `s` are measurable for the joined filtration
  have hpre : ∀ s A, MeasurableSet[halfLineFiltration α s] A → MeasurableSet[H s]
      ((fun ω : Omega α × OmegaHalfLine α ↦
        rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) ⁻¹' A) := by
    intro s A hA
    have hle : (halfLineFiltration α s).comap (fun ω : Omega α × OmegaHalfLine α ↦
        rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) ≤ H s := by
      change (⨆ r ≤ s, MeasurableSpace.comap (fun ω : OmegaHalfLine α ↦ (ω.1 r, ω.2 r))
        inferInstance).comap _ ≤ H s
      simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun r hr ↦ Measurable.comap_le ?_
      have h₁ : Measurable[H s] fun ω : Omega α × OmegaHalfLine α ↦
          (ω.1.1 (a r), ω.1.2 (a r)) :=
        (((Filtration.stronglyAdapted_natural
          (fun t ↦ (measurable_coord α t).stronglyMeasurable) (a r)).measurable.mono
            ((filtration α).mono (ha hr)) le_rfl).comp
              (comap_measurable (m := F₁ s) Prod.fst)).mono le_sup_left le_rfl
      have h₂ : Measurable[H s] fun ω : Omega α × OmegaHalfLine α ↦
          (ω.2.1 (b r), ω.2.2 (b r)) :=
        (((Filtration.stronglyAdapted_natural
          (fun t ↦ (measurable_coord_halfLine α t).stronglyMeasurable) (b r)).measurable.mono
            ((halfLineFiltration α).mono (hb hr)) le_rfl).comp
              (comap_measurable (m := F₂ s) Prod.snd)).mono le_sup_right le_rfl
      have hg : Measurable fun p : ((α → ℝ) × (α → ℝ)) × ((α → ℝ) × (α → ℝ)) ↦
          ((√(L : ℝ)⁻¹)⁻¹ • p.1.1 + (√1)⁻¹ • p.2.1,
            ((L : ℝ)⁻¹)⁻¹ • p.1.2 + (1 : ℝ)⁻¹ • p.2.2) := by fun_prop
      exact hg.comp (h₁.prodMk h₂)
    exact hle _ ⟨A, hA, rfl⟩
  -- so a process of the sum is a martingale when it is one for the joined filtration
  have key : ∀ g : (α → ℝ) × (α → ℝ) → ℝ, Continuous g →
      ∀ N : ℝ≥0 → Omega α × OmegaHalfLine α → ℝ, Martingale N H (Q.prod R) →
      (∀ t ω, g ((rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2).1 t,
        (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2).2 t) = N t ω) →
      Martingale (fun t (ω : OmegaHalfLine α) ↦ g (ω.1 t, ω.2 t)) (halfLineFiltration α)
        ((Q.prod R).map fun ω ↦
          rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) := by
    intro g hg N hN hgN
    refine martingale_map_of_setIntegral_eq hΦ
      (fun t ↦ hg.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural
        (fun t ↦ (measurable_coord_halfLine α t).stronglyMeasurable) t))
      (fun t ↦ ?_) fun s t hst A hA ↦ ?_
    · simp only [hgN]
      exact hN.integrable t
    · simp only [hgN]
      exact (hN.setIntegral_eq hst (hpre s A hA)).symm
  refine ⟨inferInstance, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · refine (ae_map_iff hΦ.aemeasurable measurableSet_setOf_mem_halfLineAllocations).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem,
      Measure.quasiMeasurePreserving_snd.ae hR.ae_mem] with ω h₁ h₂
    exact rescaleMap_add_mem ha hb ha0 hb0 hab h₁ h₂
  · refine key (fun p ↦ p.1 k) (by fun_prop) _
      (((hprod (hQ.martingale k) hone₂).smul √(L : ℝ)).add (hprod hone₁ (hR.martingale k)))
      fun t ω ↦ ?_
    simp only [(rescaleMap_add_apply a b ω t _).1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine key _ (continuous_bracket k j) _
      ((((hprod (hQ.martingale_mul k j) hone₂).smul (L : ℝ)).add
        (hprod hone₁ (hR.martingale_mul k j))).add
        (((hprod (hQ.martingale k) (hR.martingale j)).add
          (hprod (hQ.martingale j) (hR.martingale k))).smul √(L : ℝ))) fun t ω ↦ ?_
    have hsq : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt L.coe_nonneg
    simp only [(rescaleMap_add_apply a b ω t _).1, (rescaleMap_add_apply a b ω t _).2,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> linear_combination (ω.1.1 (a t) k * ω.1.1 (a t) j) * hsq

end Sum

/-- The two clocks of a restart at time `L > 0`: `a(t) = min(t / L, 1)` and `b(t) = (t - L)⁺`. -/
lemma exists_clocks {L : ℝ≥0} (hL : 0 < L) : ∃ (a : C(ℝ≥0, I)) (b : C(ℝ≥0, ℝ≥0)),
    Monotone a ∧ Monotone b ∧ a 0 = 0 ∧ b 0 = 0 ∧ (∀ t, b t = t - L) ∧
      ∀ t, (L : ℝ) * a t + b t = t := by
  have hL' : 0 < (L : ℝ) := NNReal.coe_pos.2 hL
  let a : C(ℝ≥0, I) := ⟨fun t ↦ Set.projIcc 0 1 zero_le_one ((t : ℝ) / L), by fun_prop⟩
  let b : C(ℝ≥0, ℝ≥0) := ⟨fun t ↦ t - L, by fun_prop⟩
  have ha : ∀ t, ((a t : I) : ℝ) = max 0 (min 1 ((t : ℝ) / L)) := fun t ↦ rfl
  refine ⟨a, b, fun s t h ↦ Set.monotone_projIcc zero_le_one (by gcongr),
    fun s t h ↦ tsub_le_tsub_right h L, Subtype.ext (by simp [ha]), zero_tsub L, fun _ ↦ rfl,
    fun t ↦ ?_⟩
  have hb : ((b t : ℝ≥0) : ℝ) = max ((t : ℝ) - L) 0 := NNReal.coe_sub_def
  rw [ha, hb]
  rcases le_total t L with h | h
  · have h' : (t : ℝ) ≤ L := NNReal.coe_le_coe.2 h
    rw [min_eq_right ((div_le_one hL').2 h'), max_eq_right (by positivity),
      max_eq_right (sub_nonpos.2 h'), add_zero, mul_div_cancel₀ _ hL'.ne']
  · have h' : (L : ℝ) ≤ t := NNReal.coe_le_coe.2 h
    rw [min_eq_left ((one_le_div hL').2 h'), max_eq_right zero_le_one,
      max_eq_left (sub_nonneg.2 h')]
    ring

/-- [INC-P017, Lemma `lem:scaling`(ii)] For every `Q ∈ 𝒲` and `L > 0` there is `Q' ∈ 𝒲_∞` with
`Q'^{[L]} = Q`: `Q` with its scaling undone on `[0, L]`, then an independent policy. -/
theorem scaling_extend
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) {L : NNReal} (hL : 0 < L) :
    ∃ Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q' ∧
      Incognita.StochasticBandits.LimitGame.rescaleHalfLine α L Q' = Q := by
  obtain ⟨R, hR⟩ := exists_isHalfLinePolicy (α := α)
  have := hQ.isProbabilityMeasure
  have := hR.isProbabilityMeasure
  have hL' : 0 < (L : ℝ) := NNReal.coe_pos.2 hL
  obtain ⟨a, b, hma, hmb, ha0, hb0, hb, hab⟩ := exists_clocks hL
  -- on `[0, L]` only the first clock runs
  have hbu : ∀ u : I, b (unitToHalfLine L u) = 0 := fun u ↦ by
    rw [hb]
    refine tsub_eq_zero_of_le ?_
    rw [← NNReal.coe_le_coe, coe_unitToHalfLine]
    exact mul_le_of_le_one_right L.coe_nonneg u.property.2
  have hau : ∀ u : I, a (unitToHalfLine L u) = u := fun u ↦ by
    have h := hab (unitToHalfLine L u)
    rw [hbu, coe_unitToHalfLine, NNReal.coe_zero, add_zero] at h
    exact Subtype.ext (mul_left_cancel₀ hL'.ne' h)
  refine ⟨_, isHalfLinePolicy_map_add hQ hR hma hmb ha0 hb0 hab, ?_⟩
  rw [rescaleHalfLine, Measure.map_map (measurable_rescaleMap _ _)
    (measurable_rescaleMap_add _ a b)]
  have hae : (rescaleMap (α := α) (L : ℝ) (unitToHalfLine L) ∘
      fun ω : Omega α × OmegaHalfLine α ↦
        rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) =ᵐ[Q.prod R]
      Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hR.ae_mem] with ω hω
    have hs : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hL').ne'
    refine Prod.ext ?_ ?_ <;> ext u k
    · have h := (rescaleMap_add_apply (L := L) a b ω (unitToHalfLine L u) k).1
      rw [hau, hbu, hω.1, Pi.zero_apply, add_zero] at h
      exact (congrArg ((√(L : ℝ))⁻¹ * ·) h).trans (inv_mul_cancel_left₀ hs _)
    · have h := (rescaleMap_add_apply (L := L) a b ω (unitToHalfLine L u) k).2
      rw [hau, hbu, hω.2.2.1, Pi.zero_apply, add_zero] at h
      exact (congrArg ((L : ℝ)⁻¹ * ·) h).trans (inv_mul_cancel_left₀ hL'.ne' _)
  rw [Measure.map_congr hae]
  exact Measure.map_fst_prod.trans (by simp)

end Incognita.P017
