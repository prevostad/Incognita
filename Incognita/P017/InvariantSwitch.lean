/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ActTranslate
public import Incognita.P017.Flat
public import Incognita.P017.SwitchKernel

/-! # An invariant policy that switches to another policy

The competitors of the proofs of [INC-P017, Lemmas `lem:follow` and `lem:blowup`]. Let
`Q ∈ 𝒲^inv`, `u ∈ (0, 1]` and `F ∈ 𝒥_u`, and let `R ∈ 𝒲`. The policy that follows `Q`, except on
`F`, where it applies `R` from the time `u` to the rewards minus `X̄(u)`, is in `𝒲^inv`
(`exists_invariant_switch`): given the past, the rewards and the clocks after `u` have the law
`𝒯_{X̄(u)} R`, and `𝒯_c 𝒯_b = 𝒯_{b+c}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q R : Measure (Omega α)}

/-- **An invariant policy that switches** [INC-P017, proof of Lemma `lem:blowup`, Step 2]: for
`Q ∈ 𝒲^inv`, `F ∈ 𝒥_u` and `R ∈ 𝒲`, there is `Q' ∈ 𝒲^inv` with the law `Q` outside `F` and on
`𝓕_u`, and such that on `F`, given the path `ω` before `u`, the increments of the path after `u`
have the law `N(ω) = 𝒯_{X̄(u)} R`. -/
lemma exists_invariant_switch (hQ : IsInvariantPolicy α Q) (hR : IsLimitPolicy α R) {u : I}
    (hu : 0 < u) {F : Set (Omega α)} (hF : MeasurableSet[invariantFiltration α u] F)
    {a b : C(I, I)} (ha : ∀ s, a s = min s u) (hb : ∀ s, (b s : ℝ) = max ((s : ℝ) - u) 0) :
    ∃ (N : Kernel (Omega α) (Omega α)) (Q' : Measure (Omega α)), IsMarkovKernel N ∧
      (∀ ω, N ω = translate α (empiricalMean u ω) R) ∧ IsInvariantPolicy α Q' ∧
      Q'.trim ((filtration α).le u) = Q.trim ((filtration α).le u) ∧
      Q'.restrict Fᶜ = Q.restrict Fᶜ ∧
      Q'.restrict F = ((Q.restrict F) ⊗ₘ N).map fun p ↦
        (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b) := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  have := hR.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  let N : Kernel (Omega α) (Omega α) := ⟨fun ω ↦ translate α (empiricalMean u ω) R,
    (Measure.measurable_of_measurable_coe _ fun A hA ↦
      Incognita.P001.measurable_translate_apply R hA).comp (measurable_empiricalMean u)⟩
  have hNa : ∀ ω, N ω = translate α (empiricalMean u ω) R := fun _ ↦ rfl
  have hNl : ∀ ω, IsLimitPolicy α (N ω) := fun ω ↦ Incognita.P001.isLimitPolicy_translate hR _
  have : IsMarkovKernel N := ⟨fun ω ↦ (hNl ω).isProbabilityMeasure⟩
  let Ψ : Omega α × Omega α → Omega α := fun p ↦
    (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b)
  have hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b) := fun _ ↦ rfl
  have hΨm : Measurable Ψ := Continuous.measurable (by fun_prop)
  have hb0 : ∀ s ≤ u, b s = 0 := fun s hs ↦ Subtype.ext (by
    rw [hb]; exact max_eq_right (sub_nonpos.2 (Subtype.coe_le_coe.2 hs)))
  have hbm : Monotone b := fun s v h ↦ Subtype.coe_le_coe.1 (by
    rw [hb, hb]; exact max_le_max (sub_le_sub_right (Subtype.coe_le_coe.2 h) _) le_rfl)
  have hN0 : ∀ ω, ∀ᵐ r ∂N ω, r.1 0 = 0 ∧ r.2 0 = 0 := fun ω ↦
    (hNl ω).ae_mem.mono fun r hr ↦ ⟨hr.1, hr.2.2.1⟩
  obtain ⟨hlaw, hlaw', htrim⟩ := switch_kernel_law (Q := Q) hΨ ha hb0 hN0 hF.1
  refine ⟨N, Q.restrict Fᶜ + ((Q.restrict F) ⊗ₘ N).map Ψ, this, hNa, ⟨?_, fun c ↦ ?_⟩, htrim, hlaw',
    hlaw⟩
  · exact isLimitPolicy_switch_kernel hQ.isLimitPolicy (𝒢 := filtration α)
      measurable_coord_filtration hΨ ha hb0 hbm (fun _ ↦ unitInterval.nonneg') (e := Subtype.val) hb
      (measurableSet_setOf_mem_allocations α) (fun r hr ↦ ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩)
      (fun ω ↦ (hNl ω).ae_mem) (fun ω ↦ (hNl ω).martingale) (fun ω ↦ (hNl ω).martingale_mul) hF.1
  -- the invariance
  have hS := measurable_shiftMap α c
  have hau : a u = u := by rw [ha, min_self]
  have ha1 : a 1 = u := by rw [ha]; exact min_eq_right unitInterval.le_one'
  have hinv : ∀ᵐ ω ∂Q, ω.2 ∈ allocations α ∧ (shiftMap α c ω ∈ F ↔ ω ∈ F) :=
    hQ.isLimitPolicy.ae_mem.mono fun ω hω ↦ ⟨hω.2, hF.2 c ω hω.1 hω.2⟩
  ext B hB
  let H : Omega α → ℝ≥0∞ := fun ω ↦ N ω ((fun r ↦ Ψ (ω, r)) ⁻¹' B)
  have hH : Measurable H := Kernel.measurable_kernel_prodMk_left (hΨm hB)
  have hHu : Measurable[filtration α u] H := by
    have h : H = H ∘ fun ω : Omega α ↦ (ω.1.comp a, ω.2.comp a) := funext fun ω ↦ by
      have h1 : ∀ s, a (a s) = a s := fun s ↦ by simp [ha]
      have h2 : ∀ r, Ψ ((ω.1.comp a, ω.2.comp a), r) = Ψ (ω, r) := fun r ↦ by
        refine Prod.ext ?_ ?_ <;> ext s k <;> simp [Ψ, h1]
      simp only [H, Function.comp_apply, h2, hNa, empiricalMean, ContinuousMap.comp_apply, hau]
    rw [h]
    exact hH.comp (Incognita.P001.measurable_stop ha)
  have hQ'B : (Q.restrict Fᶜ + ((Q.restrict F) ⊗ₘ N).map Ψ) B = Q (Fᶜ ∩ B) + ∫⁻ ω in F, H ω ∂Q := by
    rw [add_apply, Measure.restrict_apply hB, Measure.map_apply hΨm hB,
      Measure.compProd_apply (hΨm hB), Set.inter_comm]
    rfl
  -- the paths that switch, given the past
  have hkey : ∀ ω : Omega α, ω.2 ∈ allocations α → ∫⁻ r, (shiftMap α c ⁻¹' B).indicator
      (fun ω ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω)) (Ψ (ω, r)) ∂N ω =
        ENNReal.ofReal (likelihoodAt (fun _ ↦ -c) u ω) * H (shiftMap α c ω) := fun ω hω ↦ by
    have h1 : N (shiftMap α c ω) = translate α c (N ω) := by
      have h2 : empiricalMean u (shiftMap α c ω) = c + empiricalMean u ω := by
        have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
        simp only [empiricalMean, shiftMap, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          hω.2.2 u]
        field_simp
        ring
      rw [hNa, hNa, h2, Incognita.P001.translate_translate]
    have h3 : ∀ r, Ψ (shiftMap α c ω, shiftMap α c r) = shiftMap α c (Ψ (ω, r)) := fun r ↦ by
      refine Prod.ext ?_ rfl
      ext s k
      simp only [Ψ, shiftMap, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    let G : Omega α → ℝ≥0∞ := fun r ↦ (shiftMap α c ⁻¹' B).indicator 1 (Ψ (ω, r))
    have hΨω : Measurable fun r ↦ Ψ (ω, r) := hΨm.comp measurable_prodMk_left
    have hG : Measurable[filtration α (b 1)] G := by
      let a' : C(I, I) := ⟨fun s ↦ min s (b 1), by fun_prop⟩
      have h : G = G ∘ fun r : Omega α ↦ (r.1.comp a', r.2.comp a') := funext fun r ↦ by
        have h2 : ∀ s, a' (b s) = b s := fun s ↦ min_eq_left (hbm unitInterval.le_one')
        have h3 : Ψ (ω, (r.1.comp a', r.2.comp a')) = Ψ (ω, r) := by
          refine Prod.ext ?_ ?_ <;> ext s k <;> simp [Ψ, h2]
        simp only [G, Function.comp_apply, h3]
      rw [h]
      exact ((measurable_one.indicator (hS hB)).comp hΨω).comp
        (Incognita.P001.measurable_stop fun _ ↦ rfl)
    have h4 : ∀ r, likelihood α (fun _ ↦ -c) (Ψ (ω, r)) =
        likelihoodAt (fun _ ↦ -c) u ω * likelihoodAt (fun _ ↦ -c) (b 1) r := fun r ↦ by
      simp only [Ψ, likelihood, likelihoodAt, ← Real.exp_add, ContinuousMap.add_apply,
        ContinuousMap.comp_apply, ha1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      ring
    have h5 : H (shiftMap α c ω) =
        ∫⁻ r, ENNReal.ofReal (likelihood α (fun _ ↦ -c) r) * G r ∂N ω := by
      simp only [H, h1]
      rw [Incognita.P001.translate_apply c _ (show MeasurableSet
        ((fun r ↦ Ψ (shiftMap α c ω, r)) ⁻¹' B) from hΨm.comp measurable_prodMk_left hB)]
      refine lintegral_congr fun r ↦ ?_
      by_cases h : Ψ (shiftMap α c ω, shiftMap α c r) ∈ B
      · have h' : shiftMap α c (Ψ (ω, r)) ∈ B := h3 r ▸ h
        simp [G, Set.indicator, h, h']
      · have h' : shiftMap α c (Ψ (ω, r)) ∉ B := h3 r ▸ h
        simp [G, Set.indicator, h, h']
    rw [h5, lintegral_likelihood_mul (hNl ω) _ _ hG,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun r ↦ ?_
    by_cases h : shiftMap α c (Ψ (ω, r)) ∈ B
    · simp [G, Set.indicator, h, h4, ENNReal.ofReal_mul (Real.exp_nonneg _), likelihoodAt]
    · simp [G, Set.indicator, h]
  have hind := (Incognita.P001.measurable_ofReal_likelihood fun _ : α ↦ -c).indicator (hS hB)
  have hFB : MeasurableSet (Fᶜ ∩ B) := hFm.compl.inter hB
  have hsplit := Measure.lintegral_compProd (μ := Q.restrict F) (κ := N) (hind.comp hΨm)
  simp only [Function.comp_apply] at hsplit
  rw [Incognita.P001.translate_apply c _ hB, lintegral_add_measure, lintegral_map hind hΨm,
    hsplit, hQ'B]
  congr 1
  · -- outside `F`
    conv_rhs => rw [← hQ.translate_eq c, Incognita.P001.translate_apply c _ hFB]
    rw [← lintegral_indicator hFm.compl]
    refine lintegral_congr_ae (hinv.mono fun ω hω ↦ ?_)
    by_cases h : ω ∈ F <;> by_cases h' : shiftMap α c ω ∈ B <;> simp [Set.indicator, h, h', hω.2]
  · -- on `F`
    have h := (((scaling_translate hu).2 Q c hQ.isLimitPolicy).2 (hQ.translate_eq c) (fun _ ↦ -c)
      (F.indicator H) (hHu.indicator hF.1)).symm
    have h0 : ((fun _ ↦ -c) + fun _ ↦ c : α → ℝ) = 0 := by ext; simp
    simp only [h0, likelihoodAt, Pi.zero_apply, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, sub_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_mul] at h
    rw [← lintegral_indicator hFm, ← lintegral_indicator hFm, ← h]
    refine lintegral_congr_ae (hinv.mono fun ω hω ↦ ?_)
    by_cases h' : ω ∈ F
    · simp only [Set.indicator_of_mem h', Set.indicator_of_mem (hω.2.2 h')]
      exact hkey ω hω.1
    · simp [Set.indicator, h', hω.2]

end Incognita.P017
