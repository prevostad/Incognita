/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LimitPoliciesClosed
public import Incognita.P017.SwitchKernel
public import Incognita.P017.ValueBounds

/-! # A limit policy that switches to another one on an event of the past

Let `Q ∈ 𝒲`, `t ∈ [0, 1]`, `A ∈ 𝓕_t` and `R ∈ 𝒲_∞`. The policy that follows `Q`, except on `A`,
where it runs from the time `t` an independent copy of `R`, is a limit policy
(`isLimitPolicy_switch`). Its law is `Q` on `Aᶜ`, plus the image of `Q|_A ⊗ R` by the map
`(ω, r) ↦ ω(· ∧ t) + r((· - t)⁺)`. The paper uses such policies in the proofs of [INC-P017, Lemma
`lem:escape`] (elimination of an arm) and of [INC-P017, Lemmas `lem:follow` and `lem:blowup`].

In the statements, `a(s) = s ∧ t` and `b(s) = (s - t)⁺` are the two clocks of the path, and `Ψ` is
the map.

## Main statements

* `switch_law`: the law of the policy on `A`, on `Aᶜ` and on `𝓕_t`.
* `isLimitPolicy_switch`: it is a limit policy.
* `exists_switch`: the same, with its risk.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Switch

variable {α : Type*} [Fintype α] {Q : Measure (Omega α)} {R : Measure (OmegaHalfLine α)}
  {t : I} {A : Set (Omega α)} {a : C(I, I)} {b : C(I, ℝ≥0)}
  {Ψ : Omega α × OmegaHalfLine α → Omega α}

omit [Fintype α] in
/-- The map `Ψ(ω, r) = ω ∘ a + r ∘ b` is measurable. -/
lemma measurable_switch [Finite α]
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b)) :
    Measurable Ψ := by
  have := Fintype.ofFinite α
  rw [funext hΨ]
  exact Continuous.measurable (by fun_prop)

/-- The policy that switches on `A` has on `A` the image of the law `Q|_A ⊗ R`, and it has the law
`Q` on `Aᶜ` and on `𝓕_t`: the path before `t` is not changed by the switch. -/
lemma switch_law [IsProbabilityMeasure R]
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b))
    (ha : ∀ s, a s = min s t) (hb : ∀ s ≤ t, b s = 0) (hR0 : ∀ᵐ r ∂R, r.1 0 = 0 ∧ r.2 0 = 0)
    (hA : MeasurableSet[filtration α t] A) :
    (Q.restrict Aᶜ + ((Q.restrict A).prod R).map Ψ).restrict A = ((Q.restrict A).prod R).map Ψ ∧
      (Q.restrict Aᶜ + ((Q.restrict A).prod R).map Ψ).restrict Aᶜ = Q.restrict Aᶜ ∧
      (Q.restrict Aᶜ + ((Q.restrict A).prod R).map Ψ).trim ((filtration α).le t) =
        Q.trim ((filtration α).le t) := by
  have hA' := (filtration α).le t A hA
  have hΨm := measurable_switch hΨ
  have hmem : ∀ {B}, MeasurableSet[filtration α t] B →
      ∀ᵐ p ∂((Q.restrict A).prod R), Ψ p ∈ B ↔ p.1 ∈ B := fun {B} hB ↦ by
    obtain ⟨B', -, rfl⟩ := Incognita.P001.exists_preimage_stop ha hB
    have h : ∀ s, b (a s) = 0 ∧ a (a s) = a s := fun s ↦
      ⟨hb _ (by rw [ha]; exact min_le_right _ _), by simp [ha]⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hR0] with p hr
    simp only [Set.mem_preimage, hΨ]
    refine iff_of_eq (congrArg (· ∈ B') (Prod.ext ?_ ?_)) <;> ext s k <;> simp [h, hr]
  have h1 : (((Q.restrict A).prod R).map Ψ).restrict A = ((Q.restrict A).prod R).map Ψ := by
    refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hΨm.aemeasurable hA').2 ?_)
    filter_upwards [hmem hA, Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hA')]
      with p hp hpA using hp.2 hpA
  refine ⟨?_, ?_, @Measure.ext _ (filtration α t) _ _ fun B hB ↦ ?_⟩
  · rw [Measure.restrict_add, Measure.restrict_restrict hA', Set.inter_compl_self,
      Measure.restrict_empty, zero_add, h1]
  · rw [Measure.restrict_add, Measure.restrict_restrict hA'.compl, Set.inter_self, ← h1,
      Measure.restrict_restrict hA'.compl, Set.compl_inter_self, Measure.restrict_empty, add_zero]
  · have hB' := (filtration α).le t B hB
    have h : ((Q.restrict A).prod R) (Ψ ⁻¹' B) = ((Q.restrict A).prod R) (B ×ˢ Set.univ) :=
      measure_congr ((hmem hB).mono fun p hp ↦ hp.trans ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)
    rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB, add_apply,
      Measure.map_apply hΨm hB', Measure.restrict_apply hB', h, Measure.prod_prod, measure_univ,
      mul_one, Measure.restrict_apply hB', add_comm]
    exact measure_inter_add_sdiff B hA'

/-- **The martingales of the policy that switches.** Let `g` be continuous. If `g(X(s), τ(s))` is a
martingale under `Q`, and `g(x + X(v), u + τ(v))` is one under `R` for all vectors `x` and `u`, then
`g(X(s), τ(s))` is a martingale for the policy that switches from `Q` to `R` on `A ∈ 𝓕_t`. -/
lemma martingale_switch [IsFiniteMeasure Q] [IsProbabilityMeasure R]
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b))
    (ha : ∀ s, a s = min s t) (hb : ∀ s, b s = Real.toNNReal ((s : ℝ) - t))
    (hR0 : ∀ᵐ r ∂R, r.1 0 = 0 ∧ r.2 0 = 0)
    (hA : MeasurableSet[filtration α t] A) {g : (α → ℝ) × (α → ℝ) → ℝ} (hg : Continuous g)
    (hQ : Martingale (fun s (ω : Omega α) ↦ g (ω.1 s, ω.2 s)) (filtration α) Q)
    (hR : ∀ x u : α → ℝ, Martingale (fun v (r : OmegaHalfLine α) ↦ g (x + r.1 v, u + r.2 v))
      (halfLineFiltration α) R)
    (hint : ∀ v, Integrable (fun p : Omega α × OmegaHalfLine α ↦
      g (p.1.1 t + p.2.1 v, p.1.2 t + p.2.2 v)) (Q.prod R)) :
    Martingale (fun s (ω : Omega α) ↦ g (ω.1 s, ω.2 s)) (filtration α)
      (Q.restrict Aᶜ + ((Q.restrict A).prod R).map Ψ) := by
  have hb0 : ∀ s ≤ t, b s = 0 := fun s hs ↦ by
    rw [hb, Real.toNNReal_eq_zero]; exact sub_nonpos.2 (Subtype.coe_le_coe.2 hs)
  have hbm : Monotone b := fun u v h ↦ by
    rw [hb, hb]; exact Real.toNNReal_le_toNNReal (sub_le_sub_right (Subtype.coe_le_coe.2 h) _)
  simpa only [Measure.compProd_const] using martingale_switch_kernel (N := Kernel.const _ R)
    (fun v ↦ (Filtration.stronglyAdapted_natural (fun v ↦
      (measurable_coord_halfLine α v).stronglyMeasurable) v).measurable) hΨ ha hb0 hbm
    (fun _ ↦ hR0) hA hg hQ (fun _ ↦ hR) (by simpa only [Measure.compProd_const] using hint)

variable [DecidableEq α]

/-- **The policy that switches is a limit policy.** Let `Q ∈ 𝒲`, `A ∈ 𝓕_t` and `R ∈ 𝒲_∞`. The policy
that follows `Q`, except on `A`, where it runs an independent copy of `R` from the time `t`, is in
`𝒲`. -/
lemma isLimitPolicy_switch (hQ : IsLimitPolicy α Q) (hR : IsHalfLinePolicy α R)
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b))
    (ha : ∀ s, a s = min s t) (hb : ∀ s, b s = Real.toNNReal ((s : ℝ) - t))
    (hA : MeasurableSet[filtration α t] A) :
    IsLimitPolicy α (Q.restrict Aᶜ + ((Q.restrict A).prod R).map Ψ) := by
  have := hQ.isProbabilityMeasure
  have := hR.isProbabilityMeasure
  have hbm : Monotone b := fun u v h ↦ by
    rw [hb, hb]; exact Real.toNNReal_le_toNNReal (sub_le_sub_right (Subtype.coe_le_coe.2 h) _)
  simpa only [Measure.compProd_const] using isLimitPolicy_switch_kernel (N := Kernel.const _ R)
    (z := 0) (e := fun v : ℝ≥0 ↦ (v : ℝ)) (G := {r | r.1 0 = 0 ∧ r.2 ∈ halfLineAllocations α}) hQ
    (fun v ↦ (Filtration.stronglyAdapted_natural (fun v ↦
      (measurable_coord_halfLine α v).stronglyMeasurable) v).measurable) hΨ ha
    (fun s hs ↦ by
      rw [hb, Real.toNNReal_eq_zero]; exact sub_nonpos.2 (Subtype.coe_le_coe.2 hs)) hbm
    (fun _ ↦ zero_le) (fun s ↦ by rw [hb, Real.coe_toNNReal'])
    measurableSet_setOf_mem_halfLineAllocations (fun r hr ↦ ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩)
    (fun _ ↦ hR.ae_mem) (fun _ ↦ hR.martingale) (fun _ ↦ hR.martingale_mul) hA

/-- **Switching on an event of the past.** Let `Q ∈ 𝒲`, `A ∈ 𝓕_t` and `R ∈ 𝒲_∞`. There is a limit
policy with the law `Q` outside `A` whose risk on `A` is that of `Q` before the time `t` and that of
`R` after it. -/
lemma exists_switch [Nontrivial α] (hQ : IsLimitPolicy α Q) (hR : IsHalfLinePolicy α R)
    (hA : MeasurableSet[filtration α t] A) :
    ∃ Q' : Measure (Omega α), IsLimitPolicy α Q' ∧ Q'.restrict Aᶜ = Q.restrict Aᶜ ∧
      ∀ h : α → ℝ, ∫⁻ ω in A, ENNReal.ofReal (likelihood α h ω * loss α h ω) ∂Q' ≤
        ∫⁻ ω in A, ENNReal.ofReal (likelihoodAt h t ω) * (ENNReal.ofReal (lossAt h t ω) +
          riskAt R h (Real.toNNReal (1 - t))) ∂Q := by
  have := hQ.isProbabilityMeasure
  have := hR.isProbabilityMeasure
  let a : C(I, I) := ⟨fun s ↦ min s t, by fun_prop⟩
  let b : C(I, ℝ≥0) := ⟨fun s ↦ Real.toNNReal ((s : ℝ) - t), by fun_prop⟩
  have ha : ∀ s, a s = min s t := fun _ ↦ rfl
  have hb : ∀ s, b s = Real.toNNReal ((s : ℝ) - t) := fun _ ↦ rfl
  have hb0 : ∀ s ≤ t, b s = 0 := fun s hs ↦ by
    rw [hb, Real.toNNReal_eq_zero]; exact sub_nonpos.2 (Subtype.coe_le_coe.2 hs)
  have hR0 : ∀ᵐ r ∂R, r.1 0 = 0 ∧ r.2 0 = 0 := hR.ae_mem.mono fun r hr ↦ ⟨hr.1, hr.2.2.1⟩
  let Ψ : Omega α × OmegaHalfLine α → Omega α := fun p ↦
    (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b)
  have hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b) := fun _ ↦ rfl
  have hΨm := measurable_switch hΨ
  obtain ⟨hlaw, hlaw', -⟩ := switch_law (Q := Q) hΨ ha hb0 hR0 hA
  refine ⟨_, isLimitPolicy_switch hQ hR hΨ ha hb hA, hlaw', fun h ↦ ?_⟩
  have ha1 : a 1 = t := by rw [ha]; exact min_eq_right unitInterval.le_one'
  have hb1 : b 1 = Real.toNNReal (1 - t) := by rw [hb]; rfl
  rw [hlaw, lintegral_map (measurable_likelihood_mul_loss h) hΨm, ← hb1]
  -- the likelihood factorizes and the regret is a sum
  let l₂ : OmegaHalfLine α → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (likelihoodAt h (b 1) r)
  let f₂ : OmegaHalfLine α → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (likelihoodAt h (b 1) r * lossAt h (b 1) r)
  have hl₂ : Measurable l₂ := measurable_ofReal_likelihoodAt' _ _
  have hf₂ : Measurable f₂ := measurable_likelihoodAt_mul_lossAt _ _
  have hm := (measurable_likelihood_mul_loss h).comp hΨm
  refine (lintegral_prod _ hm.aemeasurable).trans_le (lintegral_mono fun ω ↦ ?_)
  have hpt : ∀ r, ENNReal.ofReal (likelihood α h (Ψ (ω, r)) * loss α h (Ψ (ω, r))) ≤
      ENNReal.ofReal (likelihoodAt h t ω) * (ENNReal.ofReal (lossAt h t ω) * l₂ r + f₂ r) :=
    fun r ↦ by
      have h1 : likelihood α h (Ψ (ω, r)) = likelihoodAt h t ω * likelihoodAt h (b 1) r := by
        simp only [Ψ, likelihood, likelihoodAt, ← Real.exp_add, ContinuousMap.add_apply,
          ContinuousMap.comp_apply, ha1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        ring
      have h2 : loss α h (Ψ (ω, r)) = lossAt h t ω + lossAt h (b 1) r := by
        simp only [Ψ, loss, lossAt, ContinuousMap.add_apply, ContinuousMap.comp_apply, ha1,
          Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hp₂ : 0 ≤ likelihoodAt h (b 1) r := Real.exp_nonneg _
      rw [h1, h2, mul_assoc, ENNReal.ofReal_mul (p := likelihoodAt h t ω) (Real.exp_nonneg _),
        mul_add, ← ENNReal.ofReal_mul' (p := lossAt h t ω) hp₂, mul_comm (lossAt h t ω)]
      gcongr
      exact ENNReal.ofReal_add_le
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ hl₂, lintegral_likelihoodAt_halfLine hR, mul_one]
  rfl

end Switch

end Incognita.P017
