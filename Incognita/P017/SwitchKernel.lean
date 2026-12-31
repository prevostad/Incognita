/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LimitPoliciesClosed
public import Incognita.P017.Pulled
public import Incognita.P017.ScalingRescale
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # A limit policy that switches to a policy chosen from the past

Let `Q ∈ 𝒲`, `t ∈ [0, 1]` and `A ∈ 𝓕_t`, and let `N` be a Markov kernel that gives, for each path
`ω`, the law `N(ω)` of a limit policy. The policy that follows `Q`, except on `A`, where it runs
from the time `t` a policy of law `N(ω)`, is a limit policy (`isLimitPolicy_switch_kernel`). Its law
is `Q` on `Aᶜ`, plus the image of `Q|_A ⊗ N` by the map `(ω, r) ↦ ω(· ∧ t) + r((· - t)⁺)`.

The times of the second policy are in a set `S`, which is `[0, 1]` in the proof of [INC-P017, Lemma
`lem:follow`] and `[0, ∞)` in that of [INC-P017, Lemma `lem:escape`]
(`Incognita.P017.isLimitPolicy_switch`, where `N` is constant). In the statements, `a(s) = s ∧ t`
and `b(s) = (s - t)⁺` are the two clocks of the path, `z` is the time `0` of `S`, and `Ψ` is the
map.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {α S : Type*} [Fintype α] [TopologicalSpace S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [Preorder S] {Q : Measure (Omega α)}
  {N : Kernel (Omega α) (C(S, α → ℝ) × C(S, α → ℝ))} [IsMarkovKernel N]
  {t : I} {A : Set (Omega α)} {a : C(I, I)} {b : C(I, S)} {z : S}
  {Ψ : Omega α × (C(S, α → ℝ) × C(S, α → ℝ)) → Omega α}

omit [Preorder S] in
/-- The policy that switches on `A` has on `A` the image of the law `Q|_A ⊗ N`, and it has the law
`Q` on `Aᶜ` and on `𝓕_t`: the path before `t` is not changed by the switch. -/
lemma switch_kernel_law [SFinite Q]
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b))
    (ha : ∀ s, a s = min s t) (hb : ∀ s ≤ t, b s = z)
    (hN0 : ∀ ω, ∀ᵐ r ∂N ω, r.1 z = 0 ∧ r.2 z = 0) (hA : MeasurableSet[filtration α t] A) :
    (Q.restrict Aᶜ + ((Q.restrict A) ⊗ₘ N).map Ψ).restrict A = ((Q.restrict A) ⊗ₘ N).map Ψ ∧
      (Q.restrict Aᶜ + ((Q.restrict A) ⊗ₘ N).map Ψ).restrict Aᶜ = Q.restrict Aᶜ ∧
      (Q.restrict Aᶜ + ((Q.restrict A) ⊗ₘ N).map Ψ).trim ((filtration α).le t) =
        Q.trim ((filtration α).le t) := by
  have hA' := (filtration α).le t A hA
  have hΨm : Measurable Ψ := by rw [funext hΨ]; exact Continuous.measurable (by fun_prop)
  have hfst : ((Q.restrict A) ⊗ₘ N).map Prod.fst = Q.restrict A := Measure.fst_compProd _ _
  have h0 : ∀ᵐ p ∂((Q.restrict A) ⊗ₘ N), p.2.1 z = 0 ∧ p.2.2 z = 0 :=
    Measure.ae_compProd_of_ae_ae ((isClosed_singleton.preimage (by fun_prop : Continuous
      fun p : Omega α × (C(S, α → ℝ) × C(S, α → ℝ)) ↦ p.2.1 z)).inter (isClosed_singleton.preimage
        (by fun_prop : Continuous fun p : Omega α × (C(S, α → ℝ) × C(S, α → ℝ)) ↦
          p.2.2 z))).measurableSet (ae_of_all _ hN0)
  have hmem : ∀ {B}, MeasurableSet[filtration α t] B →
      ∀ᵐ p ∂((Q.restrict A) ⊗ₘ N), Ψ p ∈ B ↔ p.1 ∈ B := fun {B} hB ↦ by
    obtain ⟨B', -, rfl⟩ := Incognita.P001.exists_preimage_stop ha hB
    have h : ∀ s, b (a s) = z ∧ a (a s) = a s := fun s ↦
      ⟨hb _ (by rw [ha]; exact min_le_right _ _), by simp [ha]⟩
    filter_upwards [h0] with p hr
    simp only [Set.mem_preimage, hΨ]
    refine iff_of_eq (congrArg (· ∈ B') (Prod.ext ?_ ?_)) <;> ext s k <;> simp [h, hr]
  have h1 : (((Q.restrict A) ⊗ₘ N).map Ψ).restrict A = ((Q.restrict A) ⊗ₘ N).map Ψ := by
    refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hΨm.aemeasurable hA').2 ?_)
    filter_upwards [hmem hA, ae_of_ae_map measurable_fst.aemeasurable
      (hfst.symm ▸ ae_restrict_mem hA')] with p hp hpA using hp.2 hpA
  refine ⟨?_, ?_, @Measure.ext _ (filtration α t) _ _ fun B hB ↦ ?_⟩
  · rw [Measure.restrict_add, Measure.restrict_restrict hA', Set.inter_compl_self,
      Measure.restrict_empty, zero_add, h1]
  · rw [Measure.restrict_add, Measure.restrict_restrict hA'.compl, Set.inter_self, ← h1,
      Measure.restrict_restrict hA'.compl, Set.compl_inter_self, Measure.restrict_empty, add_zero]
  · have hB' := (filtration α).le t B hB
    have h : ((Q.restrict A) ⊗ₘ N) (Ψ ⁻¹' B) = Q (B ∩ A) := by
      have h2 := Measure.map_apply (μ := (Q.restrict A) ⊗ₘ N) measurable_fst hB'
      rw [← Measure.restrict_apply hB', ← congrArg (· B) hfst, h2]
      exact measure_congr (s := Ψ ⁻¹' B) (t := Prod.fst ⁻¹' B) (hmem hB)
    rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB, add_apply,
      Measure.map_apply hΨm hB', Measure.restrict_apply hB', h, add_comm]
    exact measure_inter_add_sdiff B hA'

/-- **The martingales of the policy that switches.** Let `g` be continuous. If `g(X(s), τ(s))` is a
martingale under `Q`, and `g(x + X(v), u + τ(v))` is one under every `N(ω)` for all vectors `x` and
`u`, then `g(X(s), τ(s))` is a martingale for the policy that switches from `Q` to `N` on
`A ∈ 𝓕_t`. -/
lemma martingale_switch_kernel [IsFiniteMeasure Q]
    {𝒢 : Filtration S (inferInstance : MeasurableSpace (C(S, α → ℝ) × C(S, α → ℝ)))}
    (h𝒢 : ∀ v, Measurable[𝒢 v] fun r : C(S, α → ℝ) × C(S, α → ℝ) ↦ (r.1 v, r.2 v))
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b))
    (ha : ∀ s, a s = min s t) (hb : ∀ s ≤ t, b s = z) (hbm : Monotone b)
    (hN0 : ∀ ω, ∀ᵐ r ∂N ω, r.1 z = 0 ∧ r.2 z = 0)
    (hA : MeasurableSet[filtration α t] A) {g : (α → ℝ) × (α → ℝ) → ℝ} (hg : Continuous g)
    (hQ : Martingale (fun s (ω : Omega α) ↦ g (ω.1 s, ω.2 s)) (filtration α) Q)
    (hN : ∀ ω, ∀ x u : α → ℝ, Martingale (fun v (r : C(S, α → ℝ) × C(S, α → ℝ)) ↦
      g (x + r.1 v, u + r.2 v)) 𝒢 (N ω))
    (hint : ∀ v, Integrable (fun p : Omega α × (C(S, α → ℝ) × C(S, α → ℝ)) ↦
      g (p.1.1 t + p.2.1 v, p.1.2 t + p.2.2 v)) (Q ⊗ₘ N)) :
    Martingale (fun s (ω : Omega α) ↦ g (ω.1 s, ω.2 s)) (filtration α)
      (Q.restrict Aᶜ + ((Q.restrict A) ⊗ₘ N).map Ψ) := by
  have hΨm : Measurable Ψ := by rw [funext hΨ]; exact Continuous.measurable (by fun_prop)
  have htrim := (switch_kernel_law (Q := Q) hΨ ha hb hN0 hA).2.2
  set Q' := Q.restrict Aᶜ + ((Q.restrict A) ⊗ₘ N).map Ψ with hQ'
  let f : I → Omega α → ℝ := fun s ω ↦ g (ω.1 s, ω.2 s)
  have hfm : ∀ s, StronglyMeasurable[filtration α s] (f s) := fun s ↦
    stronglyMeasurable_comp_coord hg s
  have hfm' : ∀ s, StronglyMeasurable (f s) := fun s ↦ (hfm s).mono ((filtration α).le s)
  -- after the time `t`, the path is that of the second policy started at the point at `t`
  have hafter : ∀ s, t ≤ s → ∀ p, f s (Ψ p) = g (p.1.1 t + p.2.1 (b s), p.1.2 t + p.2.2 (b s)) :=
    fun s hs p ↦ by simp [f, hΨ, ha, min_eq_right hs]
  -- before the time `t`, the integrals are those under `Q`
  have hbefore : ∀ s ≤ t, ∀ B, MeasurableSet[filtration α t] B →
      ∫ ω in B, f s ω ∂Q' = ∫ ω in B, f s ω ∂Q := fun s hs B hB ↦ by
    have hs' := (hfm s).mono ((filtration α).mono hs)
    rw [setIntegral_trim ((filtration α).le t) hs' hB, htrim,
      ← setIntegral_trim ((filtration α).le t) hs' hB]
  have hintA : ∀ s, t ≤ s → Integrable (fun p ↦ f s (Ψ p)) ((Q.restrict A) ⊗ₘ N) :=
    fun s hs ↦ by
      simp only [hafter s hs]
      refine (hint (b s)).mono_measure (Measure.le_iff.2 fun B hB ↦ ?_)
      rw [Measure.compProd_apply hB, Measure.compProd_apply hB]
      exact setLIntegral_le_lintegral _ _
  have hintQ' : ∀ s, Integrable (f s) Q' := fun s ↦ by
    rcases le_total s t with hs | hs
    · have hs' := (hfm s).mono ((filtration α).mono hs)
      refine integrable_of_integrable_trim ((filtration α).le t) ?_
      rw [htrim]
      exact (hQ.integrable s).trim _ hs'
    · exact (hQ.integrable s).restrict.add_measure
        ((integrable_map_measure (hfm' s).aestronglyMeasurable hΨm.aemeasurable).2 (hintA s hs))
  have hlate : ∀ s v, t ≤ s → s ≤ v → ∀ B, MeasurableSet[filtration α s] B →
      ∫ ω in B, f v ω ∂Q' = ∫ ω in B, f s ω ∂Q' := fun s v hs hsv B hB ↦ by
    have hB' := (filtration α).le s B hB
    have hsplit : ∀ v', t ≤ v' → ∫ ω in B, f v' ω ∂Q' = ∫ ω in B ∩ Aᶜ, f v' ω ∂Q +
        ∫ ω in A, (∫ r in (fun r ↦ Ψ (ω, r)) ⁻¹' B, f v' (Ψ (ω, r)) ∂N ω) ∂Q := fun v' hv' ↦ by
      have h1 := (hintQ' v').restrict (s := B)
      rw [hQ', Measure.restrict_add] at h1 ⊢
      rw [integral_add_measure h1.left_of_add_measure h1.right_of_add_measure,
        Measure.restrict_restrict hB', setIntegral_map hB' (hfm' v').aestronglyMeasurable
          hΨm.aemeasurable, ← integral_indicator (hΨm hB'), Measure.integral_compProd]
      · congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        exact integral_indicator (hΨm.comp measurable_prodMk_left hB')
      · exact (hintA v' hv').indicator (hΨm hB')
    rw [hsplit v (hs.trans hsv), hsplit s hs]
    congr 1
    · exact (hQ.setIntegral_eq hsv (hB.inter ((filtration α).mono hs _ hA.compl))).symm
    · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [hafter _ hs, hafter _ (hs.trans hsv)]
      refine ((hN ω _ _).setIntegral_eq (hbm hsv) (measurableSet_preimage_of_coord (fun u hu ↦ ?_)
        hB)).symm
      have h2 := (h𝒢 (b u)).mono (𝒢.mono (hbm hu)) le_rfl
      simp only [hΨ]
      exact (h2.fst.const_add (ω.1 (a u))).prodMk (h2.snd.const_add (ω.2 (a u)))
  rw [← Measure.map_id (μ := Q')]
  refine martingale_map measurable_id hfm hintQ' fun s v hsv B hB ↦ ?_
  change ∫ ω in B, f v ω ∂Q' = ∫ ω in B, f s ω ∂Q'
  rcases le_total t s with hs | hs
  · exact hlate s v hs hsv B hB
  have hBt := (filtration α).mono hs B hB
  rcases le_total v t with hv | hv
  · rw [hbefore v hv B hBt, hbefore s hs B hBt]
    exact (hQ.setIntegral_eq hsv hB).symm
  · rw [hlate t v le_rfl hv B hBt, hbefore t le_rfl B hBt, hbefore s hs B hBt]
    exact (hQ.setIntegral_eq hs hB).symm

variable [DecidableEq α]

/-- **The policy that switches is a limit policy.** Let `Q ∈ 𝒲` and `A ∈ 𝓕_t`, and let every
`N(ω)` be the law of a limit policy on the times `S`: `G` is a measurable set of pairs of a path and
a clock, whose time is `e`. The policy that follows `Q`, except on `A`, where it runs a policy of
law `N(ω)` from the time `t`, is in `𝒲`. -/
lemma isLimitPolicy_switch_kernel (hQ : IsLimitPolicy α Q)
    {𝒢 : Filtration S (inferInstance : MeasurableSpace (C(S, α → ℝ) × C(S, α → ℝ)))}
    (h𝒢 : ∀ v, Measurable[𝒢 v] fun r : C(S, α → ℝ) × C(S, α → ℝ) ↦ (r.1 v, r.2 v))
    (hΨ : ∀ p, Ψ p = (p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b))
    (ha : ∀ s, a s = min s t) (hb : ∀ s ≤ t, b s = z) (hbm : Monotone b) (hz : ∀ v, z ≤ v)
    {e : S → ℝ} (he : ∀ s, e (b s) = max ((s : ℝ) - t) 0)
    {G : Set (C(S, α → ℝ) × C(S, α → ℝ))} (hG : MeasurableSet G)
    (hGm : ∀ r ∈ G, r.1 z = 0 ∧ (∀ k, Monotone fun v ↦ r.2 v k) ∧ r.2 z = 0 ∧
      ∀ v, ∑ k, r.2 v k = e v) (hNG : ∀ ω, ∀ᵐ r ∂N ω, r ∈ G)
    (hN1 : ∀ ω k, Martingale (fun v (r : C(S, α → ℝ) × C(S, α → ℝ)) ↦ r.1 v k) 𝒢 (N ω))
    (hN2 : ∀ ω k j, Martingale (fun v (r : C(S, α → ℝ) × C(S, α → ℝ)) ↦
      r.1 v k * r.1 v j - if k = j then r.2 v k else 0) 𝒢 (N ω))
    (hA : MeasurableSet[filtration α t] A) :
    IsLimitPolicy α (Q.restrict Aᶜ + ((Q.restrict A) ⊗ₘ N).map Ψ) := by
  have := hQ.isProbabilityMeasure
  have hA' := (filtration α).le t A hA
  have hΨm : Measurable Ψ := by rw [funext hΨ]; exact Continuous.measurable (by fun_prop)
  have hN0 : ∀ ω, ∀ᵐ r ∂N ω, r.1 z = 0 ∧ r.2 z = 0 := fun ω ↦
    (hNG ω).mono fun r hr ↦ ⟨(hGm r hr).1, (hGm r hr).2.2.1⟩
  have ham : Monotone a := fun u v h ↦ by rw [ha, ha]; exact min_le_min_right _ h
  have hclock : ∀ r ∈ G, ∀ v k, 0 ≤ r.2 v k ∧ r.2 v k ≤ e v := fun r hr v k ↦ by
    obtain ⟨-, h1, h2, h3⟩ := hGm r hr
    have h0 : ∀ k, 0 ≤ r.2 v k := fun k ↦ by simpa [h2] using h1 k (hz v)
    exact ⟨h0 k, h3 v ▸ Finset.single_le_sum (f := fun k ↦ r.2 v k) (fun k _ ↦ h0 k)
      (Finset.mem_univ k)⟩
  -- square integrability
  have hfst : MeasurePreserving Prod.fst (Q ⊗ₘ N) Q := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hX : ∀ k, MemLp (fun p : Omega α × (C(S, α → ℝ) × C(S, α → ℝ)) ↦ p.1.1 t k) 2 (Q ⊗ₘ N) :=
    fun k ↦ ((memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2
      (integrable_sq_reward hQ k t)).comp_measurePreserving hfst
  have hGae : ∀ᵐ p ∂(Q ⊗ₘ N), p.2 ∈ G :=
    Measure.ae_compProd_of_ae_ae (measurable_snd hG) (ae_of_all _ hNG)
  have hc : ∀ ω v k, Integrable (fun r : C(S, α → ℝ) × C(S, α → ℝ) ↦ r.2 v k) (N ω) :=
    fun ω v k ↦ .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (e v)
      ((hNG ω).mono fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hclock r hr v k).1]; exact (hclock r hr v k).2)
  have hY : ∀ v k, MemLp (fun p : Omega α × (C(S, α → ℝ) × C(S, α → ℝ)) ↦ p.2.1 v k) 2
      (Q ⊗ₘ N) := fun v k ↦ by
    refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2
      ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [HasFiniteIntegral, Measure.lintegral_compProd (Continuous.measurable (by fun_prop)).eNorm]
    refine (lintegral_mono fun ω ↦ (?_ : _ ≤ ENNReal.ofReal (e v))).trans_lt (by simp)
    have h1 := hN2 ω k k
    simp only [ite_true] at h1
    have h2 : Integrable (fun r : C(S, α → ℝ) × C(S, α → ℝ) ↦ r.1 v k ^ 2) (N ω) :=
      ((h1.integrable v).add (hc ω v k)).congr (ae_of_all _ fun r ↦ by simp [sq])
    have h3 := h1.setIntegral_eq (hz v) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      ((hN0 ω).mono fun r hr ↦ by simp [hr]), integral_zero] at h3
    have h4 : ∫ r, r.1 v k ^ 2 ∂N ω = ∫ r, r.2 v k ∂N ω := by
      rw [← sub_eq_zero, ← integral_sub h2 (hc ω v k), h3]
      simp only [sq]
    simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ sq_nonneg _), h4]
    refine ENNReal.ofReal_le_ofReal ((integral_mono_ae (hc ω v k) (integrable_const (e v))
      ((hNG ω).mono fun r hr ↦ (hclock r hr v k).2)).trans (by simp))
  refine ⟨⟨?_⟩, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · have h := congrArg (fun μ ↦ μ Set.univ) (switch_kernel_law (Q := Q) hΨ ha hb hN0 hA).2.2
    simpa only [trim_measurableSet_eq _ MeasurableSet.univ, measure_univ] using h
  · refine ae_add_measure_iff.2 ⟨ae_restrict_of_ae hQ.ae_mem,
      (ae_map_iff hΨm.aemeasurable (measurableSet_setOf_mem_allocations α)).2 ?_⟩
    have h1 : ∀ᵐ p ∂((Q.restrict A) ⊗ₘ N), p.1.1 0 = 0 ∧ p.1.2 ∈ allocations α :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [show ((Q.restrict A) ⊗ₘ N).map Prod.fst = _ from Measure.fst_compProd _ _]
        exact ae_restrict_of_ae hQ.ae_mem)
    filter_upwards [h1, Measure.ae_compProd_of_ae_ae (measurable_snd hG)
      (ae_of_all (Q.restrict A) hNG)] with p hp' hpG
    have hp := hGm _ hpG
    have ha0 : a 0 = 0 := by rw [ha]; exact min_eq_left unitInterval.nonneg'
    have hb0 : b 0 = z := hb 0 unitInterval.nonneg'
    rw [hΨ]
    refine ⟨by simp [ha0, hb0, hp.1, hp'.1], fun k u v huv ↦ ?_,
      by simp [ha0, hb0, hp.2.2.1, hp'.2.2.1], fun s ↦ ?_⟩
    · exact add_le_add (hp'.2.1 k (ham huv)) (hp.2.1 k (hbm huv))
    · simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, Pi.add_apply,
        Finset.sum_add_distrib, hp.2.2.2, hp'.2.2.2]
      rw [ha, he]
      rcases le_total s t with h | h
      · simp [min_eq_left h, Subtype.coe_le_coe.2 h]
      · simp [min_eq_right h, Subtype.coe_le_coe.2 h]
  · refine martingale_switch_kernel h𝒢 hΨ ha hb hbm hN0 hA (g := fun p ↦ p.1 k) (by fun_prop)
      (hQ.martingale k) (fun ω x _ ↦ ?_) fun v ↦
        ((hX k).add (hY v k)).integrable one_le_two
    exact (martingale_const 𝒢 (N ω) (x k)).add (hN1 ω k)
  · refine martingale_switch_kernel h𝒢 hΨ ha hb hbm hN0 hA (continuous_bracket k j)
      (hQ.martingale_mul k j) (fun ω x u ↦ ?_) fun v ↦ ?_
    · convert ((martingale_const 𝒢 (N ω)
        (x k * x j - if k = j then u k else 0)).add (hN2 ω k j)).add
        (((hN1 ω j).smul (x k)).add ((hN1 ω k).smul (x j))) using 1
      funext v r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · refine (((hX k).add (hY v k)).integrable_mul ((hX j).add (hY v j))).sub ?_
      split_ifs with hkj
      · refine (hfst.integrable_comp_of_integrable (Incognita.P001.integrable_alloc hQ k t)).add
          (.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (e v)
            (hGae.mono fun p hp ↦ ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (hclock _ hp v k).1]
        exact (hclock _ hp v k).2
      · exact integrable_zero _ _ _

end Incognita.P017
