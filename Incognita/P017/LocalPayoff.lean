/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.MergeArms
public import Incognita.P017.WindowLaw
public import Incognita.P017.WindowPath
public import Mathlib.Topology.TietzeExtension

/-! # The payoff of the local game under weak limits

Tools for [INC-P017, Lemma `lem:blowup`].

* `continuousOn_integral_reward_clock`: the integral of a reward against a clock is a continuous
  function of the paths, on the paths whose second component is a clock.
* `tendsto_integral_of_continuousOn`: the integral of such a function, of linear growth in the
  rewards, passes to the weak limits of limit policies; `exists_abs_integral_translate_sub_le`: it
  changes little under a small translation.
* `isLimitPolicy_map_restrictArms`, `exists_map_restrictArms_eq`: the limit policies for the arms
  of `J` are those for all the arms that pull no arm outside `J`.
* `localPayoff_map_restrictArms`: their payoffs, with all the arms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame Incognita.P001

/-- The error of a Riemann sum at the left ends of the cells of a grid, for a finite measure on
`[0, 1]`: the case of `[0, 1]` of `MeasureTheory.VectorMeasure.norm_sum_sub_setIntegral_Ioc_le`. -/
lemma abs_setIntegral_sub_sum_le (μ : Measure I) [IsFiniteMeasure μ] {f : I → ℝ} (hf : Continuous f)
    {t : ℕ → I} (ht : Monotone t) {ε : ℝ} (n : ℕ)
    (h : ∀ i < n, ∀ s ∈ Set.Ioc (t i) (t (i + 1)), |f s - f (t i)| ≤ ε) :
    |∫ s in Set.Ioc (t 0) (t n), f s ∂μ -
      ∑ i ∈ Finset.range n, f (t i) * μ.real (Set.Ioc (t i) (t (i + 1)))| ≤
        ε * μ.real (Set.Ioc (t 0) (t n)) := by
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) := .subtypeVal measurableSet_Icc
  have hpre : ∀ u v : I, (Subtype.val : I → ℝ) ⁻¹' Set.Ioc (u : ℝ) v = Set.Ioc u v := fun _ _ ↦ rfl
  have hv : (μ.map Subtype.val).toSignedMeasure.variation = μ.map (Subtype.val : I → ℝ) :=
    Measure.variation_toSignedMeasure
  have : IsFiniteMeasure (μ.map (Subtype.val : I → ℝ)).toSignedMeasure.variation := by
    rw [hv]; infer_instance
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ = 1 := by
    rw [ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.opNorm_lsmul]
  have hc : Continuous fun x ↦ f (Set.projIcc 0 1 zero_le_one x) := hf.comp continuous_projIcc
  have h1 := VectorMeasure.norm_sum_sub_setIntegral_Ioc_le
    (μ := (μ.map (Subtype.val : I → ℝ)).toSignedMeasure)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (f := fun x ↦ f (Set.projIcc 0 1 zero_le_one x)) (n := n) (τ := fun i ↦ (t i : ℝ))
    (ξ := fun i ↦ (t i : ℝ)) (fun i j hij ↦ ht hij)
    (by
      apply (VectorMeasure.integrable_indicator_iff measurableSet_Ioc).1
      exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
        (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)) (ε := ε)
    (fun i hi x hx ↦ by
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(t i).property.1.trans hx.1.le, hx.2.trans (t (i + 1)).property.2⟩
      rw [Set.projIcc_of_mem zero_le_one hx', Set.projIcc_val, Real.norm_eq_abs, abs_sub_comm]
      exact h i hi ⟨x, hx'⟩ hx)
  rw [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc, he.setIntegral_map, hpre, hB,
    hv, mul_one, measureReal_def, he.map_apply, hpre, norm_sub_rev] at h1
  simpa [Measure.toSignedMeasure_apply_measurable, measureReal_def, he.map_apply, hpre,
    mul_comm] using h1

section Continuity

variable {α : Type*} [Fintype α]

/-- The integral of a reward against a clock is at most the largest reward. -/
lemma abs_integral_reward_clock_le {p : Omega α} (hp : p.2 ∈ allocations α) (r : I) (l k : α) :
    |∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k| ≤ ‖p.1‖ := by
  have hfin : IsFiniteMeasure (clockMeasure p.2 k) :=
    isFiniteMeasure_of_le _ (clockMeasure_le_volume hp k)
  refine (norm_setIntegral_le_of_norm_le_const (C := ‖p.1‖) (measure_lt_top _ _) fun s _ ↦
    (norm_le_pi_norm _ l).trans (p.1.norm_coe_le_norm s)).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact (measureReal_mono (Set.subset_univ _)).trans ((ENNReal.toReal_mono (by simp)
    (clockMeasure_le_volume hp k _)).trans (by simp))

/-- **The integral of a reward against a clock is continuous** on the paths whose second component
is a clock. -/
lemma continuousOn_integral_reward_clock (r : I) (l k : α) :
    ContinuousOn (fun p : Omega α ↦ ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k)
      {p | p.2 ∈ allocations α} := by
  intro p₀ hp₀
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hx : Continuous fun s : I ↦ p₀.1 s l := by fun_prop
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hx) (ε / 4) (by positivity)
  obtain ⟨t, h0, h1, hmono, hmesh⟩ := exists_grid (unitInterval.nonneg' (t := r))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hR : ∀ p : Omega α, p.2 ∈ allocations α →
      |∫ s in Set.Ioc 0 r, p₀.1 s l ∂clockMeasure p.2 k - ∑ i ∈ Finset.range (n + 1),
        p₀.1 (t n i) l * (p.2 (t n (i + 1)) k - p.2 (t n i) k)| ≤ ε / 4 := fun p hp ↦ by
    have hfin : IsFiniteMeasure (clockMeasure p.2 k) :=
      isFiniteMeasure_of_le _ (clockMeasure_le_volume hp k)
    have h := abs_setIntegral_sub_sum_le (clockMeasure p.2 k) hx (hmono n) (ε := ε / 4) (n + 1)
      fun i hi s hs ↦ (hosc (a := s) (b := t n i) (by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hs.1.le))]
        have : (s : ℝ) ≤ t n (i + 1) := hs.2
        linarith [hmesh n i (Nat.lt_succ_iff.1 hi)])).le
    rw [h0, h1] at h
    refine (le_of_eq ?_).trans (h.trans (mul_le_of_le_one_right (by positivity) ?_))
    · congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [measureReal_def, clockMeasure_Ioc (hp.1 k), ENNReal.toReal_ofReal
        (sub_nonneg.2 (hp.1 k (hmono n i.le_succ)))]
    · exact (measureReal_mono (Set.subset_univ _)).trans ((ENNReal.toReal_mono (by simp)
        (clockMeasure_le_volume hp k _)).trans (by simp))
  have hS : Tendsto (fun p : Omega α ↦ ∑ i ∈ Finset.range (n + 1),
      p₀.1 (t n i) l * (p.2 (t n (i + 1)) k - p.2 (t n i) k)) (𝓝[{p | p.2 ∈ allocations α}] p₀)
        (𝓝 (∑ i ∈ Finset.range (n + 1), p₀.1 (t n i) l * (p₀.2 (t n (i + 1)) k -
          p₀.2 (t n i) k))) := (Continuous.tendsto (by fun_prop) p₀).mono_left nhdsWithin_le_nhds
  have hN : Tendsto (fun p : Omega α ↦ ‖p.1 - p₀.1‖) (𝓝[{p | p.2 ∈ allocations α}] p₀) (𝓝 0) := by
    have h : Tendsto (fun p : Omega α ↦ ‖p.1 - p₀.1‖) (𝓝 p₀) (𝓝 ‖p₀.1 - p₀.1‖) :=
      Continuous.tendsto (by fun_prop) p₀
    rw [sub_self, norm_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 hS (ε / 4) (by positivity),
    hN.eventually_lt_const (show 0 < ε / 4 by positivity)] with p hp hp1 hp2
  have hfin : IsFiniteMeasure (clockMeasure p.2 k) :=
    isFiniteMeasure_of_le _ (clockMeasure_le_volume hp k)
  have hi : ∀ x : C(I, α → ℝ), IntegrableOn (fun s ↦ x s l) (Set.Ioc 0 r) (clockMeasure p.2 k) :=
    fun x ↦ ((by fun_prop : Continuous fun s ↦ x s l).integrableOn_Icc (a := 0) (b := r)).mono_set
      Set.Ioc_subset_Icc_self
  have h3 := abs_integral_reward_clock_le (p := (p.1 - p₀.1, p.2)) hp r l k
  simp only [ContinuousMap.sub_apply, Pi.sub_apply] at h3
  rw [integral_sub (hi _) (hi _)] at h3
  have h4 := abs_le.1 (hR p hp)
  have h5 := abs_le.1 (hR p₀ hp₀)
  have h6 := abs_le.1 (h3.trans hp2.le)
  rw [Real.dist_eq] at hp1 ⊢
  have h7 := abs_lt.1 hp1
  exact abs_lt.2 ⟨by linarith [h4.1, h5.2, h6.1, h7.1], by linarith [h4.2, h5.1, h6.2, h7.2]⟩

end Continuity

section Limits

variable {α : Type*} [Fintype α] [DecidableEq α] {f : Omega α → ℝ} {C : ℝ}

/-- Functions of linear growth in the rewards, continuous on the paths whose second component is a
clock, agree there with a continuous function; their second moments, and their means, are bounded
uniformly over the limit policies. -/
lemma exists_continuous_eq (hf : ContinuousOn f {p | p.2 ∈ allocations α})
    (hC : ∀ p : Omega α, p.2 ∈ allocations α → |f p| ≤ C * (1 + ‖p.1‖)) :
    ∃ (G : C(Omega α, ℝ)) (B : ℝ≥0), ∀ R : Measure (Omega α), IsLimitPolicy α R →
      f =ᵐ[R] G ∧ ∫⁻ p, ENNReal.ofReal (G p ^ 2) ∂R ≤ B ∧ Integrable f R ∧
        |∫ p, f p ∂R| ≤ 1 + B := by
  set S : Set (Omega α) := {p | p.1 0 = 0 ∧ p.2 ∈ allocations α}
  have hfS : ContinuousOn f S := hf.mono fun p hp ↦ hp.2
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_setOf_mem_allocations
    ⟨S.domRestrict f, hfS.domRestrict⟩
  have hGf : ∀ p ∈ S, G p = f p := fun p hp ↦ congrArg (fun g : C(S, ℝ) ↦ g ⟨p, hp⟩) hG
  obtain ⟨B, hB⟩ := exists_lintegral_norm_sq_le α
  refine ⟨G, (2 * C ^ 2).toNNReal * (1 + B), fun R hR ↦ ?_⟩
  have := hR.isProbabilityMeasure
  have hfG : f =ᵐ[R] G := hR.ae_mem.mono fun p hp ↦ (hGf p hp).symm
  have h2 : ∫⁻ p, ENNReal.ofReal (G p ^ 2) ∂R ≤ ((2 * C ^ 2).toNNReal * (1 + B) : ℝ≥0) := by
    calc _ ≤ ∫⁻ p, ENNReal.ofReal (2 * C ^ 2) * (1 + ENNReal.ofReal (‖p.1‖ ^ 2)) ∂R := by
          refine lintegral_mono_ae (hR.ae_mem.mono fun p hp ↦ ?_)
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), hGf p hp]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := pow_le_pow_left₀ (abs_nonneg _) (hC p hp.2) 2
          rw [sq_abs, mul_pow] at h
          nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - ‖p.1‖))]
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one]
          push_cast
          gcongr
          · rfl
          · exact hB R hR
  have hi := Incognita.ProbabilityMeasure.integrable_of_lintegral_sq_ne_top G.continuous
    (h2.trans_lt ENNReal.coe_lt_top).ne
  refine ⟨hfG, h2, hi.congr hfG.symm, ?_⟩
  have hsq : Integrable (fun p ↦ G p ^ 2) R := by
    refine ⟨(G.continuous.pow 2).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact h2.trans_lt ENNReal.coe_lt_top
  have h3 : ∫ p, G p ^ 2 ∂R ≤ ((2 * C ^ 2).toNNReal * (1 + B) : ℝ≥0) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsq.1]
    exact ENNReal.toReal_le_coe_of_le_coe h2
  rw [integral_congr_ae hfG]
  calc |∫ p, G p ∂R| ≤ ∫ p, |G p| ∂R := abs_integral_le_integral_abs
    _ ≤ ∫ p, (1 + G p ^ 2) ∂R := integral_mono hi.abs ((integrable_const _).add hsq) fun p ↦ by
        dsimp only; nlinarith [sq_nonneg (|G p| - 1), sq_abs (G p), abs_nonneg (G p)]
    _ ≤ _ := by rw [integral_add (integrable_const _) hsq]; simpa using h3

variable [Nontrivial α]

/-- **The means pass to the weak limits of limit policies**, for the functions of linear growth in
the rewards that are continuous on the paths whose second component is a clock. -/
lemma tendsto_integral_of_continuousOn (hf : ContinuousOn f {p | p.2 ∈ allocations α})
    (hC : ∀ p : Omega α, p.2 ∈ allocations α → |f p| ≤ C * (1 + ‖p.1‖))
    {Rs : ℕ → ProbabilityMeasure (Omega α)} {R : ProbabilityMeasure (Omega α)}
    (hlim : Tendsto Rs atTop (𝓝 R)) (hRs : ∀ n, IsLimitPolicy α (Rs n : Measure (Omega α))) :
    Tendsto (fun n ↦ ∫ p, f p ∂(Rs n : Measure (Omega α))) atTop
      (𝓝 (∫ p, f p ∂(R : Measure (Omega α)))) := by
  obtain ⟨G, B, hG⟩ := exists_continuous_eq hf hC
  rw [integral_congr_ae (hG _ (isLimitPolicy_of_tendsto hlim hRs)).1]
  simp only [fun n ↦ integral_congr_ae (hG _ (hRs n)).1]
  exact Incognita.ProbabilityMeasure.tendsto_integral_of_lintegral_sq_bdd hlim G.continuous
    ((iSup_le fun n ↦ (hG _ (hRs n)).2.1).trans_lt ENNReal.coe_lt_top)

/-- The means of these functions change little under a small translation `𝒯_b`. -/
lemma exists_abs_integral_translate_sub_le (hf : ContinuousOn f {p | p.2 ∈ allocations α})
    (hC : ∀ p : Omega α, p.2 ∈ allocations α → |f p| ≤ C * (1 + ‖p.1‖)) {R : Measure (Omega α)}
    (hR : IsLimitPolicy α R) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b, |∫ p, f p ∂translate α b R - ∫ p, f p ∂R| ≤ ε + D * b ^ 2 := by
  have := hR.isProbabilityMeasure
  have hT := fun b ↦ isLimitPolicy_translate hR b
  have h0 : translate α 0 R = R := ((act_translate.{_, 0} (α := α) 0).1 R hR).2.2.2.1
  -- the translation is continuous at `0`
  have hlim : Tendsto (fun b ↦ ∫ p, f p ∂translate α b R) (𝓝 0) (𝓝 (∫ p, f p ∂R)) := by
    refine tendsto_of_seq_tendsto fun b hb ↦ ?_
    let P : ℝ → ProbabilityMeasure (Omega α) := fun b ↦ ⟨_, (hT b).isProbabilityMeasure⟩
    let P₀ : ProbabilityMeasure (Omega α) := ⟨R, this⟩
    have hP : Tendsto (fun n ↦ P (b n)) atTop (𝓝 (P 0)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro φ
      obtain ⟨M, hM⟩ := hb.norm.bddAbove_range
      have hS : Continuous fun q : ℝ × Omega α ↦ shiftMap α q.1 q.2 := by unfold shiftMap; fun_prop
      have hc : Continuous fun q : ℝ × Omega α ↦
          likelihood α (fun _ ↦ -q.1) q.2 * φ (shiftMap α q.1 q.2) :=
        (by unfold likelihood; fun_prop : Continuous fun q : ℝ × Omega α ↦
          likelihood α (fun _ ↦ -q.1) q.2).mul (φ.continuous.comp hS)
      have hbd : ∀ n, ∫⁻ ω, ENNReal.ofReal ((likelihood α (fun _ ↦ -b n) ω *
          φ (shiftMap α (b n) ω)) ^ 2) ∂R ≤
            ENNReal.ofReal (‖φ‖ ^ 2) * ENNReal.ofReal (Real.exp (∑ _k : α, M ^ 2)) := fun n ↦ by
        calc _ ≤ ∫⁻ ω, ENNReal.ofReal (‖φ‖ ^ 2) *
              ENNReal.ofReal (likelihood α (fun _ ↦ -b n) ω ^ 2) ∂R := lintegral_mono fun ω ↦ by
              rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_comm]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (φ.norm_coe_le_norm _) 2
          _ ≤ _ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine mul_le_mul_right ((lintegral_sq_likelihood_le hR _).trans
                (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Finset.sum_le_sum fun _ _ ↦ ?_)))) _
              rw [neg_sq, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM ⟨n, rfl⟩) 2
      have h := (vitali_weak hc hb (tendsto_const_nhds (x := P₀))
        ((iSup_le hbd).trans_lt (by finiteness))).2
      simpa only [P, P₀, ProbabilityMeasure.coe_mk, integral_translate _ _ φ.continuous] using h
    have h := tendsto_integral_of_continuousOn hf hC hP fun n ↦ hT (b n)
    simpa only [P, ProbabilityMeasure.coe_mk, h0, Function.comp_def] using h
  obtain ⟨G, B, hG⟩ := exists_continuous_eq hf hC
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
  refine ⟨2 * (1 + B) / δ ^ 2, by positivity, fun b ↦ ?_⟩
  rcases lt_or_ge |b| δ with h | h
  · exact (hδ' (by simpa using h)).le.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := abs_le.1 (hG _ (hT b)).2.2.2
    have h2 := abs_le.1 (hG _ hR).2.2.2
    have h3 : 2 * (1 + B : ℝ) ≤ 2 * (1 + B) / δ ^ 2 * b ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : δ ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ hδ.le h 2
      gcongr
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

end Limits

section Restrict

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Measure (Omega α)} {J : Finset α}

/-- A limit policy that pulls no arm outside `J` is a limit policy for the arms of `J`. -/
lemma isLimitPolicy_map_restrictArms (hR : IsLimitPolicy α R) (hJ : J.Nonempty)
    (hz : ∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0) :
    IsLimitPolicy J (R.map (restrictArms J)) := by
  obtain ⟨j₀, hj₀⟩ := hJ
  let f : α → J := fun a ↦ if h : a ∈ J then ⟨a, h⟩ else ⟨j₀, hj₀⟩
  obtain ⟨Φ, -, hΦ, h1, h2⟩ := exists_isLimitPolicy_merge hR f (ε := fun _ ↦ 1) (by simp)
  have hs : ∀ x : α → ℝ, (∀ k ∉ J, x k = 0) → ∀ a : J, ∑ l with f l = a, x l = x a := fun x hx a ↦
    Finset.sum_eq_single_of_mem (a : α) (by simp [f]) fun l hl hla ↦ by
      by_cases h : l ∈ J
      · exact absurd (congrArg Subtype.val (by simpa [f, h] using hl)) hla
      · exact hx l h
  rwa [Measure.map_congr (g := restrictArms J) (by
    filter_upwards [hz, ae_reward_eq_zero_of_clock hR] with p h3 h4
    refine Prod.ext (ContinuousMap.ext fun s ↦ funext fun a ↦ ?_)
      (ContinuousMap.ext fun s ↦ funext fun a ↦ ?_)
    · rw [h1, one_mul, hs (p.1 s) fun k hk ↦ h4 k s (h3 k hk s) s le_rfl]; rfl
    · rw [h2, hs (p.2 s) fun k hk ↦ h3 k hk s]; rfl)] at hΦ

/-- A limit policy for the arms of `J` is a limit policy for all the arms that pulls no arm
outside `J`. -/
lemma exists_map_restrictArms_eq {R' : Measure (Omega J)} (hR' : IsLimitPolicy J R') :
    ∃ R : Measure (Omega α), IsLimitPolicy α R ∧ (∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0) ∧
      R.map (restrictArms J) = R' := by
  obtain ⟨Φ, hΦm, hΦ, h1, h2⟩ := exists_isLimitPolicy_merge hR' (Subtype.val : J → α)
    (ε := fun _ ↦ 1) (by simp)
  refine ⟨_, hΦ, ?_, ?_⟩
  · have hm : MeasurableSet {p : Omega α | ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun r ↦
        isClosed_eq (by fun_prop) continuous_const).measurableSet
    refine (ae_map_iff hΦm.aemeasurable hm).2 (ae_of_all _ fun p k hk r ↦ ?_)
    rw [h2]
    exact Finset.sum_eq_zero fun l hl ↦ absurd ((Finset.mem_filter.1 hl).2 ▸ l.property) hk
  · have hs : ∀ a : J, ({l : J | (l : α) = a} : Finset J) = {a} := fun a ↦ by
      ext l; simp
    rw [Measure.map_map (measurable_restrictArms J) hΦm]
    convert Measure.map_id using 2
    funext p
    refine Prod.ext (ContinuousMap.ext fun s ↦ funext fun a ↦ ?_)
      (ContinuousMap.ext fun s ↦ funext fun a ↦ ?_)
    · change (Φ p).1 s a = p.1 s a; rw [h1, hs]; simp
    · change (Φ p).2 s a = p.2 s a; rw [h2, hs]; simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The payoff of a limit policy that pulls no arm outside `J`**, with all the arms. The numbers
`c_l` do not matter, because the clocks add up to the time and the rewards are centred. -/
lemma localPayoff_map_restrictArms (hR : IsLimitPolicy α R) (hJ : J.Nonempty)
    (hz : ∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0) (v : α → E) (c : α → ℝ) (r : I) :
    localPayoff (fun j : J ↦ v j) r (R.map (restrictArms J)) =
      ∫ p, ∑ k, ∑ l, (⟪v k, v l⟫_ℝ + c l) *
        ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k ∂R := by
  have := hR.isProbabilityMeasure
  have hRJ := isLimitPolicy_map_restrictArms hR hJ hz
  -- the payoff is a continuous function of the paths of the arms of `J`
  let g : Omega J → ℝ := fun p ↦ ∑ k : J, ∑ l : J, ⟪v k, v l⟫_ℝ *
    ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k
  have hg : ContinuousOn g {p | p.2 ∈ allocations J} := continuousOn_finsetSum _ fun k _ ↦
    continuousOn_finsetSum _ fun l _ ↦ (continuousOn_integral_reward_clock r l k).const_mul _
  have hgm : AEStronglyMeasurable g (R.map (restrictArms J)) := by
    have h := hg.mono (t := {p | p.1 0 = 0 ∧ p.2 ∈ allocations J}) fun p hp ↦ hp.2
    have h1 := h.aestronglyMeasurable (μ := R.map (restrictArms J))
      isClosed_setOf_mem_allocations.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hRJ.ae_mem] at h1
  have h1 : localPayoff (fun j : J ↦ v j) r (R.map (restrictArms J)) =
      ∫ p, g p ∂R.map (restrictArms J) :=
    integral_congr_ae (hRJ.ae_mem.mono fun p hp ↦ Finset.sum_congr rfl fun k _ ↦ by
      have : IsFiniteMeasure (clockMeasure p.2 k) :=
        isFiniteMeasure_of_le _ (clockMeasure_le_volume hp.2 k)
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun (l : J) _ ↦ ((by fun_prop : Continuous fun s ↦
        ⟪v k, v l⟫_ℝ * p.1 s l).integrableOn_Icc (a := 0) (b := r)).mono_set
          Set.Ioc_subset_Icc_self]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by
        dsimp only
        rw [real_inner_comm, inner_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_smul_right, mul_comm]))
  have hprod : ∀ l, Integrable (fun p : Omega α ↦ ∫ s in Set.Ioc 0 r, p.1 s l) R := fun l ↦
    (integrable_reward_prod hR l r).integral_prod_left
  have hc : ∫ p : Omega α, (∑ l, c l * ∫ s in Set.Ioc 0 r, p.1 s l) ∂R = 0 := by
    rw [integral_finsetSum _ fun l _ ↦ (hprod l).const_mul _]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_const_mul, integral_integral_swap (f := fun (p : Omega α) (s : I) ↦ p.1 s l)
      (integrable_reward_prod hR l r)]
    simp [integral_coord_eq_zero hR]
  have hgi : Integrable (fun p ↦ g (restrictArms J p)) R := by
    have hb : ∀ p : Omega J, p.2 ∈ allocations J →
        |g p| ≤ (∑ k : J, ∑ l : J, |⟪v k, v l⟫_ℝ|) * (1 + ‖p.1‖) := fun p hp ↦ by
      simp only [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
      rw [abs_mul]
      gcongr
      exact (abs_integral_reward_clock_le hp r l k).trans (by linarith)
    obtain ⟨_, _, h⟩ := exists_continuous_eq hg hb
    exact (h _ hRJ).2.2.1.comp_measurable (measurable_restrictArms J)
  rw [h1, integral_map (measurable_restrictArms J).aemeasurable hgm,
    ← add_zero (∫ p, g (restrictArms J p) ∂R), ← hc,
    ← integral_add hgi (integrable_finsetSum _ fun l _ ↦ (hprod l).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hz, ae_reward_eq_zero_of_clock hR, hR.ae_mem] with p h2 h3 hp
  have h4 : ∀ k ∉ J, clockMeasure p.2 k = 0 := fun k hk ↦ by
    rw [← Measure.measure_univ_eq_zero, clockMeasure_univ hp.2, h2 k hk, ENNReal.ofReal_zero]
  have h5 : ∀ k, ∑ l : J, ⟪v k, v l⟫_ℝ * ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k =
      ∑ l, ⟪v k, v l⟫_ℝ * ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k := fun k ↦ by
    rw [Finset.sum_coe_sort J fun l ↦ ⟪v k, v l⟫_ℝ *
      ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k]
    exact Finset.sum_subset (Finset.subset_univ J) fun l _ hl ↦ by
      simp [fun s ↦ h3 l s (h2 l hl s) s le_rfl]
  have h6 : ∀ l, ∑ k, ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k =
      ∫ s in Set.Ioc 0 r, p.1 s l := fun l ↦
    sum_setIntegral_clock_eq hp.2 (f := fun _ s ↦ p.1 s l) (F := fun s ↦ p.1 s l) (by fun_prop)
      (fun _ ↦ ae_of_all _ fun _ ↦ rfl) r
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_congr rfl fun (k : J) _ ↦ h5 k).trans ((Finset.sum_coe_sort J fun k ↦
      ∑ l, ⟪v k, v l⟫_ℝ * ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k).trans
        (Finset.sum_subset (Finset.subset_univ J) fun k _ hk ↦ by simp [h4 k hk]))
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum, h6]

end Restrict

end Incognita.P017
