/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.GuardTilt
public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
public import Mathlib.MeasureTheory.Measure.Support

/-! # P019, `prop:guards`(c): guards and fragility of the exponential families

The laws are `P_θ = ρ.expFamily id θ`, for `θ` in an open interval `Θ`; `ψ = cgf id ρ` is the
log-partition function, `ψ'(θ)` is the mean of `P_θ`, and
`KL(P_θ, P_θ') = ψ(θ') - ψ(θ) - ψ'(θ) (θ' - θ)`.

* The guards are those of `Incognita/P019/GuardTilt.lean`: a tilt of `P_θ` is in the family, and a
  continuous function of the parameter is a measurable function of the mean (`exists_weight`). The
  weight is `1` for the guard, `1 + θ - inf Θ` if `Θ` is bounded below, and
  `1 + ψ(θ) - θ y₀ - log ρ{y₀}` if the support of `ρ` has the least element `y₀`, which is an atom.
* If `Θ` is not bounded below and there is no such atom, `KL(P_θ, P_θ₁)` is larger than any multiple
  of `1 + m(P_θ₁) - m(P_θ)` as `θ → -∞` (`exists_forall_mul_le_klDiv`); this is why the family is
  fragile (`isFragile_expFamily`).
* `guard_exp_family`: the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

variable {ρ : Measure ℝ} {Θ : Set ℝ}

/-- A continuous function of the natural parameter is a measurable function of the mean, continuous
at the means of the family. -/
lemma exists_weight (hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c) {g : ℝ → ℝ}
    (hg : ContinuousOn g (interior (integrableExpSet id ρ))) : ∃ q : ℝ → ℝ, Measurable q ∧
      ∀ θ ∈ interior (integrableExpSet id ρ), ContinuousAt q (deriv (cgf id ρ) θ) ∧
        q (deriv (cgf id ρ) θ) = g θ := by
  classical
  have hopen := Measure.isOpen_expFamilyMeans hρ
  have hcont : ContinuousOn (fun x ↦ g (ρ.natParam id x)) (ρ.expFamilyMeans id) :=
    hg.comp (Measure.continuousOn_natParam hρ)
      fun _ hx ↦ Measure.natParam_mem_interior_integrableExpSet hx
  refine ⟨(ρ.expFamilyMeans id).piecewise (fun x ↦ g (ρ.natParam id x)) fun _ ↦ 0,
    hcont.measurable_piecewise continuousOn_const hopen.measurableSet, fun θ hθ ↦ ?_⟩
  have hmem := Measure.deriv_cgf_mem_expFamilyMeans hθ
  refine ⟨(hcont.continuousAt (hopen.mem_nhds hmem)).congr ?_, ?_⟩
  · filter_upwards [hopen.mem_nhds hmem] with x hx
    rw [Set.piecewise_eq_of_mem _ _ _ hx]
  · rw [Set.piecewise_eq_of_mem _ _ _ hmem, Measure.natParam_deriv_cgf hρ hθ]

/-- If `θ x ≤ θ y` for every `y ∈ S`, then `ψ(θ) ≥ log ρ(S) + θ x`. -/
lemma log_measureReal_add_mul_le_cgf {S : Set ℝ} (hS : 0 < ρ S) {θ x : ℝ}
    (hθ : θ ∈ integrableExpSet id ρ) (h : ∀ y ∈ S, θ * x ≤ θ * y) :
    Real.log (ρ.real S) + θ * x ≤ cgf id ρ θ := by
  have hsub : S ⊆ {y | Real.exp (θ * x) ≤ Real.exp (θ * id y)} :=
    fun y hy ↦ Real.exp_le_exp.2 (h y hy)
  have hfin : ρ {y | Real.exp (θ * x) ≤ Real.exp (θ * id y)} < ∞ :=
    Integrable.measure_ge_lt_top hθ (Real.exp_pos _)
  have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun y ↦ (Real.exp_pos (θ * id y)).le) hθ
    (Real.exp (θ * x))
  have h2 : 0 < ρ.real S := ENNReal.toReal_pos hS.ne' ((measure_mono hsub).trans_lt hfin).ne
  have h3 : Real.exp (θ * x) * ρ.real S ≤ mgf id ρ θ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin.ne) (Real.exp_pos _).le).trans h1
  rw [cgf, Real.le_log_iff_exp_le ((mul_pos (Real.exp_pos _) h2).trans_le h3), Real.exp_add,
    Real.exp_log h2, mul_comm]
  exact h3

/-- In an exponential family, `𝒦(P_θ, m(P_θ')) = ψ(θ') - ψ(θ) - ψ'(θ) (θ' - θ)` if
`m(P_θ) < m(P_θ')`. -/
lemma dInf_expFamily [NeZero ρ] (hΘ : IsOpen Θ) (hΘ' : Θ.OrdConnected)
    (hsub : Θ ⊆ integrableExpSet id ρ) {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (h : deriv (cgf id ρ) θ < deriv (cgf id ρ) θ') :
    dInf (ρ.expFamily id '' Θ) (ρ.expFamily id θ) (ρ.expFamily id θ')[id] =
      ENNReal.ofReal (cgf id ρ θ' - cgf id ρ θ - deriv (cgf id ρ) θ * (θ' - θ)) := by
  have hint : Θ ⊆ interior (integrableExpSet id ρ) := interior_maximal hsub hΘ
  rw [← Measure.integral_expFamily (hint hθ), ← Measure.integral_expFamily (hint hθ')] at h
  rw [(isRegularPair_expFamily hΘ hΘ' hsub ⟨θ, hθ, rfl⟩ ⟨θ', hθ', rfl⟩ h).2,
    Measure.klDiv_expFamily (hint hθ) (hsub hθ')]

/-- The weighted statistics are guards of an exponential family, and strong guards for a weight `g`
with `KL(P_θ, P_θ₁) < g(θ₁) (1 + m(P_θ₁) - m(P_θ))`. -/
lemma exists_guard_expFamily (hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c) (hΘ : IsOpen Θ)
    (hΘ' : Θ.OrdConnected) (hsub : Θ ⊆ integrableExpSet id ρ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (interior (integrableExpSet id ρ))) (hg0 : ∀ θ ∈ Θ, 0 < g θ) :
    ∃ Ψ : TwoSampleStatistic, IsGuard (ρ.expFamily id '' Θ) Ψ ∧
      ((∀ θ ∈ Θ, ∀ θ₁ ∈ Θ, θ < θ₁ → deriv (cgf id ρ) θ < deriv (cgf id ρ) θ₁ →
        cgf id ρ θ₁ - cgf id ρ θ - deriv (cgf id ρ) θ * (θ₁ - θ) <
          g θ₁ * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) θ)) →
        IsStrongGuard (ρ.expFamily id '' Θ) Ψ) := by
  have : NeZero ρ := ⟨by rintro rfl; exact hρ 0 (by simp [EventuallyEq])⟩
  have hint : Θ ⊆ interior (integrableExpSet id ρ) := interior_maximal hsub hΘ
  obtain ⟨q, hqm, hq⟩ := exists_weight hρ hg
  obtain ⟨Ψ, hΨ⟩ := exists_weightedStatistic hqm
  have hF : ∀ P ∈ ρ.expFamily id '' Θ, IsProbabilityMeasure P ∧
      0 ∈ interior (integrableExpSet id P) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨Measure.isProbabilityMeasure_expFamily (hsub hθ),
      Measure.zero_mem_interior_integrableExpSet_expFamily (hint hθ)⟩
  have hqF : ∀ Q ∈ ρ.expFamily id '' Θ, ContinuousAt q Q[id] ∧ 0 < q Q[id] := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Measure.integral_expFamily (hint hθ)]
    exact ⟨(hq θ (hint hθ)).1, (hq θ (hint hθ)).2 ▸ hg0 θ hθ⟩
  have htilt : ∀ R ∈ ρ.expFamily id '' Θ, ∀ᶠ t in 𝓝 (0 : ℝ),
      R.expFamily id t ∈ ρ.expFamily id '' Θ := by
    rintro _ ⟨θ, hθ, rfl⟩
    have h : Tendsto (fun t : ℝ ↦ θ + t) (𝓝 0) (𝓝 θ) := by
      simpa using (continuous_const_add θ).tendsto 0
    filter_upwards [h (hΘ.mem_nhds hθ)] with t ht
    exact ⟨θ + t, ht, (Measure.expFamily_expFamily (hsub hθ) t).symm⟩
  refine ⟨Ψ, isGuard_weighted hΨ hF hqF (fun P hP Q hQ h ↦ ?_) htilt, fun hlt ↦
    isStrongGuard_weighted hΨ hF hqF htilt ?_⟩
  · exact (isRegularPair_expFamily hΘ hΘ' hsub hP hQ h).1.dInf_ne_top
  · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ₁, hθ₁, rfl⟩ h
    rw [Measure.integral_expFamily (hint hθ), Measure.integral_expFamily (hint hθ₁)] at h
    have hθθ : θ < θ₁ := ((strictMonoOn_deriv_cgf hρ).lt_iff_lt (hint hθ) (hint hθ₁)).1 h
    have h1 := hlt θ hθ θ₁ hθ₁ hθθ h
    rw [dInf_expFamily hΘ hΘ' hsub hθ hθ₁ h, Measure.integral_expFamily (hint hθ),
      Measure.integral_expFamily (hint hθ₁), (hq θ₁ (hint hθ₁)).2]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hg0 θ₁ hθ₁) (by linarith))).2 h1

/-- If `m(P_θ) ≥ L` for every `θ ≤ θ₁`, the measure `ρ` does not charge `(-∞, L)`. -/
lemma le_of_mem_support_of_le_deriv_cgf {θ₁ L : ℝ}
    (hint : Set.Iic θ₁ ⊆ interior (integrableExpSet id ρ))
    (hL : ∀ θ ≤ θ₁, L ≤ deriv (cgf id ρ) θ) {y : ℝ} (hy : y ∈ ρ.support) : L ≤ y := by
  by_contra! hlt
  obtain ⟨x, hyx, hxL⟩ := exists_between hlt
  have hpos : 0 < ρ (Set.Iic x) := (Measure.mem_support_iff_forall y).1 hy _ (Iic_mem_nhds hyx)
  set a := Real.log (ρ.real (Set.Iic x))
  -- a very negative parameter
  set θ := min (min θ₁ 0) ((a + L * θ₁ - cgf id ρ θ₁ - 1) / (L - x))
  have h1 : θ ≤ θ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h0 : θ ≤ 0 := (min_le_left _ _).trans (min_le_right _ _)
  have h2 : θ * (L - x) ≤ a + L * θ₁ - cgf id ρ θ₁ - 1 :=
    (le_div_iff₀ (sub_pos.2 hxL)).1 (min_le_right _ _)
  have h3 := log_measureReal_add_mul_le_cgf hpos (interior_subset (hint h1)) (x := x)
    fun y hy ↦ mul_le_mul_of_nonpos_left hy h0
  have h4 := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hint h1)
    (interior_subset (hint (Set.mem_Iic.2 le_rfl)))
  have h5 : L * (θ₁ - θ) ≤ deriv (cgf id ρ) θ * (θ₁ - θ) :=
    mul_le_mul_of_nonneg_right (hL θ h1) (sub_nonneg.2 h1)
  linarith

/-- If `ρ` is carried by `[L, ∞)` and `ψ(θ) - θ L` is bounded below as `θ → -∞`, then `L` is an atom
of `ρ`: `∫ e^{θ (y - L)} dρ` tends to `ρ{L}`. -/
lemma measure_singleton_pos_of_le_cgf {θ₁ L c : ℝ} (hint : Set.Iic θ₁ ⊆ integrableExpSet id ρ)
    (hρL : ∀ᵐ y ∂ρ, L ≤ y) (hρ0 : ρ ≠ 0) (hc : ∀ θ < θ₁, c ≤ cgf id ρ θ - θ * L) :
    0 < ρ {L} := by
  have hθ (n : ℕ) : θ₁ - n ≤ θ₁ := by simp
  have hexp (θ y : ℝ) : Real.exp (θ * (y - L)) = Real.exp (θ * y) * Real.exp (-(θ * L)) := by
    rw [← Real.exp_add]
    ring_nf
  have hi (θ : ℝ) (h : θ ≤ θ₁) : Integrable (fun y ↦ Real.exp (θ * (y - L))) ρ := by
    simp_rw [hexp]
    exact Integrable.mul_const (hint h) _
  have hlim : Tendsto (fun n : ℕ ↦ ∫ y, Real.exp ((θ₁ - n) * (y - L)) ∂ρ) atTop
      (𝓝 (∫ y, ({L} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ Real.exp (θ₁ * (y - L)))
      (fun n ↦ (hi _ (hθ n)).aestronglyMeasurable) (hi _ le_rfl) (fun n ↦ ?_) ?_
    · filter_upwards [hρL] with y hy
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hθ n) (sub_nonneg.2 hy))
    · filter_upwards [hρL] with y hy
      rcases hy.eq_or_lt with rfl | hlt
      · simp
      · rw [Set.indicator_of_notMem (by simpa using hlt.ne')]
        refine Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const (sub_pos.2 hlt) ?_)
        exact tendsto_atBot_add_const_left _ _
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  rw [integral_indicator_const _ (measurableSet_singleton L), smul_eq_mul, mul_one] at hlim
  have hge : Real.exp c ≤ ρ.real {L} := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := hint (hθ n)
    simp_rw [hexp]
    rw [integral_mul_const]
    have : NeZero ρ := ⟨hρ0⟩
    have h2 : ∫ y, Real.exp ((θ₁ - n) * y) ∂ρ = Real.exp (cgf id ρ (θ₁ - n)) :=
      (Real.exp_log (mgf_pos' hρ0 h1)).symm
    rw [h2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hc (θ₁ - n) (by linarith)])
  exact (ENNReal.toReal_pos_iff.1 ((Real.exp_pos c).trans_le hge)).1

/-- **The divergence at the end `-∞` of the parameters** [INC-P019, proof of Proposition
`prop:guards`(c)]: if the parameters are not bounded below, and if the support of `ρ` has no least
element that is an atom, then `KL(P_θ, P_θ₁) ≥ A (1 + m(P_θ₁) - m(P_θ))` for every `θ` small
enough, for every `A`. -/
lemma exists_forall_mul_le_klDiv (hρ0 : ρ ≠ 0) {θ₁ : ℝ}
    (hint : Set.Iic θ₁ ⊆ interior (integrableExpSet id ρ))
    (hatom : ¬ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) {A : ℝ} (hA : 0 ≤ A) :
    ∃ θ₀ ≤ θ₁, ∀ θ ≤ θ₀, A * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) θ) ≤
      cgf id ρ θ₁ - cgf id ρ θ - deriv (cgf id ρ) θ * (θ₁ - θ) := by
  have hmono {θ θ' : ℝ} (h : θ ≤ θ') (h' : θ' ≤ θ₁) :
      deriv (cgf id ρ) θ ≤ deriv (cgf id ρ) θ' :=
    monotoneOn_deriv_cgf (hint (h.trans h')) (hint h') h
  have htan {θ θ' : ℝ} (h : θ ≤ θ₁) (h' : θ' ≤ θ₁) :
      cgf id ρ θ + deriv (cgf id ρ) θ * (θ' - θ) ≤ cgf id ρ θ' :=
    Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hint h) (interior_subset (hint h'))
  by_cases hbdd : BddBelow (deriv (cgf id ρ) '' Set.Iic θ₁)
  · set L := sInf (deriv (cgf id ρ) '' Set.Iic θ₁) with hLdef
    have hL (θ : ℝ) (h : θ ≤ θ₁) : L ≤ deriv (cgf id ρ) θ := csInf_le hbdd ⟨θ, h, rfl⟩
    set M := A * (1 + deriv (cgf id ρ) θ₁ - L) with hM
    -- the divergence is not bounded
    obtain ⟨θ₀, h0, hθ₀⟩ : ∃ θ₀ ≤ θ₁,
        M ≤ cgf id ρ θ₁ - cgf id ρ θ₀ - deriv (cgf id ρ) θ₀ * (θ₁ - θ₀) := by
      by_contra! hlt
      have hLρ (y : ℝ) (hy : y ∈ ρ.support) : L ≤ y := le_of_mem_support_of_le_deriv_cgf hint hL hy
      have hpos : 0 < ρ {L} := by
        refine measure_singleton_pos_of_le_cgf (c := cgf id ρ θ₁ - θ₁ * L - M)
          (hint.trans interior_subset) ?_ hρ0 fun θ hθ ↦ ?_
        · filter_upwards [Measure.support_mem_ae (μ := ρ)] with y hy using hLρ y hy
        · have h1 : (cgf id ρ θ₁ - cgf id ρ θ - M) / (θ₁ - θ) ≤ L := by
            refine le_csInf ⟨_, θ₁, le_rfl, rfl⟩ ?_
            rintro _ ⟨θ', h', rfl⟩
            rw [div_le_iff₀ (sub_pos.2 hθ)]
            have h2 := htan h' hθ.le
            have h3 := hlt θ' h'
            linarith
          rw [div_le_iff₀ (sub_pos.2 hθ)] at h1
          linarith
      refine hatom ⟨L, ⟨(Measure.mem_support_iff_forall L).2 fun U hU ↦ ?_, hLρ⟩, hpos⟩
      exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))
    refine ⟨θ₀, h0, fun θ hθ ↦ ?_⟩
    have h1 : A * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) θ) ≤ M := by
      have := hL θ (hθ.trans h0)
      rw [hM]
      gcongr
    have h2 := htan (hθ.trans h0) h0
    have h3 : 0 ≤ (θ₁ - θ₀) * (deriv (cgf id ρ) θ₀ - deriv (cgf id ρ) θ) :=
      mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 (hmono hθ h0))
    linarith
  · set θ' := θ₁ - (A + 1) with hθ'
    have h' : θ' ≤ θ₁ := by linarith
    obtain ⟨_, ⟨θ₂, h2, rfl⟩, hlt⟩ := not_bddBelow_iff.1 hbdd
      ((A + 1) * deriv (cgf id ρ) θ' - A * (1 + deriv (cgf id ρ) θ₁))
    refine ⟨min θ' θ₂, (min_le_left _ _).trans h', fun θ hθ ↦ ?_⟩
    have h3 : θ ≤ θ' := hθ.trans (min_le_left _ _)
    have h4 := hmono (hθ.trans (min_le_right _ _)) h2
    have h5 := htan (h3.trans h') h'
    have h6 := htan h' le_rfl
    have h7 : θ₁ - θ' = A + 1 := by rw [hθ']; ring
    have h8 : deriv (cgf id ρ) θ * (θ₁ - θ) =
        deriv (cgf id ρ) θ * (θ' - θ) + deriv (cgf id ρ) θ * (A + 1) := by rw [← h7]; ring
    rw [h7] at h6
    linarith

/-- An exponential family whose parameters are not bounded below is fragile, if the support of `ρ`
has no least element that is an atom [INC-P019, proof of Proposition `prop:guards`(c)]: `Q = G` is
`P_θ₁`, and `P_i` is `P_θ` for `θ = θ₁ - 1 - i`. -/
lemma isFragile_expFamily (hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c) (hΘ : IsOpen Θ)
    (hΘ' : Θ.OrdConnected) (hΘ₀ : Θ.Nonempty) (hsub : Θ ⊆ integrableExpSet id ρ)
    (hbdd : ¬ BddBelow Θ) (hatom : ¬ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) :
    IsFragile (ρ.expFamily id '' Θ) := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; exact hρ 0 (by simp [EventuallyEq])
  have : NeZero ρ := ⟨hρ0⟩
  have hint : Θ ⊆ interior (integrableExpSet id ρ) := interior_maximal hsub hΘ
  obtain ⟨θ₁, hθ₁⟩ := hΘ₀
  obtain ⟨θp, hp, hθp⟩ : ∃ θp, θ₁ < θp ∧ θp ∈ Θ :=
    (((hΘ.eventually_mem hθ₁).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi θ₁))).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  have hIic : Set.Iic θ₁ ⊆ Θ := fun θ hθ ↦ by
    obtain ⟨θ', h', hlt⟩ := not_bddBelow_iff.1 hbdd θ
    exact hΘ'.out h' hθ₁ ⟨hlt.le, hθ⟩
  have hmean (θ : ℝ) (hθ : θ ∈ Θ) : (ρ.expFamily id θ)[id] = deriv (cgf id ρ) θ :=
    Measure.integral_expFamily (hint hθ)
  have hmono {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (h : θ < θ') :
      deriv (cgf id ρ) θ < deriv (cgf id ρ) θ' := strictMonoOn_deriv_cgf hρ (hint hθ) (hint hθ') h
  have hkl (θ : ℝ) (hθ : θ ∈ Θ) (θ' : ℝ) (hθ' : θ' ∈ Θ) :=
    Measure.klDiv_expFamily (hint hθ) (hsub hθ')
  set θ : ℕ → ℝ := fun i ↦ θ₁ - 1 - i with hθdef
  have hlt (i : ℕ) : θ i < θ₁ := by
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    simp only [hθdef]
    linarith
  have hθ (i : ℕ) : θ i ∈ Θ := hIic (hlt i).le
  have hm (i : ℕ) := hmono (hθ i) hθ₁ (hlt i)
  set d : ℕ → ℝ := fun i ↦
    cgf id ρ θ₁ - cgf id ρ (θ i) - deriv (cgf id ρ) (θ i) * (θ₁ - θ i) with hd
  have hdInf (i : ℕ) : dInf (ρ.expFamily id '' Θ) (ρ.expFamily id (θ i)) (ρ.expFamily id θ₁)[id] =
      ENNReal.ofReal (d i) := dInf_expFamily hΘ hΘ' hsub (hθ i) hθ₁ (hm i)
  have hkey (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ i in atTop,
      A * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) (θ i)) ≤ d i := by
    obtain ⟨θ₀, -, h⟩ := exists_forall_mul_le_klDiv hρ0 (hIic.trans hint) hatom hA
    obtain ⟨N, hN⟩ := exists_nat_ge (θ₁ - 1 - θ₀)
    filter_upwards [eventually_ge_atTop N] with i hi
    have hi' : (N : ℝ) ≤ i := by exact_mod_cast hi
    exact h (θ i) (by simp only [hθdef]; linarith)
  have hratio (ϑ : ℝ) (hϑ : ϑ ∈ Θ) : limsup (fun i ↦ klDiv (ρ.expFamily id (θ i))
      (ρ.expFamily id ϑ) / dInf (ρ.expFamily id '' Θ) (ρ.expFamily id (θ i))
        (ρ.expFamily id θ₁)[id]) atTop ≤ 1 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ limsup_le_of_le (by isBoundedDefault) ?_
    have hε' : (0 : ℝ) < ε := hε
    set B := cgf id ρ ϑ - cgf id ρ θ₁ - deriv (cgf id ρ) θ₁ * (ϑ - θ₁) with hB
    have hB0 : 0 ≤ B := by
      linarith [Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hint hθ₁) (hsub hϑ)]
    filter_upwards [hkey ((B + |ϑ - θ₁|) / ε) (by positivity)] with i hi
    have hmi := hm i
    rw [hdInf i, hkl _ (hθ i) _ hϑ]
    refine ENNReal.div_le_of_le_mul ?_
    have h1 : (1 : ℝ≥0∞) + ε = ENNReal.ofReal (1 + ε) := by
      rw [ENNReal.ofReal_add zero_le_one hε'.le, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hε'] at hi
    have h2 : (ϑ - θ₁) * (deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) (θ i)) ≤
        |ϑ - θ₁| * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) (θ i)) :=
      mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
    have h3 : B * 1 ≤ B * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) (θ i)) :=
      mul_le_mul_of_nonneg_left (by linarith) hB0
    have h4 : cgf id ρ ϑ - cgf id ρ (θ i) - deriv (cgf id ρ) (θ i) * (ϑ - θ i) =
        d i + B + (ϑ - θ₁) * (deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) (θ i)) := by
      rw [hB, hd]
      ring
    rw [h4]
    linarith
  refine ⟨_, ⟨θ₁, hθ₁, rfl⟩, _, ⟨θ 0, hθ 0, rfl⟩, _, ⟨θp, hθp, rfl⟩, ?_, ?_,
    ⟨ρ.expFamily id θ₁, Measure.isProbabilityMeasure_expFamily (hsub hθ₁), ?_, ?_⟩,
    fun i ↦ ρ.expFamily id (θ i), fun i ↦ ⟨⟨θ i, hθ i, rfl⟩, ?_, ?_⟩, ?_, hratio _ (hθ 0),
    hratio _ hθp⟩
  · rw [hmean _ (hθ 0), hmean _ hθ₁]
    exact hm 0
  · rw [hmean _ hθp, hmean _ hθ₁]
    exact hmono hθ₁ hθp hp
  · rw [hkl _ hθ₁ _ (hθ 0)]
    exact ENNReal.ofReal_ne_top
  · rw [hkl _ hθ₁ _ hθp]
    exact ENNReal.ofReal_ne_top
  · rw [hmean _ (hθ i), hmean _ hθ₁]
    exact hm i
  · rw [hdInf i]
    exact ENNReal.ofReal_ne_top
  · simp_rw [hdInf]
    refine ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop.2 fun b ↦ ?_)
    filter_upwards [hkey |b| (abs_nonneg b)] with i hi
    have h1 : |b| * 1 ≤ |b| * (1 + deriv (cgf id ρ) θ₁ - deriv (cgf id ρ) (θ i)) :=
      mul_le_mul_of_nonneg_left (by linarith [hm i]) (abs_nonneg b)
    linarith [le_abs_self b]

/-- [INC-P019, Proposition `prop:guards`(c)] An exponential family `{P_θ : θ ∈ Θ}`, for an open
interval `Θ`, has a guard. It has a strong guard if `inf Θ > -∞`, or if the support of `ρ` has a
smallest element and this element is an atom of `ρ`; it is fragile otherwise. -/
theorem guard_exp_family {ρ : Measure ℝ}
    (hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c) {Θ : Set ℝ} (hΘ : IsOpen Θ) (hΘ' : Θ.OrdConnected)
    (hΘ₀ : Θ.Nonempty) (hint : Θ ⊆ integrableExpSet id ρ) :
    (∃ Ψ : TwoSampleStatistic, IsGuard (ρ.expFamily id '' Θ) Ψ) ∧
      ((BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
        ∃ Ψ : TwoSampleStatistic, IsStrongGuard (ρ.expFamily id '' Θ) Ψ) ∧
      (¬ (BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
        IsFragile (ρ.expFamily id '' Θ)) := by
  have hint' : Θ ⊆ interior (integrableExpSet id ρ) := interior_maximal hint hΘ
  have hψ : ContinuousOn (cgf id ρ) (interior (integrableExpSet id ρ)) :=
    analyticOnNhd_cgf.continuousOn
  refine ⟨?_, ?_, fun h ↦ isFragile_expFamily hρ hΘ hΘ' hΘ₀ hint (fun h' ↦ h (Or.inl h'))
    fun h' ↦ h (Or.inr h')⟩
  · obtain ⟨Ψ, hΨ, -⟩ := exists_guard_expFamily hρ hΘ hΘ' hint (g := fun _ ↦ 1) continuousOn_const
      fun _ _ ↦ one_pos
    exact ⟨Ψ, hΨ⟩
  · rintro (hbdd | ⟨y₀, hy₀, hpos⟩)
    · have hlow (θ : ℝ) (hθ : θ ∈ Θ) : sInf Θ ≤ θ := csInf_le hbdd hθ
      obtain ⟨Ψ, -, hΨ⟩ := exists_guard_expFamily hρ hΘ hΘ' hint (g := fun θ ↦ 1 + (θ - sInf Θ))
        (by fun_prop) fun θ hθ ↦ by linarith [hlow θ hθ]
      refine ⟨Ψ, hΨ fun θ hθ θ₁ hθ₁ _ h ↦ ?_⟩
      have h1 := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hint' hθ₁) (hint hθ)
      have h2 := hlow θ hθ
      have h3 := hlow θ₁ hθ₁
      nlinarith
    · have : NeZero ρ := ⟨by rintro rfl; exact hρ 0 (by simp [EventuallyEq])⟩
      have hle (θ : ℝ) (hθ : θ ∈ Θ) : Real.log (ρ.real {y₀}) + θ * y₀ ≤ cgf id ρ θ :=
        log_measureReal_add_mul_le_cgf hpos (hint hθ) (by rintro y rfl; exact le_rfl)
      have hmean (θ : ℝ) (hθ : θ ∈ Θ) : y₀ ≤ deriv (cgf id ρ) θ := by
        have := Measure.isProbabilityMeasure_expFamily (hint hθ)
        rw [← Measure.integral_expFamily (hint' hθ)]
        have h1 : ∀ᵐ y ∂(ρ.expFamily id θ), y₀ ≤ id y := by
          refine (Measure.expFamily_absolutelyContinuous ρ id θ).ae_le ?_
          filter_upwards [Measure.support_mem_ae (μ := ρ)] with y hy using hy₀.2 hy
        simpa using integral_mono_ae (integrable_const y₀)
          (Measure.integrable_expFamily (hint' hθ)) h1
      obtain ⟨Ψ, -, hΨ⟩ := exists_guard_expFamily hρ hΘ hΘ' hint
        (g := fun θ ↦ 1 + (cgf id ρ θ - θ * y₀ - Real.log (ρ.real {y₀}))) (by fun_prop)
        fun θ hθ ↦ by linarith [hle θ hθ]
      refine ⟨Ψ, hΨ fun θ hθ θ₁ hθ₁ hlt h ↦ ?_⟩
      have h1 := hle θ hθ
      have h2 := hle θ₁ hθ₁
      have h3 : 0 ≤ (θ₁ - θ) * (deriv (cgf id ρ) θ - y₀) :=
        mul_nonneg (by linarith) (sub_nonneg.2 (hmean θ hθ))
      nlinarith

end Incognita.P019
