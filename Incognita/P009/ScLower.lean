/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Measure.NullSections
public import Incognita.P009.Continuity
public import Incognita.P009.LowerAnytime
public import Incognita.P009.PriceThresholds

/-! # P009, `thm:sc`(i), (ii): the pointwise bound holds on a null and meagre set only

Proofs of the frozen statements `sc_lower_null` and `sc_lower_null_anytime` [INC-P009, Theorem
`thm:sc`(i), (ii)], with exactly their types. The instances with the pointwise bound are covered by
sets `𝒪 ∩ Z_q`, `𝒪` open and `Z_q` closed, where the bound holds with the constant `q` from the
round `q` on. By `eventually_sc_abandon`, a section of positive measure (only the parameter of `a`
moves) would make the learner abandon `a` where it is optimal by a gap `≍ 1 / log T`, which costs
the other arms more than the class `𝒮_C` allows. An anytime learner is a constant family.
-/

@[expose] public section

open MeasureTheory Learning Bandits Set Filter Topology

open ProbabilityTheory (cgf integrableExpSet IsMarkovKernel analyticOnNhd_cgf)

open Function (update)

namespace Incognita.P009

open StochasticBandits ArrayModel

/-- [INC-P009, proof of Theorem `thm:sc`(i), Step 2] The set `S` of gaps, its segment `[u₀, u₁]` and
the window, for a section `Y` of positive measure below the best parameter `m`. -/
lemma exists_segment_of_volume_ne_zero {A' Y : Set ℝ} {m : ℝ} (hA'o : IsOpen A')
    (hA'c : A'.OrdConnected) (hm : m ∈ A') (hYm : MeasurableSet Y) (hY : Y ⊆ A' ∩ Iio m)
    (h : volume Y ≠ 0) :
    ∃ u₀ u₁ ε h₀ : ℝ, ∃ S : Set ℝ, 0 < u₀ ∧ u₀ < u₁ ∧ ε ∈ Ioc 0 1 ∧ 0 < h₀ ∧
      Icc (m - (1 + ε) * u₁) (m + h₀) ⊆ A' ∧ MeasurableSet S ∧ S ⊆ Icc u₀ u₁ ∧
      0 < ∫ u in S, u⁻¹ ∧ ∀ u ∈ S, m - u ∈ Y := by
  obtain ⟨x, hx, hpos⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure h
  obtain ⟨ρ, hρ, hρA⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hA'o.inter isOpen_Iio).mem_nhds (hY hx))
  obtain ⟨h₀, hh₀, hhA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hA'o.mem_nhds hm)
  rw [Real.closedBall_eq_Icc] at hρA hhA
  have hρm : x + ρ < m := (hρA (right_mem_Icc.2 (by linarith))).2
  have hu₁ : 0 < m - x + ρ / 2 := by linarith
  have hI : MeasurableSet (Y ∩ Icc (x - ρ / 2) (x + ρ / 2)) := hYm.inter measurableSet_Icc
  have hSI : (fun u ↦ m - u) ⁻¹' (Y ∩ Icc (x - ρ / 2) (x + ρ / 2)) ⊆
      Icc (m - x - ρ / 2) (m - x + ρ / 2) := fun u hu ↦
    ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩
  have hSm := hI.preimage (measurable_const_sub m)
  refine ⟨m - x - ρ / 2, m - x + ρ / 2, ρ / 2 / (m - x + ρ / 2), h₀, _, by linarith, by linarith,
    ⟨by positivity, (div_le_one hu₁).2 (by linarith)⟩, hh₀, ?_, hSm, hSI, ?_, fun u hu ↦ hu.1⟩
  · rw [show m - (1 + ρ / 2 / (m - x + ρ / 2)) * (m - x + ρ / 2) = x - ρ by
      rw [add_mul, div_mul_cancel₀ _ hu₁.ne']; ring]
    exact hA'c.out (hρA (left_mem_Icc.2 (by linarith))).1 (hhA (right_mem_Icc.2 (by linarith)))
  · have hSu : ∀ u ∈ Icc (m - x - ρ / 2) (m - x + ρ / 2), 0 < u := fun u hu ↦ by linarith [hu.1]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [inter_eq_right.2 fun u hu ↦ (inv_pos.2 (hSu u (hSI hu))).ne',
        (Measure.measurePreserving_sub_left volume m).measure_preimage hI.nullMeasurableSet]
      exact hpos _ (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith))))
    · exact (ae_restrict_mem hSm).mono fun u hu ↦ (inv_pos.2 (hSu u (hSI hu))).le
    · exact (continuousOn_inv₀.mono fun u hu ↦ (hSu u hu).ne').integrableOn_Icc.mono_set hSI

variable {α : Type*} [Finite α] [Nontrivial α]

/-- The best parameter of an instance is a continuous function of the instance. -/
lemma continuous_iSup_apply : Continuous fun θ : α → ℝ ↦ ⨆ k, θ k := by
  have := Fintype.ofFinite α
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun k _ ↦ continuous_apply k

variable [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {𝔪 : Measure ℝ}
  [SigmaFinite 𝔪] [NeZero 𝔪]

/-- [INC-P009, proof of Theorem `thm:sc`(i), Steps 1 and 6] On `Θ^K`, the pointwise bound with one
constant, at every round `T ≥ q`, defines a closed set (`lem:continuity`). -/
lemma exists_isClosed_pointwise (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (π : ℕ → Algorithm Unit α ℝ) (a : α) (b : ℕ → ℝ) (q : ℕ) :
    ∃ Z : Set (α → ℝ), IsClosed Z ∧ ∀ θ, (∀ k, θ k ∈ interior (integrableExpSet id 𝔪)) →
      (θ ∈ Z ↔ ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ T, q ≤ T →
        (InformationTheory.klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id (⨆ k, θ k))).toReal *
          ∫ ω, (pullCount IT.action a T ω : ℝ)
            ∂(trajMeasure (π T) (Environment.bandit (expFamilyBandit 𝔪 θ))) ≤ b T) := by
  let p : (α → ℝ) → Prop := fun θ ↦ ∀ k, θ k ∈ interior (integrableExpSet id 𝔪)
  have hM (θ : Subtype p) : IsMarkovKernel (expFamilyBandit 𝔪 θ.val) :=
    isMarkovKernel_expFamilyBandit fun j ↦ interior_subset (θ.property j)
  have hsup (θ : Subtype p) : (⨆ k, θ.val k) ∈ interior (integrableExpSet id 𝔪) := by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := θ.val)
    exact hj ▸ θ.property j
  have hI : Continuous fun θ : Subtype p ↦ (InformationTheory.klDiv (𝔪.expFamily id (θ.val a))
      (𝔪.expFamily id (⨆ k, θ.val k))).toReal := by
    simp_rw [fun θ : Subtype p ↦
      Measure.toReal_klDiv_expFamily (θ.property a) (interior_subset (hsup θ))]
    have h1 := (continuous_apply a).comp (continuous_subtypeVal (p := p))
    have h2 := continuous_iSup_apply.comp (continuous_subtypeVal (p := p))
    have h3 : ContinuousOn (cgf id 𝔪) (interior (integrableExpSet id 𝔪)) :=
      analyticOnNhd_cgf.continuousOn
    exact ((h3.comp_continuous h2 hsup).sub (h3.comp_continuous h1 fun θ ↦ θ.property a)).sub
      ((analyticOnNhd_cgf.deriv.continuousOn.comp_continuous h1 fun θ ↦ θ.property a).mul
        (h2.sub h1))
  have hcl : IsClosed (⋂ T, ⋂ _ : q ≤ T, {θ : Subtype p | (InformationTheory.klDiv
      (𝔪.expFamily id (θ.val a)) (𝔪.expFamily id (⨆ k, θ.val k))).toReal *
        ∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure (π T) (Environment.bandit (expFamilyBandit 𝔪 θ.val))) ≤ b T}) :=
    isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
      isClosed_le (hI.mul (counts_continuous 𝔪 h𝔪 α T (π T) a)) continuous_const
  obtain ⟨Z, hZ, hZ'⟩ := isClosed_induced_iff.1 hcl
  refine ⟨Z, hZ, fun θ hθ ↦ ?_⟩
  have h := Set.ext_iff.1 hZ' ⟨θ, hθ⟩
  simp only [mem_iInter] at h
  exact h.trans ⟨fun h _ ↦ h, fun h ↦ @h (hM ⟨θ, hθ⟩)⟩

/-- The number of dyadic blocks up to `a L²`, to the power `4`, is at most any power of `L`. -/
lemma eventually_dyadic_sq_le_rpow {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, ((⌊Real.logb 2 (a * L ^ 2)⌋₊ : ℝ) + 1) ^ 4 ≤ L ^ e := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / e)
  rw [div_le_iff₀ he] at hm
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_dyadic_pow_le ha m),
    eventually_ge_atTop 1] with L h1 hL
  refine le_trans ?_ h1
  have h2 : L ^ 2 ≤ (L ^ e) ^ m := by
    rw [← Real.rpow_mul_natCast (by linarith), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  gcongr
  norm_num

omit [Nontrivial α] in
/-- **The arm that becomes optimal is abandoned** [INC-P009, proof of Theorem `thm:sc`(i), (ii),
Steps 3 and 7b]: `lem:mixture-set` in the array model, for the count of the arm `a` at the round
`t`. The parameters of `a` are `m - u`, `u ∈ S`, where the pointwise bound holds with the constant
`q`, and `m + u₀ / L`, the target. The factor `Γ₂` of `lem:mixture-set` costs an arbitrarily small
power of `L = log T`. -/
lemma eventually_sc_abandon (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {θ : α → ℝ} (a : α)
    {m h₀ u₀ u₁ ε c q s : ℝ} {S : Set ℝ} (hc : c < 0) (hq : 0 ≤ q) (hs : s < -c + 1 / 2)
    (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁) (hε : ε ∈ Ioc 0 1) (hh₀ : 0 < h₀)
    (hW : Icc (m - (1 + ε) * u₁) (m + h₀) ⊆ interior (integrableExpSet id 𝔪))
    (hθ : ∀ j, θ j ∈ interior (integrableExpSet id 𝔪))
    (hSm : MeasurableSet S) (hS : S ⊆ Icc u₀ u₁) (hΛS : 0 < ∫ u in S, u⁻¹) :
    ∃ κ n : ℝ, 0 < κ ∧ ∀ᶠ L : ℝ in atTop, ∀ t : ℕ, Real.log t ∈ Icc (L / 2) L →
      ∀ alg : Algorithm Unit α ℝ,
      (∀ u ∈ S, ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (update θ a (m - u)))],
        (InformationTheory.klDiv (𝔪.expFamily id (m - u)) (𝔪.expFamily id m)).toReal *
          ∫ ω, (pullCount IT.action a t ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (update θ a (m - u))))) ≤
              Real.log t + c * Real.log (Real.log t) + q) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (update θ a (m + u₀ / L)))],
        κ * L ^ s ≤ t * (trajMeasure alg (Environment.bandit
          (expFamilyBandit 𝔪 (update θ a (m + u₀ / L))))).real
            {ω | (pullCount IT.action a t ω : ℝ) ≤ n * L ^ 2} := by
  have : Nonempty α := ⟨a⟩
  have hu₁ : u₁ ≤ (1 + ε) * u₁ := by nlinarith [hε.1]
  have hcont : ContinuousOn (iteratedDeriv 2 (cgf id 𝔪)) (Icc (m - (1 + ε) * u₁) (m + h₀)) :=
    ((analyticOnNhd_cgf.mono hW).iterated_deriv 2).continuousOn.congr fun x _ ↦ by
      rw [iteratedDeriv_eq_iterate]
  have hne : (Icc (m - (1 + ε) * u₁) (m + h₀)).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  obtain ⟨vm, hv₁⟩ : ∃ v, iteratedDeriv 2 (cgf id 𝔪) x₁ = v := ⟨_, rfl⟩
  obtain ⟨vp, hv₂⟩ : ∃ v, iteratedDeriv 2 (cgf id 𝔪) x₂ = v := ⟨_, rfl⟩
  have hvm : 0 < vm := hv₁ ▸ ProbabilityTheory.iteratedDeriv_two_cgf_pos h𝔪 (hW hx₁)
  have hvp : 0 < vp := hv₂ ▸ ProbabilityTheory.iteratedDeriv_two_cgf_pos h𝔪 (hW hx₂)
  -- the constants of `mixture_lower_set`
  obtain ⟨qε, hqε⟩ : ∃ x, min (1 / (4 * (vp / vm)))
    (ε ^ 2 / (vp / vm * (1 + 2 * ε)) / (1 + ε ^ 2 / (vp / vm * (1 + 2 * ε)))) = x := ⟨_, rfl⟩
  obtain ⟨cE, hcE⟩ : ∃ x, 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) *
    Real.exp (-(5 * (vp / vm))) / √(vp / vm) = x := ⟨_, rfl⟩
  have hε0 := hε.1
  have hqε0 : 0 < qε := by rw [← hqε]; positivity
  have hcE0 : 0 < cE := by rw [← hcE]; positivity
  obtain ⟨A, hA⟩ : ∃ A, 1 / 2 * (Real.exp (-q) * (1 / 2) ^ (-c)) = A := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [← hA]; positivity
  have hlog : 0 < Real.log (u₁ / u₀) := Real.log_pos ((one_lt_div hu₀).2 hu₀₁)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (BatchedBandits.eventually_mul_rpow_add_one_le_exp
    (Real.log (u₁ / u₀)) (1 / 2) (half_pos hqε0))
  have hv0 : 0 < vm * u₀ ^ 2 := by positivity
  refine ⟨cE / (16 * Real.exp 4) * (∫ u in S, u⁻¹) * A, 4 / (vm * u₀ ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (u₀ / h₀),
    eventually_ge_atTop (4 * (vm * u₀ ^ 2)), eventually_ge_atTop (4 * (1 / qε)),
    eventually_ge_atTop (4 * X), eventually_budget_mem_Icc hc hq,
    eventually_dyadic_sq_le_rpow (by positivity : 0 < 4 / (vm * u₀ ^ 2)) (sub_pos.2 hs)]
    with L hL hL₁ hL₂ hL₃ hL₄ hbud hJ t ht alg hH _
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hbud t ht
  generalize Real.log t + c * Real.log (Real.log t) + q = β at hβ₁ hβ₂ hβ₃ hH
  have hL0 : 0 < L := by linarith
  have hβ0 : 0 < β := by linarith
  have hδ : 0 < u₀ / L := by positivity
  have hsub : Icc (m - (1 + ε) * u₁) (m + u₀ / L) ⊆ Icc (m - (1 + ε) * u₁) (m + h₀) :=
    Icc_subset_Icc_right (by linarith [(div_le_comm₀ hh₀ hL0).1 hL₁])
  have hnst : 1 ≤ 4 * β ^ 2 / (vm * u₀ ^ 2) := by
    rw [le_div_iff₀ hv0]
    nlinarith
  have hn : 4 * β ^ 2 / (vm * u₀ ^ 2) ≤ 4 / (vm * u₀ ^ 2) * L ^ 2 := by
    rw [div_mul_eq_mul_div]
    gcongr
  -- the mixture lemma in the array model
  have hν : ∀ x ∈ Icc (m - (1 + ε) * u₁) (m + u₀ / L),
      IsMarkovKernel (expFamilyBandit 𝔪 (update θ a x)) := fun x hx ↦
    isMarkovKernel_expFamilyBandit fun j ↦ interior_subset (by
      rcases eq_or_ne j a with rfl | hj
      · simpa using hW (hsub hx)
      · simpa [hj] using hθ j)
  have hm : m ∈ Icc (m - (1 + ε) * u₁) (m + u₀ / L) := ⟨by linarith, by linarith⟩
  have hset := array_setting a (θ := fun x ↦ update θ a x) (by simp)
    (fun x x' j hj ↦ by simp [hj]) hν hm
  have hcount : ∀ ω : ℕ → Round Unit α ℝ, min (pullCount IT.action a t ω) t =
    pullCount IT.action a t ω := fun ω ↦ min_eq_left (pullCount_le a t ω)
  have h := mixture_lower_set 𝔪 h𝔪 (hW (hsub hm)) hu₀ hu₀₁ hε hβ0 (δ := u₀ / L)
    ⟨hδ.le, by gcongr⟩ (hsub.trans hW) hvm (fun x hx ↦ hv₁ ▸ hmin (hsub hx))
    (fun x hx ↦ hv₂ ▸ hmax (hsub hx)) hnst
    (fun x ↦ arrayMeasure (expFamilyBandit 𝔪 (update θ a x))) (fun x hx ↦ (hset x hx).1)
    (X := fun i ω ↦ ω.2 i a) (U := fun ω ↦ (ω.1, fun p : {j // j ≠ a} × ℕ ↦ ω.2 p.2 p.1))
    (fun i ↦ by fun_prop) (by fun_prop) (fun x hx ↦ (hset x hx).2.1)
    (fun x hx ↦ (hset x hx).2.2.1) (fun x hx ↦ (hset x hx).2.2.2.1)
    (fun x hx ↦ (hset x hx).2.2.2.2)
    (τ := fun ω ↦ ((min (pullCount (action alg) a t ω) t : ℕ) : ℕ∞))
    (measurableSet_truncated_count_le_array alg a t t) hSm hS hΛS fun u hu ↦ by
      have := hν (m - u) ⟨by linarith [(hS hu).2], by linarith [(hS hu).1]⟩
      exact array_cost_le alg a t t _ ENNReal.toReal_nonneg (by simpa only [hcount] using hH u hu)
  dsimp only at h
  rw [hqε, hcE] at h
  have h' := le_measureReal_of_array alg a t t _ (by positivity) (h (by linarith) (by
    have h1 := hX β (by linarith)
    rw [Real.sqrt_eq_rpow, show qε * β / 2 = qε / 2 * β by ring]
    linarith))
  simp only [hcount] at h'
  have hJ' : ((⌊Real.logb 2 (4 * β ^ 2 / (vm * u₀ ^ 2))⌋₊ : ℝ) + 1) ^ 4 ≤ L ^ (-c + 1 / 2 - s) := by
    refine le_trans ?_ hJ
    gcongr
    norm_num
  have hJ0 : 0 < ((⌊Real.logb 2 (4 * β ^ 2 / (vm * u₀ ^ 2))⌋₊ : ℝ) + 1) ^ 4 := by positivity
  generalize ((⌊Real.logb 2 (4 * β ^ 2 / (vm * u₀ ^ 2))⌋₊ : ℝ) + 1) ^ 4 = J at h' hJ' hJ0
  have hAL : A * L ^ s ≤ t * (√β * Real.exp (-β)) / J := by
    rw [le_div_iff₀ hJ0]
    calc A * L ^ s * J ≤ A * L ^ s * L ^ (-c + 1 / 2 - s) := by gcongr
      _ = A * L ^ (-c + 1 / 2) := by rw [mul_assoc, ← Real.rpow_add hL0]; ring_nf
      _ ≤ _ := hA ▸ hβ₃
  calc _ = cE / (16 * Real.exp 4) * (∫ u in S, u⁻¹) * (A * L ^ s) := by ring
    _ ≤ cE / (16 * Real.exp 4) * (∫ u in S, u⁻¹) * (t * (√β * Real.exp (-β)) / J) := by gcongr
    _ = t * (cE / (16 * Real.exp 4 * J) * (∫ u in S, u⁻¹) * √β * Real.exp (-β)) := by
        field_simp
    _ ≤ _ := by
        gcongr
        exact h'.trans (measureReal_mono fun ω hω ↦ le_trans hω hn)

/-- **Reduction to the sections** [INC-P009, proof of Theorem `thm:sc`(i), (ii), Steps 1, 2, 5, 6]:
if, on no instance, the arm `a` made optimal by `u₀ / L` is abandoned at the rounds `t ∈ [√T, T]`
with probability `κ L^s / t`, `s < -c + 1/2`, `L = log T`, then the instances where the pointwise
bound with the coefficient `c` holds at `a` form a null and meagre set. -/
lemma sc_null_of_not_abandon {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A' : Set ℝ} (hA'o : IsOpen A') (hA'c : A'.OrdConnected)
    (hA' : A' ⊆ interior (integrableExpSet id 𝔪)) (π : ℕ → Algorithm Unit α ℝ) (a : α) {c s : ℝ}
    (hc : c < 0) (hs : s < -c + 1 / 2)
    (hfalse : ∀ θ : α → ℝ, (∀ k, θ k ∈ A') → ∀ m h₀ u₀ κ n : ℝ, 0 < h₀ → 0 < u₀ → 0 < κ →
      Icc m (m + h₀) ⊆ A' → (∀ j ≠ a, θ j ≤ m) →
      ¬ ∀ᶠ L : ℝ in atTop, ∀ t : ℕ, Real.log t ∈ Icc (L / 2) L →
        ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (update θ a (m + u₀ / L)))],
          κ * L ^ s ≤ t * (trajMeasure (π t) (Environment.bandit
            (expFamilyBandit 𝔪 (update θ a (m + u₀ / L))))).real
              {ω | (pullCount IT.action a t ω : ℝ) ≤ n * L ^ 2}) :
    volume {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
      SatisfiesPointwiseBound 𝔪 c π θ a} = 0 ∧
    IsMeagre {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
      SatisfiesPointwiseBound 𝔪 c π θ a} := by
  choose Z hZ hZ' using fun q : ℕ ↦ exists_isClosed_pointwise h𝔪 π a
    (fun T ↦ Real.log T + c * Real.log (Real.log T) + q) q
  obtain ⟨O, hO, hOmem⟩ : ∃ O : Set (α → ℝ), IsOpen O ∧
      ∀ θ, θ ∈ O ↔ (∀ k, θ k ∈ A') ∧ θ a < ⨆ k, θ k :=
    ⟨(⋂ k, (fun θ ↦ θ k) ⁻¹' A') ∩ {θ | θ a < ⨆ k, θ k},
      (isOpen_iInter_of_finite fun k ↦ hA'o.preimage (continuous_apply k)).inter
        (isOpen_lt (continuous_apply a) continuous_iSup_apply), fun θ ↦ by simp⟩
  have hnull : ∀ q, volume (O ∩ Z q) = 0 := by
    refine fun q ↦ volume_eq_zero_of_update (hO.measurableSet.inter (hZ q).measurableSet) a
      fun θ₀ ↦ by_contra fun h ↦ ?_
    -- an instance `θ` of the section; `m` is its best parameter
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero h
    obtain ⟨θ, hθdef⟩ : ∃ θ, update θ₀ a x₀ = θ := ⟨_, rfl⟩
    simp_rw [show ∀ x, update θ₀ a x = update θ a x from fun x ↦ by simp [← hθdef]] at h
    obtain ⟨hθ, ha⟩ := (hOmem θ).1 (hθdef ▸ hx₀.1)
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := θ)
    obtain ⟨m, hm⟩ : ∃ m, (⨆ k, θ k) = m := ⟨_, rfl⟩
    have hle : ∀ j, θ j ≤ m := fun j ↦ hm ▸ le_ciSup (finite_range θ).bddAbove j
    rw [hm] at ha hj₀
    have hj₀a : j₀ ≠ a := by rintro rfl; exact ha.ne hj₀
    have hsup : ∀ x, x < (⨆ k, update θ a x k) → (⨆ k, update θ a x k) = m := by
      intro x hx
      refine le_antisymm ?_ (by
        simpa [hj₀a, hj₀] using le_ciSup (finite_range (update θ a x)).bddAbove j₀)
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := update θ a x)
      have hja : j ≠ a := by rintro rfl; simp [← hj] at hx
      rw [← hj, Function.update_of_ne hja]
      exact hle j
    have hY : ∀ x, update θ a x ∈ O ∩ Z q → (∀ k, update θ a x k ∈ A') ∧ x < m ∧
        (⨆ k, update θ a x k) = m := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := (hOmem _).1 hx.1
      rw [Function.update_self] at h2
      exact ⟨h1, hsup x h2 ▸ h2, hsup x h2⟩
    obtain ⟨u₀, u₁, ε, h₀, S, hu₀, hu₀₁, hε, hh₀, hW, hSm, hS, hΛS, hSY⟩ :=
      exists_segment_of_volume_ne_zero hA'o hA'c (hj₀ ▸ hθ j₀ : m ∈ A')
        ((hO.measurableSet.inter (hZ q).measurableSet).preimage (measurable_update θ))
        (fun x hx ↦ ⟨by simpa using (hY x hx).1 a, (hY x hx).2.1⟩) h
    obtain ⟨κ, n, hκ, hev⟩ := eventually_sc_abandon h𝔪 a hc (Nat.cast_nonneg q) hs
      hu₀ hu₀₁ hε hh₀ (hW.trans hA') (fun k ↦ hA' (hθ k)) hSm hS hΛS
    refine hfalse θ hθ m h₀ u₀ κ n hh₀ hu₀ hκ ((Icc_subset_Icc_left (by
      nlinarith [hε.1])).trans hW) (fun j _ ↦ hle j) ?_
    filter_upwards [hev, eventually_ge_atTop (2 * q : ℝ)] with L hL hLq t ht _
    refine hL t ht (π t) fun u hu _ ↦ ?_
    have h3 := (hZ' q _ fun k ↦ hA' ((hY _ (hSY u hu)).1 k)).1 (hSY u hu).2 t (by
      exact_mod_cast (by linarith [ht.1, Real.log_le_self (Nat.cast_nonneg t)] : (q : ℝ) ≤ t))
    rwa [Function.update_self, (hY _ (hSY u hu)).2.2] at h3
  have hcov : {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
      SatisfiesPointwiseBound 𝔪 c π θ a} ⊆ ⋃ q, O ∩ Z q := by
    rintro θ ⟨hθ, ha, C, T', hT', hb⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := θ)
    have hsup : (⨆ k, θ k) ∈ A' := hj ▸ hθ j
    obtain ⟨h0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 ha.le
      ((hA'c.out (hθ a) hsup).trans hA') rfl rfl
    have hI := (hquad _ (left_mem_Icc.2 ha.le) _ (right_mem_Icc.2 ha.le)).1
    rw [← expFamilyKinf_eq_klDiv h𝔪 (hA' (hθ a)) (hA' hsup)] at hI
    have hI0 := lt_of_lt_of_le (by have := sub_pos.2 ha; positivity) hI
    obtain ⟨q, hq⟩ := exists_nat_ge (max (T' : ℝ) (C + (expFamilyKinf 𝔪 θ a).toReal))
    refine mem_iUnion.2 ⟨q, (hOmem θ).2 ⟨hθ, ha⟩, (hZ' q θ fun k ↦ hA' (hθ k)).2 fun T hT ↦ ?_⟩
    have h1 := hb T (by exact_mod_cast (le_max_left _ _).trans (hq.trans (Nat.cast_le.2 hT)))
    rw [← sub_le_iff_le_add, le_div_iff₀' hI0] at h1
    rw [← expFamilyKinf_eq_klDiv h𝔪 (hA' (hθ a)) (hA' hsup)]
    linarith [(le_max_right _ _).trans hq]
  exact ⟨measure_mono_null hcov (measure_iUnion_null hnull), (isMeagre_iUnion fun q ↦
    (isNowhereDense_inter_of_null hO (hZ q) (hnull q)).isMeagre).mono hcov⟩

omit [SigmaFinite 𝔪] in
/-- [INC-P009, proof of Theorem `thm:sc`(i), Step 4, the upper bound] When `a` is optimal by
`u₀ / L`, `L = log T`, the class `𝒮_C` allows the other arms `O(L³)` rounds, fewer than `κ L^p` for
`p > 3` at some horizon `T`, where a property `Q` true for `L` large also holds. -/
lemma exists_sc_horizon {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {A' : Set ℝ}
    (hA' : A' ⊆ interior (integrableExpSet id 𝔪)) {C : ℝ} (hC : 0 < C)
    {π : ℕ → Algorithm Unit α ℝ}
    (hπ : IsUniformlySuperFastConvergentFamily π (expFamilyClass 𝔪 A') C) {θ : α → ℝ}
    (hθ : ∀ k, θ k ∈ A') {a i : α} (hi : a ≠ i) {m h₀ u₀ κ p : ℝ} (hh₀ : 0 < h₀) (hu₀ : 0 < u₀)
    (hκ : 0 < κ) (hp : 3 < p) (hJ : Icc m (m + h₀) ⊆ A') (hle : ∀ j ≠ a, θ j ≤ m) (n : ℝ)
    {Q : ℝ → Prop} (hQ : ∀ᶠ L in atTop, Q L) :
    ∃ T : ℕ, 96 ≤ Real.log T ∧ Q (Real.log T) ∧ n * Real.log T ^ 2 ≤ √(T : ℝ) / 4 ∧
      ∃ _ : IsMarkovKernel (expFamilyBandit 𝔪 (update θ a (m + u₀ / Real.log T))),
        let P := trajMeasure (π T) (Environment.bandit
          (expFamilyBandit 𝔪 (update θ a (m + u₀ / Real.log T))))
        ∫ ω, (pullCount IT.action i T ω : ℝ) ∂P +
          ∫ ω, ∑ j with j ≠ a ∧ j ≠ i, (pullCount IT.action j T ω : ℝ) ∂P <
            κ * Real.log T ^ p := by
  obtain ⟨v, hvm⟩ : ∃ v, sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc m (m + h₀)) = v := ⟨_, rfl⟩
  obtain ⟨hv, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (by linarith : m ≤ m + h₀) (hJ.trans hA') hvm rfl
  obtain ⟨T, ⟨hL, hQT, hLh, hn, hD⟩, hT2⟩ := (((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually ((eventually_ge_atTop 96).and (hQ.and
      ((eventually_ge_atTop (u₀ / h₀)).and ((eventually_mul_pow_add_one_le_exp one_half_pos
        (4 * |n|) 2).and (eventually_loss_ge (by linarith) hp hκ
          ((1 + Fintype.card α) * (C / (v * u₀) ^ 2)) 0 1)))))).and (eventually_ge_atTop 2)).exists
  simp only [Function.comp_apply] at hL hQT hLh hn hD
  obtain ⟨L, hLT⟩ : ∃ L, Real.log T = L := ⟨_, rfl⟩
  rw [hLT] at hL hQT hLh hn hD
  have hL0 : 0 < L := by linarith
  rw [one_div_mul_eq_div, Real.exp_half, ← hLT, Real.exp_log (by positivity), hLT] at hn
  have hh : 0 < u₀ / L := by positivity
  have hmem : m + u₀ / L ∈ Icc m (m + h₀) :=
    ⟨by linarith, by linarith [(div_le_comm₀ hh₀ hL0).1 hLh]⟩
  have hm : m ∈ Icc m (m + h₀) := ⟨le_rfl, by linarith⟩
  have hin : ∀ k, update θ a (m + u₀ / L) k ∈ A' := fun k ↦ by
    rcases eq_or_ne k a with rfl | hk
    · simpa using hJ hmem
    · simpa [hk] using hθ k
  have hM : IsMarkovKernel (expFamilyBandit 𝔪 (update θ a (m + u₀ / L))) :=
    isMarkovKernel_expFamilyBandit fun k ↦ interior_subset (hA' (hin k))
  -- the gap of every arm `j ≠ a` is at least `v u₀ / L`
  have hd : v * (u₀ / L) ≤ deriv (cgf id 𝔪) (m + u₀ / L) - deriv (cgf id 𝔪) m := by
    have h1 := (hquad _ hm _ hmem).1
    have h2 := (hquad _ hmem _ hm).1
    rw [Measure.toReal_klDiv_expFamily (hA' (hJ hm)) (interior_subset (hA' (hJ hmem)))] at h1
    rw [Measure.toReal_klDiv_expFamily (hA' (hJ hmem)) (interior_subset (hA' (hJ hm)))] at h2
    refine le_of_mul_le_mul_right ?_ hh
    linarith
  have hN : ∀ j ≠ a, ∫ ω, (pullCount IT.action j T ω : ℝ) ∂(trajMeasure (π T) (Environment.bandit
      (expFamilyBandit 𝔪 (update θ a (m + u₀ / L))))) ≤ C / (v * u₀) ^ 2 * L ^ (3 : ℝ) := by
    intro j hj
    have hg := LMLExplore.Bandits.sub_le_gap (expFamilyBandit 𝔪 (update θ a (m + u₀ / L))) j a
    simp only [expFamilyBandit_apply, Function.update_self, Function.update_of_ne hj] at hg
    rw [Measure.integral_expFamily (hA' (hJ hmem)), Measure.integral_expFamily (hA' (hθ j))] at hg
    have hg' := (hd.trans (sub_le_sub_left (ProbabilityTheory.monotoneOn_deriv_cgf (hA' (hθ j))
      (hA' (hJ hm)) (hle j hj)) _)).trans hg
    have hg0 : 0 < v * (u₀ / L) := by positivity
    refine (hπ _ ⟨_, hin, rfl⟩ j (hg0.trans_le hg') T hT2).trans ?_
    rw [hLT]
    calc C * L / _ ^ 2 ≤ C * L / (v * (u₀ / L)) ^ 2 := by gcongr
      _ = C / (v * u₀) ^ 2 * L ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; field_simp
  refine ⟨T, hLT ▸ hL, hLT ▸ hQT, ?_, hLT ▸ hM, ?_⟩
  · rw [hLT]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self n) (sq_nonneg L), abs_nonneg n]
  · subst hLT
    intro P
    rw [integral_finsetSum _ fun j _ ↦ integrable_pullCount IT.measurable_action j T]
    have h1 := (Finset.sum_le_card_nsmul (Finset.univ.filter fun j ↦ j ≠ a ∧ j ≠ i) _ _
      fun j hj ↦ hN j (Finset.mem_filter.1 hj).2.1).trans
        (nsmul_le_nsmul_left (by positivity) (Finset.card_le_univ _))
    rw [nsmul_eq_mul] at h1
    linarith [hN i hi.symm]

end Incognita.P009

/-- [INC-P009, Theorem `thm:sc`(i)] Proof of the frozen statement
`Incognita.Statements.P009.sc_lower_null`: at the horizon `T`, the abandon of `a` costs the other
arms `≳ (log T)^s` rounds, `3 < s < -c + 1/2`. -/
theorem Incognita.P009.sc_lower_null (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A' : Set ℝ} (hA'o : IsOpen A') (hA'c : A'.OrdConnected)
    (hA' : A' ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
      Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
        (Incognita.StochasticBandits.expFamilyClass 𝔪 A') C →
      ∀ c : ℝ, c < -5 / 2 → ∀ a : α,
        MeasureTheory.volume {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBound 𝔪 c π θ a} = 0 ∧
        IsMeagre {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBound 𝔪 c π θ a} := by
  intro α _ _ _ _ _ C hC π hπ c hc a
  obtain ⟨i, hi⟩ := exists_ne a
  obtain ⟨s, hs, hs'⟩ := exists_between (by linarith : 3 < -c + 1 / 2)
  refine sc_null_of_not_abandon h𝔪 hA'o hA'c hA' π a (by linarith) hs'
    fun θ hθ m h₀ u₀ κ n hh₀ hu₀ hκ hJ hle hev ↦ ?_
  obtain ⟨T, hL, h1, hn, _, h2⟩ := exists_sc_horizon h𝔪 hA' hC hπ hθ hi.symm hh₀ hu₀
    (half_pos hκ) hs hJ hle n hev
  have hTT : √(T : ℝ) ≤ T := Real.sqrt_le_self_iff.2 (.inr (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ by simp [h] at hL; linarith))
  have h3 := h1 T ⟨by linarith, le_rfl⟩
  have h4 := (half_mul_prob_le hi.symm (π T) (StochasticBandits.expFamilyBandit 𝔪
    (Function.update θ a (m + u₀ / Real.log T))) (hn.trans (by linarith))).trans (add_le_add_left
      (setIntegral_le_integral (integrable_pullCount IT.measurable_action i T)
        (.of_forall fun ω ↦ Nat.cast_nonneg _)) _)
  linarith

/-- [INC-P009, Theorem `thm:sc`(ii)] Proof of the frozen statement
`Incognita.Statements.P009.sc_lower_null_anytime`: `a` is abandoned at the end of each dyadic block
of `[√T, T]`, and the costs add up, which gains a factor `log T` on part (i). -/
theorem Incognita.P009.sc_lower_null_anytime (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A' : Set ℝ} (hA'o : IsOpen A') (hA'c : A'.OrdConnected)
    (hA' : A' ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ alg : Learning.Algorithm Unit α ℝ,
      Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
        (Incognita.StochasticBandits.expFamilyClass 𝔪 A') C →
      ∀ c : ℝ, c < -3 / 2 → ∀ a : α,
        MeasureTheory.volume {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime 𝔪 c alg θ a} = 0 ∧
        IsMeagre {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime 𝔪 c alg θ a} := by
  intro α _ _ _ _ _ C hC alg hπ c hc a
  obtain ⟨i, hi⟩ := exists_ne a
  obtain ⟨s, hs, hs'⟩ := exists_between (by linarith : 2 < -c + 1 / 2)
  refine sc_null_of_not_abandon h𝔪 hA'o hA'c hA' (fun _ ↦ alg) a (by linarith) hs'
    fun θ hθ m h₀ u₀ κ n hh₀ hu₀ hκ hJ hle hev ↦ ?_
  obtain ⟨T, hL, h1, hn, _, h2⟩ := exists_sc_horizon (π := fun _ ↦ alg) h𝔪 hA' hC hπ hθ hi.symm
    hh₀ hu₀ (by positivity : 0 < κ / 8) (by linarith : 3 < s + 1) hJ hle n hev
  have hL0 : 0 < Real.log T := by linarith
  have hT0 : 0 < T := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hL0
  obtain ⟨E, -, hE⟩ := exists_blocks_event hi.symm alg hL hn
  have h3 := (hE _ (κ * Real.log T ^ s) (by positivity) fun t ht htT ↦
    h1 t ⟨half_log_le_log hT0 ht, Real.log_le_log ((Real.sqrt_pos.2 (Nat.cast_pos.2 hT0)).trans_le
      ht) (by exact_mod_cast htT)⟩).1.trans (add_le_add_left (setIntegral_le_integral
        (integrable_pullCount IT.measurable_action i T) (.of_forall fun ω ↦ Nat.cast_nonneg _)) _)
  rw [Real.rpow_add_one hL0.ne'] at h2
  linarith
