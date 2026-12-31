/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.GaussSmooth
public import Incognita.P017.WindowLaw
public import Incognita.P017.WindowPath

/-! # The posterior means on a short window are linear in the new rewards

Step 1 of the proof of [INC-P017, Lemma `lem:blowup`]: `exists_hasStrictFDerivAt_postMean` computes
the derivative of the posterior means in the rewards, with the vectors of `stateVector`, and
`exists_abs_postMean_window_sub_le` is `(eq:taylor)`, with an explicit error. The increment of the
state is the one of the paper's proof; here it is compared with the state at `u`, and not with the
representation `X - X̄(u) τ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
  {s₀ : (α → ℝ) × (α → ℝ)}

/-- **The derivative of the posterior means** in the rewards `y`, `∑_l dy_l = 0`, at a state `s₀`:
`∂_l m_k = ⟨v_k, v_l⟩ + c_l`, where `c_l` does not depend on `k`. -/
lemma exists_hasStrictFDerivAt_postMean (hρ : IsExchangeablePrior ρ) (hs₀ : s₀ ∈ stateSpace α) :
    ∃ c : α → ℝ, ∀ k, ∑ l, s₀.2 l * (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) = 0 ∧
      ∃ D : ℝ × (α → ℝ) × (α → ℝ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ postMean ρ x.1 x.2 k) D
          (∑ i, s₀.2 i, s₀) ∧
        ∀ d : α → ℝ, ∑ l, d l = 0 →
          D (0, d, 0) = ∑ l, d l * (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) := by
  set t₀ := ∑ i, s₀.2 i
  set μ := stateMeasure ρ s₀
  have ht₀ : 0 < t₀ := Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty
  have hm := memLp_sub_clockMean_stateMeasure hρ hs₀
  have hS : ∀ᵐ g ∂μ, ∑ k, g k = 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (hρ.scaledPrior t₀).ae_sum_eq_zero
  -- the mean `ḡ` and the coordinates are in `L²`
  have hbar : MemLp (fun g : α → ℝ ↦ clockMean g s₀) 2 μ := by
    refine ((memLp_finsetSum Finset.univ fun l _ ↦ hm l).const_mul
      (-(Fintype.card α : ℝ)⁻¹)).ae_eq (hS.mono fun g hg ↦ ?_)
    simp [Finset.sum_sub_distrib, hg]
  have hg : ∀ k, MemLp (fun g : α → ℝ ↦ g k) 2 μ := fun k ↦ by
    convert (hm k).add hbar using 1; ext g; simp
  have hB : ∀ k l, ⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ +
      ∫ g, clockMean g s₀ * (g l - clockMean g s₀) ∂μ = ∫ g, g k * (g l - clockMean g s₀) ∂μ :=
    fun k l ↦ by
      rw [stateVector, stateVector, dite_eq_left (hm k), dite_eq_left (hm l), L2.inner_def]
      refine (integral_add (L2.integrable_inner _ _) (hbar.integrable_mul (hm l))).symm.trans
        (integral_congr_ae ?_)
      filter_upwards [(hm k).coeFn_toLp, (hm l).coeFn_toLp] with g h1 h2
      simp only [h1, h2, RCLike.inner_apply, conj_trivial, Pi.mul_apply]
      ring
  refine ⟨fun l ↦ ∫ g, clockMean g s₀ * (g l - clockMean g s₀) ∂μ, fun k ↦ ?_⟩
  simp only [hB]
  have hsum : ∀ d : α → ℝ, ∑ l, d l * ∫ g, g k * (g l - clockMean g s₀) ∂μ =
      ∫ g, g k * (∑ l, d l * g l - (∑ l, d l) * clockMean g s₀) ∂μ := fun d ↦ by
    simp only [← integral_const_mul]
    refine (integral_finsetSum _ fun l _ ↦ ((hg k).integrable_mul (hm l)).const_mul
      (d l)).symm.trans (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.mul_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine integral_eq_zero_of_ae (ae_of_all _ fun g ↦ ?_)
    simp [clockMean, mul_inv_cancel_left₀ ht₀.ne', t₀]
  obtain ⟨⟨hC, hI⟩, -⟩ := gauss_smooth hρ (t := t₀) ⟨ht₀, hs₀.2.2⟩ hs₀ k
  refine ⟨_, hC.hasStrictFDerivAt_fderiv (by simp), fun d hd ↦ ?_⟩
  obtain ⟨P, hP, hPΛ⟩ := exists_clm_stateLikelihood (α := α)
  -- the derivative of the integrand along `(0, d, 0)`
  have hline : ∀ g : α → ℝ, fderiv ℝ (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ ((√x.1)⁻¹ • g) k *
      stateLikelihood ((√x.1)⁻¹ • g) x.2) (t₀, s₀) (0, d, 0) =
        ((√t₀)⁻¹ • g) k * ((∑ l, d l * ((√t₀)⁻¹ • g) l) * stateLikelihood ((√t₀)⁻¹ • g) s₀) :=
    fun g ↦ by
      have hdiff : DifferentiableAt ℝ (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ ((√x.1)⁻¹ • g) k *
          stateLikelihood ((√x.1)⁻¹ • g) x.2) (t₀, s₀) := by
        have h1 := (hP (t₀, s₀) ht₀ ht₀.ne').differentiableAt (by simp)
        have h2 := (contDiffAt_inv_sqrt_fst (x := (t₀, s₀)) ht₀).differentiableAt (by simp)
        simp only [hPΛ, Pi.smul_apply, smul_eq_mul]
        fun_prop
      rw [← hdiff.lineDeriv_eq_fderiv]
      refine HasLineDerivAt.lineDeriv ?_
      have h : HasDerivAt (fun τ : ℝ ↦ ((√t₀)⁻¹ • g) k *
          (Real.exp (τ * ∑ l, d l * ((√t₀)⁻¹ • g) l) * stateLikelihood ((√t₀)⁻¹ • g) s₀))
          (((√t₀)⁻¹ • g) k * ((Real.exp (0 * ∑ l, d l * ((√t₀)⁻¹ • g) l) *
            (1 * ∑ l, d l * ((√t₀)⁻¹ • g) l)) * stateLikelihood ((√t₀)⁻¹ • g) s₀)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const _).exp).mul_const _).const_mul _
      rw [zero_mul, Real.exp_zero, one_mul, one_mul] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
      simp only [Prod.smul_mk, Prod.mk_add_mk, add_zero, stateLikelihood, ← Real.exp_add,
        clockMean, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        mul_zero, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 2
      rw [add_comm (∑ _, _) (∑ _, _), ← add_sub_assoc]
      congr 2
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← iteratedFDeriv_one_apply (fun _ ↦ (0, d, 0)), (hI 1).2,
    ContinuousMultilinearMap.integral_apply (hI 1).1, hsum, hd]
  simp only [iteratedFDeriv_one_apply, hline, zero_mul, sub_zero, μ, stateMeasure]
  have hΛ : Measurable fun g : α → ℝ ↦ stateLikelihood g s₀ := by
    unfold stateLikelihood clockMean; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_stateLikelihood s₀)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), scaledPrior, integral_map (by fun_prop)
      (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, stateLikelihood, smul_eq_mul]
  ring

omit [Nontrivial α] in
/-- The maximum norm of the difference of two states is at most their distance. -/
lemma norm_sub_le_stateDist (s s' : (α → ℝ) × (α → ℝ)) : ‖s - s'‖ ≤ stateDist s s' :=
  max_le ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k ↦
    (abs_sub_le_stateDist s s' k).1) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k ↦
      (abs_sub_le_stateDist s s' k).2)

omit [Nontrivial α] in
/-- The time of a state of a path is close to that of a state close to it. -/
lemma abs_sub_sum_clock_le {ω : Omega α} (hω : ω.2 ∈ allocations α) (w : I)
    (s : (α → ℝ) × (α → ℝ)) :
    |(w : ℝ) - ∑ l, s.2 l| ≤ Fintype.card α * stateDist (pathState w ω) s := by
  rw [← hω.2.2 w, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦
    (abs_sub_le_stateDist (pathState w ω) s l).2).trans_eq (by simp))

omit [Nontrivial α] in
/-- The increment of the rewards at the time `v = u + ζ s` is `√ζ χ(s)`. -/
lemma reward_windowTime_sub {ζ : ℝ} (hζ : 0 < ζ) (ω : Omega α) (u s : I) (l : α) :
    ω.1 (windowTime u ζ s) l - ω.1 u l = √ζ * (windowMap u ζ ω).1 s l ∧
      |ω.1 (windowTime u ζ s) l - ω.1 u l| ≤ √ζ * ‖(windowMap u ζ ω).1‖ := by
  have hsζ : 0 < √ζ := Real.sqrt_pos.2 hζ
  have hX : ω.1 (windowTime u ζ s) l - ω.1 u l = √ζ * (windowMap u ζ ω).1 s l := by
    simp [windowMap, rescaleMap, mul_inv_cancel_left₀ hsζ.ne']
  refine ⟨hX, ?_⟩
  rw [hX, abs_mul, abs_of_pos hsζ]
  gcongr
  exact (norm_le_pi_norm _ l).trans ((windowMap u ζ ω).1.norm_coe_le_norm s)

section Increment

variable {ω : Omega α} {u s : I} {ζ : ℝ} (hω : ω.2 ∈ allocations α) (hu : 0 < u) (hζ : 0 < ζ)
  (huζ : (u : ℝ) + ζ ≤ 1)

include hω hu hζ huζ

/-- The increment of the state on a window, in the units of the window. -/
lemma stateDist_windowTime_le :
    stateDist (pathState (windowTime u ζ s) ω) (pathState u ω) ≤
      2 * (Fintype.card α : ℝ) ^ 2 * (√ζ * ‖(windowMap u ζ ω).1‖) +
        3 * Fintype.card α * (ζ * (1 + |empiricalMean u ω|)) := by
  have h3 := stateDist_pathState_le hu (t := windowTime u ζ 1) ⟨le_windowTime hζ.le huζ s,
    monotone_windowTime hζ.le huζ unitInterval.le_one'⟩ hω
  rw [coe_windowTime hζ.le huζ, Set.Icc.coe_one, mul_one, add_sub_cancel_left] at h3
  have hS := (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
    (reward_windowTime_sub hζ ω u s l).2).trans_eq (by simp; rfl)
  refine h3.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS zero_le_two)
    (mul_le_mul_of_nonneg_left (b := 2 * |empiricalMean u ω| + 1)
      (c := 3 * (1 + |empiricalMean u ω|)) (by linarith [abs_nonneg (empiricalMean u ω)]) hζ.le))
    (Nat.cast_nonneg _)).trans_eq (by ring))

/-- **The increment `(eq:increment)` of the state**, against numbers `B_l` with
`∑_l a⁰_l B_l = 0`: the rewards of the window count, and not the change of `X̄`. -/
lemma abs_sum_state_sub_le {B : α → ℝ} (h0 : ∑ l, s₀.2 l * B l = 0) {M t₀ δ : ℝ}
    (hM : ∑ l, |B l| ≤ M) (ht₀ : 0 < t₀) (hv0 : t₀ / 2 ≤ windowTime u ζ s) (hδ : 0 ≤ δ)
    (h2 : stateDist (pathState (windowTime u ζ s) ω) s₀ ≤ δ) :
    |∑ l, ((pathState (windowTime u ζ s) ω).1 l - (pathState u ω).1 l) * B l -
      √ζ * ∑ l, B l * (windowMap u ζ ω).1 s l| ≤
      2 / t₀ * (Fintype.card α * (√ζ * ‖(windowMap u ζ ω).1‖) + ζ * |empiricalMean u ω|) *
        (δ * M) + |empiricalMean u ω| * (ζ * M) := by
  have hX := reward_windowTime_sub hζ ω u s
  have huv : u ≤ windowTime u ζ s := le_windowTime hζ.le huζ s
  have hv : (windowTime u ζ s : ℝ) = u + ζ * s := coe_windowTime hζ.le huζ s
  set v := windowTime u ζ s
  have hvζ : (v : ℝ) - u ≤ ζ := by rw [hv]; nlinarith [s.property.2]
  have huv' : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.2 huv
  set A := empiricalMean u ω
  set N := ‖(windowMap u ζ ω).1‖
  set E := empiricalMean v ω - A
  have hE : |E| ≤ 2 / t₀ * (Fintype.card α * (√ζ * N) + ζ * |A|) := by
    have hu0 : (0 : ℝ) < u := unitInterval.coe_pos.2 hu
    have h3 : (v : ℝ) * E = ∑ l, (ω.1 v l - ω.1 u l) - ((v : ℝ) - u) * A := by
      simp only [E, A, empiricalMean, Finset.sum_sub_distrib]
      field_simp [(hu0.trans_le huv).ne']
      ring
    have h4 : (v : ℝ) * |E| ≤ Fintype.card α * (√ζ * N) + ζ * |A| := by
      rw [← abs_of_nonneg v.property.1, ← abs_mul, h3]
      refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun l _ ↦ (hX l).2).trans_eq (by simp))) ?_)
      rw [abs_mul, abs_of_nonneg huv']
      gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]
    nlinarith [abs_nonneg E]
  have hsum : ∀ (b : α → ℝ) (r : ℝ), 0 ≤ r → (∀ l, |b l| ≤ r) → |∑ l, b l * B l| ≤ r * M :=
    fun b r hr hb ↦ (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hb l) (abs_nonneg _))).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hM hr)))
  have h3 := hsum _ _ hδ fun l ↦ (abs_sub_le_stateDist (pathState v ω) s₀ l).2.trans h2
  have h4 := hsum (fun l ↦ ω.2 v l - ω.2 u l) ζ hζ.le fun l ↦ by
    have h := Incognita.P001.sub_mem_Icc_of_mem_allocations hω huv l
    rw [abs_of_nonneg h.1]
    exact h.2.trans hvζ
  have h5 : ∑ l, ((pathState v ω).1 l - (pathState u ω).1 l) * B l -
      √ζ * ∑ l, B l * (windowMap u ζ ω).1 s l =
        -(E * ∑ l, ((pathState v ω).2 l - s₀.2 l) * B l) - A * ∑ l, (ω.2 v l - ω.2 u l) * B l := by
    have h6 : ∑ l, ((pathState v ω).2 l - s₀.2 l) * B l = ∑ l, ω.2 v l * B l := by
      simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero, pathState]
    rw [h6]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [mul_left_comm, ← (hX l).1]; simp only [E, A, pathState]; ring
  rw [h5]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul]
  gcongr

end Increment

/-- **The posterior means on a short window**, `(eq:taylor)`: near the state `s₀`,
`ζ^{-1/2} (m_k(t, st(u + ζ s)) - m_k(u, st(u)))` is `∑_l (⟨v_k, v_l⟩ + c_l) χ_l(s)`, up to an error
which is small with respect to the largest reward `χ` on the window, and to
`√ζ (1 + |X̄(u)|)`. -/
lemma exists_abs_postMean_window_sub_le (hρ : IsExchangeablePrior ρ) (hs₀ : s₀ ∈ stateSpace α) :
    ∃ c : α → ℝ, ∀ ε > 0, ∃ δ > 0, ∃ C ≥ 0, ∀ ω : Omega α, ω.2 ∈ allocations α → ∀ (u t s : I)
      (ζ : ℝ), 0 < u → 0 < ζ → ζ ≤ δ → (u : ℝ) + ζ ≤ 1 → u ≤ t → (t : ℝ) ≤ u + ζ →
      stateDist (pathState u ω) s₀ ≤ δ → stateDist (pathState (windowTime u ζ s) ω) s₀ ≤ δ → ∀ k,
      |(√ζ)⁻¹ * (postMean ρ t (pathState (windowTime u ζ s) ω) k -
        postMean ρ u (pathState u ω) k) - ∑ l, (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) *
          (windowMap u ζ ω).1 s l| ≤
        ε * ‖(windowMap u ζ ω).1‖ + C * (√ζ * (1 + |empiricalMean u ω|)) := by
  obtain ⟨c, hc⟩ := exists_hasStrictFDerivAt_postMean hρ hs₀
  choose h0 D hD hDd using hc
  set t₀ := ∑ i, s₀.2 i
  have ht₀ : 0 < t₀ := Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty
  set K : ℝ := (Fintype.card α : ℝ)
  have hK : 1 ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨M, hM⟩ := Finite.exists_le fun k ↦
    ∑ l, |⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l| + ‖D k‖
  have hM' : ∀ k, ∑ l, |⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l| ≤ M ∧ ‖D k‖ ≤ M :=
    fun k ↦ ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hM k), (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans (hM k)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' (Classical.arbitrary α)).2
  refine ⟨c, fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ p in 𝓝 (((t₀, s₀), (t₀, s₀)) : (ℝ × (α → ℝ) × (α → ℝ)) × _), ∀ k,
      ‖postMean ρ p.1.1 p.1.2 k - postMean ρ p.2.1 p.2.2 k - D k (p.1 - p.2)‖ ≤
        ε / (4 * K ^ 2) * ‖p.1 - p.2‖ := eventually_all.2 fun k ↦
    (hasStrictFDerivAt_iff_isLittleO.1 (hD k)).bound (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ > 0, δ ≤ 1 ∧ (K + 2) * δ ≤ δ₁ / 2 ∧ K * δ ≤ t₀ / 2 ∧
      δ * (4 * M * K) ≤ ε * t₀ := by
    have h : ∀ {a b : ℝ}, 0 < b → ∀ᶠ δ in 𝓝[>] (0 : ℝ), a * δ ≤ b := fun {a b} hb ↦
      (((Continuous.tendsto (by fun_prop : Continuous fun δ ↦ a * δ) 0).mono_left
        nhdsWithin_le_nhds).eventually_lt_const (by simpa using hb)).mono fun _ h ↦ h.le
    obtain ⟨δ, h1, h2, h3, h4, h5⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
      ((h (a := 1) one_pos).and ((h (a := K + 2) (half_pos hδ₁)).and ((h (a := K)
        (half_pos ht₀)).and (h (a := 4 * M * K) (mul_pos hε ht₀)))))).exists
    exact ⟨δ, h1, by simpa using h2, h3, h4, by linarith⟩
  refine ⟨δ, hδ, ε + 2 * M + 2 * M / t₀, by positivity,
    fun ω hω u t s ζ hu hζ hζδ huζ hut htζ h1 h2 k ↦ ?_⟩
  have h3 := stateDist_windowTime_le (s := s) hω hu hζ huζ
  -- the time of a state close to `s₀`
  have htime : ∀ w : I, stateDist (pathState w ω) s₀ ≤ δ → |(w : ℝ) - t₀| ≤ K * δ := fun w hw ↦
    (abs_sub_sum_clock_le hω w s₀).trans (by gcongr)
  have h4 := abs_sum_state_sub_le hω hu hζ huζ (h0 k) (hM' k).1 ht₀
    (by linarith [(abs_le.1 (htime _ h2)).1]) hδ.le h2
  have huv : u ≤ windowTime u ζ s := le_windowTime hζ.le huζ s
  have hv : (windowTime u ζ s : ℝ) = u + ζ * s := coe_windowTime hζ.le huζ s
  set v := windowTime u ζ s
  have hut' : (0 : ℝ) ≤ t - u := sub_nonneg.2 hut
  have hdist : ∀ w : I, |(w : ℝ) - t₀| ≤ (K + 1) * δ → ∀ s, stateDist s s₀ ≤ δ →
      dist ((w : ℝ), s) (t₀, s₀) < δ₁ := fun w hw s hs ↦
    max_lt (hw.trans_lt (by linarith)) ((dist_eq_norm s s₀).trans_lt
      (((norm_sub_le_stateDist s s₀).trans hs).trans_lt (by nlinarith)))
  have hstrict := hδ₁' (y := (((t : ℝ), pathState v ω), ((u : ℝ), pathState u ω))) (max_lt
    (hdist t (by
      have h3 := abs_le.1 (htime u h1)
      exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩) _ h2)
    (hdist u ((htime u h1).trans (by linarith)) _ h1)) k
  set A := empiricalMean u ω
  set N := ‖(windowMap u ζ ω).1‖
  have hsq : √ζ * √ζ = ζ := Real.mul_self_sqrt hζ.le
  have hsζ : 0 < √ζ := Real.sqrt_pos.2 hζ
  have hN : 0 ≤ √ζ * N := mul_nonneg hsζ.le (norm_nonneg _)
  have hA : 0 ≤ ζ * |A| := mul_nonneg hζ.le (abs_nonneg A)
  -- the increment of the state
  set y : α → ℝ := (pathState v ω).1 - (pathState u ω).1
  set a : α → ℝ := (pathState v ω).2 - (pathState u ω).2
  have hsplit : (((t : ℝ), pathState v ω) - ((u : ℝ), pathState u ω) : ℝ × (α → ℝ) × (α → ℝ)) =
      (0, y, 0) + ((t : ℝ) - u, 0, a) := by simp [y, a, Prod.ext_iff]
  have hd : ‖(((t : ℝ), pathState v ω) - ((u : ℝ), pathState u ω) : ℝ × (α → ℝ) × (α → ℝ))‖ ≤
      2 * K ^ 2 * (√ζ * N) + 3 * K * (ζ * (1 + |A|)) := by
    refine max_le ?_ ((norm_sub_le_stateDist _ _).trans h3)
    change |(t : ℝ) - u| ≤ _
    rw [abs_of_nonneg hut']
    have : 0 ≤ 2 * K ^ 2 * (√ζ * N) := by positivity
    have : 1 * (ζ * (1 + |A|)) ≤ 3 * K * (ζ * (1 + |A|)) := by gcongr; linarith
    linarith
  have hy : ∑ l, y l = 0 := by
    have h3 : ∀ w : I, 0 < w → ∑ l, (pathState w ω).1 l = 0 := fun w hw ↦ by
      simp only [pathState, Finset.sum_sub_distrib, ← Finset.sum_mul, hω.2.2 w, empiricalMean]
      rw [mul_inv_cancel_left₀ (unitInterval.coe_pos.2 hw).ne', sub_self]
    simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, h3 v (hu.trans_le huv), h3 u hu, sub_self]
  have h5 : |D k ((t : ℝ) - u, 0, a)| ≤ M * ζ := ((D k).le_opNorm _).trans (by
    refine mul_le_mul (hM' k).2 (max_le ?_ (max_le (by simpa using hζ.le)
      ((pi_norm_le_iff_of_nonneg hζ.le).2 fun l ↦ ?_))) (norm_nonneg _) hM0
    · change |(t : ℝ) - u| ≤ _
      rw [abs_of_nonneg hut']
      linarith
    · have h := Incognita.P001.sub_mem_Icc_of_mem_allocations hω huv l
      change |ω.2 v l - ω.2 u l| ≤ ζ
      rw [abs_of_nonneg h.1]
      exact h.2.trans (by rw [hv]; nlinarith [s.property.2]))
  dsimp only at hstrict
  rw [hsplit, map_add, hDd k y hy, ← hsplit, Real.norm_eq_abs] at hstrict
  replace hstrict := hstrict.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  -- collect the errors
  have h8 : ε / (4 * K ^ 2) * (2 * K ^ 2 * (√ζ * N) + 3 * K * (ζ * (1 + |A|))) ≤
      ε / 2 * (√ζ * N) + ε * (ζ * (1 + |A|)) := by
    have : ε / (4 * K ^ 2) * (2 * K ^ 2 * (√ζ * N) + 3 * K * (ζ * (1 + |A|))) =
        ε / 2 * (√ζ * N) + 3 / (4 * K) * (ε * (ζ * (1 + |A|))) := by field_simp; ring
    rw [this]
    have h9 : 3 / (4 * K) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) h9)
  have h9 : 2 / t₀ * (K * (√ζ * N) + ζ * |A|) * (δ * M) ≤
      ε / 2 * (√ζ * N) + 2 * M / t₀ * (ζ * (1 + |A|)) := by
    have h10 : 2 / t₀ * (K * (√ζ * N) + ζ * |A|) * (δ * M) =
        δ * (4 * M * K) / t₀ / 2 * (√ζ * N) + 2 * M / t₀ * (δ * (ζ * |A|)) := by ring
    rw [h10]
    have h11 : δ * (4 * M * K) / t₀ ≤ ε := (div_le_iff₀ ht₀).2 hδ4
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) hN)
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [mul_le_of_le_one_left hA hδ1]
  have h10 : √ζ * (ε * N + (ε + 2 * M + 2 * M / t₀) * (√ζ * (1 + |A|))) =
      ε * (√ζ * N) + (ε + 2 * M + 2 * M / t₀) * (ζ * (1 + |A|)) := by
    linear_combination (ε + 2 * M + 2 * M / t₀) * (1 + |A|) * hsq
  have hMA : |A| * (ζ * M) + M * ζ ≤ 2 * M * (ζ * (1 + |A|)) := by
    linarith [mul_nonneg hM0 hζ.le, mul_nonneg hM0 hA]
  rw [← mul_le_mul_iff_right₀ hsζ, h10]
  refine le_of_eq_of_le (b := |postMean ρ t (pathState v ω) k - postMean ρ u (pathState u ω) k -
    √ζ * ∑ l, (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) * (windowMap u ζ ω).1 s l|) ?_ ?_
  · rw [← abs_of_pos hsζ, ← abs_mul, abs_of_pos hsζ, mul_sub, mul_inv_cancel_left₀ hsζ.ne']
  · have h12 := abs_le.1 (hstrict.trans h8)
    have h13 := abs_le.1 (h4.trans (add_le_add h9 le_rfl))
    have h14 := abs_le.1 h5
    simp only [y, Pi.sub_apply] at h12
    exact abs_le.2 ⟨by linarith [h12.1, h13.1, h14.1], by linarith [h12.2, h13.2, h14.2]⟩

end Incognita.P017
