/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.Actions
public import Incognita.P001.Likelihood
public import Incognita.P001.VitaliWeak
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # P001, `lem:g-compact`(iii): the limit policies form a convex closed set

Two of the three parts of [INC-P001, Lemma `lem:g-compact`(iii)]: the set `𝒲` of limit policies
is convex (Step 3 of the paper's proof) and closed for the weak topology (Step 5). Tightness
(Step 4) is not proved here.

Closedness follows the paper's Step 5. Let `Q_n → Q` with `Q_n ∈ 𝒲`. The set of the pairs
`(X, τ)` with `X(0) = 0` and `τ ∈ 𝒜` is closed, so it carries `Q` (portmanteau). For a process
`M` of `𝓜` (a continuous function of the coordinate `(X(t), τ(t))`), `u ≤ t` and a bounded
continuous `ζ` on `Ω`, `E_{Q_n}[(M_t - M_u) ζ(ω(· ∧ u))] = 0` passes to the limit by
`vitali_weak`, with the uniform second moments of `M` under limit policies. Instead of the
paper's monotone class argument, the identity for all bounded continuous `ζ` says that two finite
measures on `Ω`, the images by `ω ↦ ω(· ∧ u)` of `(M_t - M_u)^± · Q`, are equal
(`ext_of_forall_integral_eq_of_IsFiniteMeasure`); every set of `𝓕_u` is the preimage of a Borel
set by `ω ↦ ω(· ∧ u)`, so `E_Q[(M_t - M_u) 1_A] = 0` for `A ∈ 𝓕_u`.

## Main statements

* `Incognita.P001.martingale_of_tendsto`: a continuous function of the coordinate that is a
  martingale under every `Q_n`, with second moments bounded uniformly, is a martingale under the
  weak limit `Q`.
* `Incognita.P001.isLimitPolicy_of_tendsto`, `Incognita.P001.isClosed_setOf_isLimitPolicy`: `𝒲` is
  closed.
* `Incognita.P001.isLimitPolicy_convexComb`: `𝒲` is convex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-! ### The stopped path `ω(· ∧ u)` -/

section Stop

/-- Every set of `𝓕_u` is the preimage of a Borel set of `Ω` by the stopped path
`ω ↦ ω(· ∧ u)` (here `ω ↦ (ω.1 ∘ c, ω.2 ∘ c)` for a map `c` of `[0, 1]` with `c s = s ∧ u`):
the coordinates up to time `u` are those of the stopped path. -/
lemma exists_preimage_stop {u : I} {c : C(I, I)} (hc : ∀ s, c s = min s u) {A : Set (Omega α)}
    (hA : MeasurableSet[filtration α u] A) :
    ∃ B : Set (Omega α), MeasurableSet B ∧
      A = (fun ω : Omega α ↦ (ω.1.comp c, ω.2.comp c)) ⁻¹' B := by
  have hle : filtration α u ≤ MeasurableSpace.comap
      (fun ω : Omega α ↦ (ω.1.comp c, ω.2.comp c)) inferInstance := by
    change (⨆ r ≤ u, MeasurableSpace.comap (fun ω : Omega α ↦ (ω.1 r, ω.2 r)) inferInstance) ≤ _
    refine iSup₂_le fun r hr ↦ ?_
    have e : (fun ω : Omega α ↦ (ω.1 r, ω.2 r)) =
        (fun ω : Omega α ↦ (ω.1 r, ω.2 r)) ∘ fun ω : Omega α ↦ (ω.1.comp c, ω.2.comp c) := by
      ext ω <;> simp [hc, min_eq_left hr]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coord α r).comap_le
  obtain ⟨B, hB, rfl⟩ := hle A hA
  exact ⟨B, hB, rfl⟩

/-- The stopped path `ω ↦ ω(· ∧ u)` is `𝓕_u`-measurable. -/
lemma measurable_stop {u : I} {c : C(I, I)} (hc : ∀ s, c s = min s u) :
    Measurable[filtration α u] fun ω : Omega α ↦ (ω.1.comp c, ω.2.comp c) := by
  have hcoord : ∀ s, Measurable[filtration α u] fun ω : Omega α ↦ (ω.1 (c s), ω.2 (c s)) :=
    fun s ↦ ((Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord α t).stronglyMeasurable) (c s)).measurable).mono
      ((filtration α).mono (by rw [hc]; exact min_le_right s u)) le_rfl
  refine Measurable.prodMk ?_ ?_
  · exact (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (filtration α u) _).2
      fun s ↦ (hcoord s).fst
  · exact (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (filtration α u) _).2
      fun s ↦ (hcoord s).snd

end Stop

/-! ### Martingales under a weak limit -/

section Limit

omit [Fintype α] in
/-- `((a - b) c)² ≤ 2 B² (a² + b²)` for `|c| ≤ B`. -/
private lemma sq_sub_mul_le (a b : ℝ) {c B : ℝ} (hc : |c| ≤ B) :
    ((a - b) * c) ^ 2 ≤ 2 * B ^ 2 * (a ^ 2 + b ^ 2) := by
  have h1 : c ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h2 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  rw [mul_pow]
  calc (a - b) ^ 2 * c ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * B ^ 2 :=
        mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
    _ = 2 * B ^ 2 * (a ^ 2 + b ^ 2) := by ring

variable [Nontrivial α] {g : (α → ℝ) × (α → ℝ) → ℝ} {Qs : ℕ → ProbabilityMeasure (Omega α)}
  {Q : ProbabilityMeasure (Omega α)}

/-- Step 5 of [INC-P001, Lemma `lem:g-compact`], for one process: if `M_t = g(X(t), τ(t))` with
`g` continuous is a martingale under every `Q_n`, with `E_{Q_n}[M_t²] ≤ C` for all `n` and `t`,
and `Q_n → Q` weakly, then `M` is a martingale under `Q`. -/
lemma martingale_of_tendsto (hg : Continuous g) (hQ : Tendsto Qs atTop (𝓝 Q))
    (hM : ∀ n, Martingale (fun t (ω : Omega α) ↦ g (ω.1 t, ω.2 t)) (filtration α)
      (Qs n : Measure (Omega α)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n t, ∫⁻ ω, ENNReal.ofReal (g (ω.1 t, ω.2 t) ^ 2) ∂(Qs n : Measure (Omega α)) ≤ C) :
    Martingale (fun t (ω : Omega α) ↦ g (ω.1 t, ω.2 t)) (filtration α) (Q : Measure (Omega α)) := by
  set f : I → Omega α → ℝ := fun t ω ↦ g (ω.1 t, ω.2 t) with hf_def
  have hfc : ∀ t, Continuous (f t) := fun t ↦ hg.comp (by fun_prop)
  have hadapt : StronglyAdapted (filtration α) f := fun t ↦ stronglyMeasurable_comp_coord hg t
  -- integrability under the limit, by the first claim of `vitali_weak`
  have hint : ∀ t, Integrable (f t) (Q : Measure (Omega α)) := fun t ↦ by
    refine Incognita.ProbabilityMeasure.integrable_of_lintegral_sq_ne_top (hfc t) ?_
    have := (vitali_weak (Θ := ℝ) (f := fun p ↦ f t p.2) ((hfc t).comp continuous_snd)
      (tendsto_const_nhds (x := (0 : ℝ))) hQ
      ((iSup_le fun n ↦ hb n t).trans_lt hC.lt_top)).1
    simpa using this.ne
  have hset : ∀ u t, u ≤ t → ∀ A, MeasurableSet[filtration α u] A →
      ∫ ω in A, f t ω ∂(Q : Measure (Omega α)) = ∫ ω in A, f u ω ∂(Q : Measure (Omega α)) := by
    intro u t hut A hA
    set c : C(I, I) := ⟨fun s ↦ min s u, by fun_prop⟩ with hc_def
    have hc : ∀ s, c s = min s u := fun _ ↦ rfl
    set φ : Omega α → Omega α := fun ω ↦ (ω.1.comp c, ω.2.comp c) with hφ_def
    have hφc : Continuous φ := by
      refine Continuous.prodMk ?_ ?_
      · exact (ContinuousMap.continuous_precomp c).comp continuous_fst
      · exact (ContinuousMap.continuous_precomp c).comp continuous_snd
    have hφm : Measurable φ := hφc.measurable
    set D : Omega α → ℝ := fun ω ↦ f t ω - f u ω with hD_def
    have hDi : Integrable D (Q : Measure (Omega α)) := (hint t).sub (hint u)
    -- Step 1: `E_Q[D ζ(ω(· ∧ u))] = 0` for every bounded continuous `ζ`
    have h1 : ∀ ζ : Omega α →ᵇ ℝ, ∫ ω, D ω * ζ (φ ω) ∂(Q : Measure (Omega α)) = 0 := by
      intro ζ
      have hcont : Continuous fun p : ℝ × Omega α ↦ D p.2 * ζ (φ p.2) :=
        (((hfc t).sub (hfc u)).comp continuous_snd).mul
          (ζ.continuous.comp (hφc.comp continuous_snd))
      have hbd : (⨆ n, ∫⁻ ω, ENNReal.ofReal ((D ω * ζ (φ ω)) ^ 2)
          ∂(Qs n : Measure (Omega α))) < ⊤ := by
        refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
            ⟨hC.lt_top, hC.lt_top⟩) : ENNReal.ofReal (2 * ‖ζ‖ ^ 2) * (C + C) < ⊤)
        calc ∫⁻ ω, ENNReal.ofReal ((D ω * ζ (φ ω)) ^ 2) ∂(Qs n : Measure (Omega α))
            ≤ ∫⁻ ω, ENNReal.ofReal (2 * ‖ζ‖ ^ 2) *
                (ENNReal.ofReal (f t ω ^ 2) + ENNReal.ofReal (f u ω ^ 2))
                ∂(Qs n : Measure (Omega α)) := by
              refine lintegral_mono fun ω ↦ ?_
              rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal
                (sq_sub_mul_le (f t ω) (f u ω)
                  (by simpa [Real.norm_eq_abs] using ζ.norm_coe_le_norm (φ ω)))
          _ = ENNReal.ofReal (2 * ‖ζ‖ ^ 2) *
                (∫⁻ ω, ENNReal.ofReal (f t ω ^ 2) ∂(Qs n : Measure (Omega α)) +
                  ∫⁻ ω, ENNReal.ofReal (f u ω ^ 2) ∂(Qs n : Measure (Omega α))) := by
              rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
          _ ≤ ENNReal.ofReal (2 * ‖ζ‖ ^ 2) * (C + C) := by gcongr <;> exact hb n _
      have hlim := (vitali_weak (Θ := ℝ) (f := fun p ↦ D p.2 * ζ (φ p.2)) hcont
        (tendsto_const_nhds (x := (0 : ℝ))) hQ hbd).2
      have hzero : ∀ n, ∫ ω, D ω * ζ (φ ω) ∂(Qs n : Measure (Omega α)) = 0 := fun n ↦
        Incognita.Martingale.integral_sub_mul_eq_zero (hM n) hut
          ((ζ.continuous.measurable.comp (measurable_stop hc)).stronglyMeasurable)
          (C := ‖ζ‖) fun ω ↦ by simpa [Real.norm_eq_abs] using ζ.norm_coe_le_norm (φ ω)
      simp only [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    -- Step 2: the images of `D⁺ · Q` and `D⁻ · Q` by the stopped path are equal
    set Q' : Measure (Omega α) := (Q : Measure (Omega α)) with hQ'
    have : IsFiniteMeasure (Q'.withDensity fun ω ↦ ENNReal.ofReal (D ω)) :=
      isFiniteMeasure_withDensity_ofReal hDi.2
    have : IsFiniteMeasure (Q'.withDensity fun ω ↦ ENNReal.ofReal (-D ω)) :=
      isFiniteMeasure_withDensity_ofReal hDi.neg.2
    have hDm : Measurable D := ((hfc t).sub (hfc u)).measurable
    have hint_map : ∀ (s : ℝ → ℝ), Measurable s → ∀ ζ : Omega α →ᵇ ℝ,
        ∫ x, ζ x ∂((Q'.withDensity fun ω ↦ ENNReal.ofReal (s (D ω))).map φ) =
          ∫ ω, max (s (D ω)) 0 * ζ (φ ω) ∂Q' := fun s hs ζ ↦ by
      have hsm : AEMeasurable (fun ω ↦ ENNReal.ofReal (s (D ω))) Q' :=
        (hs.comp hDm).ennreal_ofReal.aemeasurable
      rw [integral_map hφm.aemeasurable ζ.continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀
hsm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp [ENNReal.toReal_ofReal']
    have hbdd : ∀ ζ : Omega α →ᵇ ℝ, ∀ᵐ ω ∂Q', ‖ζ (φ ω)‖ ≤ ‖ζ‖ := fun ζ ↦
      ae_of_all _ fun ω ↦ ζ.norm_coe_le_norm (φ ω)
    have hmeq : (Q'.withDensity fun ω ↦ ENNReal.ofReal (D ω)).map φ =
        (Q'.withDensity fun ω ↦ ENNReal.ofReal (-D ω)).map φ := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ζ ↦ ?_
      have e1 := hint_map (fun x ↦ x) measurable_id ζ
      have e2 := hint_map (fun x ↦ -x) measurable_neg ζ
      have i1 : Integrable (fun ω ↦ max (D ω) 0 * ζ (φ ω)) Q' :=
        hDi.pos_part.mul_bdd (ζ.continuous.comp hφc).aestronglyMeasurable (hbdd ζ)
      have i2 : Integrable (fun ω ↦ max (-D ω) 0 * ζ (φ ω)) Q' :=
        hDi.neg_part.mul_bdd (ζ.continuous.comp hφc).aestronglyMeasurable (hbdd ζ)
      rw [e1, e2, ← sub_eq_zero, ← integral_sub i1 i2]
      simp only [← sub_mul, max_zero_sub_eq_self]
      exact h1 ζ
    -- Step 3: every set of `𝓕_u` is the preimage of a Borel set by the stopped path
    obtain ⟨B, hB, rfl⟩ := exists_preimage_stop hc hA
    have hμ := congrArg (fun μ : Measure (Omega α) ↦ μ B) hmeq
    rw [Measure.map_apply hφm hB, Measure.map_apply hφm hB, withDensity_apply _ (hφm hB),
      withDensity_apply _ (hφm hB)] at hμ
    rw [← sub_eq_zero, ← integral_sub (hint t).integrableOn (hint u).integrableOn]
    change ∫ ω in φ ⁻¹' B, D ω ∂Q' = 0
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hDi.restrict, hμ, sub_self]
  have hM' := martingale_map (P := (Q : Measure (Omega α))) measurable_id hadapt hint
    fun u t hut A hA ↦ by simpa using hset u t hut A hA
  rwa [Measure.map_id] at hM'

end Limit

/-! ### The set of limit policies is closed -/

section Closed

variable [Nontrivial α] [DecidableEq α]

omit [Nontrivial α] [DecidableEq α] in
/-- The set of the pairs `(X, τ)` with `X(0) = 0` and `τ` an allocation is closed. -/
lemma isClosed_setOf_mem_allocations :
    IsClosed {ω : Omega α | ω.1 0 = 0 ∧ ω.2 ∈ allocations α} := by
  rw [Set.ofPred_and]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  have h1 : IsClosed {ω : Omega α | ∀ k, Monotone fun t ↦ ω.2 t k} := by
    simp only [Monotone, Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {ω : Omega α | ω.2 0 = 0} := isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {ω : Omega α | ∀ t, ∑ k, ω.2 t k = t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) continuous_const
  have : {ω : Omega α | ω.2 ∈ allocations α} =
      {ω : Omega α | ∀ k, Monotone fun t ↦ ω.2 t k} ∩ {ω : Omega α | ω.2 0 = 0} ∩
        {ω : Omega α | ∀ t, ∑ k, ω.2 t k = t} := by
    ext ω
    simp [allocations, and_assoc]
  rw [this]
  exact (h1.inter h2).inter h3

omit [Nontrivial α] in
/-- `E_Q[X_k(t)⁴] ≤ |C₄|` for a limit policy `Q`, from the fourth-moment bound of
[INC-P001, Lemma `lem:g-compact`(ii)] with `u = 0` (`X(0) = 0` under `Q`). -/
lemma lintegral_coord_pow_four_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {C₄ : ℝ}
    (hC₄ : ∀ (k : α) (u t : I), u ≤ t →
      Integrable (fun ω ↦ (ω.1 t k - ω.1 u k) ^ 4) Q ∧
        ∫ ω, (ω.1 t k - ω.1 u k) ^ 4 ∂Q ≤ C₄ * ((t : ℝ) - u) ^ 2) (k : α) (t : I) :
    ∫⁻ ω, ENNReal.ofReal (ω.1 t k ^ 4) ∂Q ≤ ENNReal.ofReal |C₄| := by
  obtain ⟨hi, hle⟩ := hC₄ k 0 t (unitInterval.nonneg' (t := t))
  have hae : (fun ω : Omega α ↦ ENNReal.ofReal (ω.1 t k ^ 4)) =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal ((ω.1 t k - ω.1 0 k) ^ 4) :=
    hQ.ae_mem.mono fun ω hω ↦ by simp [hω.1]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  have ht0 : (0 : ℝ) ≤ t := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  simp only [Set.Icc.coe_zero, sub_zero]
  nlinarith [le_abs_self C₄, abs_nonneg C₄, mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1 :
    (t : ℝ) ^ 2 ≤ 1) (abs_nonneg C₄), sq_nonneg (t : ℝ)]

omit [Nontrivial α] in
/-- `E_Q[(X_k(t) X_j(t) - 1{k = j} τ_k(t))²] ≤ 2|C₄| + 2` for a limit policy `Q`. -/
lemma lintegral_sq_coord_mul_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {C₄ : ℝ}
    (hC₄ : ∀ (k : α) (u t : I), u ≤ t →
      Integrable (fun ω ↦ (ω.1 t k - ω.1 u k) ^ 4) Q ∧
        ∫ ω, (ω.1 t k - ω.1 u k) ^ 4 ∂Q ≤ C₄ * ((t : ℝ) - u) ^ 2) (k j : α) (t : I) :
    ∫⁻ ω, ENNReal.ofReal ((ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) ^ 2) ∂Q ≤
      ENNReal.ofReal |C₄| + ENNReal.ofReal |C₄| + 2 := by
  have hpt : ∀ᵐ ω ∂Q, ENNReal.ofReal ((ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) ^ 2) ≤
      ENNReal.ofReal (ω.1 t k ^ 4) + ENNReal.ofReal (ω.1 t j ^ 4) + 2 := by
    filter_upwards [hQ.ae_mem] with ω hω
    have hτ : |if k = j then ω.2 t k else 0| ≤ 1 := by
      split_ifs
      · exact abs_le.2 ⟨by linarith [(mem_Icc_of_mem_allocations α hω.2 t k).1],
          (mem_Icc_of_mem_allocations α hω.2 t k).2⟩
      · simp
    set a := ω.1 t k
    set b := ω.1 t j
    set e := if k = j then ω.2 t k else 0
    have he : e ^ 2 ≤ 1 := by nlinarith [sq_abs e, abs_nonneg e]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_add (by positivity) zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (a * b + e), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a * b - e)]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_left (by fun_prop)]
  have := hQ.isProbabilityMeasure
  gcongr
  · exact lintegral_coord_pow_four_le hQ hC₄ k t
  · exact lintegral_coord_pow_four_le hQ hC₄ j t
  · simp

/-- Step 5 of [INC-P001, Lemma `lem:g-compact`]: a weak limit of limit policies is a limit
policy. -/
lemma isLimitPolicy_of_tendsto {Qs : ℕ → ProbabilityMeasure (Omega α)}
    {Q : ProbabilityMeasure (Omega α)} (hQ : Tendsto Qs atTop (𝓝 Q))
    (hQs : ∀ n, IsLimitPolicy α (Qs n : Measure (Omega α))) :
    IsLimitPolicy α (Q : Measure (Omega α)) := by
  obtain ⟨C₄, hC₄⟩ := limitPolicy_fourth_moment
  have hF := isClosed_setOf_mem_allocations (α := α)
  refine ⟨inferInstance, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · have h1 : ∀ n, (Qs n : Measure (Omega α)) {ω | ω.1 0 = 0 ∧ ω.2 ∈ allocations α} = 1 :=
      fun n ↦ (prob_compl_eq_zero_iff hF.measurableSet).1 (ae_iff.1 (hQs n).ae_mem)
    have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hF
    simp only [h1, limsup_const] at this
    exact ae_iff.2 ((prob_compl_eq_zero_iff hF.measurableSet).2 (le_antisymm prob_le_one this))
  · refine martingale_of_tendsto (g := fun p ↦ p.1 k) (by fun_prop) hQ
      (fun n ↦ (hQs n).martingale k) (C := 1 + Fintype.card α) (by simp) fun n t ↦ ?_
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_bound_le (hQs n) t)
    have := Finset.single_le_sum (f := fun j ↦ ω.1 t j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
    simp only at this ⊢
    linarith
  · refine martingale_of_tendsto
      (g := fun p ↦ p.1 k * p.1 j - if k = j then p.2 k else 0) (by split_ifs <;> fun_prop) hQ
      (fun n ↦ (hQs n).martingale_mul k j)
      (C := ENNReal.ofReal |C₄| + ENNReal.ofReal |C₄| + 2) (by simp) fun n t ↦ ?_
    exact lintegral_sq_coord_mul_le (hQs n) (hC₄ α _ (hQs n)) k j t

/-- Step 5 of [INC-P001, Lemma `lem:g-compact`]: the set `𝒲` of limit policies is closed in
`𝒫(Ω)` for the weak topology. The space `𝒫(Ω)` is metrizable (Lévy–Prokhorov), so sequences
suffice. -/
lemma isClosed_setOf_isLimitPolicy :
    IsClosed {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure (Omega α))} :=
  IsSeqClosed.isClosed fun _ _ hQs hQ ↦ isLimitPolicy_of_tendsto hQ hQs

end Closed

/-! ### The set of limit policies is convex -/

/-- Step 3 of [INC-P001, Lemma `lem:g-compact`]: for limit policies `Q, Q'` and `λ ∈ [0, 1]`,
`λ Q + (1 - λ) Q'` is a limit policy: the mixture of `Q, Q'` by the law
`λ δ_true + (1 - λ) δ_false` on `Bool` ([INC-P001, Lemma `lem:g-act`(iv)], `act_mixture`). -/
lemma isLimitPolicy_convexComb [Nontrivial α] [DecidableEq α] {Q Q' : Measure (Omega α)}
    (hQ : IsLimitPolicy α Q) (hQ' : IsLimitPolicy α Q') {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    IsLimitPolicy α (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') := by
  set lam : Measure Bool :=
    ENNReal.ofReal l • Measure.dirac true + ENNReal.ofReal (1 - l) • Measure.dirac false
  have : IsProbabilityMeasure lam := ⟨by
    simp [lam, ← ENNReal.ofReal_add hl.1 (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l)]⟩
  have hm : Measurable fun b : Bool ↦ cond b Q Q' := measurable_of_countable _
  have hmix := (act_mixture (fun b ↦ cond b Q Q') (fun b ↦ by cases b <;> assumption)
    (fun A hA ↦ (Measure.measurable_coe hA).comp hm) lam).1
  have e : lam.bind (fun b ↦ cond b Q Q') =
      ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q' := by
    ext s hs
    rw [Measure.bind_apply hs hm.aemeasurable]
    simp [lam, lintegral_add_measure, lintegral_smul_measure]
  rwa [e] at hmix

end Incognita.P001
