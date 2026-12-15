/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TimeChange
public import TauCeti.Probability.Process.HittingTime
public import Mathlib.Probability.Kernel.Representation

/-! # P001, `lem:skor`: the exit of a Brownian motion from a random interval

Steps of the proof of the frozen statement `Incognita.Statements.P001.skorokhod_embedding`
[INC-P001, Lemma `lem:skor`]: the first stopping time `ρ_1`, the exit time of `B` from an interval
`(a(V), b(V))` drawn at time `0`. The paper cites the construction [Bil95, Section 37]; here the
exit is analysed directly, for endpoints `a ≤ 0 ≤ b` that are `ℱ_0`-measurable random variables,
relative to any filtration `ℱ` for which `W` is a Brownian motion with continuous paths.

The exit time is Mathlib's `hittingAfter` of the closed set `[0, ∞)` by the continuous adapted
process `max (a - W_t) (W_t - b)`, from time `0`: a stopping time by Tau Ceti's closed-set entrance
times (`isStoppingTime_exit`). Up to the exit `a ≤ W ≤ b`, and at a finite exit `W ∈ {a, b}`
(`exit_bounds`, `exit_value`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability

open scoped NNReal ENNReal Topology

namespace Incognita.P001

section Exit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {a b : Ω → ℝ}

/-- The exit time of `W` from `(a, b)`, `a, b` measurable at time `0`, is a stopping time. -/
lemma isStoppingTime_exit (hWa : Adapted ℱ W) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b) :
    IsStoppingTime ℱ
      (hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) := by
  refine Adapted.isStoppingTime_hittingAfter_of_isClosed (fun t ↦ ?_) (fun ω ↦ ?_) isClosed_Ici 0
  · have ha' : Measurable[ℱ t] a := ha.mono (ℱ.mono zero_le) le_rfl
    have hb' : Measurable[ℱ t] b := hb.mono (ℱ.mono zero_le) le_rfl
    exact (ha'.sub (hWa t)).max ((hWa t).sub hb')
  · have := hWc ω
    fun_prop

/-- Up to the exit time, the path stays in `[a, b]` (when it starts there). -/
lemma exit_bounds (hWc : ∀ ω, Continuous fun t ↦ W t ω) {ω : Ω} (h0 : a ω ≤ W 0 ω)
    (h0' : W 0 ω ≤ b ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤
      hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0 ω) :
    a ω ≤ W t ω ∧ W t ω ≤ b ω := by
  have hc : Continuous fun t ↦ max (a ω - W t ω) (W t ω - b ω) := by
    have := hWc ω
    fun_prop
  have h := hc.le_of_le_hittingAfter_Ici zero_le (by simp; constructor <;> linarith) ht
  simp only [max_le_iff] at h
  constructor <;> linarith [h.1, h.2]

/-- At a finite exit time, the path is at `a` or at `b` (when it starts in `[a, b]`). -/
lemma exit_value (hWc : ∀ ω, Continuous fun t ↦ W t ω) {ω : Ω} (h0 : a ω ≤ W 0 ω)
    (h0' : W 0 ω ≤ b ω)
    (hfin : hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0 ω ≠ ⊤) :
    stoppedValue W (hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) ω =
        a ω ∨
      stoppedValue W (hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) ω =
        b ω := by
  have hc : Continuous fun t ↦ max (a ω - W t ω) (W t ω - b ω) := by
    have := hWc ω
    fun_prop
  obtain ⟨u, hu, -, hmem⟩ := isClosed_Ici.exists_hittingAfter_eq (X := fun t ω ↦
    max (a ω - W t ω) (W t ω - b ω)) hc hfin
  have hb := exit_bounds hWc h0 h0' hu.ge
  simp only [stoppedValue, hu]
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  simp only [mem_Ici, le_max_iff, sub_nonneg] at hmem
  rcases hmem with h | h
  · exact Or.inl (le_antisymm h hb.1)
  · exact Or.inr (le_antisymm hb.2 h)

end Exit

section OptionalSampling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Optional sampling at a bounded stopping time against a bounded `ℱ_0`-measurable variable:
`E[h M_τ] = E[h M_0]`. -/
lemma integral_mul_stoppedValue_eq {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) {h : Ω → ℝ} (hh : StronglyMeasurable[ℱ 0] h) {K : ℝ}
    (hK : ∀ ω, |h ω| ≤ K) :
    ∫ ω, h ω * stoppedValue M τ ω ∂P = ∫ ω, h ω * M 0 ω ∂P := by
  have hσ := isStoppingTime_const ℱ (0 : ℝ≥0)
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc
  have hce := hM.stoppedValue_ae_eq_condExp_of_le_of_ae_isRightContinuous hprog
    (ae_of_all _ fun ω ↦ (hMc ω).isRightContinuous) hτ hσ (fun ω ↦ zero_le) hb
  rw [IsStoppingTime.measurableSpace_const, stoppedValue_const] at hce
  have hint := (integral_stoppedValue_eq hM hMc hτ hb).1
  calc ∫ ω, h ω * stoppedValue M τ ω ∂P
      = ∫ ω, (P[h * stoppedValue M τ | ℱ 0]) ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, h ω * M 0 ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le 0) hh hint K
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK ω), hce] with ω h1 h2
        rw [h1, Pi.mul_apply, ← h2]

/-- Optional sampling of `W` and of `W² - t` at a bounded stopping time against a bounded
`ℱ_0`-measurable variable: `E[h W_τ] = 0` and `E[h W_τ²] = E[h τ]`. -/
lemma integral_mul_stoppedValue_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) {h : Ω → ℝ} (hh : StronglyMeasurable[ℱ 0] h) {K : ℝ}
    (hK : ∀ ω, |h ω| ≤ K) :
    ∫ ω, h ω * stoppedValue W τ ω ∂P = 0 ∧
      ∫ ω, h ω * stoppedValue W τ ω ^ 2 ∂P = ∫ ω, h ω * ((τ ω).untopA : ℝ) ∂P := by
  have h0 : W 0 =ᵐ[P] 0 := hW.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hhm : AEStronglyMeasurable h P := (hh.mono (ℱ.le 0)).aestronglyMeasurable
  have hhb : ∀ᵐ ω ∂P, ‖h ω‖ ≤ K := ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK ω
  refine ⟨?_, ?_⟩
  · rw [integral_mul_stoppedValue_eq hW.martingale hWc hτ hb hh hK]
    refine (integral_congr_ae (h0.mono fun ω hω ↦ ?_)).trans (integral_zero _ _)
    simp [hω]
  · have hNc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω ^ 2 - (t : ℝ) := fun ω ↦ by
      have := hWc ω
      fun_prop
    have he := integral_mul_stoppedValue_eq (P := P) hW.martingale_sq_sub hNc hτ hb hh hK
    have hsv : stoppedValue (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) τ =
        fun ω ↦ stoppedValue W τ ω ^ 2 - ((τ ω).untopA : ℝ) := rfl
    rw [hsv] at he
    have hz : ∫ ω, h ω * (W 0 ω ^ 2 - ((0 : ℝ≥0) : ℝ)) ∂P = 0 := by
      refine (integral_congr_ae (h0.mono fun ω hω ↦ ?_)).trans (integral_zero _ _)
      simp [hω]
    rw [hz] at he
    have hτb : ∀ ω, ((τ ω).untopA : ℝ) ≤ T := fun ω ↦
      NNReal.coe_le_coe.2 (WithTop.untopA_le (hb ω))
    have hτi : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
      Integrable.of_bound (measurable_untopA_real hτ).aestronglyMeasurable T
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg NNReal.zero_le_coe]
          exact hτb ω)
    have hi1 := (integral_stoppedValue_sq hW hWc hτ hb).1.bdd_mul hhm hhb
    have hi2 := hτi.bdd_mul hhm hhb
    simp_rw [mul_sub] at he
    rw [integral_sub hi1 hi2] at he
    linarith

end OptionalSampling

section ExitLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {a b : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- A finite time `x` is eventually below the integers: `min x n = x` for all large `n`. -/
lemma eventually_min_natCast_eq {x : WithTop ℝ≥0} (hx : x ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, min x ((n : ℝ≥0) : WithTop ℝ≥0) = x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (x.untop hx)
  refine eventually_atTop.2 ⟨N, fun n hn ↦ min_eq_left ?_⟩
  rw [← WithTop.coe_untop _ hx, WithTop.coe_le_coe]
  exact_mod_cast hN.trans (by exact_mod_cast hn)

omit [IsProbabilityMeasure P] in
/-- Almost surely (where `W_0 = 0`), the path stays in `[a, b]` up to the exit time `τ`, and the
stopped values `W_{τ ∧ n}` lie in `[a, b]`. -/
lemma ae_exit_bounds (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) :
    ∀ᵐ ω ∂P, ∀ n : ℝ≥0, a ω ≤ stoppedValue W (fun ω ↦ min (τ ω) n) ω ∧
      stoppedValue W (fun ω ↦ min (τ ω) n) ω ≤ b ω := by
  filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω n
  have hne : min (τ ω) (n : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top
    (min_le_right _ _)
  have hle : (((min (τ ω) (n : WithTop ℝ≥0)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
    rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
    exact min_le_left _ _
  subst hτ
  exact exit_bounds hWc (by simp [hω, (hab ω).1]) (by simp [hω, (hab ω).2]) hle

omit [IsProbabilityMeasure P] in
/-- Almost surely, at a finite exit time the path is at `a` or at `b`. -/
lemma ae_exit_value (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ → stoppedValue W τ ω = a ω ∨ stoppedValue W τ ω = b ω := by
  filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hfin
  subst hτ
  exact exit_value hWc (by simp [hω, (hab ω).1]) (by simp [hω, (hab ω).2]) hfin

/-- The exit time of `(a, b)`, with `ℱ_0`-measurable endpoints `a ≤ 0 ≤ b`, is almost surely
finite: on `{|a|, |b| ≤ C}`, `n P(τ = ∞) ≤ E[τ ∧ n] = E[W_{τ ∧ n}²] ≤ C²`. -/
lemma ae_exit_ne_top (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b) (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hbd := ae_exit_bounds (P := P) hW hWc hab hτ
  set G : ℕ → Set Ω := fun C ↦ {ω | |a ω| ≤ C ∧ |b ω| ≤ C} with hG
  have hGm : ∀ C, MeasurableSet[ℱ 0] (G C) := fun C ↦
    (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const)
  have hT : MeasurableSet {ω | τ ω = ⊤} := hτs.measurable' (measurableSet_singleton ⊤)
  have hnull : ∀ C : ℕ, P (G C ∩ {ω | τ ω = ⊤}) = 0 := by
    intro C
    set h : Ω → ℝ := (G C).indicator 1
    have hh : StronglyMeasurable[ℱ 0] h :=
      (stronglyMeasurable_const.indicator (hGm C))
    have hK : ∀ ω, |h ω| ≤ 1 := fun ω ↦ by
      by_cases hω : ω ∈ G C <;> simp [h, hω]
    have key : ∀ n : ℕ, (n : ℝ) * P.real (G C ∩ {ω | τ ω = ⊤}) ≤ (C : ℝ) ^ 2 := by
      intro n
      have hρ := hτs.min_const (n : ℝ≥0)
      obtain ⟨-, he⟩ := integral_mul_stoppedValue_brownian (P := P) hW hWc hρ
        (T := n) (fun ω ↦ min_le_right _ _) hh hK
      have hup : ∫ ω, h ω * stoppedValue W (fun ω ↦ min (τ ω) (n : ℝ≥0)) ω ^ 2 ∂P ≤
          (C : ℝ) ^ 2 := by
        calc _ ≤ ∫ _, (C : ℝ) ^ 2 ∂P := by
              refine integral_mono_ae ?_ (integrable_const _) ?_
              · exact (integral_stoppedValue_sq hW hWc hρ (T := n)
                  (fun ω ↦ min_le_right _ _)).1.bdd_mul
                  (hh.mono (ℱ.le 0)).aestronglyMeasurable
                  (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK ω)
              · filter_upwards [hbd] with ω hω
                by_cases hωG : ω ∈ G C
                · simp only [h, indicator_of_mem hωG, Pi.one_apply, one_mul]
                  have h1 := (hω n).1
                  have h2 := (hω n).2
                  have := hωG.1
                  have := hωG.2
                  rw [abs_le] at *
                  nlinarith
                · simp only [h, indicator_of_notMem hωG, zero_mul]
                  positivity
          _ = (C : ℝ) ^ 2 := by simp
      have hlow : (n : ℝ) * P.real (G C ∩ {ω | τ ω = ⊤}) ≤
          ∫ ω, h ω * ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ∂P := by
        rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ ((ℱ.le 0 _ (hGm C)).inter hT)]
        refine integral_mono_ae ((integrable_const _).indicator ((ℱ.le 0 _ (hGm C)).inter hT))
          ?_ (ae_of_all _ fun ω ↦ ?_)
        · refine Integrable.bdd_mul (c := 1) ?_ (hh.mono (ℱ.le 0)).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK ω)
          refine Integrable.of_bound (measurable_untopA_real hρ).aestronglyMeasurable n
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg NNReal.zero_le_coe]
          exact_mod_cast WithTop.untopA_le (min_le_right _ _)
        · by_cases hω : ω ∈ G C ∩ {ω | τ ω = ⊤}
          · rw [indicator_of_mem hω]
            simp only [h, indicator_of_mem hω.1, Pi.one_apply, one_mul]
            rw [show τ ω = ⊤ from hω.2, min_eq_right le_top,
              WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
            simp
          · rw [indicator_of_notMem hω]
            by_cases hωG : ω ∈ G C
            · simp only [h, indicator_of_mem hωG, Pi.one_apply, one_mul]
              positivity
            · simp [h, hωG]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ (C : ℝ) ^ 2 / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h0 : P.real (G C ∩ {ω | τ ω = ⊤}) ≤ 0 := by
      refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
      rw [le_div_iff₀ (by exact_mod_cast hn)]
      linarith [key n]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
      (le_antisymm h0 measureReal_nonneg)
  have hcov : {ω | τ ω = ⊤} ⊆ ⋃ C : ℕ, G C ∩ {ω | τ ω = ⊤} := fun ω hω ↦ by
    obtain ⟨C, hC⟩ := exists_nat_ge (max |a ω| |b ω|)
    exact mem_iUnion.2 ⟨C, ⟨(le_max_left _ _).trans hC, (le_max_right _ _).trans hC⟩, hω⟩
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact measure_mono_null hcov (measure_iUnion_null hnull)

/-- **Optional sampling at the exit time**: for a bounded `ℱ_0`-measurable `h` that vanishes
outside `{|a|, |b| ≤ C}`, `E[h W_τ] = 0`, by dominated convergence along `τ ∧ n`. -/
lemma integral_mul_exit_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0)
    {h : Ω → ℝ} (hh : StronglyMeasurable[ℱ 0] h) {K C : ℝ} (hK : ∀ ω, |h ω| ≤ K) (hC0 : 0 ≤ C)
    (hC : ∀ ω, h ω ≠ 0 → |a ω| ≤ C ∧ |b ω| ≤ C) :
    ∫ ω, h ω * stoppedValue W τ ω ∂P = 0 := by
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hfin := ae_exit_ne_top (P := P) hW hWc ha hb hab hτ
  have hbd := ae_exit_bounds (P := P) hW hWc hab hτ
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  set F : ℕ → Ω → ℝ := fun n ω ↦
    h ω * stoppedValue W (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω with hF
  have hF0 : ∀ n, ∫ ω, F n ω ∂P = 0 := fun n ↦
    (integral_mul_stoppedValue_brownian hW hWc (hτs.min_const (n : ℝ≥0)) (T := n)
      (fun ω ↦ min_le_right _ _) hh hK).1
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
    (f := fun ω ↦ h ω * stoppedValue W τ ω) (fun _ ↦ K * C)
    (fun n ↦ ((hh.mono (ℱ.le 0)).measurable.mul ((measurable_stoppedValue hprog
      (hτs.min_const (n : ℝ≥0))).mono (hτs.min_const _).measurableSpace_le
        le_rfl)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ?_) ?_
  · exact tendsto_nhds_unique hlim (by simp [hF0])
  · filter_upwards [hbd] with ω hω
    rw [hF, Real.norm_eq_abs, abs_mul]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ω)
    by_cases hh0 : h ω = 0
    · simp only [hh0, abs_zero, zero_mul]
      positivity
    · obtain ⟨h1, h2⟩ := hC ω hh0
      have h3 := (hω n).1
      have h4 := (hω n).2
      refine mul_le_mul (hK ω) ?_ (abs_nonneg _) hK0
      rw [abs_le] at *
      constructor <;> linarith
  · filter_upwards [hfin] with ω hω
    refine tendsto_const_nhds.congr' ((eventually_min_natCast_eq hω).mono fun n hmin ↦ ?_)
    simp only [hF, stoppedValue, hmin]

/-- On `G = {|a|, |b| ≤ C}`: `E[1_G W_τ²] = E[1_G (-ab)]`, since `W_τ ∈ {a, b}` gives
`W_τ² = (a + b) W_τ - ab`, and `E[1_G (a + b) W_τ] = 0` (`integral_mul_exit_eq_zero`). -/
lemma integral_indicator_mul_exit_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) (C : ℕ) :
    ∫ ω, {ω | |a ω| ≤ C ∧ |b ω| ≤ C}.indicator 1 ω * stoppedValue W τ ω ^ 2 ∂P =
      ∫ ω, {ω | |a ω| ≤ C ∧ |b ω| ≤ C}.indicator 1 ω * (-(a ω * b ω)) ∂P := by
  set G : Set Ω := {ω | |a ω| ≤ C ∧ |b ω| ≤ C}
  have hGm : MeasurableSet[ℱ 0] G :=
    (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const)
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hWm : Measurable (stoppedValue W τ) :=
    (measurable_stoppedValue hprog hτs).mono hτs.measurableSpace_le le_rfl
  have hval : ∀ᵐ ω ∂P, stoppedValue W τ ω = a ω ∨ stoppedValue W τ ω = b ω := by
    filter_upwards [ae_exit_ne_top (P := P) hW hWc ha hb hab hτ,
      ae_exit_value (P := P) hW hWc hab hτ] with ω h1 h2 using h2 h1
  have hh : StronglyMeasurable[ℱ 0] (G.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hGm
  have hh' : StronglyMeasurable[ℱ 0] fun ω ↦ G.indicator (1 : Ω → ℝ) ω * (a ω + b ω) :=
    hh.mul (ha.add hb).stronglyMeasurable
  have hz := integral_mul_exit_eq_zero (P := P) hW hWc ha hb hab hτ hh' (K := 2 * C)
    (C := C) (fun ω ↦ ?_) (Nat.cast_nonneg C) (fun ω hω ↦ ?_)
  rotate_left
  · by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω, Pi.one_apply, one_mul]
      have := hω.1
      have := hω.2
      rw [abs_le] at *
      constructor <;> linarith
    · simp [hω]
  · by_cases hω' : ω ∈ G
    · exact hω'
    · simp [hω'] at hω
  have hbd : ∀ᵐ ω ∂P, ω ∈ G → |stoppedValue W τ ω| ≤ C := by
    filter_upwards [hval] with ω hω hωG
    rcases hω with h | h <;> rw [h]
    exacts [hωG.1, hωG.2]
  have hmeasG : MeasurableSet G := ℱ.le 0 _ hGm
  have hi1 : Integrable (fun ω ↦ G.indicator (1 : Ω → ℝ) ω * (a ω + b ω) *
      stoppedValue W τ ω) P := by
    refine Integrable.of_bound (C := 2 * C * C) ((((hh'.mono (ℱ.le 0)).measurable).mul
      hWm).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω
    by_cases hωG : ω ∈ G
    · simp only [indicator_of_mem hωG, Pi.one_apply, one_mul, Real.norm_eq_abs, abs_mul]
      have h1 := hωG.1
      have h2 := hωG.2
      refine mul_le_mul ?_ (hω hωG) (abs_nonneg _) (by positivity)
      calc |a ω + b ω| ≤ |a ω| + |b ω| := abs_add_le _ _
        _ ≤ 2 * C := by linarith
    · simp only [indicator_of_notMem hωG, zero_mul, norm_zero]
      positivity
  have hi2 : Integrable (fun ω ↦ G.indicator (1 : Ω → ℝ) ω * (-(a ω * b ω))) P := by
    refine Integrable.of_bound (C := C * C) ((((hh.mono (ℱ.le 0)).measurable).mul
      ((ha.mono (ℱ.le 0) le_rfl).mul (hb.mono (ℱ.le 0) le_rfl)).neg).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hωG : ω ∈ G
    · simp only [indicator_of_mem hωG, Pi.one_apply, one_mul, Real.norm_eq_abs, abs_neg,
        abs_mul]
      exact mul_le_mul hωG.1 hωG.2 (abs_nonneg _) (by positivity)
    · simp only [indicator_of_notMem hωG, zero_mul, norm_zero]
      positivity
  calc ∫ ω, G.indicator 1 ω * stoppedValue W τ ω ^ 2 ∂P
      = ∫ ω, (G.indicator (1 : Ω → ℝ) ω * (a ω + b ω) * stoppedValue W τ ω +
          G.indicator (1 : Ω → ℝ) ω * (-(a ω * b ω))) ∂P := by
        refine integral_congr_ae (hval.mono fun ω hω ↦ ?_)
        simp only
        rcases hω with h | h <;> rw [h] <;> ring
    _ = ∫ ω, G.indicator 1 ω * (-(a ω * b ω)) ∂P := by
        rw [integral_add hi1 hi2, hz, zero_add]

/-- The mean exit time on `G = {|a|, |b| ≤ C}`: `E[1_G τ] = E[1_G (-ab)]` in `[0, ∞]`.
`E[1_G (τ ∧ n)] = E[1_G W_{τ ∧ n}²]` tends to `E[1_G τ]` (monotone convergence) and to
`E[1_G W_τ²] = E[1_G (-ab)]` (dominated convergence, `integral_indicator_mul_exit_sq`). -/
lemma lintegral_indicator_exit (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) (C : ℕ) :
    ∫⁻ ω, {ω | |a ω| ≤ C ∧ |b ω| ≤ C}.indicator (fun ω ↦ ((τ ω).untopA : ℝ≥0∞)) ω ∂P =
      ∫⁻ ω, {ω | |a ω| ≤ C ∧ |b ω| ≤ C}.indicator
        (fun ω ↦ ENNReal.ofReal (-(a ω * b ω))) ω ∂P := by
  set G : Set Ω := {ω | |a ω| ≤ C ∧ |b ω| ≤ C} with hG
  have hGm : MeasurableSet[ℱ 0] G :=
    (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const)
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hfin := ae_exit_ne_top (P := P) hW hWc ha hb hab hτ
  have hbd := ae_exit_bounds (P := P) hW hWc hab hτ
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  set h : Ω → ℝ := G.indicator 1 with hhdef
  have hh : StronglyMeasurable[ℱ 0] h := stronglyMeasurable_const.indicator hGm
  have hK : ∀ ω, |h ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ G <;> simp [h, hω]
  have h0 : ∀ ω, 0 ≤ h ω := fun ω ↦ by by_cases hω : ω ∈ G <;> simp [h, hω]
  have hhm : AEStronglyMeasurable h P := (hh.mono (ℱ.le 0)).aestronglyMeasurable
  have hhb : ∀ᵐ ω ∂P, ‖h ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK ω
  have hconv : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → Integrable (fun ω ↦ h ω * f ω) P →
      ENNReal.ofReal (∫ ω, h ω * f ω ∂P) =
        ∫⁻ ω, G.indicator (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂P := by
    intro f hf hi
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ mul_nonneg (h0 ω) (hf ω))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ G <;> simp [h, hω]
  -- the truncated times
  have hn : ∀ n : ℕ, ∫⁻ ω, G.indicator (fun ω ↦
      (((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0) : ℝ≥0∞)) ω ∂P =
      ENNReal.ofReal (∫ ω, h ω *
        stoppedValue W (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ^ 2 ∂P) := by
    intro n
    have hρ := hτs.min_const (n : ℝ≥0)
    rw [(integral_mul_stoppedValue_brownian hW hWc hρ (T := n) (fun ω ↦ min_le_right _ _)
      hh hK).2]
    have hi : Integrable (fun ω ↦ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) P :=
      Integrable.of_bound (measurable_untopA_real hρ).aestronglyMeasurable n
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg NNReal.zero_le_coe]
          exact_mod_cast WithTop.untopA_le (min_le_right _ _))
    rw [hconv _ (fun _ ↦ NNReal.zero_le_coe) (hi.bdd_mul hhm hhb)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hL : Tendsto (fun n : ℕ ↦ ∫⁻ ω, G.indicator (fun ω ↦
      (((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0) : ℝ≥0∞)) ω ∂P) atTop
      (𝓝 (∫⁻ ω, G.indicator (fun ω ↦ ((τ ω).untopA : ℝ≥0∞)) ω ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) ?_ ?_
    · exact (((WithTop.measurable_untopA.comp
        (hτs.min_const (n : ℝ≥0)).measurable').coe_nnreal_ennreal).indicator
        (ℱ.le 0 _ hGm)).aemeasurable
    · filter_upwards [hfin] with ω hω n n' hnn'
      refine indicator_le_indicator ?_
      refine ENNReal.coe_le_coe.2 (WithTop.untopA_mono ?_ ?_)
      · exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      · exact min_le_min_left _ (WithTop.coe_le_coe.2 (by exact_mod_cast hnn'))
    · filter_upwards [hfin] with ω hω
      refine tendsto_const_nhds.congr' ((eventually_min_natCast_eq hω).mono fun n hmin ↦ ?_)
      by_cases hωG : ω ∈ G
      · simp only [indicator_of_mem hωG, hmin]
      · simp only [indicator_of_notMem hωG]
  have hR : Tendsto (fun n : ℕ ↦ ∫ ω, h ω *
      stoppedValue W (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ^ 2 ∂P) atTop
      (𝓝 (∫ ω, h ω * stoppedValue W τ ω ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C : ℝ) ^ 2)
      (fun n ↦ ((hh.mono (ℱ.le 0)).measurable.mul (((measurable_stoppedValue hprog
        (hτs.min_const (n : ℝ≥0))).mono (hτs.min_const _).measurableSpace_le
          le_rfl).pow_const 2)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [hbd] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hωG : ω ∈ G
      · simp only [h, indicator_of_mem hωG, Pi.one_apply, abs_one, one_mul]
        have h1 := (hω n).1
        have h2 := (hω n).2
        have h3 := hωG.1
        have h4 := hωG.2
        rw [abs_le] at h3 h4
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith
      · simp [h, hωG]
    · filter_upwards [hfin] with ω hω
      refine tendsto_const_nhds.congr' ((eventually_min_natCast_eq hω).mono fun n hmin ↦ ?_)
      simp only [stoppedValue, hmin]
  have heq := tendsto_nhds_unique hL
    (((ENNReal.continuous_ofReal.tendsto _).comp hR).congr fun n ↦ (hn n).symm)
  rw [heq, integral_indicator_mul_exit_sq hW hWc ha hb hab hτ C]
  have hab0 : ∀ ω, 0 ≤ -(a ω * b ω) := fun ω ↦ by
    nlinarith [(hab ω).1, (hab ω).2]
  refine hconv _ hab0 (Integrable.of_bound (C := C * C) ((hh.mono (ℱ.le 0)).measurable.mul
    ((ha.mono (ℱ.le 0) le_rfl).mul (hb.mono (ℱ.le 0) le_rfl)).neg).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_))
  by_cases hωG : ω ∈ G
  · simp only [h, indicator_of_mem hωG, Pi.one_apply, one_mul, Real.norm_eq_abs, abs_neg,
      abs_mul]
    exact mul_le_mul hωG.1 hωG.2 (abs_nonneg _) (by positivity)
  · simp only [h, indicator_of_notMem hωG, zero_mul, norm_zero]
    positivity

/-- **The mean exit time**: `E[τ] = E[-ab]` in `[0, ∞]`, from `lintegral_indicator_exit` on
`G_C = {|a|, |b| ≤ C}` and monotone convergence as `C → ∞`. -/
lemma lintegral_exit (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) :
    ∫⁻ ω, ((τ ω).untopA : ℝ≥0∞) ∂P = ∫⁻ ω, ENNReal.ofReal (-(a ω * b ω)) ∂P := by
  set G : ℕ → Set Ω := fun C ↦ {ω | |a ω| ≤ C ∧ |b ω| ≤ C} with hG
  have hGm : ∀ C, MeasurableSet[ℱ 0] (G C) := fun C ↦
    (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const)
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hτm : Measurable fun ω ↦ ((τ ω).untopA : ℝ≥0∞) :=
    (WithTop.measurable_untopA.comp hτs.measurable').coe_nnreal_ennreal
  have hGlim : ∀ f : Ω → ℝ≥0∞, Measurable f →
      Tendsto (fun C : ℕ ↦ ∫⁻ ω, (G C).indicator f ω ∂P) atTop (𝓝 (∫⁻ ω, f ω ∂P)) := by
    intro f hf
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun C ↦ (hf.indicator (ℱ.le 0 _ (hGm C))).aemeasurable)
      (ae_of_all _ fun ω C C' hCC' ↦ indicator_le_indicator_of_subset (fun ω' hω' ↦ by
        simp only [hG, mem_ofPred_eq] at hω' ⊢
        exact ⟨hω'.1.trans (by exact_mod_cast hCC'), hω'.2.trans (by exact_mod_cast hCC')⟩)
        (fun _ ↦ zero_le) ω)
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_)
    obtain ⟨C, hC⟩ := exists_nat_ge (max |a ω| |b ω|)
    refine eventually_atTop.2 ⟨C, fun C' hC' ↦ (indicator_of_mem ?_ f).symm⟩
    simp only [hG, mem_ofPred_eq]
    exact ⟨(le_max_left _ _).trans (hC.trans (by exact_mod_cast hC')),
      (le_max_right _ _).trans (hC.trans (by exact_mod_cast hC'))⟩
  have hstep := fun C : ℕ ↦ lintegral_indicator_exit (P := P) hW hWc ha hb hab hτ C
  exact tendsto_nhds_unique (hGlim _ hτm) ((hGlim _ (ENNReal.measurable_ofReal.comp
    ((ha.mono (ℱ.le 0) le_rfl).mul (hb.mono (ℱ.le 0) le_rfl)).neg)).congr fun C ↦ (hstep C).symm)

/-- **The law of the exit value**: for a bounded measurable `φ`,
`E[φ(W_τ)] = E[(φ(a) b - φ(b) a)/(b - a)]` (and `E[φ(a)]` where `a = b`, that is `a = b = 0`).
Since `W_τ ∈ {a, b}`, `φ(W_τ)` is this quantity plus `s W_τ` with the `ℱ_0`-measurable slope
`s = (φ(b) - φ(a))/(b - a)`, and `E[s W_τ] = 0` by `integral_mul_exit_eq_zero` on
`{|a|, |b| ≤ n, b - a ≥ 1/(n + 1)}` and dominated convergence (`|s W_τ| ≤ 2 sup |φ|`). -/
lemma integral_comp_exit (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    ∫ ω, φ (stoppedValue W τ ω) ∂P =
      ∫ ω, (if a ω < b ω then (φ (a ω) * b ω - φ (b ω) * a ω) / (b ω - a ω) else φ (a ω)) ∂P := by
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hWm : Measurable (stoppedValue W τ) :=
    (measurable_stoppedValue hprog hτs).mono hτs.measurableSpace_le le_rfl
  have hval : ∀ᵐ ω ∂P, stoppedValue W τ ω = a ω ∨ stoppedValue W τ ω = b ω := by
    filter_upwards [ae_exit_ne_top (P := P) hW hWc ha hb hab hτ,
      ae_exit_value (P := P) hW hWc hab hτ] with ω h1 h2 using h2 h1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set s : Ω → ℝ := fun ω ↦ if a ω < b ω then (φ (b ω) - φ (a ω)) / (b ω - a ω) else 0 with hs
  set Φ : Ω → ℝ := fun ω ↦
    if a ω < b ω then (φ (a ω) * b ω - φ (b ω) * a ω) / (b ω - a ω) else φ (a ω) with hΦ
  have hlt : MeasurableSet[ℱ 0] {ω | a ω < b ω} := measurableSet_lt ha hb
  have hsm : Measurable[ℱ 0] s :=
    Measurable.ite hlt (((hφ.comp hb).sub (hφ.comp ha)).div (hb.sub ha)) measurable_const
  have hΦm : Measurable[ℱ 0] Φ := Measurable.ite hlt
    ((((hφ.comp ha).mul hb).sub ((hφ.comp hb).mul ha)).div (hb.sub ha)) (hφ.comp ha)
  -- `|s W_τ| ≤ 2M` almost surely
  have hsW : ∀ᵐ ω ∂P, |s ω * stoppedValue W τ ω| ≤ 2 * M := by
    filter_upwards [hval] with ω hω
    by_cases hlt' : a ω < b ω
    · have hpos : 0 < b ω - a ω := sub_pos.2 hlt'
      have hWle : |stoppedValue W τ ω| ≤ b ω - a ω := by
        rcases hω with h | h <;> rw [h, abs_le] <;> constructor <;>
          linarith [(hab ω).1, (hab ω).2]
      simp only [hs, ite_eq_left hlt', abs_mul, abs_div, abs_of_pos hpos]
      calc |φ (b ω) - φ (a ω)| / (b ω - a ω) * |stoppedValue W τ ω|
          ≤ |φ (b ω) - φ (a ω)| / (b ω - a ω) * (b ω - a ω) :=
            mul_le_mul_of_nonneg_left hWle (by positivity)
        _ = |φ (b ω) - φ (a ω)| := div_mul_cancel₀ _ hpos.ne'
        _ ≤ 2 * M := by
            calc |φ (b ω) - φ (a ω)| ≤ |φ (b ω)| + |φ (a ω)| := abs_sub _ _
              _ ≤ 2 * M := by linarith [hM (a ω), hM (b ω)]
    · simp only [hs, ite_eq_right hlt', zero_mul, abs_zero]
      positivity
  -- the decomposition `φ(W_τ) = Φ + s W_τ`
  have hdec : ∀ᵐ ω ∂P, φ (stoppedValue W τ ω) = Φ ω + s ω * stoppedValue W τ ω := by
    filter_upwards [hval] with ω hω
    by_cases hlt' : a ω < b ω
    · have hne : b ω - a ω ≠ 0 := (sub_pos.2 hlt').ne'
      simp only [hΦ, hs, ite_eq_left hlt']
      rcases hω with h | h <;> rw [h] <;> field_simp <;> ring
    · have heq : a ω = b ω := le_antisymm ((hab ω).1.trans (hab ω).2) (not_lt.1 hlt')
      have hW' : stoppedValue W τ ω = a ω := by rcases hω with h | h <;> rw [h, heq]
      simp only [hΦ, hs, ite_eq_right hlt', hW', zero_mul, add_zero]
  -- `E[s W_τ] = 0`
  have hzero : ∫ ω, s ω * stoppedValue W τ ω ∂P = 0 := by
    set G : ℕ → Set Ω := fun n ↦
      {ω | |a ω| ≤ n ∧ |b ω| ≤ n ∧ 1 / ((n : ℝ) + 1) ≤ b ω - a ω} with hG
    have hGm : ∀ n, MeasurableSet[ℱ 0] (G n) := fun n ↦
      (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
        ((measurableSet_le (continuous_abs.measurable.comp hb) measurable_const).inter
          (measurableSet_le measurable_const (hb.sub ha)))
    have hF0 : ∀ n : ℕ, ∫ ω, (G n).indicator s ω * stoppedValue W τ ω ∂P = 0 := by
      intro n
      refine integral_mul_exit_eq_zero (P := P) hW hWc ha hb hab hτ
        (hsm.stronglyMeasurable.indicator (hGm n)) (K := 2 * M * ((n : ℝ) + 1)) (C := n)
        (fun ω ↦ ?_) (Nat.cast_nonneg n) (fun ω hω ↦ ?_)
      · by_cases hωG : ω ∈ G n
        · rw [indicator_of_mem hωG]
          have hd := hωG.2.2
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hpos : 0 < b ω - a ω := lt_of_lt_of_le (by positivity) hd
          simp only [hs, ite_eq_left (sub_pos.1 hpos), abs_div, abs_of_pos hpos]
          rw [div_le_iff₀ hpos]
          have h1 : |φ (b ω) - φ (a ω)| ≤ 2 * M := (abs_sub _ _).trans
            (by linarith [hM (a ω), hM (b ω)])
          have h2 : 1 ≤ ((n : ℝ) + 1) * (b ω - a ω) := by
            rwa [div_le_iff₀ hn1, mul_comm] at hd
          nlinarith
        · rw [indicator_of_notMem hωG, abs_zero]
          positivity
      · by_cases hωG : ω ∈ G n
        · exact ⟨hωG.1, hωG.2.1⟩
        · exact absurd (indicator_of_notMem hωG s) hω
    have hlim := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω ↦ (G n).indicator s ω * stoppedValue W τ ω)
      (f := fun ω ↦ s ω * stoppedValue W τ ω) (fun _ ↦ 2 * M)
      (fun n ↦ (((hsm.indicator (hGm n)).mono (ℱ.le 0) le_rfl).mul hWm).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact tendsto_nhds_unique hlim (by simp [hF0])
    · filter_upwards [hsW] with ω hω
      rw [Real.norm_eq_abs]
      by_cases hωG : ω ∈ G n
      · rwa [indicator_of_mem hωG]
      · rw [indicator_of_notMem hωG, zero_mul, abs_zero]
        positivity
    · refine tendsto_const_nhds.congr' ?_
      by_cases hlt' : a ω < b ω
      · obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max |a ω| |b ω|)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (b ω - a ω))
        refine eventually_atTop.2 ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have hn₁ : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
        have hn₂ : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
        have hpos : 0 < b ω - a ω := sub_pos.2 hlt'
        have hmem : ω ∈ G n := by
          refine ⟨(le_max_left _ _).trans (hN₁.trans hn₁),
            (le_max_right _ _).trans (hN₁.trans hn₁), ?_⟩
          rw [div_le_iff₀ (by positivity), mul_comm]
          rw [div_lt_iff₀ hpos] at hN₂
          nlinarith
        simp only [indicator_of_mem hmem]
      · have hs0 : s ω = 0 := ite_eq_right hlt'
        refine Eventually.of_forall fun n ↦ ?_
        by_cases hωG : ω ∈ G n
        · simp only [indicator_of_mem hωG]
        · simp only [indicator_of_notMem hωG, hs0]
  have hΦi : Integrable Φ P := by
    refine Integrable.of_bound (C := M) (hΦm.mono (ℱ.le 0) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hlt' : a ω < b ω
    · have hpos : 0 < b ω - a ω := sub_pos.2 hlt'
      simp only [hΦ, ite_eq_left hlt', abs_div, abs_of_pos hpos]
      rw [div_le_iff₀ hpos]
      have h1 := hM (a ω)
      have h2 := hM (b ω)
      have h3 := (hab ω).1
      have h4 := (hab ω).2
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith
    · simp only [hΦ, ite_eq_right hlt']
      exact hM _
  have hsWi : Integrable (fun ω ↦ s ω * stoppedValue W τ ω) P :=
    Integrable.of_bound (C := 2 * M)
      (((hsm.mono (ℱ.le 0) le_rfl).mul hWm).aestronglyMeasurable)
      (hsW.mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  rw [integral_congr_ae hdec, integral_add hΦi hsWi, hzero, add_zero]

end ExitLaw

section EmbeddingLaw

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- For a law `ν` with `∫ y = 0` and `∫ y² = 1`: `y` and `y²` are integrable, `c = ∫_{y > 0} y`
is positive, and `∫_{y ≤ 0} y = -c`. -/
lemma embedding_moments (h1 : ∫ y, y ∂ν = 0) (h2 : ∫ y, y ^ 2 ∂ν = 1) :
    Integrable (fun y ↦ y) ν ∧ Integrable (fun y : ℝ ↦ y ^ 2) ν ∧ 0 < ∫ y in Ioi 0, y ∂ν ∧
      ∫ y in Iic 0, y ∂ν = -∫ y in Ioi 0, y ∂ν := by
  have hi2 : Integrable (fun y : ℝ ↦ y ^ 2) ν :=
    Integrable.of_integral_ne_zero (by rw [h2]; norm_num)
  have hi1 : Integrable (fun y ↦ y) ν := (hi2.add (integrable_const 1)).mono'
    measurable_id.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs y, abs_nonneg y])
  have hsplit (f : ℝ → ℝ) (hf : Integrable f ν) :
      ∫ y in Ioi 0, f y ∂ν + ∫ y in Iic 0, f y ∂ν = ∫ y, f y ∂ν := by
    rw [← compl_Ioi]
    exact integral_add_compl measurableSet_Ioi hf
  have hneg : ∫ y in Iic 0, y ∂ν = -∫ y in Ioi 0, y ∂ν := by
    linarith [hsplit _ hi1]
  refine ⟨hi1, hi2, ?_, hneg⟩
  have hc0 : 0 ≤ ∫ y in Ioi 0, y ∂ν := setIntegral_nonneg measurableSet_Ioi fun y hy ↦ le_of_lt hy
  refine lt_of_le_of_ne hc0 fun hc ↦ ?_
  have hp : (fun y ↦ y) =ᵐ[ν.restrict (Ioi 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun y hy ↦ le_of_lt hy) hi1.integrableOn).1 hc.symm
  have hn : (fun y ↦ -y) =ᵐ[ν.restrict (Iic 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Iic).mono
      fun y hy ↦ neg_nonneg.2 hy) hi1.neg.integrableOn).1 (by rw [integral_neg, hneg, ← hc]; simp)
  have hp2 : ∫ y in Ioi 0, y ^ 2 ∂ν = 0 :=
    (integral_congr_ae (hp.mono fun y hy ↦ by simp only [Pi.zero_apply] at hy; simp [hy])).trans
      (integral_zero _ _)
  have hn2 : ∫ y in Iic 0, y ^ 2 ∂ν = 0 :=
    (integral_congr_ae (hn.mono fun y hy ↦ by
      simp only [Pi.zero_apply, neg_eq_zero] at hy; simp [hy])).trans (integral_zero _ _)
  have := hsplit _ hi2
  rw [hp2, hn2, h2] at this
  norm_num at this

/-- **The randomized embedding law** [Bil95, Section 37] (to be checked): with
`c = ∫_{y > 0} y`, the law `μ(da, db) = ((b - a)/c) ν(da) ν(db)` on `{a ≤ 0} × {b > 0}` mixes the
exit laws: for a bounded measurable `φ`, `∫ (φ(a) b - φ(b) a)/(b - a) μ(da, db) = ∫ φ dν`. -/
lemma integral_embeddingLaw (h1 : ∫ y, y ∂ν = 0) (h2 : ∫ y, y ^ 2 ∂ν = 1) {φ : ℝ → ℝ}
    (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    ∫ p, (if p.1 < p.2 then (φ p.1 * p.2 - φ p.2 * p.1) / (p.2 - p.1) else φ p.1)
        ∂((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))).withDensity
          (fun p ↦ (((p.2 - p.1) / ∫ y in Ioi 0, y ∂ν).toNNReal : ℝ≥0∞)) =
      ∫ y, φ y ∂ν := by
  obtain ⟨hi1, -, hc, hneg⟩ := embedding_moments h1 h2
  set c := ∫ y in Ioi 0, y ∂ν
  have hφi : Integrable φ ν := (integrable_const M).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  have hae : ∀ᵐ p ∂(ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0)), p.1 ≤ 0 ∧ 0 < p.2 := by
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Iic.prod measurableSet_Ioi)).mono fun p hp ↦ hp
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  calc _ = ∫ p, (φ p.1 * p.2 - p.1 * φ p.2) / c
        ∂(ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0)) := by
        refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
        have hlt : p.1 < p.2 := hp.1.trans_lt hp.2
        have hd : 0 ≤ (p.2 - p.1) / c := div_nonneg (sub_nonneg.2 hlt.le) hc.le
        simp only [ite_eq_left hlt, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hd]
        field_simp [(sub_pos.2 hlt).ne']
    _ = ((∫ x in Iic 0, φ x ∂ν) * c - (∫ x in Iic 0, x ∂ν) * ∫ x in Ioi 0, φ x ∂ν) / c := by
        have e1 := integral_prod_mul (μ := ν.restrict (Iic 0)) (ν := ν.restrict (Ioi 0)) φ
          (fun x : ℝ ↦ x)
        have e2 := integral_prod_mul (μ := ν.restrict (Iic 0)) (ν := ν.restrict (Ioi 0))
          (fun x : ℝ ↦ x) φ
        rw [integral_div, integral_sub (hφi.restrict.mul_prod hi1.restrict)
          (hi1.restrict.mul_prod hφi.restrict), e1, e2]
    _ = ∫ x in Ioi 0, φ x ∂ν + ∫ x in Iic 0, φ x ∂ν := by
        rw [hneg]
        field_simp
        ring
    _ = ∫ y, φ y ∂ν := by
        rw [← compl_Ioi]
        exact integral_add_compl measurableSet_Ioi hφi

/-- The mean exit time under the embedding law: `∫ -ab μ(da, db) = ∫ y² dν = 1`. -/
lemma lintegral_embeddingLaw (h1 : ∫ y, y ∂ν = 0) (h2 : ∫ y, y ^ 2 ∂ν = 1) :
    ∫⁻ p, ENNReal.ofReal (-(p.1 * p.2))
        ∂((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))).withDensity
          (fun p ↦ (((p.2 - p.1) / ∫ y in Ioi 0, y ∂ν).toNNReal : ℝ≥0∞)) = 1 := by
  obtain ⟨hi1, hi2, hc, hneg⟩ := embedding_moments h1 h2
  set c := ∫ y in Ioi 0, y ∂ν
  have hae : ∀ᵐ p ∂(ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0)), p.1 ≤ 0 ∧ 0 < p.2 := by
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Iic.prod measurableSet_Ioi)).mono fun p hp ↦ hp
  have hA : Integrable (fun p : ℝ × ℝ ↦ (-p.1) * p.2 ^ 2)
      ((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))) := hi1.neg.restrict.mul_prod hi2.restrict
  have hB : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2)
      ((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))) := hi2.restrict.mul_prod hi1.restrict
  have hint : Integrable (fun p : ℝ × ℝ ↦ (-p.1) * p.2 ^ 2 / c + p.1 ^ 2 * p.2 / c)
      ((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))) := (hA.div_const c).add (hB.div_const c)
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  calc _ = ∫⁻ p, ENNReal.ofReal ((-p.1) * p.2 ^ 2 / c + p.1 ^ 2 * p.2 / c)
        ∂(ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0)) := by
        refine lintegral_congr_ae (hae.mono fun p hp ↦ ?_)
        have hd : 0 ≤ (p.2 - p.1) / c := div_nonneg (by linarith [hp.1, hp.2]) hc.le
        simp only [Pi.mul_apply]
        rw [show (((p.2 - p.1) / c).toNNReal : ℝ≥0∞) = ENNReal.ofReal ((p.2 - p.1) / c) from rfl,
          ← ENNReal.ofReal_mul hd]
        congr 1
        field_simp
        ring
    _ = ENNReal.ofReal (∫ p, ((-p.1) * p.2 ^ 2 / c + p.1 ^ 2 * p.2 / c)
        ∂(ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))) := by
        refine (ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun p hp ↦ ?_)).symm
        have h1' : 0 ≤ -p.1 := neg_nonneg.2 hp.1
        simp only [Pi.zero_apply]
        have : 0 ≤ (-p.1) * p.2 ^ 2 + p.1 ^ 2 * p.2 :=
          add_nonneg (mul_nonneg h1' (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hp.2.le)
        rw [← add_div]
        exact div_nonneg this hc.le
    _ = 1 := by
        have e1 := integral_prod_mul (μ := ν.restrict (Iic 0)) (ν := ν.restrict (Ioi 0))
          (fun x : ℝ ↦ -x) (fun x : ℝ ↦ x ^ 2)
        have e2 := integral_prod_mul (μ := ν.restrict (Iic 0)) (ν := ν.restrict (Ioi 0))
          (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x)
        rw [integral_add (hA.div_const c) (hB.div_const c), integral_div, integral_div, e1, e2,
          integral_neg, hneg]
        have hsplit : ∫ y in Ioi 0, y ^ 2 ∂ν + ∫ y in Iic 0, y ^ 2 ∂ν = 1 := by
          rw [← h2, ← compl_Ioi]
          exact integral_add_compl measurableSet_Ioi hi2
        rw [← ENNReal.ofReal_one]
        congr 1
        field_simp
        change c * ∫ y in Ioi 0, y ^ 2 ∂ν + (∫ y in Iic 0, y ^ 2 ∂ν) * c = c
        linear_combination c * hsplit

omit [IsProbabilityMeasure ν] in
/-- A uniform variable on `[0, 1]`, projected on `unitInterval`, has the Lebesgue law. -/
lemma map_projIcc_of_isUniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {V : Ω → ℝ} (hV : Measurable V) (hu : pdf.IsUniform V (Icc 0 1) P) :
    P.map (fun ω ↦ projIcc (0 : ℝ) 1 zero_le_one (V ω)) = (volume : Measure unitInterval) := by
  have hmap : P.map V = (volume : Measure unitInterval).map Subtype.val := by
    rw [hu.map_eq, unitInterval.measurePreserving_subtypeVal.map_eq, ProbabilityTheory.cond,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [show (fun ω ↦ projIcc (0 : ℝ) 1 zero_le_one (V ω)) = projIcc (0 : ℝ) 1 zero_le_one ∘ V
      from rfl, ← Measure.map_map continuous_projIcc.measurable hV, hmap,
    Measure.map_map continuous_projIcc.measurable measurable_subtypeVal]
  have : (projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val) = id := by
    funext x
    exact projIcc_val zero_le_one x
  rw [this, Measure.map_id]

/-- **The interval drawn from a uniform variable** [Bil95, Section 37] (to be checked): a Borel
map `G` from `ℝ` to the pairs `a ≤ 0 ≤ b` such that, for `V` uniform on `[0, 1]` and
`(a, b) = G(V)`, `G(V)` has the law `μ` of `integral_embeddingLaw`, hence
`E[(φ(a) b - φ(b) a)/(b - a)] = ∫ φ dν` for every bounded measurable `φ`, and `E[-ab] = 1`. The map
is Mathlib's `Measure.exists_measurable_map_eq` for `μ`, moved to `(0, 0)` off the support
of `μ`. -/
lemma exists_embeddingMap (h1 : ∫ y, y ∂ν = 0) (h2 : ∫ y, y ^ 2 ∂ν = 1) :
    ∃ G : ℝ → ℝ × ℝ, Measurable G ∧ (∀ x, (G x).1 ≤ 0 ∧ 0 ≤ (G x).2) ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {V : Ω → ℝ}, Measurable V →
        pdf.IsUniform V (Icc 0 1) P →
        P.map (fun ω ↦ G (V ω)) = ((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))).withDensity
          (fun p ↦ (((p.2 - p.1) / ∫ y in Ioi 0, y ∂ν).toNNReal : ℝ≥0∞)) ∧
        (∀ φ : ℝ → ℝ, Measurable φ → ∀ M : ℝ, (∀ x, |φ x| ≤ M) →
          ∫ ω, (if (G (V ω)).1 < (G (V ω)).2 then
              (φ (G (V ω)).1 * (G (V ω)).2 - φ (G (V ω)).2 * (G (V ω)).1) /
                ((G (V ω)).2 - (G (V ω)).1) else φ (G (V ω)).1) ∂P = ∫ y, φ y ∂ν) ∧
        ∫⁻ ω, ENNReal.ofReal (-((G (V ω)).1 * (G (V ω)).2)) ∂P = 1 := by
  set μ : Measure (ℝ × ℝ) := ((ν.restrict (Iic 0)).prod (ν.restrict (Ioi 0))).withDensity
    (fun p ↦ (((p.2 - p.1) / ∫ y in Ioi 0, y ∂ν).toNNReal : ℝ≥0∞)) with hμ
  have hone := integral_embeddingLaw h1 h2 (φ := fun _ ↦ 1) measurable_const (M := 1)
    (fun _ ↦ by simp)
  have hΦ1 : ∀ p : ℝ × ℝ,
      (if p.1 < p.2 then (1 * p.2 - 1 * p.1) / (p.2 - p.1) else 1) = (1 : ℝ) := by
    intro p
    split_ifs with h
    · field_simp [(sub_pos.2 h).ne']
    · rfl
  simp only [hΦ1, integral_const, smul_eq_mul, mul_one, probReal_univ] at hone
  have hμ1 : μ univ = 1 := by
    rw [measureReal_def] at hone
    exact (ENNReal.toReal_eq_one_iff _).1 hone
  have : IsProbabilityMeasure μ := ⟨hμ1⟩
  obtain ⟨f, hf, hfμ⟩ := μ.exists_measurable_map_eq
  have hsupp : ∀ᵐ p ∂μ, p.1 ≤ 0 ∧ 0 ≤ p.2 := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Iic.prod measurableSet_Ioi)).mono fun p hp ↦
      ⟨hp.1, le_of_lt hp.2⟩
  set G₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦ if p.1 ≤ 0 ∧ 0 ≤ p.2 then p else (0, 0) with hG₀
  have hG₀m : Measurable G₀ := Measurable.ite ((measurableSet_le measurable_fst
    measurable_const).inter (measurableSet_le measurable_const measurable_snd)) measurable_id
    measurable_const
  have hG₀μ : μ.map G₀ = μ := by
    rw [Measure.map_congr (g := id) (hsupp.mono fun p hp ↦ ?_), Measure.map_id]
    simp only [hG₀, id, ite_eq_left hp]
  refine ⟨fun x ↦ G₀ (f (projIcc 0 1 zero_le_one x)),
    hG₀m.comp (hf.comp continuous_projIcc.measurable), fun x ↦ ?_, ?_⟩
  · simp only [hG₀]
    split_ifs with h
    exacts [h, ⟨le_rfl, le_rfl⟩]
  intro Ω mΩ P V hV hu
  have hGV : Measurable fun ω ↦ G₀ (f (projIcc (0 : ℝ) 1 zero_le_one (V ω))) :=
    hG₀m.comp (hf.comp (continuous_projIcc.measurable.comp hV))
  have hmap : P.map (fun ω ↦ G₀ (f (projIcc (0 : ℝ) 1 zero_le_one (V ω)))) = μ := by
    calc P.map (fun ω ↦ G₀ (f (projIcc (0 : ℝ) 1 zero_le_one (V ω))))
        = (P.map fun ω ↦ projIcc (0 : ℝ) 1 zero_le_one (V ω)).map (G₀ ∘ f) := by
          have hpV : Measurable fun ω ↦ projIcc (0 : ℝ) 1 zero_le_one (V ω) :=
            continuous_projIcc.measurable.comp hV
          rw [Measure.map_map (hG₀m.comp hf) hpV]
          rfl
      _ = μ := by
          rw [map_projIcc_of_isUniform hV hu, ← Measure.map_map hG₀m hf, hfμ, hG₀μ]
  refine ⟨hmap, fun φ hφ M hM ↦ ?_, ?_⟩
  · rw [← integral_embeddingLaw h1 h2 hφ hM, ← hμ, ← hmap, integral_map hGV.aemeasurable]
    exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((((hφ.comp measurable_fst).mul measurable_snd).sub
        ((hφ.comp measurable_snd).mul measurable_fst)).div (measurable_snd.sub measurable_fst))
      (hφ.comp measurable_fst)).aestronglyMeasurable
  · have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (-(p.1 * p.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_fst.mul measurable_snd).neg
    rw [← lintegral_embeddingLaw h1 h2, ← hμ, ← hmap, lintegral_map hm hGV]

end EmbeddingLaw

/-- [INC-P001, Lemma `lem:skor`, the first stopping time] **Skorokhod's randomized embedding**
[Bil95, Section 37] (to be checked): for a law `ν` with `∫ y = 0` and `∫ y² = 1` there is a Borel
map `G` from `ℝ` to the pairs `a ≤ 0 ≤ b` such that, for every Brownian motion `W` relative to a
filtration `ℱ`, with continuous paths, and every `ℱ_0`-measurable `V` uniform on `[0, 1]`, the exit
time `ρ` of `W` from the interval `(a, b) = G(V)` is an almost surely finite stopping time with
`W_ρ ∼ ν` and `E ρ = 1`. The paper cites the construction; here `W_ρ ∼ ν` is
`integral_comp_exit` with `integral_embeddingLaw`, and `E ρ = E[-ab] = 1` is `lintegral_exit` with
`lintegral_embeddingLaw`. The map `G` does not depend on the probability space, so that the later
stopping times of `lem:skor` can use it with the later uniform variables. -/
theorem exists_exit_embedding {ν : Measure ℝ} [IsProbabilityMeasure ν] (h1 : ∫ y, y ∂ν = 0)
    (h2 : ∫ y, y ^ 2 ∂ν = 1) :
    ∃ G : ℝ → ℝ × ℝ, Measurable G ∧ (∀ x, (G x).1 ≤ 0 ∧ 0 ≤ (G x).2) ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}, IsFilteredPreBrownianReal ℱ W P →
        (∀ ω, Continuous fun t ↦ W t ω) → ∀ {V : Ω → ℝ}, Measurable[ℱ 0] V →
        pdf.IsUniform V (Icc 0 1) P →
        IsStoppingTime ℱ (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0) ∧
        (∀ᵐ ω ∂P, hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω ≠ ⊤) ∧
        HasLaw (stoppedValue W (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0)) ν P ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ∂P = 1 := by
  obtain ⟨G, hG, hGb, hGlaw⟩ := exists_embeddingMap h1 h2
  refine ⟨G, hG, hGb, fun {Ω mΩ P _ ℱ W} hW hWc {V} hV hu ↦ ?_⟩
  have ha : Measurable[ℱ 0] fun ω ↦ (G (V ω)).1 := measurable_fst.comp (hG.comp hV)
  have hb : Measurable[ℱ 0] fun ω ↦ (G (V ω)).2 := measurable_snd.comp (hG.comp hV)
  have hab : ∀ ω, (G (V ω)).1 ≤ 0 ∧ 0 ≤ (G (V ω)).2 := fun ω ↦ hGb (V ω)
  obtain ⟨-, hint, hlint⟩ := hGlaw (hV.mono (ℱ.le 0) le_rfl) hu
  have hτs := isStoppingTime_exit hW.adapted hWc ha hb
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hXm := (measurable_stoppedValue hprog hτs).mono hτs.measurableSpace_le le_rfl
  refine ⟨hτs, ae_exit_ne_top hW hWc ha hb hab rfl, ⟨hXm.aemeasurable, ?_⟩, ?_⟩
  · ext s hs
    have hφ : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
    have hM : ∀ x, |s.indicator (1 : ℝ → ℝ) x| ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]
    have e := integral_comp_exit hW hWc ha hb hab rfl hφ hM
    rw [hint _ hφ 1 hM, ← integral_map hXm.aemeasurable hφ.aestronglyMeasurable,
      integral_indicator_one hs, integral_indicator_one hs] at e
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e
  · rw [lintegral_exit hW hWc ha hb hab rfl]
    exact hlint

end Incognita.P001
