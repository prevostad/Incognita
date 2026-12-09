/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ActTranslate

/-! # P001, `lem:g-cont`: the risk is bounded, continuous and affine

The proof of the frozen statement `Incognita.Statements.P001.risk_continuous_affine`, following
the paper:

* **bound**: on the allocations `0 ≤ ∑_k (max h - h_k) τ_k(1) ≤ max h - min h`
  (`loss_nonneg`, `loss_le`), and `E_Q[ℓ_h] = 1` (`likelihood_martingale`, `lem:g-like`(a));
* **continuity**: `(h, ω) ↦ ℓ_h(ω) · loss_h(ω)` is continuous, its second moments are bounded by
  `(max h - min h)² e^{|h|²}` (`likelihood_moment`, `lem:g-like`(b)), so the Vitali lemma
  `vitali_weak` (`lem:g-V`) applies along sequences; the space `𝒫(Ω) × ℝ^K` is metrizable, so
  sequences suffice;
* **affinity**: the risk is the lower integral of a fixed function.

## Main statements

* `Incognita.P001.risk_eq_ofReal_integral`: `r(Q, h) = E_Q[ℓ_h · loss_h]` as a real integral.
* `Incognita.P001.continuousOn_risk`: `(Q, h) ↦ r(Q, h)` is continuous on `𝒲 × ℝ^K`.
* `Incognita.P001.risk_continuous_affine` [INC-P001, Lemma `lem:g-cont`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

/-- On the allocations, the regret is nonnegative. -/
lemma loss_nonneg {ω : Omega α} (hω : ω.2 ∈ allocations α) (h : α → ℝ) : 0 ≤ loss α h ω :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.2 (le_ciSup (Finite.bddAbove_range h) k))
    (mem_Icc_of_mem_allocations α hω 1 k).1

/-- On the allocations, the regret is at most the spread `max h - min h`. -/
lemma loss_le {ω : Omega α} (hω : ω.2 ∈ allocations α) (h : α → ℝ) :
    loss α h ω ≤ (⨆ k, h k) - ⨅ k, h k := by
  calc loss α h ω ≤ ∑ k, ((⨆ i, h i) - ⨅ i, h i) * ω.2 1 k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (sub_le_sub_left (ciInf_le (Finite.bddBelow_range h) k) _)
          (mem_Icc_of_mem_allocations α hω 1 k).1
    _ = (⨆ i, h i) - ⨅ i, h i := by
        rw [← Finset.mul_sum, hω.2.2 1]
        simp

variable [DecidableEq α]

/-- Under a limit policy, the integrand `ℓ_h · loss_h` of the risk is nonnegative a.e. -/
lemma ae_likelihood_mul_loss_nonneg {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) : ∀ᵐ ω ∂Q, 0 ≤ likelihood α h ω * loss α h ω :=
  hQ.ae_mem.mono fun _ hω ↦ mul_nonneg (Real.exp_nonneg _) (loss_nonneg hω.2 h)

variable [Nontrivial α]

/-- Under a limit policy, the integrand `ℓ_h · loss_h` of the risk is integrable: it is at most
`(max h - min h) ℓ_h`. -/
lemma integrable_likelihood_mul_loss {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) : Integrable (fun ω ↦ likelihood α h ω * loss α h ω) Q := by
  have hl : Integrable (likelihood α h) Q := by
    simpa only [Real.rpow_one] using (likelihood_moment hQ h le_rfl).1
  refine (hl.const_mul ((⨆ k, h k) - ⨅ k, h k)).mono'
    (Continuous.aestronglyMeasurable (by unfold likelihood loss; fun_prop)) ?_
  filter_upwards [hQ.ae_mem] with ω hω
  have hpos : 0 ≤ likelihood α h ω := Real.exp_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hpos (loss_nonneg hω.2 h)), mul_comm]
  exact mul_le_mul_of_nonneg_right (loss_le hω.2 h) hpos

/-- Under a limit policy, the risk is the real integral `r(Q, h) = E_Q[ℓ_h · loss_h]`. -/
lemma risk_eq_ofReal_integral {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ) :
    risk α Q h = ENNReal.ofReal (∫ ω, likelihood α h ω * loss α h ω ∂Q) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_likelihood_mul_loss hQ h)
    (ae_likelihood_mul_loss_nonneg hQ h)).symm

/-- **Bound** [INC-P001, Lemma `lem:g-cont`]: `r(Q, h) ≤ max h - min h` for a limit policy. -/
lemma risk_le_spread {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ) :
    risk α Q h ≤ ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) := by
  have hl : Integrable (likelihood α h) Q := by
    simpa only [Real.rpow_one] using (likelihood_moment hQ h le_rfl).1
  rw [risk_eq_ofReal_integral hQ h]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ ω, likelihood α h ω * loss α h ω ∂Q
      ≤ ∫ ω, ((⨆ k, h k) - ⨅ k, h k) * likelihood α h ω ∂Q := by
        refine integral_mono_ae (integrable_likelihood_mul_loss hQ h)
          (hl.const_mul _) ?_
        filter_upwards [hQ.ae_mem] with ω hω
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (loss_le hω.2 h) (Real.exp_nonneg _)
    _ = (⨆ k, h k) - ⨅ k, h k := by
        rw [integral_const_mul, (likelihood_martingale hQ h).2, mul_one]

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- The spread `h ↦ max h - min h` is continuous. -/
lemma continuous_spread [Finite α] [Nonempty α] :
    Continuous fun h : α → ℝ ↦ (⨆ k, h k) - ⨅ k, h k := by
  have := Fintype.ofFinite α
  simp_rw [← Finset.sup'_univ_eq_ciSup, ← Finset.inf'_univ_eq_ciInf]
  exact (Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i).sub
    (Continuous.finset_inf'_apply _ fun i _ ↦ continuous_apply i)

omit [DecidableEq α] in
/-- The integrand `(h, ω) ↦ ℓ_h(ω) · loss_h(ω)` of the risk is jointly continuous: it only
depends on `h`, `X(1)` and `τ(1)`. -/
lemma continuous_likelihood_mul_loss :
    Continuous fun p : (α → ℝ) × Omega α ↦ likelihood α p.1 p.2 * loss α p.1 p.2 := by
  have hsup : Continuous fun h : α → ℝ ↦ ⨆ k, h k := by
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  have hsup' : Continuous fun p : (α → ℝ) × Omega α ↦ ⨆ k, p.1 k := hsup.comp continuous_fst
  unfold likelihood loss
  fun_prop

/-- The second moment of the integrand of the risk under a limit policy:
`E_Q[(ℓ_h loss_h)²] ≤ (max h - min h)² e^{|h|²}` (`likelihood_moment`, `lem:g-like`(b)). -/
lemma lintegral_sq_likelihood_mul_loss_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((likelihood α h ω * loss α h ω) ^ 2) ∂Q ≤
      ENNReal.ofReal (((⨆ k, h k) - ⨅ k, h k) ^ 2 * Real.exp (∑ k, h k ^ 2)) := by
  calc ∫⁻ ω, ENNReal.ofReal ((likelihood α h ω * loss α h ω) ^ 2) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (((⨆ k, h k) - ⨅ k, h k) ^ 2) *
          ENNReal.ofReal (likelihood α h ω ^ 2) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ.ae_mem] with ω hω
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (loss_nonneg hω.2 h) (loss_le hω.2 h) 2) (sq_nonneg _)
    _ = ENNReal.ofReal (((⨆ k, h k) - ⨅ k, h k) ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (likelihood α h ω ^ 2) ∂Q :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (Continuous.measurable (by unfold likelihood; fun_prop)))
    _ ≤ ENNReal.ofReal (((⨆ k, h k) - ⨅ k, h k) ^ 2) *
          ENNReal.ofReal (Real.exp (∑ k, h k ^ 2)) := by
        gcongr
        exact lintegral_sq_likelihood_le hQ h
    _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm

/-- **Continuity** [INC-P001, Lemma `lem:g-cont`], along sequences: if `Q_n → Q` weakly in `𝒲`
and `h_n → h`, then `r(Q_n, h_n) → r(Q, h)` (the Vitali lemma `vitali_weak`, `lem:g-V`). -/
lemma tendsto_risk {Qs : ℕ → ProbabilityMeasure (Omega α)} {Q : ProbabilityMeasure (Omega α)}
    (hQs : ∀ n, IsLimitPolicy α (Qs n : Measure _)) (hQ : IsLimitPolicy α (Q : Measure _))
    (hlim : Tendsto Qs atTop (𝓝 Q)) {hs : ℕ → α → ℝ} {h : α → ℝ}
    (hh : Tendsto hs atTop (𝓝 h)) :
    Tendsto (fun n ↦ risk α (Qs n : Measure _) (hs n)) atTop (𝓝 (risk α (Q : Measure _) h)) := by
  set f : (α → ℝ) × Omega α → ℝ := fun p ↦ likelihood α p.1 p.2 * loss α p.1 p.2
  set g : (α → ℝ) → ℝ := fun h ↦ ((⨆ k, h k) - ⨅ k, h k) ^ 2 * Real.exp (∑ k, h k ^ 2)
  have hg : Continuous g := (continuous_spread.pow 2).mul (by fun_prop)
  have hgb : BddAbove (Set.range fun n ↦ g (hs n)) := ((hg.tendsto h).comp hh).bddAbove_range
  obtain ⟨C, hC⟩ := hgb
  have hn : ∀ n, ∫⁻ ω, ENNReal.ofReal (f (hs n, ω) ^ 2) ∂(Qs n : Measure _) ≤ ENNReal.ofReal C :=
    fun n ↦ (lintegral_sq_likelihood_mul_loss_le (hQs n) (hs n)).trans
      (ENNReal.ofReal_le_ofReal (hC ⟨n, rfl⟩))
  have hbound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (f (hs n, ω) ^ 2) ∂(Qs n : Measure _)) < ⊤ :=
    (iSup_le hn).trans_lt ENNReal.ofReal_lt_top
  have hlimf := (vitali_weak continuous_likelihood_mul_loss hh hlim hbound).2
  have e : ∀ n, risk α (Qs n : Measure _) (hs n) =
      ENNReal.ofReal (∫ ω, f (hs n, ω) ∂(Qs n : Measure _)) :=
    fun n ↦ risk_eq_ofReal_integral (hQs n) (hs n)
  rw [risk_eq_ofReal_integral hQ h]
  simp only [e]
  exact (ENNReal.continuous_ofReal.tendsto _).comp hlimf

/-- **Continuity** [INC-P001, Lemma `lem:g-cont`]: `(Q, h) ↦ r(Q, h)` is continuous on
`𝒲 × ℝ^K`. The space `𝒫(Ω) × ℝ^K` is metrizable (Lévy–Prokhorov), so sequences suffice. -/
lemma continuousOn_risk :
    ContinuousOn (fun p : ProbabilityMeasure (Omega α) × (α → ℝ) ↦ risk α (p.1 : Measure _) p.2)
      {p | IsLimitPolicy α (p.1 : Measure _)} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro x p hx
  have hx' : Tendsto (fun n ↦ ((x n : ProbabilityMeasure (Omega α) × (α → ℝ)))) atTop
      (𝓝 (p : ProbabilityMeasure (Omega α) × (α → ℝ))) :=
    (continuous_subtype_val.tendsto _).comp hx
  exact tendsto_risk (fun n ↦ (x n).property) p.property ((continuous_fst.tendsto _).comp hx')
    ((continuous_snd.tendsto _).comp hx')

omit [Nontrivial α] [DecidableEq α] in
/-- **Affinity** [INC-P001, Lemma `lem:g-cont`]: the risk of a mixture is the mixture of the
risks; no assumption on `Q, Q'` is needed. -/
lemma risk_add_smul (a b : ℝ≥0∞) (Q Q' : Measure (Omega α)) (h : α → ℝ) :
    risk α (a • Q + b • Q') h = a * risk α Q h + b * risk α Q' h := by
  simp only [risk, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

end Helpers

/-- [INC-P001, Lemma `lem:g-cont`] For limit policies `Q, Q'`, `h ∈ ℝ^K` and `λ ∈ [0, 1]`:
`0 ≤ r(Q, h) ≤ max h - min h`, the map `(Q, h) ↦ r(Q, h)` is continuous on `𝒲 × ℝ^K`, and
`r(λ Q + (1 - λ) Q', h) = λ r(Q, h) + (1 - λ) r(Q', h)`. The affinity holds for any measures. -/
theorem risk_continuous_affine
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∀ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q → ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.risk α Q h ≤
          ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k)) ∧
    ContinuousOn
      (fun p : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) ×
          (α → ℝ) ↦
        Incognita.StochasticBandits.LimitGame.risk α (p.1 : MeasureTheory.Measure _) p.2)
      {p | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (p.1 : MeasureTheory.Measure _)} ∧
    ∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ (h : α → ℝ), ∀ l ∈ Set.Icc (0 : ℝ) 1,
        Incognita.StochasticBandits.LimitGame.risk α
            (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') h =
          ENNReal.ofReal l * Incognita.StochasticBandits.LimitGame.risk α Q h +
            ENNReal.ofReal (1 - l) * Incognita.StochasticBandits.LimitGame.risk α Q' h :=
  ⟨fun _ hQ h ↦ risk_le_spread hQ h, continuousOn_risk,
    fun Q Q' _ _ h _ _ ↦ risk_add_smul _ _ Q Q' h⟩

end Incognita.P001
