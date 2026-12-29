/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BoundsValueLower
public import Incognita.P001.LimitPoliciesCompact
public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `lem:pulled`: every arm is pulled

The proof of the frozen statement `Incognita.Statements.P017.pulled` [INC-P017, Lemma `lem:pulled`].

As in the paper, the regret of the instance `R e_k` at the time `u` is `R u` where the arm `k` has
not been pulled, and `R → ∞`. The paper uses that `X_k(u) = 0` where `τ_k(u) = 0`. This is
`ae_eq_zero_of_clock_eq_zero`: with `D_s = {τ_k(s) = 0}`, `f(s) = E[1_{D_s} X_k(s)²]` and
`q(s) = Q(D_s)`, the martingale `X_k² - τ_k` gives `f(t) - f(s) ≤ (t - s) (q(s) - q(t))` for `s ≤ t`
(`setIntegral_sq_clock_eq_zero_le`), so `f(u) ≤ u / n` for every `n`.

## Main statements

* `ae_eq_zero_of_clock_eq_zero`: an arm that has not been pulled has the reward `0`.
* `Incognita.P017.pulled` [INC-P017, Lemma `lem:pulled`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Clock

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : Measure (Omega α)}

omit [DecidableEq α] in
/-- The event `{τ_k(s) = 0}` is in `𝓕_s`. -/
lemma measurableSet_clock_eq_zero (k : α) (s : I) :
    MeasurableSet[filtration α s] {ω : Omega α | ω.2 s k = 0} :=
  (stronglyMeasurable_comp_coord (g := fun p ↦ p.2 k) (by fun_prop) s).measurable
    (measurableSet_singleton 0)

/-- The rewards of a limit policy are square integrable. -/
lemma integrable_sq_reward (hQ : IsLimitPolicy α Q) (k : α) (r : I) :
    Integrable (fun ω : Omega α ↦ ω.1 r k ^ 2) Q := by
  refine (((hQ.martingale_mul k k).integrable r).add (Incognita.P001.integrable_alloc hQ k r)).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp [sq]

/-- One step in time: `E[1{τ_k(t) = 0} X_k(t)²] - E[1{τ_k(s) = 0} X_k(s)²]` is at most
`(t - s) (Q(τ_k(s) = 0) - Q(τ_k(t) = 0))` for `s ≤ t`. -/
lemma setIntegral_sq_clock_eq_zero_le (hQ : IsLimitPolicy α Q) (k : α) {s t : I} (hst : s ≤ t) :
    ∫ ω in {ω | ω.2 t k = 0}, ω.1 t k ^ 2 ∂Q + (t - s) * Q.real {ω | ω.2 t k = 0} ≤
      ∫ ω in {ω | ω.2 s k = 0}, ω.1 s k ^ 2 ∂Q + (t - s) * Q.real {ω | ω.2 s k = 0} := by
  have := hQ.isProbabilityMeasure
  set D : I → Set (Omega α) := fun r ↦ {ω | ω.2 r k = 0}
  have hD : ∀ r, MeasurableSet (D r) := fun r ↦
    (filtration α).le r _ (measurableSet_clock_eq_zero k r)
  have hclock := Incognita.P001.integrable_alloc hQ k
  have hsq := integrable_sq_reward hQ k
  have hM := hQ.martingale_mul k k
  simp only [ite_true, ← sq] at hM
  -- the martingale on the event `D s`
  have h1 := hM.setIntegral_eq hst (measurableSet_clock_eq_zero k s)
  rw [integral_sub (hsq s).integrableOn (hclock s).integrableOn,
    integral_sub (hsq t).integrableOn (hclock t).integrableOn,
    setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) (hD s) (fun ω hω ↦ hω), integral_zero,
    sub_zero] at h1
  have hsub : ∀ᵐ ω ∂Q, ω ∈ D t → ω ∈ D s := by
    filter_upwards [hQ.ae_mem] with ω hω (h : ω.2 t k = 0)
    exact le_antisymm ((hω.2.1 k hst).trans_eq h) (mem_Icc_of_mem_allocations α hω.2 s k).1
  have h2 : ∫ ω in D t, ω.1 t k ^ 2 ∂Q ≤ ∫ ω in D s, ω.1 t k ^ 2 ∂Q :=
    setIntegral_mono_set (hsq t).integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _) hsub
  have h3 : ∫ ω in D s, ω.2 t k ∂Q ≤ (t - s) * Q.real (D s) - (t - s) * Q.real (D t) := by
    have hle : ∫ ω in D s, ω.2 t k ∂Q ≤
        ∫ ω in D s, ((t - s : ℝ) - (D t).indicator (fun _ ↦ (t - s : ℝ)) ω) ∂Q := by
      refine setIntegral_mono_ae_restrict (hclock t).integrableOn
        ((integrable_const _).sub ((integrable_const _).indicator (hD t))).integrableOn ?_
      filter_upwards [ae_restrict_mem (hD s), ae_restrict_of_ae hQ.ae_mem] with ω hs hω
      have h := (Incognita.P001.sub_mem_Icc_of_mem_allocations hω.2 hst k).2
      rw [show ω.2 s k = 0 from hs, sub_zero] at h
      by_cases ht : ω ∈ D t
      · simp [ht, show ω.2 t k = 0 from ht]
      · simpa [ht] using h
    refine hle.trans_eq ?_
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hD t)),
      setIntegral_indicator (hD t), setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_comm, mul_comm (Q.real _)]
    congr 2
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hsub] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω h, h⟩⟩
  change ∫ ω in D t, ω.1 t k ^ 2 ∂Q + (t - s) * Q.real (D t) ≤
    ∫ ω in D s, ω.1 s k ^ 2 ∂Q + (t - s) * Q.real (D s)
  linarith

/-- **An arm that has not been pulled has the reward `0`**: almost surely, `X_k(u) = 0` if
`τ_k(u) = 0`. -/
lemma ae_eq_zero_of_clock_eq_zero (hQ : IsLimitPolicy α Q) (k : α) (u : I) :
    ∀ᵐ ω ∂Q, ω.2 u k = 0 → ω.1 u k = 0 := by
  have := hQ.isProbabilityMeasure
  have hsq := integrable_sq_reward hQ k u
  -- the times `u i / n`
  have hgrid : ∀ n : ℕ, ∫ ω in {ω | ω.2 u k = 0}, ω.1 u k ^ 2 ∂Q ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hn : (0 : ℝ) < n + 1 := by positivity
    let r : ℕ → I := fun i ↦ Set.projIcc 0 1 zero_le_one ((u : ℝ) * (i / (n + 1)))
    have hr : ∀ i ≤ n + 1, (r i : ℝ) = u * (i / (n + 1)) := fun i hi ↦ by
      have hi' : (i : ℝ) / (n + 1) ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hi)
      have h0 : (0 : ℝ) ≤ i / (n + 1) := by positivity
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
        ⟨mul_nonneg u.property.1 h0, (mul_le_of_le_one_left h0 u.property.2).trans hi'⟩)
    have hstep : ∀ i ≤ n + 1, ∫ ω in {ω | ω.2 (r i) k = 0}, ω.1 (r i) k ^ 2 ∂Q +
        u / (n + 1) * Q.real {ω | ω.2 (r i) k = 0} ≤ u / (n + 1) := fun i ↦ by
      induction i with
      | zero =>
        intro _
        have h0 : r 0 = 0 := Subtype.ext (by simpa using hr 0 (Nat.zero_le _))
        have hz : ∫ ω in {ω | ω.2 (r 0) k = 0}, ω.1 (r 0) k ^ 2 ∂Q = 0 := by
          refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
          filter_upwards [hQ.ae_mem] with ω hω
          simp [h0, hω.1]
        rw [hz, zero_add]
        exact mul_le_of_le_one_right (div_nonneg u.property.1 hn.le) measureReal_le_one
      | succ i ih =>
        intro hi
        have hd : (r (i + 1) : ℝ) - r i = u / (n + 1) := by
          rw [hr _ hi, hr _ (Nat.le_of_succ_le hi)]
          push_cast
          ring
        have hle : r i ≤ r (i + 1) := by
          rw [← Subtype.coe_le_coe, ← sub_nonneg, hd]
          exact div_nonneg u.property.1 hn.le
        have h := setIntegral_sq_clock_eq_zero_le hQ k hle
        rw [hd] at h
        exact h.trans (ih (Nat.le_of_succ_le hi))
    have hu : r (n + 1) = u := Subtype.ext (by
      rw [hr _ le_rfl]
      push_cast
      rw [div_self hn.ne', mul_one])
    have h := hstep (n + 1) le_rfl
    rw [hu] at h
    have h1 : 0 ≤ (u : ℝ) / (n + 1) * Q.real {ω : Omega α | ω.2 u k = 0} :=
      mul_nonneg (div_nonneg u.property.1 hn.le) measureReal_nonneg
    have h2 : (u : ℝ) / (n + 1) ≤ 1 / (n + 1) := by gcongr; exact u.property.2
    linarith
  have hzero : ∫ ω in {ω | ω.2 u k = 0}, ω.1 u k ^ 2 ∂Q = 0 :=
    le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hgrid)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsq.integrableOn,
    Filter.EventuallyEq, ae_restrict_iff' ((filtration α).le u _ (measurableSet_clock_eq_zero k u))]
    at hzero
  filter_upwards [hzero] with ω hω h0
  simpa using hω h0

end Clock

/-- [INC-P017, Lemma `lem:pulled`] Let `V ≥ 0` and let `Q ∈ 𝒲` satisfy `r_u(Q, h) ≤ V √u` for all
`u ∈ (0, 1]` and `h ∈ ℝ^K`. Then `Q(τ_k(u) = 0) = 0` for every arm `k` and every `u ∈ (0, 1]`. -/
theorem pulled
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {V : NNReal}
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q)
    (hV : ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ,
      Incognita.StochasticBandits.LimitGame.riskAt Q h u ≤ V * ENNReal.ofReal (Real.sqrt (u : ℝ)))
    (k : α) {u : unitInterval} (hu : 0 < u) :
    Q {ω | ω.2 u k = 0} = 0 := by
  have hu' : 0 < (u : ℝ) := unitInterval.coe_pos.2 hu
  have hA : MeasurableSet {ω : Omega α | ω.2 u k = 0} :=
    (filtration α).le u _ (measurableSet_clock_eq_zero k u)
  -- the regret of the instance `n e_k`
  have key : ∀ n : ℕ, (n : ℝ≥0∞) * (ENNReal.ofReal u * Q {ω | ω.2 u k = 0}) ≤
      V * ENNReal.ofReal √(u : ℝ) := fun n ↦ by
    refine le_trans ?_ (hV u hu (Pi.single k (n : ℝ)))
    rw [← mul_assoc, ← setLIntegral_const, riskAt]
    refine (setLIntegral_mono_ae' hA ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_eq_zero_of_clock_eq_zero hQ k u, hQ.ae_mem] with ω hω hmem h0
    have hx := hω h0
    have h0' : ω.2 u k = 0 := h0
    have hsup : ⨆ i, (Pi.single k (n : ℝ) : α → ℝ) i = n := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · rcases eq_or_ne i k with rfl | h <;> simp [*]
      · simpa using le_ciSup (Set.finite_range (Pi.single k (n : ℝ) : α → ℝ)).bddAbove k
    have hl : likelihoodAt (Pi.single k (n : ℝ)) u ω = 1 := by
      rw [likelihoodAt, Finset.sum_eq_zero, Finset.sum_eq_zero, zero_div, sub_zero, Real.exp_zero]
      all_goals intro i _; rcases eq_or_ne i k with rfl | h <;> simp [*]
    have hr : lossAt (Pi.single k (n : ℝ)) u ω = n * u := by
      rw [lossAt, hsup, ← hmem.2.2.2 u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_ne i k with rfl | h <;> simp [*]
    rw [hl, hr, one_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  by_contra h
  have hpos : ENNReal.ofReal u * Q {ω | ω.2 u k = 0} ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hu').ne' h
  have hfin : (V : ℝ≥0∞) * ENNReal.ofReal √(u : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos hfin
  exact (hn.trans_le (key n)).false

end Incognita.P017
