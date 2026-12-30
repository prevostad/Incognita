/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGameChecks
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # P017, `lem:fresh`: the extended arms as limits of arms read at strictly increasing clocks

The paths of the proof of `lem:fresh` (`Incognita/P017/FreshArms.lean`); nothing here is random.

Let `(X, τ)` be a path of the game, `β` the independent paths of [INC-P017, Definition
`def:extended`], and `ε > 0`. The clocks `C^ε_k(t) = τ_k(t) + ε t` are strictly increasing
bijections of `[0, ∞)`, so there is one path `Y^ε_k` with `Y^ε_k(C^ε_k(t)) = X_k(t) + β_k(ε t)` for
all `t`. If `X_k` is a continuous function of its clock, `X_k = y_k ∘ τ_k`, then `Y^ε_k` tends to
the extended arm `Y_k` as `ε → 0`, uniformly on the compact sets.

## Main statements

* `exists_clock_orderIso`: the clock `C^ε_k` as an order isomorphism of `[0, ∞)`.
* `exists_clock_truncation`: the part `m(r) = min(r, τ_k(∞))` of a level `r` that the clock reaches.
* `extendedArm_eq_add`: `Y_k(r) = y_k(m(r)) + β_k(r - m(r))`.
* `exists_tendsto_extendedArm`: the convergence of `Y^ε_k` to `Y_k`.
-/

@[expose] public section

open Filter Topology

open scoped NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- For a clock `a` and `ε > 0`, `t ↦ a(t) + ε t` is an order isomorphism of `[0, ∞)`. -/
lemma exists_clock_orderIso {a : ℝ≥0 → ℝ≥0} (ha : Monotone a) (hc : Continuous a) (h0 : a 0 = 0)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ e : ℝ≥0 ≃o ℝ≥0, ∀ t, e t = a t + ε * t := by
  have hmono : StrictMono fun t ↦ a t + ε * t := fun s t hst ↦
    add_lt_add_of_le_of_lt (ha hst.le) (mul_lt_mul_of_pos_left hst hε)
  have hsurj : Function.Surjective fun t ↦ a t + ε * t := by
    intro r
    have hcont : Continuous fun t ↦ a t + ε * t := by fun_prop
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le (a := r / ε)) hcont.continuousOn
      (show r ∈ Set.Icc _ _ from ⟨by simp [h0], by
        rw [mul_div_cancel₀ _ hε.ne']; exact le_add_self⟩)
    exact ⟨t, ht⟩
  exact ⟨hmono.orderIsoOfSurjective _ hsurj, fun t ↦ rfl⟩

/-- **The part of a level that a clock reaches**, `m(r) = min(r, a(∞))`, for a clock `a` with
`a(0) = 0`: it is continuous, at most `r`, at least every value of `a` that is at most
`r`, and almost reached at one time for all the levels `r ≤ R`. -/
lemma exists_clock_truncation {a : ℝ≥0 → ℝ} (ha0 : a 0 = 0) :
    ∃ m : C(ℝ≥0, ℝ≥0), (∀ r, m r ≤ r) ∧ (∀ (r : ℝ≥0) t, a t ≤ r → a t ≤ m r) ∧
      (∀ R : ℝ≥0, ∀ η > 0, ∃ T, ∀ r ≤ R, (m r : ℝ) ≤ a T + η) ∧
      (∀ r : ℝ≥0, (∃ t, (r : ℝ) < a t) → m r = r) ∧
      ∀ r : ℝ≥0, ¬ (∃ t, (r : ℝ) < a t) → BddAbove (Set.range a) ∧ m r = (⨆ t, a t).toNNReal := by
  by_cases hb : BddAbove (Set.range a)
  · have hs0 : 0 ≤ ⨆ t, a t := ha0 ▸ le_ciSup hb 0
    refine ⟨⟨fun r ↦ min r (⨆ t, a t).toNNReal, by fun_prop⟩, fun r ↦ min_le_left _ _,
      fun r t h ↦ ?_, fun R η hη ↦ ?_, fun r ⟨t, ht⟩ ↦ ?_, fun r hr ↦ ⟨hb, ?_⟩⟩
    · simp only [ContinuousMap.coe_mk, NNReal.coe_min, Real.coe_toNNReal _ hs0]
      exact le_min h (le_ciSup hb t)
    · obtain ⟨T, hT⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t, a t) hη)
      refine ⟨T, fun r _ ↦ ?_⟩
      simp only [ContinuousMap.coe_mk, NNReal.coe_min, Real.coe_toNNReal _ hs0]
      exact (min_le_right _ _).trans (by linarith)
    · exact min_eq_left ((Real.le_toNNReal_iff_coe_le hs0).2 (ht.le.trans (le_ciSup hb t)))
    · push Not at hr
      exact min_eq_right (Real.toNNReal_le_iff_le_coe.2 (ciSup_le hr))
  · have hub : ∀ r : ℝ, ∃ t, r < a t := fun r ↦ by
      by_contra h
      push Not at h
      exact hb ⟨r, by rintro _ ⟨t, rfl⟩; exact h t⟩
    refine ⟨ContinuousMap.id _, fun r ↦ le_rfl, fun r t h ↦ h, fun R η hη ↦ ?_, fun r _ ↦ rfl,
      fun r hr ↦ absurd (hub r) hr⟩
    obtain ⟨T, hT⟩ := hub R
    exact ⟨T, fun r hr ↦ by
      have : (r : ℝ) ≤ R := hr
      simp only [ContinuousMap.id_apply]
      linarith⟩

variable {α : Type*} [Fintype α]

/-- **The extended arm of a path that is a function of its clock**: if `X_k = y ∘ τ_k` with `y`
continuous, and `β_k(0) = 0`, then `Y_k(r) = y(m) + β_k(r - m)` with `m = min(r, τ_k(∞))`. -/
lemma extendedArm_eq_add {p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))} {k : α}
    (hτ : p.1.2 ∈ halfLineAllocations α) (hβ : p.2 k 0 = 0) {y : C(ℝ≥0, ℝ)}
    (hy : ∀ t, p.1.1 t k = y (p.1.2 t k).toNNReal) {m : ℝ≥0} (r : ℝ≥0)
    (hm : (∃ t, (r : ℝ) < p.1.2 t k) → m = r)
    (hm' : ¬ (∃ t, (r : ℝ) < p.1.2 t k) → BddAbove (Set.range fun t ↦ p.1.2 t k) ∧
      m = (⨆ t, p.1.2 t k).toNNReal) :
    extendedArm p k r = y m + p.2 k (r - m) := by
  have h0 : p.1.2 0 k = 0 := by rw [hτ.2.1]; rfl
  by_cases h : ∃ t, (r : ℝ) < p.1.2 t k
  · obtain ⟨T, hT⟩ := h
    have hcont : Continuous fun t ↦ p.1.2 t k := by fun_prop
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le (a := T)) hcont.continuousOn
      (show (r : ℝ) ∈ Set.Icc _ _ from ⟨by simp [h0], hT.le⟩)
    change p.1.2 t k = r at ht
    rw [extendedArm_eq_of_clock_eq (hτ.1 k) (fun s t hst ↦ by rw [hy, hy, hst]) ht ⟨T, hT⟩, hy, ht,
      hm ⟨T, hT⟩, tsub_self, hβ, add_zero, Real.toNNReal_coe]
  · obtain ⟨hb, hmr⟩ := hm' h
    have hlim : Tendsto (fun t ↦ p.1.1 t k) atTop (𝓝 (y m)) := by
      simp only [hy, hmr]
      exact (y.continuous.tendsto _).comp
        ((continuous_real_toNNReal.tendsto _).comp (tendsto_atTop_ciSup (hτ.1 k) hb))
    rw [extendedArm, ite_eq_right h, hlim.limUnder_eq, hmr]

/-- **The perturbed arms tend to the extended arm.** Let `X_k = y ∘ τ_k` with `y` continuous and
`β_k(0) = 0`, let `ε_n → 0`, `ε_n > 0`, and let `Y^n` be the path with
`Y^n(τ_k(t) + ε_n t) = X_k(t) + β_k(ε_n t)` for all `t`. Then `Y^n` tends to the extended arm `Y_k`,
which is continuous, uniformly on the compact sets. -/
lemma exists_tendsto_extendedArm {p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))} {k : α}
    (hτ : p.1.2 ∈ halfLineAllocations α) (hβ : p.2 k 0 = 0) {y : C(ℝ≥0, ℝ)}
    (hy : ∀ t, p.1.1 t k = y (p.1.2 t k).toNNReal) {ε : ℕ → ℝ≥0} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) {Y : ℕ → C(ℝ≥0, ℝ)}
    (hY : ∀ n t, Y n ((p.1.2 t k).toNNReal + ε n * t) = p.1.1 t k + p.2 k (ε n * t)) :
    ∃ Z : C(ℝ≥0, ℝ), (∀ r, Z r = extendedArm p k r) ∧ Tendsto Y atTop (𝓝 Z) := by
  have h0 : p.1.2 0 k = 0 := by rw [hτ.2.1]; rfl
  have hnn : ∀ t, 0 ≤ p.1.2 t k := fun t ↦ h0 ▸ hτ.1 k zero_le
  obtain ⟨m, hmr, hmt, hmT, hm1, hm2⟩ := exists_clock_truncation (a := fun t ↦ p.1.2 t k) h0
  refine ⟨⟨fun r ↦ y (m r) + p.2 k (r - m r), by fun_prop⟩, fun r ↦
    (extendedArm_eq_add hτ hβ hy r (hm1 r) (hm2 r)).symm, ?_⟩
  -- the time at which the clock `n` reaches the level `r`
  have hv : ∀ n r, ∃ t, (p.1.2 t k).toNNReal + ε n * t = r := fun n r ↦ by
    obtain ⟨e, he⟩ := exists_clock_orderIso (a := fun t ↦ (p.1.2 t k).toNNReal)
      (fun s t hst ↦ Real.toNNReal_le_toNNReal (hτ.1 k hst)) (by fun_prop) (by simp [h0]) (hε n)
    exact ⟨e.symm r, by rw [← he, e.apply_symm_apply]⟩
  choose v hv using hv
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨R, hR⟩ := hK.bddAbove
  refine Metric.tendstoUniformlyOn_iff.2 fun e he ↦ ?_
  -- `(a, r) ↦ y(a) + β_k(r - a)` is uniformly continuous on `[0, R]²`
  have hu : UniformContinuousOn (fun q : ℝ≥0 × ℝ≥0 ↦ y q.1 + p.2 k (q.2 - q.1))
      (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (Continuous.continuousOn (by fun_prop))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu e he
  obtain ⟨T, hT⟩ := hmT R (δ / 2) (by positivity)
  have hεT : Tendsto (fun n ↦ ((ε n : ℝ≥0) : ℝ) * T) atTop (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto _).comp hε0).mul_const (T : ℝ)
  filter_upwards [hεT.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))] with n hn r hr
  have hrR : r ≤ R := hR hr
  set a : ℝ≥0 := (p.1.2 (v n r) k).toNNReal with ha
  have hac : (a : ℝ) = p.1.2 (v n r) k := Real.coe_toNNReal _ (hnn _)
  have hsum : a + ε n * v n r = r := hv n r
  have har : a ≤ r := hsum ▸ le_self_add
  have hb : ε n * v n r = r - a := eq_tsub_of_add_eq ((add_comm _ _).trans hsum)
  have hYr : Y n r = y a + p.2 k (r - a) := by
    conv_lhs => rw [← hsum]
    rw [hY, hy, hb]
  have ham : (a : ℝ) ≤ m r := by rw [hac]; exact hmt r _ (hac ▸ NNReal.coe_le_coe.2 har)
  have hsum' : (a : ℝ) + ε n * v n r = r := by exact_mod_cast hsum
  have hma : (m r : ℝ) < a + δ := by
    rcases le_total (v n r) T with h | h
    · have h1 : (m r : ℝ) ≤ r := hmr r
      have h2 : (ε n : ℝ) * v n r ≤ ε n * T :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) (ε n).coe_nonneg
      linarith
    · have h1 := hT r hrR
      have h2 : p.1.2 T k ≤ p.1.2 (v n r) k := hτ.1 k h
      linarith
  rw [hYr]
  refine hu (m r, r) ⟨⟨zero_le, (hmr r).trans hrR⟩, ⟨zero_le, hrR⟩⟩ (a, r)
    ⟨⟨zero_le, har.trans hrR⟩, ⟨zero_le, hrR⟩⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, NNReal.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end Incognita.P017
