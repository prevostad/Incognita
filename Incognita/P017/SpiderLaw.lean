/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.LinearReward
public import Incognita.StochasticBandits.LocalGameChecks
public import Mathlib.Analysis.ODE.Gronwall

/-! # The ties and the clocks of a spider

[INC-P017, Lemma `lem:spider`, (i)-(iii)] (`spider_law`). For a spider with the rewards `χ`, the
clocks `ω` and the weights `w`, there is `θ ≠ 0` such that, with `y_l = θ χ_l / w_l` for `w_l ≠ 0`:

* at each time at most one `y_l` differs from the others, and it is above them; the arms with
  `w_l = 0` are never pulled (`exists_spider_form`);
* the measure of the clock of the arm `j` is the Lebesgue measure on the times at which
  `y_j > y_k`, for any other arm `k` with `w_k ≠ 0` (`ae_clockMeasure_eq_restrict`);
* `|θ/w_j| E sin(t |w_j/θ| (y_j - y_k)⁺(s))` solves a linear equation in `s` that does not depend on
  the order of `j` and `k` (`integral_sin_pos_part`), so `P(y_j(s) > y_k(s)) / |w_j|` is the same
  for all the arms, by the uniqueness of characteristic functions (`integral_clock_pair`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Spider

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Measure (Omega α)}

/-- A continuous function that is zero at `0` and on a dense set before `s` is zero at `s`. -/
private lemma eq_zero_of_dense {D : Set I} (hD : Dense D) {f : I → ℝ} (hf : Continuous f)
    (h0 : f 0 = 0) {s : I} (h : ∀ q ∈ D, q < s → f q = 0) : f s = 0 := by
  rcases (unitInterval.nonneg' (t := s)).eq_or_lt with rfl | hs
  · exact h0
  have h1 : closure (Set.Iio s ∩ D) ⊆ {t | f t = 0} :=
    closure_minimal (fun q hq ↦ h q hq.2 hq.1) (isClosed_eq hf continuous_const)
  have h2 : s ∈ closure (Set.Iio s) := by rw [closure_Iio' (a := s) ⟨0, hs⟩]; exact Set.self_mem_Iic
  exact h1 (closure_minimal (hD.open_subset_closure_inter isOpen_Iio) isClosed_closure h2)

/-- Almost surely, the reward of an arm is zero as long as its clock is zero. -/
lemma ae_reward_eq_zero_of_clock (hR : IsLimitPolicy α R) :
    ∀ᵐ p ∂R, ∀ l r, p.2 r l = 0 → ∀ s ≤ r, p.1 s l = 0 := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  filter_upwards [ae_all_iff.2 fun l ↦ (ae_ball_iff hDc).2 fun q _ ↦
    ae_eq_zero_of_clock_eq_zero hR l q, hR.ae_mem] with p hp hp2 l r hr s hs
  refine eq_zero_of_dense hD (f := fun s ↦ p.1 s l) (by fun_prop) (by simp [hp2.1])
    fun q hq hqs ↦ hp l q hq (le_antisymm ?_ (mem_Icc_of_mem_allocations α hp2.2 q l).1)
  exact hr ▸ hp2.2.1 l (hqs.le.trans hs)

/-- Almost surely, a linear combination of the rewards that is nonnegative before a time is zero up
to this time. -/
lemma ae_forall_eq_zero_of_nonneg [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ) :
    ∀ᵐ p ∂R, ∀ r, (∀ s < r, 0 ≤ ∑ l, c l * p.1 s l) → ∀ s ≤ r, ∑ l, c l * p.1 s l = 0 := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  filter_upwards [(ae_ball_iff hDc).2 fun q _ ↦ ae_eq_zero_of_nonneg hR c q, hR.ae_mem]
    with p hp hp2 r hr s hs
  exact eq_zero_of_dense hD (f := fun s ↦ ∑ l, c l * p.1 s l) (by fun_prop) (by simp [hp2.1])
    fun q hq hqs ↦ hp q hq fun t ht ↦ hr t (ht.trans_lt (hqs.trans_le hs))

/-- If a linear combination of the rewards has a constant sign, its arms are never pulled. -/
lemma ae_eq_zero_of_forall_nonneg [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ)
    (h : ∀ᵐ p ∂R, ∀ s, 0 ≤ ∑ l, c l * p.1 s l) :
    ∀ᵐ p ∂R, ∀ l, c l ≠ 0 → ∀ s, p.2 s l = 0 ∧ p.1 s l = 0 := by
  filter_upwards [h, ae_forall_eq_zero_of_nonneg hR c, ae_clockMeasure_level_eq_zero hR c 0,
    ae_reward_eq_zero_of_clock hR, hR.ae_mem] with p h hz hc hrew hp l hl
  have hset : Set.Ioc 0 1 ∩ {s | ∑ k, c k * p.1 s k = ∑ k, c k * p.1 0 k} = Set.Ioc (0 : I) 1 :=
    Set.inter_eq_left.2 fun s _ ↦ (hz 1 (fun s _ ↦ h s) s unitInterval.le_one').trans
      (hz 1 (fun s _ ↦ h s) 0 unitInterval.le_one').symm
  have h1 := hc l hl
  rw [hset, clockMeasure_Ioc (hp.2.1 l), ENNReal.ofReal_eq_zero, hp.2.2.1, Pi.zero_apply,
    sub_zero] at h1
  have h2 : ∀ s, p.2 s l = 0 := fun s ↦ le_antisymm ((hp.2.1 l unitInterval.le_one').trans h1)
    (mem_Icc_of_mem_allocations α hp.2 s l).1
  exact fun s ↦ ⟨h2 s, hrew l s (h2 s) s le_rfl⟩

private lemma sum_single_sub (j k : α) (a b : ℝ) (x : α → ℝ) :
    ∑ l, (Pi.single j a - Pi.single k b : α → ℝ) l * x l = a * x j - b * x k := by
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

omit [Fintype α] [DecidableEq α] in
private lemma sub_eq_zero_of_smul {w x : α → ℝ} (θ : ℝ) {j k : α} (hj : w j ≠ 0) (hk : w k ≠ 0)
    {c : ℝ} (hc : c • w = x) : θ / w j * x j - θ / w k * x k = 0 := by
  simp only [← hc, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : α → E} {w : α → ℝ}

/-- If the weights are not one of the `e_j`, then for each arm another arm has a nonzero weight. -/
lemma exists_ne_weight_ne_zero (hw : IsLocalWeights v w) (hne : ∀ j, w ≠ Pi.single j 1) (j : α) :
    ∃ k, j ≠ k ∧ w k ≠ 0 := by
  by_contra! h
  have h1 : w j = 1 := by
    rw [← hw.sum_eq_one, Finset.sum_eq_single j (fun k _ hk ↦ h k hk.symm) (by simp)]
  exact hne j (funext fun k ↦ by rcases eq_or_ne k j with rfl | hk <;> simp_all [eq_comm])

/-- On the leg `-L w + p e_j`, the number `p` has the sign of a fixed number `ε_j ≠ 0`. -/
private lemma exists_leg_sign (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    (hne : ∀ j, w ≠ Pi.single j 1) (j : α) : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ x ∈ spiderLeg v w j,
      ∃ L p : ℝ, (∀ l, x l = -L * w l + if l = j then p else 0) ∧ 0 ≤ ε * p := by
  obtain ⟨k, hk⟩ : ∃ k, ⟪v j - v k, v j⟫_ℝ ≠ 0 := by
    by_contra! h
    set u := ∑ l, w l • v l
    have h1 : ⟪u, v j⟫_ℝ = ‖v j‖ ^ 2 := by
      have h2 : ∀ k, ⟪v k, v j⟫_ℝ = ‖v j‖ ^ 2 := fun k ↦ by
        linarith [h k, inner_sub_left (𝕜 := ℝ) (v j) (v k) (v j), real_inner_self_eq_norm_sq (v j)]
      simp only [u, sum_inner, real_inner_smul_left, h2, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
    rw [hw.inner_eq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1
    have hs : ∑ l, (Pi.single j 1 : α → ℝ) l • v l = v j := by simp [Pi.single_apply, ite_smul]
    exact hne j (hw.unique hv ⟨by simp, fun w' hw' ↦ by rw [hs, ← h1]; exact hw.norm_le w' hw'⟩)
  refine ⟨_, hk, ?_⟩
  rintro x ⟨L, p, rfl, hp⟩
  exact ⟨L, p, fun l ↦ by simp [Pi.single_apply], by simpa [mul_comm] using hp k⟩

/-- **The form of a spider**: with `y_l = θ χ_l / w_l`, on the leg of the arm `i` all the `y_l` are
equal to `m`, except `y_i = m + q ≥ m`. The arms with `w_l = 0` are never pulled. -/
lemma exists_spider_form [Nontrivial α] (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    (hne : ∀ j, w ≠ Pi.single j 1) (hR : IsSpider v w R) : ∃ θ : ℝ, θ ≠ 0 ∧ ∀ᵐ p ∂R,
      (∀ l, w l = 0 → ∀ s, p.2 s l = 0) ∧ ∀ s i, p.1 s ∈ spiderLeg v w i → ∃ m q : ℝ, 0 ≤ q ∧
        ∀ l, θ * p.1 s l = w l * (m + if l = i then q else 0) := by
  have hL := hR.isLimitPolicy
  have := hL.isProbabilityMeasure
  choose ε hε0 hε using exists_leg_sign hv hw hne
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    simpa [h] using hw.sum_eq_one
  have hone : ∀ l, (∀ᵐ p ∂R, ∀ s, 0 ≤ ε l * p.1 s l) →
      ∀ᵐ p ∂R, ∀ s, p.2 s l = 0 ∧ p.1 s l = 0 := fun l h ↦
    (ae_eq_zero_of_forall_nonneg hL (Pi.single l (ε l)) (h.mono fun p hp s ↦ by
      simpa [Pi.single_apply] using hp s)).mono fun p hp ↦ hp l (by simpa using hε0 l)
  have hnn : ∀ {i l : α} {q : ℝ}, 0 ≤ ε i * q → 0 ≤ ε l * if l = i then q else 0 := fun hq ↦ by
    split_ifs with h
    · exact h ▸ hq
    · simp
  -- the signs `ε_k w_k` are the same
  have hsign : ∀ k, w k ≠ 0 → 0 < ε j * w j * (ε k * w k) := fun k hk ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · exact mul_self_pos.2 (mul_ne_zero (hε0 j) hj)
    by_contra! hneg
    have h1 := ae_eq_zero_of_forall_nonneg hL
      (Pi.single j (ε j * w k * w k) - Pi.single k (ε j * w k * w j)) (by
        filter_upwards [hR.mem_leg] with p hp s
        obtain ⟨i, hi⟩ := hp s
        obtain ⟨L, q, hx, hq⟩ := hε i _ hi
        rw [sum_single_sub, hx, hx]
        rcases eq_or_ne j i with rfl | hji
        · rw [ite_eq_left rfl, ite_eq_right hjk.symm]
          nlinarith [mul_nonneg hq (sq_nonneg (w k))]
        rcases eq_or_ne k i with rfl | hki
        · rw [ite_eq_left rfl, ite_eq_right hji]
          have := hε0 k
          refine (mul_nonneg_iff_of_pos_left (c := ε k ^ 2) (by positivity)).1 ?_
          nlinarith [mul_nonneg hq (neg_nonneg.2 hneg)]
        · rw [ite_eq_right hji, ite_eq_right hki]
          exact le_of_eq (by ring))
    have h2 : ∀ᵐ p ∂R, ∀ l s, 0 ≤ ε l * p.1 s l := by
      filter_upwards [h1, hR.mem_leg] with p h1 hp l s
      have hj0 := (h1 j (by simp [hjk, hk, hε0]) s).2
      have hk0 := (h1 k (by simp [hjk.symm, hj, hk, hε0]) s).2
      obtain ⟨i, hi⟩ := hp s
      obtain ⟨L, q, hx, hq⟩ := hε i _ hi
      have hL0 : L = 0 := by
        rcases eq_or_ne j i with rfl | hji
        · simpa [hx, hjk.symm, hk] using hk0
        · simpa [hx, hji, hj] using hj0
      simpa [hx, hL0] using hnn (l := l) hq
    have h3 := ae_all_iff.2 fun l ↦ hone l (h2.mono fun p hp ↦ hp l)
    obtain ⟨p, hp, hp2⟩ := (h3.and hL.ae_mem).exists
    simpa [hp] using hp2.2.2.2 1
  have hzero : ∀ᵐ p ∂R, ∀ l, w l = 0 → ∀ s, p.2 s l = 0 ∧ p.1 s l = 0 :=
    ae_all_iff.2 fun l ↦ by
      by_cases hl : w l = 0
      · refine (hone l ?_).mono fun p hp _ ↦ hp
        filter_upwards [hR.mem_leg] with p hp s
        obtain ⟨i, hi⟩ := hp s
        obtain ⟨L, q, hx, hq⟩ := hε i _ hi
        simpa [hx, hl] using hnn (l := l) hq
      · exact ae_of_all _ fun p h ↦ absurd h hl
  refine ⟨ε j * w j, mul_ne_zero (hε0 j) hj, ?_⟩
  filter_upwards [hzero] with p hp
  refine ⟨fun l hl s ↦ (hp l hl s).1, fun s i hi ↦ ?_⟩
  obtain ⟨L, q, hx, hq⟩ := hε i _ hi
  by_cases hi0 : w i = 0
  · have hq0 : q = 0 := by simpa [hx, hi0] using (hp i hi0 s).2
    exact ⟨-(ε j * w j * L), 0, le_rfl, fun l ↦ by rw [hx, hq0, ite_self]; ring⟩
  · refine ⟨-(ε j * w j * L), ε j * w j * q / w i, ?_, fun l ↦ ?_⟩
    · have := hε0 i
      rw [show ε j * w j * q / w i = ε j * w j * (ε i * w i) * (ε i * q) / (ε i ^ 2 * w i ^ 2) by
        field_simp]
      exact div_nonneg (mul_nonneg (hsign i hi0).le hq) (by positivity)
    · rw [hx]
      split_ifs with h
      · subst h; field_simp
      · ring

/-- **The clocks of a spider**: the clock of the arm `j` runs at speed one while `y_j > y_k`, and it
does not run at the other times, for any two arms `j ≠ k` with nonzero weights. -/
lemma ae_clockMeasure_eq_restrict [Nontrivial α] (hR : IsSpider v w R) {θ : ℝ} (hθ : θ ≠ 0)
    (hform : ∀ᵐ p ∂R, ∀ s i, p.1 s ∈ spiderLeg v w i → ∃ m q : ℝ, 0 ≤ q ∧
      ∀ l, θ * p.1 s l = w l * (m + if l = i then q else 0)) :
    ∀ᵐ p ∂R, ∀ j k, j ≠ k → w j ≠ 0 → w k ≠ 0 → clockMeasure p.2 j =
      volume.restrict {s | 0 < θ / w j * p.1 s j - θ / w k * p.1 s k} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  have hocc := ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ ae_clockMeasure_level_eq_zero
    hR.isLimitPolicy (Pi.single j (θ / w j) - Pi.single k (θ / w k)) 0
  have hocc2 := ae_all_iff.2 fun i ↦ (ae_ball_iff hDc).2 fun q _ ↦
    ae_clockMeasure_level_eq_zero hR.isLimitPolicy (Pi.single i 1) q
  filter_upwards [hform, hocc, hR.leg_const, hocc2, hR.isLimitPolicy.ae_mem]
    with p hform hocc hconst hocc2 hp
  have hopen : ∀ j k, IsOpen {s | 0 < θ / w j * p.1 s j - θ / w k * p.1 s k} := fun j k ↦
    isOpen_lt continuous_const (by fun_prop)
  -- the other clocks do not run while `y_j > y_k`
  have hnull : ∀ j k, w j ≠ 0 → w k ≠ 0 → ∀ i ≠ j,
      clockMeasure p.2 i {s | 0 < θ / w j * p.1 s j - θ / w k * p.1 s k} = 0 :=
    fun j k hj hk i hij ↦ by
    refine measure_null_of_locally_null _ fun s hs ↦ ?_
    obtain ⟨a, b, hsab, hnhds, hsub⟩ :=
      exists_Icc_mem_subset_of_mem_nhds ((hopen j k).mem_nhds hs)
    have hs0 : 0 < s := unitInterval.nonneg'.lt_of_ne fun h ↦ by simp [← h, hp.1] at hs
    obtain ⟨l, hls, hl⟩ := exists_Ioc_subset_of_mem_nhds hnhds ⟨0, hs0⟩
    obtain ⟨q, hq, hqD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.2 hls)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (Ioi_mem_nhds hq.2) hnhds), ?_⟩
    obtain ⟨i', hleg, hi'⟩ := hconst (Set.Icc a b) Set.ordConnected_Icc fun t ht hmem ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      have h1 : 0 < θ / w j * p.1 t j - θ / w k * p.1 t k := hsub ht
      exact h1.ne' (sub_eq_zero_of_smul _ hj hk hc)
    have hji : j = i' := by
      by_contra hne
      obtain ⟨m, q, hq, hx⟩ := hform s i' (hleg s hsab)
      have h1 : 0 < θ / w j * p.1 s j - θ / w k * p.1 s k := hs
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hx, hx, mul_div_cancel_left₀ _ hj,
        mul_div_cancel_left₀ _ hk, ite_eq_right hne] at h1
      split_ifs at h1 <;> linarith
    refine measure_mono_null (fun t ht ↦ ?_) (hocc2 i q hqD i (by simp))
    refine ⟨⟨ht.1, unitInterval.le_one'⟩, ?_⟩
    simpa [Pi.single_apply] using hi' i (hji ▸ hij) t ht.2 q (hl ⟨hq.1, hq.2.le⟩)
  intro j k hjk hj hk
  have h1 : clockMeasure p.2 j {s | 0 < θ / w j * p.1 s j - θ / w k * p.1 s k}ᶜ = 0 := by
    have h0 : clockMeasure p.2 j {0} = 0 := by simp [← Set.Icc_self, clockMeasure_Icc (hp.2.1 j)]
    refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null (measure_union_null h0
      (hocc j k j (by simp [hjk, hθ, hj]))) (hnull k j hk hj j hjk))
    rcases (unitInterval.nonneg' (t := s)).eq_or_lt with rfl | h0s
    · exact Or.inl (Or.inl rfl)
    rcases (not_lt.1 (Set.notMem_ofPred_iff.1 hs)).eq_or_lt with h | h
    · refine Or.inl (Or.inr ⟨⟨h0s, unitInterval.le_one'⟩, ?_⟩)
      exact ((sum_single_sub j k _ _ (p.1 s)).trans h).trans (by simp [hp.1])
    · exact Or.inr (show 0 < _ by linarith)
  rw [← sum_clockMeasure hp.2, ← Measure.sum_fintype, Measure.restrict_sum_of_countable,
    Measure.sum_fintype, Finset.sum_eq_single j (fun i _ hi ↦
      Measure.restrict_eq_zero.2 (hnull j k hj hk i hi)) (by simp)]
  exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h1)).symm

/-- An integral over `(0, r]` in `[0, 1]` is an integral over an interval of `ℝ`. -/
lemma setIntegral_Ioc_unitInterval (G : ℝ → ℝ) (r : I) :
    ∫ s : I in Set.Ioc 0 r, G s = ∫ x in (0 : ℝ)..r, G x := by
  have hsub : Set.Ioc (0 : ℝ) r ∩ Set.Icc 0 1 = Set.Ioc (0 : ℝ) r :=
    Set.inter_eq_left.2 fun x hx ↦ ⟨hx.1.le, hx.2.trans r.property.2⟩
  rw [intervalIntegral.integral_of_le r.property.1, ← hsub, ← Measure.restrict_restrict
    measurableSet_Ioc, ← map_comap_subtypeVal measurableSet_Icc,
    (MeasurableEmbedding.subtypeVal measurableSet_Icc).setIntegral_map]
  rfl

/-- The equation `D(r) = c ∫_0^r D(s) ds` has only the solution `0`. -/
lemma eq_zero_of_eq_mul_integral {D : I → ℝ} (hD : Continuous D) {c : ℝ}
    (h : ∀ r, D r = c * ∫ s in Set.Ioc 0 r, D s) (r : I) : D r = 0 := by
  set G : ℝ → ℝ := fun x ↦ D (Set.projIcc 0 1 zero_le_one x)
  have hG : Continuous G := hD.comp continuous_projIcc
  have hconv : ∀ r : I, ∫ s in Set.Ioc 0 r, D s = ∫ x in (0 : ℝ)..r, G x := fun r ↦ by
    simp only [← setIntegral_Ioc_unitInterval G, G, Set.projIcc_val]
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |c|) (a := 0) (b := 1)
    (f := fun x ↦ ∫ t in (0 : ℝ)..x, G t) (f' := G)
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hG.intervalIntegrable _ _) 0).continuousOn
    (fun x _ ↦ (hG.integral_hasStrictDerivAt 0 x).hasDerivAt.hasDerivWithinAt) (by simp)
    fun x hx ↦ by
      have := h ⟨x, hx.1, hx.2.le⟩
      rw [hconv] at this
      simp only [G, Set.projIcc_of_mem zero_le_one ⟨hx.1, hx.2.le⟩, this, norm_mul]
      rfl
  rw [h, hconv, hz r r.property, mul_zero]

/-- Two nonnegative variables with proportional sine transforms are positive with proportional
probabilities. -/
private lemma mul_measureReal_pos_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX0 : ∀ p, 0 ≤ X p) (hY0 : ∀ p, 0 ≤ Y p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t, a * ∫ p, Real.sin (t * X p) ∂P = b * ∫ p, Real.sin (t * Y p) ∂P) :
    a * P.real {p | 0 < X p} = b * P.real {p | 0 < Y p} := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  have hs : ∀ {Z : Ω → ℝ}, Measurable Z → ∀ t, charFun (P.map Z) t - charFun
      (P.map fun p ↦ -Z p) t = 2 * Complex.I * (∫ p, Real.sin (t * Z p) ∂P : ℝ) := fun {Z} hZ t ↦ by
    have hi : ∀ {Y : Ω → ℝ}, Measurable Y →
        Integrable (fun p ↦ Complex.exp (t * Y p * Complex.I)) P := fun hY ↦
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    rw [charFun_apply_real, charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop),
      ← integral_sub (hi hZ) (hi (Y := fun p ↦ -Z p) hZ.neg), ← integral_complex_ofReal,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      push_cast
      rw [Complex.exp_mul_I, Complex.exp_mul_I, mul_neg, Complex.cos_neg, Complex.sin_neg]
      ring)
  have hX' : Measurable fun p ↦ -X p := hX.neg
  have hY' : Measurable fun p ↦ -Y p := hY.neg
  -- the two mixtures have the same characteristic function
  have hν : a • P.map X + b • P.map (fun p ↦ -Y p) = a • P.map (fun p ↦ -X p) + b • P.map Y := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have h2 : (a : ℂ) * (∫ p, Real.sin (t * X p) ∂P : ℝ) = b * (∫ p, Real.sin (t * Y p) ∂P : ℝ) :=
      by exact_mod_cast h t
    have hi : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) μ := fun μ _ ↦
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    simp only [charFun_apply_real, integral_add_measure (hi _) (hi _), integral_smul_nnreal_measure]
    simp only [← charFun_apply_real, NNReal.smul_def, Complex.real_smul]
    linear_combination (a : ℂ) * hs hX t - b * hs hY t + 2 * Complex.I * h2
  have h1 : ∀ {Z : Ω → ℝ}, Measurable Z → P.map Z (Set.Ioi 0) = P {p | 0 < Z p} := fun hZ ↦
    Measure.map_apply hZ measurableSet_Ioi
  have h2 : ∀ {Z : Ω → ℝ}, (∀ p, 0 ≤ Z p) → P {p | 0 < -Z p} = 0 := fun hZ ↦ by
    simp [not_lt.2 (hZ _)]
  have h3 := congrArg (fun μ ↦ (μ (Set.Ioi 0)).toReal) hν
  simp only [add_apply, smul_apply, h1 hX, h1 hY, h1 hX', h1 hY', h2 hX0, h2 hY0,
    smul_zero, add_zero, zero_add, ENNReal.toReal_smul] at h3
  exact h3

/-- **The sine transform of a leg**: `u(r) = |a| E sin(t (a χ_j(r) - b χ_k(r))⁺ / |a|)` satisfies
`u(r) = t E[(a χ_j(r) - b χ_k(r))⁺] - ½ t² ∫_0^r u(s) ds`. -/
private lemma integral_sin_pos_part [Nontrivial α] (hR : IsLimitPolicy α R) {j k : α}
    (hjk : j ≠ k) {a b t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) (hclock : ∀ᵐ p ∂R,
      clockMeasure p.2 j = volume.restrict {s | 0 < a * p.1 s j - b * p.1 s k} ∧
      clockMeasure p.2 k = volume.restrict {s | 0 < b * p.1 s k - a * p.1 s j}) (r : I) :
    |a| * ∫ p, Real.sin (t / |a| * max (a * p.1 r j - b * p.1 r k) 0) ∂R =
      t * ∫ p, max (a * p.1 r j - b * p.1 r k) 0 ∂R + -(t ^ 2 / 2) * ∫ s in Set.Ioc 0 r,
        |a| * ∫ p, Real.sin (t / |a| * max (a * p.1 s j - b * p.1 s k) 0) ∂R := by
  have := hR.isProbabilityMeasure
  have ha' := abs_pos.2 ha
  set m := t / |a|
  have hm : m ≠ 0 := div_ne_zero ht ha'.ne'
  let M : I → Omega α → ℝ := fun s p ↦ a * p.1 s j - b * p.1 s k
  let g : ℝ → ℝ := fun x ↦ Real.sin (m * max x 0)
  have hM : ∀ s p, M s p = ∑ l, (Pi.single j a - Pi.single k b : α → ℝ) l * p.1 s l :=
    fun s p ↦ (sum_single_sub j k a b _).symm
  -- `Φ(x) = x⁺ / m - sin(m x⁺) / m²`
  have hΦ : ∀ x, max x 0 / m - g x / m ^ 2 = ∫ y in (0 : ℝ)..x, (x - y) * g y := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · rw [intervalIntegral.integral_zero_ae (ae_of_all _ fun y hy ↦ ?_)]
      · simp [g, hx]
      · rw [Set.uIoc_of_ge hx] at hy; simp [g, hy.2]
    · rw [intervalIntegral.integral_congr (g := fun y ↦ (x - y) * Real.sin (m * y)) fun y hy ↦ by
        rw [Set.uIcc_of_le hx] at hy; simp [g, hy.1], intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ -((x - y) * Real.cos (m * y) / m) - Real.sin (m * y) / m ^ 2) (fun y _ ↦ ?_)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      · simp [g, hx]; ring
      · have h1 := (hasDerivAt_id' y).const_mul m
        refine ((((hasDerivAt_id' y).const_sub x).mul h1.cos).div_const m).neg.sub
          (h1.sin.div_const (m ^ 2)) |>.congr_deriv ?_
        field_simp
        ring
  have hgL : ∀ x y, |g x - g y| ≤ max 1 |m| * |x - y| := fun x y ↦ by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (le_max_right _ _) (abs_max_sub_max_le_abs _ _ _) (abs_nonneg _)
      (by positivity)
  obtain ⟨-, -, hD⟩ := integral_dynkin hR _ hM (fun x ↦ (Real.abs_sin_le_one _).trans
    (le_max_left 1 |m|)) hgL hΦ (unitInterval.nonneg' (t := r))
  have hgc : Continuous fun q : Omega α × I ↦ g (M q.2 q.1) := by
    simp only [g, M]; fun_prop
  -- only the clock of `j` counts, and it is the Lebesgue measure
  have hin : ∀ᵐ p ∂R, ∑ l, (Pi.single j a - Pi.single k b : α → ℝ) l ^ 2 *
      ∫ s in Set.Ioc 0 r, g (M s p - M 0 p) ∂clockMeasure p.2 l =
        a ^ 2 * ∫ s in Set.Ioc 0 r, g (M s p) := by
    filter_upwards [hclock, hR.ae_mem] with p hp hp0
    have hU : ∀ s ∉ {s | 0 < a * p.1 s j - b * p.1 s k}, g (M s p) = 0 := fun s hs ↦ by
      simp [g, M, max_eq_right (not_lt.1 (Set.notMem_ofPred_iff.1 hs))]
    simp only [show ∀ s, M s p - M 0 p = M s p by simp [M, hp0.1]]
    rw [Finset.sum_eq_single j (fun l _ hl ↦ ?_) (by simp), hp.1, Measure.restrict_restrict
      measurableSet_Ioc, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        Set.inter_subset_left fun s hs ↦ hU s fun h ↦ hs.2 ⟨hs.1, h⟩]
    · simp [hjk]
    · rcases eq_or_ne l k with rfl | hlk
      · rw [hp.2, Measure.restrict_restrict measurableSet_Ioc, setIntegral_eq_zero_of_forall_eq_zero
          fun s hs ↦ hU s fun h ↦ ?_, mul_zero]
        linarith [show 0 < b * p.1 s l - a * p.1 s j from hs.2,
          show 0 < a * p.1 s j - b * p.1 s l from h]
      · simp [hl, hlk]
  have hMi : Integrable (fun p ↦ max (M r p) 0) R :=
    ((((hR.martingale j).integrable r).const_mul a).sub
      (((hR.martingale k).integrable r).const_mul b)).pos_part
  have hgi : Integrable (fun p ↦ g (M r p)) R := (integrable_const (1 : ℝ)).mono'
    (hgc.comp (Continuous.prodMk_left r)).measurable.aestronglyMeasurable
    (ae_of_all _ fun p ↦ Real.abs_sin_le_one _)
  have hswap := integral_integral_swap (μ := R) (ν := volume.restrict (Set.Ioc 0 r))
    (f := fun p s ↦ g (M s p)) ((integrable_const (1 : ℝ)).mono'
      hgc.measurable.aestronglyMeasurable (ae_of_all _ fun q ↦ Real.abs_sin_le_one _))
  rw [integral_congr_ae hin, integral_const_mul, hswap, integral_congr_ae (g := fun p ↦
    max (M r p) 0 / m - g (M r p) / m ^ 2) (hR.ae_mem.mono fun p hp ↦ by simp [M, hp.1]),
    integral_sub (hMi.div_const _) (hgi.div_const _), integral_div, integral_div] at hD
  rw [integral_const_mul]
  change |a| * ∫ p, g (M r p) ∂R = t * ∫ p, max (M r p) 0 ∂R +
    -(t ^ 2 / 2) * (|a| * ∫ s in Set.Ioc 0 r, ∫ p, g (M s p) ∂R)
  have key : ∀ X G J : ℝ, X / m - G / m ^ 2 = |a| ^ 2 * J / 2 →
      |a| * G = m * |a| * X + -((m * |a|) ^ 2 / 2) * (|a| * J) := fun X G J h ↦ by
    have : G = m * X - m ^ 2 * (|a| ^ 2 * J / 2) := by rw [← h]; field_simp; ring
    rw [this]; ring
  rw [← sq_abs a] at hD
  simpa only [m, div_mul_cancel₀ t ha'.ne'] using key _ _ _ hD

/-- **The clocks of two legs**: `|a| E ω_j(r) = |b| E ω_k(r)`. -/
private lemma integral_clock_pair [Nontrivial α] (hR : IsLimitPolicy α R) {j k : α}
    (hjk : j ≠ k) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hclock : ∀ᵐ p ∂R,
      clockMeasure p.2 j = volume.restrict {s | 0 < a * p.1 s j - b * p.1 s k} ∧
      clockMeasure p.2 k = volume.restrict {s | 0 < b * p.1 s k - a * p.1 s j}) (r : I) :
    |a| * ∫ p, p.2 r j ∂R = |b| * ∫ p, p.2 r k ∂R := by
  have := hR.isProbabilityMeasure
  have hmean : ∀ s, ∫ p, max (a * p.1 s j - b * p.1 s k) 0 ∂R =
      ∫ p, max (b * p.1 s k - a * p.1 s j) 0 ∂R := fun s ↦ by
    have hj := ((hR.martingale j).integrable s).const_mul a
    have hk := ((hR.martingale k).integrable s).const_mul b
    have h1 : Integrable (fun p : Omega α ↦ a * p.1 s j - b * p.1 s k) R := hj.sub hk
    have h2 : Integrable (fun p : Omega α ↦ b * p.1 s k - a * p.1 s j) R := hk.sub hj
    rw [← sub_eq_zero, ← integral_sub h1.pos_part h2.pos_part]
    simp only [← neg_sub (a * _), max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub hj hk, integral_const_mul, integral_const_mul,
      Incognita.P001.integral_coord_eq_zero hR, Incognita.P001.integral_coord_eq_zero hR]
    simp
  have hcont : ∀ (m a b : ℝ) (j k : α),
      Continuous fun s ↦ ∫ p, Real.sin (m * max (a * p.1 s j - b * p.1 s k) 0) ∂R :=
    fun m a b j k ↦ continuous_of_dominated (bound := fun _ ↦ 1)
      (fun s ↦ (by fun_prop : Continuous _).measurable.aestronglyMeasurable)
      (fun s ↦ ae_of_all _ fun p ↦ Real.abs_sin_le_one _) (integrable_const _)
      (ae_of_all _ fun p ↦ by fun_prop)
  -- the two sine transforms solve the same equation
  have hpos : ∀ t ≠ 0, ∀ s, |a| * ∫ p, Real.sin (t / |a| * max (a * p.1 s j - b * p.1 s k) 0) ∂R =
      |b| * ∫ p, Real.sin (t / |b| * max (b * p.1 s k - a * p.1 s j) 0) ∂R := fun t ht s ↦ by
    have hu := (hcont (t / |a|) a b j k).const_mul |a|
    have hv := (hcont (t / |b|) b a k j).const_mul |b|
    refine sub_eq_zero.1 (eq_zero_of_eq_mul_integral (hu.sub hv) (c := -(t ^ 2 / 2)) (fun r ↦ ?_) s)
    have hi : ∀ {f : I → ℝ}, Continuous f → IntegrableOn f (Set.Ioc 0 r) := fun hf ↦
      (hf.integrableOn_Icc (a := 0) (b := r)).mono_set Set.Ioc_subset_Icc_self
    simp only [Pi.sub_apply]
    rw [integral_sub (hi hu) (hi hv), integral_sin_pos_part hR hjk ha ht hclock,
      integral_sin_pos_part hR hjk.symm hb ht (hclock.mono fun p h ↦ h.symm), hmean]
    ring
  have hprob : ∀ s, |a| * R.real {p | 0 < a * p.1 s j - b * p.1 s k} =
      |b| * R.real {p | 0 < b * p.1 s k - a * p.1 s j} := fun s ↦ by
    have h := mul_measureReal_pos_eq (P := R) (X := fun p ↦ max (a * p.1 s j - b * p.1 s k) 0 / |a|)
      (Y := fun p ↦ max (b * p.1 s k - a * p.1 s j) 0 / |b|)
      (by fun_prop : Continuous _).measurable (by fun_prop : Continuous _).measurable
      (fun p ↦ by positivity) (fun p ↦ by positivity) (abs_nonneg a) (abs_nonneg b) fun t ↦ by
        simp only [mul_div_assoc', ← div_mul_eq_mul_div]
        by_cases ht : t = 0
        · simp [ht]
        · exact hpos t ht s
    simpa [div_pos_iff_of_pos_right (abs_pos.2 ha), div_pos_iff_of_pos_right (abs_pos.2 hb)] using h
  -- Fubini
  have hω : ∀ {a b : ℝ} {j k : α}, (∀ᵐ p ∂R, clockMeasure p.2 j =
      volume.restrict {s | 0 < a * p.1 s j - b * p.1 s k}) → ∫ p, p.2 r j ∂R =
        ∫ s in Set.Ioc 0 r, R.real {p | 0 < a * p.1 s j - b * p.1 s k} := fun {a b j k} h ↦ by
    let W : Set (Omega α × I) := {q | 0 < a * q.1.1 q.2 j - b * q.1.1 q.2 k}
    have hW : MeasurableSet W := (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hswap := integral_integral_swap (μ := R) (ν := volume.restrict (Set.Ioc 0 r))
      (f := fun p s ↦ W.indicator (fun _ ↦ (1 : ℝ)) (p, s)) ((integrable_const 1).indicator hW)
    refine (integral_congr_ae ?_).trans (hswap.trans (integral_congr_ae (ae_of_all _ fun s ↦ ?_)))
    · filter_upwards [h, hR.ae_mem] with p hp hp2
      have hWp : MeasurableSet (Prod.mk p ⁻¹' W) := hW.preimage measurable_prodMk_left
      have h1 := congrArg ENNReal.toReal (clockMeasure_Ioc (hp2.2.1 j) 0 r)
      rw [hp, Measure.restrict_apply measurableSet_Ioc, hp2.2.2.1, Pi.zero_apply, sub_zero,
        ENNReal.toReal_ofReal (mem_Icc_of_mem_allocations α hp2.2 r j).1, Set.inter_comm] at h1
      exact h1.symm.trans ((integral_indicator_one hWp).trans (measureReal_restrict_apply hWp)).symm
    · exact integral_indicator_one (hW.preimage measurable_prodMk_right)
  rw [hω (hclock.mono fun p h ↦ h.1), hω (hclock.mono fun p h ↦ h.2), ← integral_const_mul,
    ← integral_const_mul]
  simp only [hprob]

end Spider

/-- [INC-P017, Lemma `lem:spider`, (i), (ii) and (iii)] For a spider whose weights `w` are not one
of the `e_j`: (i) almost surely, `{s : χ(s) ∈ ℝ w}` has Lebesgue measure `0`; (ii) almost surely,
for every `r > 0`, `ω_j(r) > 0` for all `j` with `w_j ≠ 0`, and `ω_j(r) = 0` for all `j` with
`w_j = 0`; (iii) `E_R[ω_j(r)] = r |w_j| / ∑_l |w_l|` for all `j` and `r ∈ [0, 1]`. -/
theorem spider_law
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hv : AffineIndependent ℝ v) {w : α → ℝ}
    (hw : Incognita.StochasticBandits.LimitGame.IsLocalWeights v w)
    (hne : ∀ j : α, w ≠ Pi.single j 1)
    {R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hR : Incognita.StochasticBandits.LimitGame.IsSpider v w R) :
    (∀ᵐ p ∂R, MeasureTheory.volume {s : unitInterval | p.1 s ∈ Submodule.span ℝ {w}} = 0) ∧
    (∀ᵐ p ∂R, ∀ r : unitInterval, 0 < r → ∀ j : α,
      (w j ≠ 0 → 0 < p.2 r j) ∧ (w j = 0 → p.2 r j = 0)) ∧
    ∀ (j : α) (r : unitInterval), ∫ p, p.2 r j ∂R = |w j| / (∑ l, |w l|) * r := by
  have hL := hR.isLimitPolicy
  have := hL.isProbabilityMeasure
  obtain ⟨θ, hθ, hform⟩ := exists_spider_form hv hw hne hR
  have hclock := ae_clockMeasure_eq_restrict hR hθ (hform.mono fun p h ↦ h.2)
  -- another arm with a nonzero weight
  have hother := exists_ne_weight_ne_zero hw hne
  have hi : ∀ᵐ p ∂R, volume {s : I | p.1 s ∈ Submodule.span ℝ {w}} = 0 := by
    filter_upwards [hclock, hform, hL.ae_mem] with p hp h0 hp2
    rw [← sum_clockMeasure hp2.2, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : w j = 0
    · refine measure_mono_null (Set.subset_univ _) ?_
      rw [clockMeasure_univ hp2.2, h0.1 j hj, ENNReal.ofReal_zero]
    obtain ⟨k, hjk, hk⟩ := hother j
    rw [hp j k hjk hj hk, Measure.restrict_apply' (isOpen_lt continuous_const
      (by fun_prop)).measurableSet]
    convert measure_empty (μ := volume)
    refine Set.eq_empty_of_forall_notMem fun s ⟨hs, hs2⟩ ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hs
    have h1 : 0 < θ / w j * p.1 s j - θ / w k * p.1 s k := hs2
    exact h1.ne' (sub_eq_zero_of_smul _ hj hk hc)
  refine ⟨hi, ?_, fun j r ↦ ?_⟩
  · filter_upwards [hi, hform, hclock, hL.ae_mem, hR.mem_leg, ae_reward_eq_zero_of_clock hL,
      ae_forall_eq_zero_of_nonneg hL fun l ↦ θ / w l]
      with p hi ⟨h0, hform⟩ hclock hp hleg hrew hnn r hr j
    refine ⟨fun hj ↦ ?_, fun hj ↦ h0 j hj r⟩
    refine lt_of_le_of_ne (mem_Icc_of_mem_allocations α hp.2 r j).1 fun hω ↦ ?_
    obtain ⟨k, hjk, hk⟩ := hother j
    -- `y_j ≤ y_k` before `r`
    have hU : ∀ s ∈ Set.Ioo 0 r, ¬ 0 < θ / w j * p.1 s j - θ / w k * p.1 s k := fun s hs h ↦ by
      obtain ⟨l, u, hlu, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs.1⟩ ⟨r, hs.2⟩).1
        ((isOpen_Ioo.inter (isOpen_lt continuous_const (by fun_prop : Continuous fun s ↦
          θ / w j * p.1 s j - θ / w k * p.1 s k))).mem_nhds ⟨hs, h⟩)
      have h1 := clockMeasure_Ioc (hp.2.1 j) 0 r
      rw [← hω, hp.2.2.1, hclock j k hjk hj hk, Measure.restrict_apply measurableSet_Ioc] at h1
      have h2 := measure_mono_null (hsub.trans (Set.inter_subset_inter_left _
        Set.Ioo_subset_Ioc_self)) (h1.trans (by simp))
      rw [unitInterval.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
      exact absurd (hlu.1.trans hlu.2) (not_lt.2 (Subtype.coe_le_coe.1 (sub_nonpos.1 h2)))
    -- so all the `y_l` are nonnegative before `r`
    have hy : ∀ s < r, ∀ l, 0 ≤ θ / w l * p.1 s l := fun s hs l ↦ by
      rcases (unitInterval.nonneg' (t := s)).eq_or_lt with rfl | hs0
      · simp [hp.1]
      by_cases hl : w l = 0
      · simp [hl]
      obtain ⟨i, hi⟩ := hleg s
      obtain ⟨m, q, hq, hx⟩ := hform s i hi
      have hdiv : ∀ l, w l ≠ 0 → θ / w l * p.1 s l = m + if l = i then q else 0 := fun l hl ↦ by
        rw [div_mul_eq_mul_div, hx, mul_div_cancel_left₀ _ hl]
      have h1 := hdiv j hj
      rw [hrew j r hω.symm s hs.le, mul_zero] at h1
      have h2 := hU s ⟨hs0, hs⟩
      rw [hdiv j hj, hdiv k hk] at h2
      rw [hdiv l hl]
      split_ifs at h1 h2 ⊢ <;> first | linarith | exact absurd (by simp_all) hjk
    have hall : Set.Ioo 0 r ⊆ {s | p.1 s ∈ Submodule.span ℝ {w}} := fun s hs ↦ by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hy s hs.2 l).1
        (hnn r (fun s hs ↦ Finset.sum_nonneg fun l _ ↦ hy s hs l) s hs.2.le)
      have h2 : p.1 s = 0 := funext fun l ↦ by
        by_cases hl : w l = 0
        · exact hrew l r (h0 l hl r) s hs.2.le
        · exact (mul_eq_zero.1 (h1 l (Finset.mem_univ l))).resolve_left (div_ne_zero hθ hl)
      simp [h2]
    have h2 := measure_mono_null hall hi
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    exact absurd hr (not_lt.2 (Subtype.coe_le_coe.1 (sub_nonpos.1 h2)))
  · -- the means are proportional to the `|w_j|`, and their sum is `r`
    have hprop : ∀ k, |w k| * ∫ p, p.2 r j ∂R = |w j| * ∫ p, p.2 r k ∂R := fun k ↦ by
      have hz : ∀ l, w l = 0 → ∫ p, p.2 r l ∂R = 0 := fun l hl ↦
        integral_eq_zero_of_ae (hform.mono fun p hp ↦ hp.1 l hl r)
      rcases eq_or_ne j k with rfl | hjk
      · rfl
      by_cases hj : w j = 0
      · simp [hj, hz j hj]
      by_cases hk : w k = 0
      · simp [hk, hz k hk]
      have h := integral_clock_pair hL hjk (div_ne_zero hθ hj) (div_ne_zero hθ hk)
        (hclock.mono fun p h ↦ ⟨h j k hjk hj hk, h k j hjk.symm hk hj⟩) r
      rw [abs_div, abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (abs_ne_zero.2 hj) (abs_ne_zero.2 hk)] at h
      exact mul_left_cancel₀ (abs_ne_zero.2 hθ) (by linarith)
    have hsum : ∑ k, ∫ p, p.2 r k ∂R = r := by
      rw [← integral_finsetSum _ fun k _ ↦ Incognita.P001.integrable_alloc hL k r,
        integral_congr_ae (hL.ae_mem.mono fun p hp ↦ hp.2.2.2 r)]
      simp
    have h1 : (∑ k, |w k|) * ∫ p, p.2 r j ∂R = |w j| * r := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ hprop k, ← Finset.mul_sum, hsum]
    have h2 : 0 < ∑ k, |w k| := by
      obtain ⟨k, -, hk⟩ := hother j
      exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨k, Finset.mem_univ k, abs_pos.2 hk⟩
    rw [div_mul_eq_mul_div, eq_div_iff h2.ne', mul_comm, h1]

end Incognita.P017
