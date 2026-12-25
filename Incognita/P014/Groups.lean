/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Relations
public import Incognita.P011.MainLower
public import Incognita.P014.MainUpper

/-! # P014, `thm:groups`: a group of short batches counts as one end

Proofs of the frozen statements, with exactly their types:

* `Incognita.P014.groups_lower` [INC-P014, Theorem `thm:groups`(i); (iii), the lower bound];
* `Incognita.P014.groups_upper` [INC-P014, Theorem `thm:groups`(ii); (iii), the limit].

The ends `r_1 < r_2 < ⋯` of `g`, completed by `r_0 = 0`, are a grid `r`, and `r_k = t_{m k}`.
`eventually_log_end_le` and `ratio_and_length_of_groups` are Step 1 of the paper's proof,
`mem_group` and `tendsto_count_sub_div` are Step 4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

section Ends

variable {K : ℕ} {g r : Grid K} {m : ℕ → ℕ}

lemma strictMono_rank (hr : ∀ k, r.t k = g.t (m k)) : StrictMono m := fun i j h ↦
  g.strictMono.lt_iff_lt.1 (by rw [← hr, ← hr]; exact r.strictMono h)

/-- [INC-P014, proof of Theorem `thm:groups`, Step 1] `log r_{k+1} ≤ log r_k⁺ + O(1)`. -/
lemma eventually_log_end_le (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop, r.logEnd (k + 1) ≤ D + g.logEnd (m k + 1) := by
  obtain ⟨C, hC⟩ := hshort
  refine ⟨Real.log (1 + max C 0), Real.log_nonneg (by linarith [le_max_right C 0]), ?_⟩
  filter_upwards [hC] with k hk
  have h0 : (0 : ℝ) < g.t (m k + 1) := g.t_pos (by omega)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  rw [Grid.logEnd, Grid.logEnd, ← Real.log_mul (by positivity) h0.ne']
  refine Real.log_le_log (r.t_pos (by omega)) ?_
  have h1 : C * Real.log (g.t (m k + 1)) ≤ max C 0 * g.t (m k + 1) :=
    mul_le_mul (le_max_left _ _) (Real.log_le_self h0.le) (g.logEnd_nonneg _) hC0
  linarith

/-- [INC-P014, proof of Theorem `thm:groups`, Step 1] The grid `(r_k)` has bounded ratios and long
batches. -/
lemma ratio_and_length_of_groups (hr : ∀ k, r.t k = g.t (m k))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlong : Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop)
    (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) :
    (∃ X : ℝ, ∀ᶠ k in atTop, r.ratio k ≤ X) ∧
      Tendsto (fun k ↦ ((r.t k : ℝ) - r.t (k - 1)) / Real.log (r.t k)) atTop atTop := by
  obtain ⟨X, hX⟩ := hratio
  obtain ⟨D, hD0, hD⟩ := eventually_log_end_le hshort
  have hX1 : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hX.exists
    exact (g.one_le_ratio ℓ).trans h
  have hm := strictMono_rank hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Y := D / Real.log 2 + X
  have hY : 0 < Y := by positivity
  have h1 : ∀ᶠ k in atTop, r.logEnd (k + 1) ≤ Y * r.logEnd k := by
    filter_upwards [hD, hm.tendsto_atTop.eventually (TwoAhead.eventually_logEnd_succ_le_mul hX),
      eventually_ge_atTop 1] with k h2 h3 h4
    have h5 : g.logEnd (m k) = r.logEnd k := by rw [Grid.logEnd, Grid.logEnd, hr]
    have h6 : D ≤ D / Real.log 2 * r.logEnd k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left (r.log_two_le_logEnd h4) hD0
    rw [h5] at h3
    calc _ ≤ D / Real.log 2 * r.logEnd k + X * r.logEnd k := by linarith
      _ = Y * r.logEnd k := by ring
  refine ⟨⟨Y, (eventually_atTop.2 ?_)⟩, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h1
    refine ⟨k₀ + 2, fun k hk ↦ ?_⟩
    have h2 := hk₀ (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h2
    rw [r.ratio_of_two_le (by omega)]
    exact (div_le_iff₀ (r.logEnd_pos (by omega))).2 h2
  · refine tendsto_atTop_mono' _ ?_ (hlong.atTop_div_const hY)
    filter_upwards [h1, eventually_ge_atTop 1] with k h2 h3
    have h4 : (g.t (m k + 1) : ℝ) ≤ r.t (k + 1) := by
      rw [hr]; exact g.t_le_t (hm (Nat.lt_succ_self k))
    have h5 : (r.t k : ℝ) ≤ g.t (m k + 1) := by rw [hr]; exact g.t_le_t (Nat.le_succ _)
    rw [Nat.add_sub_cancel, div_div]
    refine div_le_div₀ (by linarith) (by linarith) (r.logEnd_pos (by omega)) ?_
    rw [mul_comm]
    exact h2

/-- [INC-P014, proof of Theorem `thm:groups`, Step 4] If `k` is the smallest index with
`r_k ≥ t_ℓ`, then `k ≥ 1` and `r_{k-1}⁺ ≤ t_ℓ ≤ r_k`. -/
lemma mem_group (hr : ∀ k, r.t k = g.t (m k)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 ≤ sInf {k | g.t ℓ ≤ r.t k} ∧ g.t (m (sInf {k | g.t ℓ ≤ r.t k} - 1) + 1) ≤ g.t ℓ ∧
      g.t ℓ ≤ r.t (sInf {k | g.t ℓ ≤ r.t k}) := by
  set S := {k | g.t ℓ ≤ r.t k}
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨g.t ℓ, r.le_t _⟩
  have h1 : 1 ≤ sInf S := by
    by_contra h
    rw [show sInf S = 0 by omega] at hmem
    have h2 : g.t ℓ ≤ r.t 0 := hmem
    have := g.two_le_t hℓ
    rw [r.t_zero] at h2
    omega
  refine ⟨h1, g.strictMono.monotone (g.strictMono.lt_iff_lt.1 ?_), hmem⟩
  rw [← hr]
  exact not_le.1 fun h ↦ Nat.notMem_of_lt_sInf (show sInf S - 1 < sInf S by omega) h

lemma tendsto_sInf_end (g r : Grid K) :
    Tendsto (fun ℓ ↦ sInf {k | g.t ℓ ≤ r.t k}) atTop atTop := by
  refine tendsto_atTop.2 fun k ↦ ?_
  filter_upwards [g.strictMono.tendsto_atTop.eventually_gt_atTop (r.t k)] with ℓ hℓ
  have h1 : g.t ℓ ≤ r.t (sInf {k | g.t ℓ ≤ r.t k}) :=
    Nat.sInf_mem (s := {k | g.t ℓ ≤ r.t k}) ⟨g.t ℓ, r.le_t _⟩
  exact (r.strictMono.lt_iff_lt.1 (hℓ.trans_le h1)).le

/-- [INC-P014, proof of Theorem `thm:groups`, Step 3] `log r_{k(ℓ)} = O(log t_ℓ)`. -/
lemma eventually_logEnd_sInf_le (hr : ∀ k, r.t k = g.t (m k)) (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ℓ in atTop, r.logEnd (sInf {k | g.t ℓ ≤ r.t k}) ≤ C * g.logEnd ℓ := by
  obtain ⟨D, hD0, hD⟩ := eventually_log_end_le hshort
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨D / Real.log 2 + 1, by positivity, ?_⟩
  filter_upwards [((tendsto_sub_atTop_nat 1).comp (tendsto_sInf_end g r)).eventually hD,
    eventually_ge_atTop 1] with ℓ h2 h3
  obtain ⟨h4, h5, -⟩ := mem_group hr h3
  simp only [Function.comp_apply, Nat.sub_add_cancel h4] at h2
  have h7 : g.logEnd (m (sInf {k | g.t ℓ ≤ r.t k} - 1) + 1) ≤ g.logEnd ℓ :=
    Real.log_le_log (g.t_pos (by omega)) (by exact_mod_cast h5)
  have h8 : D ≤ D / Real.log 2 * g.logEnd ℓ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (g.log_two_le_logEnd h3) hD0
  linarith

end Ends

section Counts

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] in
/-- The expected counts increase by at most the number of rounds. -/
lemma integral_pullCount_le_add (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (a : α) {s t : ℕ} (h : s ≤ t) :
    ∫ ω, (pullCount IT.action a t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
      ∫ ω, (pullCount IT.action a s ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) +
        ((t : ℝ) - s) := by
  have hi (n : ℕ) := integrable_pullCount (P := trajMeasure alg (Environment.bandit ν))
    IT.measurable_action a n
  rw [← sub_le_iff_le_add', ← integral_sub (hi t) (hi s)]
  refine (integral_mono ((hi t).sub (hi s)) (integrable_const ((t : ℝ) - s)) fun ω ↦ ?_).trans_eq
    (by simp)
  have h2 := pullCount_le_add_sub (A := IT.action (𝓐 := α) (𝓨 := ℝ)) (ω := ω) a h
  have h3 : (pullCount IT.action a t ω : ℝ) ≤ pullCount IT.action a s ω + ((t : ℝ) - s) := by
    rw [← Nat.cast_sub h]
    exact_mod_cast h2
  exact sub_le_iff_le_add'.2 h3

/-- [INC-P014, proof of Theorem `thm:groups`, Step 4] If `r_{k+1} - r_k⁺ = o(log r_k⁺)`, the counts
at `t_ℓ` and at `r_{k(ℓ)}` differ by `o(log r_{k(ℓ)+2})`. -/
lemma tendsto_count_sub_div {g r : Grid (Fintype.card α)} {m : ℕ → ℕ}
    (hr : ∀ k, r.t k = g.t (m k)) (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (a : α) (h : Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) /
      Real.log (g.t (m k + 1))) atTop (𝓝 0)) :
    Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (r.t (sInf {k | g.t ℓ ≤ r.t k})) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) -
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
        Real.log (r.t (sInf {k | g.t ℓ ≤ r.t k} + 2))) atTop (𝓝 0) := by
  have h1 := h.comp ((tendsto_sub_atTop_nat 1).comp (tendsto_sInf_end g r))
  refine squeeze_zero' ?_ ?_ h1
  all_goals
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    obtain ⟨h2, h3, h4⟩ := mem_group hr hℓ
  · exact div_nonneg (sub_nonneg.2 (P011.monotone_integral_pullCount IT.measurable_action
      (trajMeasure alg (Environment.bandit ν)) a h4)) (r.logEnd_nonneg _)
  · have h5 := integral_pullCount_le_add alg ν a h4
    simp only [Function.comp_apply, Nat.sub_add_cancel h2]
    set k := sInf {k | g.t ℓ ≤ r.t k}
    have h6 : (g.t (m (k - 1) + 1) : ℝ) ≤ g.t ℓ := by exact_mod_cast h3
    have h7 : (g.t ℓ : ℝ) ≤ r.t k := by exact_mod_cast h4
    refine div_le_div₀ (by linarith) (by linarith [h5]) (g.logEnd_pos (by omega)) ?_
    exact Real.log_le_log (g.t_pos (by omega)) (h6.trans (h7.trans (r.t_le_t (by omega))))

end Counts

/-- [INC-P014, Theorem `thm:groups`(i); Theorem `thm:groups`(iii), the lower bound] (i) is
`skip_short_batches` at the ranks of the ends `r_k`, `q_ℓ` being the rank of `r_{k+1}`; (iii)
follows, since the counts at `t_ℓ` and at `r_{k(ℓ)}` are close. That the ratios are bounded and that
the batches after the `r_k` are long is not used. -/
@[nolint unusedArguments]
theorem groups_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g r : Grid (Fintype.card α)) {m : ℕ → ℕ}
    (hr : ∀ k, r.t k = g.t (m k)) (_hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (_hlong : Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop)
    (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1)))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) :
    (∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ k in atTop, c < (∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (r.t (k + 2))) ∧
    (Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
        (nhds 0) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) /
            Real.log (r.t (sInf {k | g.t ℓ ≤ r.t k} + 2))) := by
  have hm := strictMono_rank hr
  have hd := P000.toReal_dInf_pos hν ha
  have hi : ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ k in atTop, c < (∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (r.t (k + 2)) := by
    intro c hc'
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hc' (one_div_pos.2 hd))
    have hb0 : 0 < b := (le_max_right _ _).trans_lt hb1
    obtain ⟨C, hC⟩ := hshort
    obtain ⟨C', hC'⟩ := hlog
    obtain ⟨D, -, hD⟩ := eventually_log_end_le ⟨C, hC⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, ∀ k, q (m k) = m (k + 1) :=
      ⟨fun ℓ ↦ m (Function.invFun m ℓ + 1), fun k ↦
        congrArg (fun j ↦ m (j + 1)) (Function.leftInverse_invFun hm.injective k)⟩
    -- what holds for every large `k` holds for every large rank `m k`
    have hrank {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
        ∀ᶠ ℓ in atTop, ∀ k, m k = ℓ → P k := by
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h
      filter_upwards [eventually_ge_atTop (m k₀)] with ℓ hℓ k hk
      exact hk₀ k (hm.le_iff_le.1 (hk ▸ hℓ))
    have h1 := skip_short_batches hK g alg hb hc ν hν ha (I := m '' Set.Ici 1) (q := q)
      ((Set.Ici_infinite 1).image hm.injective.injOn)
      (by rintro _ ⟨k, hk, rfl⟩; exact (Set.mem_Ici.1 hk).trans (hm.id_le k))
      (by rintro _ ⟨k, -, rfl⟩; rw [hq]; exact hm (Nat.lt_succ_self k))
      ⟨max C 0, ?_⟩ ⟨max C' 0, ?_⟩ b hb2
    · have h2 := (r.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop
        (sub_pos.2 ((le_max_left c 0).trans_lt hb1))
      filter_upwards [hm.tendsto_atTop.eventually h1, eventually_ge_atTop 1,
        (tendsto_add_atTop_nat 1).eventually hD, h2.eventually_ge_atTop (b * D)] with k h3 h4 h5 h6
      have h7 := (lt_div_iff₀ (g.logEnd_pos (by omega))).1 (h3 ⟨k, h4, rfl⟩)
      rw [hq, ← hr] at h7
      refine (lt_div_iff₀ (r.logEnd_pos (by omega))).2 (lt_of_le_of_lt ?_ h7)
      have h8 : b * r.logEnd (k + 2) ≤ _ := mul_le_mul_of_nonneg_left h5 hb0.le
      simp only [Function.comp_apply] at h6
      change c * r.logEnd (k + 2) ≤ b * g.logEnd (m (k + 1) + 1)
      linarith
    · filter_upwards [hrank hC] with ℓ h2
      rintro ⟨k, -, rfl⟩
      rw [hq, ← hr]
      refine (h2 k rfl).trans (mul_le_mul (le_max_left _ _) (g.logEnd_monotone ?_)
        (g.logEnd_nonneg _) (le_max_right _ _))
      exact Nat.succ_le_succ (hm (Nat.lt_succ_self k)).le
    · filter_upwards [(tendsto_add_atTop_nat 1).eventually hC'] with ℓ h2
      rintro ⟨k, -, rfl⟩
      rw [hq]
      refine h2.trans (mul_le_mul (le_max_left _ _) (g.logEnd_monotone ?_)
        (g.logEnd_nonneg _) (le_max_right _ _))
      exact Nat.succ_le_succ (hm (Nat.lt_succ_self k)).le
  refine ⟨hi, fun h c hc' ↦ ?_⟩
  obtain ⟨b, hb1, hb2⟩ := exists_between hc'
  filter_upwards [(tendsto_sInf_end g r).eventually (hi b hb2),
    (tendsto_count_sub_div hr alg ν a h).eventually_lt_const (sub_pos.2 hb1)] with ℓ h1 h2
  rw [sub_div] at h2
  linarith

/-- [INC-P014, Theorem `thm:groups`(ii); Theorem `thm:groups`(iii), the limit] `main_upper` on the
grid `(r_k)`; the counts at the other ends of `g` are at most those at the next `r_k`. -/
theorem groups_upper {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g r : Grid (Fintype.card α))
    {m : ℕ → ℕ} (hr : ∀ k, r.t k = g.t (m k)) (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlong : Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop)
    (hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
      (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) :
    IsBatched (ta3 e r) g ∧ IsConsistentAtBatchEnds (ta3 e r) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun k ↦ (∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
          ∂(trajMeasure (ta3 e r) (Environment.bandit ν))) / Real.log (r.t (k + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        (Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
            (nhds 0) →
          Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (ta3 e r) (Environment.bandit ν))) /
              Real.log (r.t (sInf {k | g.t ℓ ≤ r.t k} + 2))) atTop
            (nhds (1 /
              (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal))) := by
  obtain ⟨hratio', hlen⟩ := ratio_and_length_of_groups hr hratio hlong hshort
  obtain ⟨-, hlim⟩ := main_upper hK e r hratio' hlen
  refine ⟨(isBatched_twoAhead e r _ _).of_isFiner ?_,
    isConsistentAtBatchEnds_of_isBigO g fun ν hν _ a ha ↦ ?_,
    fun ν _ hν a ha ↦ ⟨hlim ν hν a ha, fun h ↦ ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨m k, (hr k).symm⟩
  · obtain ⟨C, hC⟩ := exists_integral_pullCount_ta3_le e hratio' hlen hν ha
    obtain ⟨D, hD0, hD⟩ := eventually_logEnd_sInf_le hr hshort
    refine Asymptotics.IsBigO.of_bound (max C 0 * D) ?_
    filter_upwards [(tendsto_sInf_end g r).eventually hC, hD, eventually_ge_atTop 1] with ℓ h1 h2 h3
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ Real.log (g.t ℓ) from g.logEnd_nonneg ℓ), mul_assoc]
    exact ((P011.monotone_integral_pullCount IT.measurable_action
      (trajMeasure (ta3 e r) (Environment.bandit ν)) a (mem_group hr h3).2.2).trans h1).trans
      (mul_le_mul (le_max_left _ _) h2 (r.logEnd_nonneg _) (le_max_right _ _))
  · have h1 := ((hlim ν hν a ha).comp (tendsto_sInf_end g r)).sub
      (tendsto_count_sub_div hr (ta3 e r) ν a h)
    rw [sub_zero] at h1
    refine h1.congr fun ℓ ↦ ?_
    simp only [Function.comp_apply]
    ring

end Incognita.P014
