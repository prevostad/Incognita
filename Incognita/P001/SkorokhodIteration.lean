/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.Skorokhod

/-! # P001, `lem:skor`: the exit time after a stopping time

The stopping times of [INC-P001, Lemma `lem:skor`] are built recursively,
`ρ_j = ρ_{j-1} + ρ(θ_{ρ_{j-1}} B, V_j)`, where `ρ(θ_{ρ_{j-1}} B, V_j)` is the exit time of the path
restarted at `ρ_{j-1}`, `u ↦ B_{ρ_{j-1} + u} - B_{ρ_{j-1}}` (Tau Ceti's restarted increment
process), from an interval drawn at time `0`. Here: `ρ + σ` is a stopping time when `ρ` is one
(`isStoppingTime_add_exit`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

open scoped NNReal ENNReal Topology

namespace Incognita.P001

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {ρ : Ω → WithTop ℝ≥0} {a b : Ω → ℝ}

/-- The exit time of the path restarted at a finite time `r`, from `(a, b)`, is at most `t - r` if
and only if the path `W_u - W_{u ∧ r}` leaves `(a, b)` at some time `u ∈ [r, t]`. -/
lemma add_exit_le_iff (hWc : ∀ ω, Continuous fun t ↦ W t ω) {ω : Ω} {r t : ℝ≥0}
    (hρ : ρ ω = r) :
    ρ ω + hittingAfter (fun (u : ℝ≥0) ω ↦ max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω -
        stoppedValue W ρ ω)) ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) -
          b ω)) (Ici 0) 0 ω ≤ t ↔
      r ≤ t ∧ ∃ u ∈ Icc r t, 0 ≤ max (a ω - (W u ω - stoppedProcess W ρ u ω))
        ((W u ω - stoppedProcess W ρ u ω) - b ω) := by
  have huA : ∀ x : ℝ≥0, (x : WithTop ℝ≥0).untopA = x := fun x ↦ by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hS : ∀ u : ℝ≥0, stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω =
      W (r + u) ω - W r ω := fun u ↦ by
    simp only [stoppedValue, hρ, ← WithTop.coe_add, huA]
  have hc : Continuous fun u : ℝ≥0 ↦ max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω -
      stoppedValue W ρ ω)) ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) -
        b ω) := by
    simp_rw [hS]
    have := hWc ω
    fun_prop
  have hP : ∀ u : ℝ≥0, r ≤ u → W u ω - stoppedProcess W ρ u ω = W u ω - W r ω := fun u hu ↦ by
    simp only [stoppedProcess, hρ, min_eq_right (WithTop.coe_le_coe.2 hu), huA]
  rw [hρ]
  constructor
  · intro h
    have hσ : hittingAfter (fun (u : ℝ≥0) ω ↦ max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω -
        stoppedValue W ρ ω)) ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) -
          b ω)) (Ici 0) 0 ω ≠ ⊤ := fun h' ↦ by
      rw [h', WithTop.add_top, top_le_iff] at h
      exact WithTop.coe_ne_top h
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hσ
    rw [← hv, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    have hv' : hittingAfter (fun (u : ℝ≥0) ω ↦ max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω -
        stoppedValue W ρ ω)) ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) -
          b ω)) (Ici 0) 0 ω ≤ v := hv.ge
    obtain ⟨u, hu, hmem⟩ := (isClosed_Ici.hittingAfter_le_iff hc).1 hv'
    refine ⟨le_trans le_self_add h, r + u, ⟨le_self_add, (add_le_add le_rfl hu.2).trans h⟩, ?_⟩
    rw [hP _ le_self_add]
    rw [mem_Ici, hS] at hmem
    exact hmem
  · rintro ⟨hrt, u, hu, hmem⟩
    have hle : hittingAfter (fun (u : ℝ≥0) ω ↦ max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω -
        stoppedValue W ρ ω)) ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) -
          b ω)) (Ici 0) 0 ω ≤ (t - r : ℝ≥0) := by
      refine (isClosed_Ici.hittingAfter_le_iff hc).2 ⟨u - r,
        ⟨zero_le, tsub_le_tsub_right hu.2 r⟩, ?_⟩
      rw [mem_Ici, hS, add_tsub_cancel_of_le hu.1, ← hP u hu.1]
      exact hmem
    calc (r : WithTop ℝ≥0) + _ ≤ (r : WithTop ℝ≥0) + ((t - r : ℝ≥0) : WithTop ℝ≥0) :=
          add_le_add le_rfl hle
      _ = t := by rw [← WithTop.coe_add, add_tsub_cancel_of_le hrt]

/-- **The exit time after a stopping time is a stopping time**: for a continuous adapted `W`, a
stopping time `ρ` and `ℱ_0`-measurable endpoints, `ρ + σ` is a stopping time, where `σ` is the exit
time of the restarted path `W_{ρ + u} - W_ρ` from `(a, b)` (the step
`ρ_j = ρ_{j-1} + ρ(θ_{ρ_{j-1}} B, V_j)` of [INC-P001, Lemma `lem:skor`]). The event `{ρ + σ ≤ t}`
is `{ρ ≤ t}` and `sup_{u ∈ [ρ, t]} g_u ≥ 0` for the continuous adapted
`g_u = max(a - Y_u, Y_u - b)`, `Y_u = W_u - W_{u ∧ ρ}`, read on the times `min(q, t)`, `q`
rational. -/
lemma isStoppingTime_add_exit (hWa : Adapted ℱ W) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hρ : IsStoppingTime ℱ ρ) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b) :
    IsStoppingTime ℱ (fun ω ↦ ρ ω + hittingAfter (fun (u : ℝ≥0) ω ↦
      max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω))
        ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) - b ω)) (Ici 0) 0 ω) := by
  intro t
  set g : ℝ≥0 → Ω → ℝ := fun u ω ↦ max (a ω - (W u ω - stoppedProcess W ρ u ω))
    ((W u ω - stoppedProcess W ρ u ω) - b ω) with hg
  have hprog := hWa.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hgm : ∀ u, Measurable[ℱ u] (g u) := fun u ↦ by
    have h1 : Measurable[ℱ u] (stoppedProcess W ρ u) :=
      (hprog.stronglyAdapted_stoppedProcess hρ u).measurable
    have h2 : Measurable[ℱ u] a := ha.mono (ℱ.mono zero_le) le_rfl
    have h3 : Measurable[ℱ u] b := hb.mono (ℱ.mono zero_le) le_rfl
    exact (h2.sub ((hWa u).sub h1)).max (((hWa u).sub h1).sub h3)
  have hgc : ∀ ω, Continuous fun u ↦ g u ω := fun ω ↦ by
    have h1 : Continuous fun u ↦ stoppedProcess W ρ u ω := by
      have huA : ∀ x : ℝ≥0, (x : WithTop ℝ≥0).untopA = x := fun x ↦ by
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      by_cases hρt : ρ ω = ⊤
      · have : (fun u ↦ stoppedProcess W ρ u ω) = fun u ↦ W u ω := funext fun u ↦ by
          simp only [stoppedProcess, hρt, min_top_right, huA]
        rw [this]
        exact hWc ω
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hρt
        have : (fun u ↦ stoppedProcess W ρ u ω) = fun u ↦ W (min u r) ω := funext fun u ↦ by
          simp only [stoppedProcess, ← hr, ← WithTop.coe_min, huA]
        rw [this]
        exact (hWc ω).comp (continuous_id.min continuous_const)
    have := hWc ω
    simp only [hg]
    fun_prop
  -- the times `min(q, t)`, `q` rational
  set s : ℚ → ℝ≥0 := fun q ↦ min (Real.toNNReal q) t with hs
  have hset : {ω | ρ ω + hittingAfter (fun (u : ℝ≥0) ω ↦
      max (a ω - (stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω))
        ((stoppedValue W (fun ω' ↦ ρ ω' + u) ω - stoppedValue W ρ ω) - b ω)) (Ici 0) 0 ω ≤ t} =
      {ω | ρ ω ≤ t} ∩ ⋂ k : ℕ, ⋃ q : ℚ,
        ({ω | ρ ω ≤ s q} ∩ {ω | -(1 / ((k : ℝ) + 1)) < g (s q) ω}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    by_cases hρt : ρ ω = ⊤
    · simp only [hρt, WithTop.top_add, top_le_iff, WithTop.coe_ne_top, false_and]
    obtain ⟨r, hρω⟩ := WithTop.ne_top_iff_exists.1 hρt
    rw [add_exit_le_iff hWc hρω.symm, ← hρω, WithTop.coe_le_coe]
    constructor
    · rintro ⟨hrt, u, hu, hmem⟩
      refine ⟨by exact_mod_cast hrt, fun k ↦ ?_⟩
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hgc ω).continuousAt
        (g u ω + 1 / ((k : ℝ) + 1)) (by simp only [hg] at hmem ⊢; linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < u + δ by linarith)
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg u).trans hq1.le
      have hsq1 : u ≤ s q := le_min (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact hq1.le) hu.2
      have hsq2 : (s q : ℝ) ≤ q :=
        (NNReal.coe_le_coe.2 (min_le_left _ _)).trans_eq (Real.coe_toNNReal _ hq0)
      refine ⟨q, WithTop.coe_le_coe.2 (hu.1.trans hsq1), ?_⟩
      have hd : dist (s q) u < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsq1))]
        linarith
      have := hball hd
      rw [Real.dist_eq, abs_lt] at this
      simp only [hg] at hmem this ⊢
      linarith [this.1]
    · rintro ⟨hrt, hk⟩
      have hrt' : r ≤ t := by exact_mod_cast hrt
      refine ⟨hrt', ?_⟩
      obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hrt')
        (hgc ω).continuousOn
      refine ⟨u, hu, ?_⟩
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (neg_pos.2 hneg)
      obtain ⟨q, hq1, hq2⟩ := hk k
      have hmem : s q ∈ Icc r t := ⟨WithTop.coe_le_coe.1 hq1, min_le_right _ _⟩
      have := hmax hmem
      simp only [hg, mem_ofPred_eq] at this hq2 hneg
      linarith
  rw [hset]
  refine (hρ t).inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_)
  refine (ℱ.mono (min_le_right _ _) _ (hρ (s q))).inter ?_
  exact ℱ.mono (min_le_right _ _) _ (measurableSet_lt measurable_const (hgm (s q)))

end Incognita.P001
