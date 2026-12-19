/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.SimulatedPolicy
public import Incognita.P001.StepCopy
public import Incognita.P001.TwoArmReduction

/-! # P001, `prop:K2-relax`, Step 2: the run of a discrete policy inside a box

Step 2 of the proof of [INC-P001, Proposition `prop:K2-relax`] rests on one property of a discrete
policy: as long as its allocation stays in the box `B_o = [0, o_1] × ⋯`, it has only read the
arms on `[0, o_k]`. So two families of paths that agree on `[0, o_k]` for each arm `k` give the
same allocation at every time `s` at which one of them is in `B_o` (`alloc_congr_of_le`).

## Main statements

* `Incognita.P001.props_congr_of_le`: the proportions of the cells that start in the box.
* `Incognita.P001.alloc_congr_of_le`: the allocation in the box.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Box

variable {α : Type*} [Fintype α] (π : DiscretePolicy α)

/-- **The proportions of the cells that start in the box**: if the paths `y'` agree with `y` on
`[0, o_k]` for every arm `k`, the proportion of the cell `j` is the same for `y` and `y'` as soon
as the allocation of `y` at its start `t_j` lies in the box `B_o`. -/
lemma props_congr_of_le (u : ℝ) {y y' : α → C(ℝ≥0, ℝ)} {o : α → ℝ≥0}
    (hy : ∀ k (r : ℝ≥0), r ≤ o k → y' k r = y k r) (j : ℕ)
    (hj : ∀ k, π.allocFrom (π.props u y) π.grid.m (π.grid.time j) k ≤ o k) :
    π.props u y' j = π.props u y j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j π.grid.m with hjm | hjm
    · have hmono : ∀ k, Monotone fun s ↦ π.allocFrom (π.props u y) π.grid.m s k := fun k ↦
        allocFrom_mono π fun i _ ↦ props_nonneg π u y i k
      have hlt : ∀ i < j, π.props u y' i = π.props u y i := fun i hi ↦
        ih i hi fun k ↦ (hmono k (time_mono _ hi.le)).trans (hj k)
      rw [props_of_lt π u y' hjm, props_of_lt π u y hjm,
        obsFrom_congr π y' (q' := π.props u y) hlt]
      congr 2
      ext s k
      simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
      refine hy k _ (Real.toNNReal_le_iff_le_coe.2 ?_)
      have hmj : Monotone fun s ↦ π.allocFrom (π.props u y) j s k :=
        allocFrom_mono π fun i _ ↦ props_nonneg π u y i k
      have h1 : π.allocFrom (π.props u y) j s k ≤
          π.allocFrom (π.props u y) j (π.grid.time j) k := by
        rcases le_total (s : ℝ) (π.grid.time j) with hs | hs
        · exact hmj hs
        · rw [allocFrom_of_ge π _ hs]
      rw [← allocFrom_of_le π _ hjm.le le_rfl] at h1
      exact h1.trans (hj k)
    · simp only [DiscretePolicy.props]
      rw [propsUpTo_eq_zero π u y' _ j hjm, propsUpTo_eq_zero π u y _ j hjm]

/-- **The allocation in the box**: if the paths `y'` agree with `y` on `[0, o_k]` for every arm
`k`, the allocations of `y` and `y'` agree at every time at which the allocation of `y` lies in the
box `B_o`. -/
lemma alloc_congr_of_le (u : ℝ) {y y' : α → C(ℝ≥0, ℝ)} {o : α → ℝ≥0}
    (hy : ∀ k (r : ℝ≥0), r ≤ o k → y' k r = y k r) (s : I) (hs : ∀ k, π.alloc u y s k ≤ o k) :
    π.alloc u y' s = π.alloc u y s := by
  simp only [DiscretePolicy.alloc, ContinuousMap.coe_mk, DiscretePolicy.allocFrom]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : π.grid.cellTime j s = 0
  · simp [h0]
  have hlt : π.grid.time j < s := by
    by_contra hle
    exact h0 (cellTime_of_le π.grid (not_lt.1 hle))
  rw [props_congr_of_le π u hy j fun k ↦
    (allocFrom_mono π (n := π.grid.m) (k := k) (fun i _ ↦ props_nonneg π u y i k) hlt.le).trans
      (hs k)]

end Box

section Curve

/-! ### The first passages of an allocation of two arms

For an allocation `c` of two arms, `∃ s, β ≤ c_2(s) ∧ c_1(s) < α` says that arm `2` reaches the
level `β` before arm `1` reaches the level `α` (the paper's arm `1` is `0`). -/

variable {c c' : C(I, Fin 2 → ℝ)}

/-- **A level is reached**: an allocation that reaches `β ≥ 0` on arm `k` before the time `s`
equals `β` at some time `s' ≤ s` (intermediate value theorem; `c(0) = 0`). -/
lemma exists_eq_of_le_alloc (hc : c ∈ allocations (Fin 2)) (k : Fin 2) {s : I} {β : ℝ}
    (hβ : 0 ≤ β) (hs : β ≤ c s k) : ∃ s' ≤ s, c s' k = β := by
  have hcont : ContinuousOn (fun t : I ↦ c t k) (Set.Icc 0 s) :=
    ((continuous_apply k).comp c.continuous).continuousOn
  have h0 : c 0 k = 0 := by rw [hc.2.1]; rfl
  obtain ⟨s', hs', hval⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := s)) hcont
    ⟨h0.symm ▸ hβ, hs⟩
  exact ⟨s', hs'.2, hval⟩

/-- A witness of `∃ s, β ≤ c_2(s) ∧ c_1(s) < α` inside the box: `c_2(s) = β`. -/
lemma exists_hit_eq (hc : c ∈ allocations (Fin 2)) {α β : ℝ} (hβ : 0 ≤ β)
    (h : ∃ s, β ≤ c s 1 ∧ c s 0 < α) : ∃ s, c s 1 = β ∧ c s 0 < α := by
  obtain ⟨s, hs1, hs0⟩ := h
  obtain ⟨s', hs's, hs'⟩ := exists_eq_of_le_alloc hc 1 hβ hs1
  exact ⟨s', hs', (hc.1 0 hs's).trans_lt hs0⟩

/-- A witness of `α ≤ c_1(1)` without `∃ s, β ≤ c_2(s) ∧ c_1(s) < α`, inside the box:
`c_1(s) = α` and `c_2(s) ≤ β` (arm `1` reaches `α` first). -/
lemma exists_reach_eq (hc : c ∈ allocations (Fin 2)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hreach : α ≤ c 1 0) (hnot : ¬∃ s, β ≤ c s 1 ∧ c s 0 < α) : ∃ s, c s 0 = α ∧ c s 1 ≤ β := by
  obtain ⟨s, -, hs⟩ := exists_eq_of_le_alloc hc 0 hα hreach
  rcases le_or_gt (c s 1) β with h1 | h1
  · exact ⟨s, hs, h1⟩
  obtain ⟨s', hs's, hs'⟩ := exists_eq_of_le_alloc hc 1 hβ h1.le
  refine ⟨s', le_antisymm (hs ▸ hc.1 0 hs's) (not_lt.1 fun hlt ↦ hnot ⟨s', hs'.ge, hlt⟩),
    hs'.le⟩

/-- **The first passage is read in the box**: if `c'` agrees with `c` at the times at which `c`
lies in the box `[0, α] × [0, β]`, then `∃ s, β ≤ c_2(s) ∧ c_1(s) < α` passes from `c` to `c'`. -/
lemma hit_of_agree (hc : c ∈ allocations (Fin 2)) {α β : ℝ} (hβ : 0 ≤ β)
    (hag : ∀ s, c s 0 ≤ α → c s 1 ≤ β → c' s = c s) (h : ∃ s, β ≤ c s 1 ∧ c s 0 < α) :
    ∃ s, β ≤ c' s 1 ∧ c' s 0 < α := by
  obtain ⟨s, hs1, hs0⟩ := exists_hit_eq hc hβ h
  have he := hag s hs0.le hs1.le
  rw [← he] at hs1 hs0
  exact ⟨s, hs1.ge, hs0⟩

/-- The same for `α ≤ c_1(1)` without `∃ s, β ≤ c_2(s) ∧ c_1(s) < α`, when `c` and `c'` agree in
the box in both directions. -/
lemma reach_of_agree (hc : c ∈ allocations (Fin 2)) (hc' : c' ∈ allocations (Fin 2)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hag : ∀ s, c s 0 ≤ α → c s 1 ≤ β → c' s = c s)
    (hag' : ∀ s, c' s 0 ≤ α → c' s 1 ≤ β → c s = c' s)
    (h : α ≤ c 1 0 ∧ ¬∃ s, β ≤ c s 1 ∧ c s 0 < α) :
    α ≤ c' 1 0 ∧ ¬∃ s, β ≤ c' s 1 ∧ c' s 0 < α := by
  obtain ⟨s, hs0, hs1⟩ := exists_reach_eq hc hα hβ h.1 h.2
  have he := hag s hs0.le hs1
  refine ⟨?_, fun h' ↦ h.2 (hit_of_agree hc' hβ hag' h')⟩
  calc α = c' s 0 := by rw [he, hs0]
    _ ≤ c' 1 0 := hc'.1 0 s.property.2

end Curve

section Data

/-! ### Events of the run in `𝒦_o`

On the data space `ℝ × (Fin 2 → C(ℝ≥0, ℝ))` of the two-armed game, an event that does not change
when the paths are stopped at `o_k` is in `𝒦_o` (`measurableSet_obsSigma_of_stop`). The first
passages of the allocation of a discrete policy inside the box `B_o` are such events. -/

open Incognita.StochasticBandits.TwoArm

/-- **An event that only sees the paths on `[0, o_k]` is in `𝒦_o`**: a measurable event that does
not change when the paths are stopped at the times `o_k`. -/
lemma measurableSet_obsSigma_of_stop {o : Fin 2 → ℝ≥0} {E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))}
    (hE : MeasurableSet E)
    (hinv : ∀ x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)),
      x ∈ E ↔ (x.1, fun k ↦ (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ))) ∈ E) :
    MeasurableSet[obsSigma o] E := by
  set g : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ × (Fin 2 → C(ℝ≥0, ℝ)) := fun x ↦
    (x.1, fun k ↦ (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ))) with hg
  have hgm : Measurable[obsSigma o] g := by
    refine Measurable.prodMk (Measurable.of_comap_le le_sup_left) ?_
    exact measurable_pi_continuousMap_of_eval fun k s ↦
      measurable_obsSigma_eval (min_le_right s (o k))
  have : E = g ⁻¹' E := by
    ext x
    exact hinv x
  rw [this]
  exact hgm hE

variable (π : DiscretePolicy (Fin 2))

/-- The allocation of a discrete policy is a measurable function of the data. -/
lemma measurable_alloc_data :
    Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ π.alloc x.1 x.2 :=
  measurable_snd.comp π.measurable_run

lemma measurable_alloc_data_apply (s : I) (k : Fin 2) :
    Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ π.alloc x.1 x.2 s k :=
  (measurable_pi_apply k).comp ((continuous_eval_const s).measurable.comp (measurable_alloc_data π))

/-- **The first passage is measurable**: `{∃ s, β ≤ τ_2(s) ∧ τ_1(s) < α}`, a union over the
rational times (`τ_1` is continuous and `τ_2` nondecreasing). -/
lemma measurableSet_hit (α β : ℝ) :
    MeasurableSet {x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) |
      ∃ s, β ≤ π.alloc x.1 x.2 s 1 ∧ π.alloc x.1 x.2 s 0 < α} := by
  set p : ℚ → I := fun q ↦ Set.projIcc 0 1 zero_le_one q with hp
  have heq : {x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) |
      ∃ s, β ≤ π.alloc x.1 x.2 s 1 ∧ π.alloc x.1 x.2 s 0 < α} =
      ⋃ q : ℚ, {x | β ≤ π.alloc x.1 x.2 (p q) 1 ∧ π.alloc x.1 x.2 (p q) 0 < α} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs1, hs0⟩
      set c := π.alloc x.1 x.2
      have hc := alloc_mem_allocations π x.1 x.2
      rcases eq_or_lt_of_le s.property.2 with h1 | h1
      · refine ⟨1, ?_⟩
        have : p 1 = s := by ext; simp [hp, h1]
        rw [this]
        exact ⟨hs1, hs0⟩
      -- continuity of `τ_1` at `s`
      have hg : Continuous fun r : ℝ ↦ c (Set.projIcc 0 1 zero_le_one r) 0 := by fun_prop
      have hev : ∀ᶠ r in nhds (s : ℝ), c (Set.projIcc 0 1 zero_le_one r) 0 < α := by
        refine hg.continuousAt.eventually_lt continuousAt_const ?_
        simpa using hs0
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right (s : ℝ) hδ) h1)
      have hq0 : (0 : ℝ) ≤ q := s.property.1.trans hq1.le
      have hqle : s ≤ p q := by
        change (s : ℝ) ≤ Set.projIcc 0 1 zero_le_one (q : ℝ)
        rw [Set.projIcc_of_mem _ ⟨hq0, hq2.le.trans (min_le_right _ _)⟩]
        exact hq1.le
      refine ⟨q, hs1.trans (hc.1 1 hqle), hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left ((s : ℝ) + δ) 1, hq2]
    · rintro ⟨q, hq⟩
      exact ⟨p q, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ (measurableSet_le measurable_const
    (measurable_alloc_data_apply π _ 1)).inter
    (measurableSet_lt (measurable_alloc_data_apply π _ 0) measurable_const)

/-- Paths that agree on `[0, o_k]` give allocations that agree at the times at which one of them is
in a box `[0, α] × [0, β] ⊆ B_o`. -/
lemma alloc_agree (u : ℝ) {y y' : Fin 2 → C(ℝ≥0, ℝ)} {o : Fin 2 → ℝ≥0}
    (hy : ∀ k (r : ℝ≥0), r ≤ o k → y' k r = y k r) {α β : ℝ} (hα : α ≤ o 0) (hβ : β ≤ o 1)
    (s : I) (h0 : π.alloc u y s 0 ≤ α) (h1 : π.alloc u y s 1 ≤ β) :
    π.alloc u y' s = π.alloc u y s :=
  alloc_congr_of_le π u hy s (Fin.forall_fin_two.2 ⟨h0.trans hα, h1.trans hβ⟩)

/-- **The first passage of arm `2` inside `B_o` is in `𝒦_o`**. -/
lemma measurableSet_obsSigma_hit {o : Fin 2 → ℝ≥0} {α β : ℝ} (hβ0 : 0 ≤ β) (hα : α ≤ o 0)
    (hβ : β ≤ o 1) :
    MeasurableSet[obsSigma o] {x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) |
      ∃ s, β ≤ π.alloc x.1 x.2 s 1 ∧ π.alloc x.1 x.2 s 0 < α} := by
  refine measurableSet_obsSigma_of_stop (measurableSet_hit π α β) fun x ↦ ?_
  have hy : ∀ k (r : ℝ≥0), r ≤ o k →
      (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ)) r = x.2 k r := fun k r hr ↦ by
    simp [min_eq_left hr]
  have hy' : ∀ k (r : ℝ≥0), r ≤ o k →
      x.2 k r = (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ)) r := fun k r hr ↦
    (hy k r hr).symm
  exact ⟨hit_of_agree (alloc_mem_allocations π _ _) hβ0 (alloc_agree π x.1 hy hα hβ),
    hit_of_agree (alloc_mem_allocations π _ _) hβ0 (alloc_agree π x.1 hy' hα hβ)⟩

/-- **The first passage of arm `1` inside `B_o` is in `𝒦_o`**: `α ≤ τ_1(1)` without
`∃ s, β ≤ τ_2(s) ∧ τ_1(s) < α`. -/
lemma measurableSet_obsSigma_reach {o : Fin 2 → ℝ≥0} {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : α ≤ o 0) (hβ : β ≤ o 1) :
    MeasurableSet[obsSigma o] {x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) | α ≤ π.alloc x.1 x.2 1 0 ∧
      ¬∃ s, β ≤ π.alloc x.1 x.2 s 1 ∧ π.alloc x.1 x.2 s 0 < α} := by
  refine measurableSet_obsSigma_of_stop
    ((measurableSet_le measurable_const (measurable_alloc_data_apply π 1 0)).inter
      (measurableSet_hit π α β).compl) fun x ↦ ?_
  have hy : ∀ k (r : ℝ≥0), r ≤ o k →
      (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ)) r = x.2 k r := fun k r hr ↦ by
    simp [min_eq_left hr]
  have hy' : ∀ k (r : ℝ≥0), r ≤ o k →
      x.2 k r = (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ)) r := fun k r hr ↦
    (hy k r hr).symm
  have hc := alloc_mem_allocations π x.1 x.2
  have hc' := alloc_mem_allocations π x.1
    (fun k ↦ (⟨fun s ↦ x.2 k (min s (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ)))
  exact ⟨reach_of_agree hc hc' hα0 hβ0 (alloc_agree π x.1 hy hα hβ) (alloc_agree π x.1 hy' hα hβ),
    reach_of_agree hc' hc hα0 hβ0 (alloc_agree π x.1 hy' hα hβ) (alloc_agree π x.1 hy hα hβ)⟩

end Data

end Incognita.P001
