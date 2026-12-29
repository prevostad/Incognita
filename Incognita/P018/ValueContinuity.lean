/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Value

/-! # P018, `lem:value`(d), `lem:usc` and `lem:regular`: continuity of the values

The upper semicontinuity of the programme in the sizes `c` (`lem:value`(d)) and in the parameter `θ`
(`lem:usc`) have the same proof: if `x` satisfies the constraints at `(θ, c)`, then `x + ε`
satisfies them strictly, with a margin given by `lem:value`(a), hence also near `(θ, c)`, uniformly
over a compact set of alternatives. The information is jointly lower semicontinuous, products
`∞ · 0` included, and this replaces the subsequences of the paper.

## Main statements

* `eventually_programme_lt`: the common step, in the pair `(θ, c)`.
* `value_continuous` [INC-P018, lem:value(d)], `value_semicontinuous` [INC-P018, lem:usc],
  `regular_of_dense` [INC-P018, lem:regular]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- The product of `[0, ∞]` is lower semicontinuous, also at `(0, ∞)` and `(∞, 0)`, where it is `0`
and not continuous. -/
lemma lowerSemicontinuous_ennreal_mul :
    LowerSemicontinuous fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * p.2 := by
  intro p y hy
  have h : p.1 * p.2 ≠ 0 := (pos_of_gt hy).ne'
  exact (ENNReal.tendsto_mul (Or.inl (left_ne_zero_of_mul h))
    (Or.inl (right_ne_zero_of_mul h))).eventually (lt_mem_nhds hy)

section Step

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  [Fintype ι] {M : StructuredModel Θ α ι} {θ : Θ}

/-- Near a parameter `θ ∈ Θ_1` the information is lower semicontinuous in the parameter, the sizes
and the alternative together. -/
lemma lowerSemicontinuousAt_information [TopologicalSpace Θ] (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) (x : α → ℝ≥0) (c : ι → ℝ≥0∞) (ϑ : Θ) :
    LowerSemicontinuousAt
      (fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦ M.information q.1.1 x q.1.2 q.2) ((θ, c), ϑ) := by
  classical
  have hpair : Continuous fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦ (q.1.1, q.2) := by fun_prop
  have h : LowerSemicontinuousAt (fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * M.targetKL k q.1.1 q.2 +
        ∑ j, q.1.2 j * M.sourceKL j q.1.1 q.2) ((θ, c), ϑ) := by
    refine LowerSemicontinuousAt.add (lowerSemicontinuousAt_sum fun k _ ↦ ?_)
      (lowerSemicontinuousAt_sum fun j _ ↦ ?_)
    · exact ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        ((hM.continuous_targetKL k).comp hpair)).continuousAt.lowerSemicontinuousAt
    · have hg : Continuous fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦ (q.1.2 j, M.sourceKL j q.1.1 q.2) :=
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
          ((hM.continuous_sourceKL j).comp hpair)
      exact (lowerSemicontinuous_ennreal_mul _).comp hg.continuousAt
  have hbest : ∀ᶠ q : (Θ × (ι → ℝ≥0∞)) × Θ in 𝓝 ((θ, c), ϑ),
      bestArm (M.target q.1.1) = bestArm (M.target θ) := by
    have h1 : ContinuousAt (fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦ q.1.1) ((θ, c), ϑ) := by fun_prop
    exact h1.eventually (eventually_bestArm_eq hM hθ)
  intro y hy
  filter_upwards [h y hy, hbest] with q hq hb
  simpa only [StructuredModel.information, hb] using hq

/-- **The common step of `lem:value`(d) and `lem:usc`.** Let `D` be a compact set of parameters in
the closure of `𝓑_{k⋆}`. If the programme over the alternatives of `D` that keep the law of `k⋆` is
smaller than `a` at `(θ, c)`, it is smaller than `a` near `(θ, c)`. -/
lemma eventually_programme_lt [MetricSpace Θ] [CompactSpace Θ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hDc : IsClosed D)
    (hD : D ⊆ closure (M.suboptimalAt (bestArm (M.target θ)))) {c : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : M.programme θ {ϑ ∈ D | M.targetKL (bestArm (M.target θ)) θ ϑ = 0} c < a) :
    ∀ᶠ p : Θ × (ι → ℝ≥0∞) in 𝓝 (θ, c),
      M.programme p.1 {ϑ ∈ D | M.targetKL (bestArm (M.target θ)) p.1 ϑ = 0} p.2 < a := by
  classical
  obtain ⟨x, hx'⟩ := iInf_lt_iff.1 ha
  obtain ⟨hx, hxa⟩ := iInf_lt_iff.1 hx'
  -- the cost of `x + ε` at the parameter `θ'` is continuous in `(ε, θ')`
  have hcost : Continuous fun q : ℝ≥0 × Θ ↦
      ENNReal.ofReal (allocationCost (fun k ↦ x k + q.1) (M.target q.2)) := by
    refine ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun k _ ↦ ?_)
    exact (NNReal.continuous_coe.comp (continuous_const.add continuous_fst)).mul
      ((continuous_gap hM k).comp continuous_snd)
  have hnear : ∀ᶠ q : ℝ≥0 × Θ in 𝓝 (0, θ),
      ENNReal.ofReal (allocationCost (fun k ↦ x k + q.1) (M.target q.2)) < a :=
    hcost.continuousAt.eventually_lt continuousAt_const (by simpa using hxa)
  obtain ⟨ε, hεa, hε⟩ : ∃ ε : ℝ≥0, (∀ᶠ θ' in 𝓝 θ,
      ENNReal.ofReal (allocationCost (fun k ↦ x k + ε) (M.target θ')) < a) ∧ 0 < ε := by
    have h := (nhds_prod_eq (x := (0 : ℝ≥0)) (y := θ) ▸ hnear).curry
    exact ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), 0 < ε)).exists
  -- `x + ε` satisfies the constraints strictly near `(θ, c)`
  have hfeas : ∀ᶠ p : Θ × (ι → ℝ≥0∞) in 𝓝 (θ, c), ∀ ϑ ∈ D,
      M.targetKL (bestArm (M.target θ)) p.1 ϑ = 0 →
        1 < M.information p.1 (fun k ↦ x k + ε) p.2 ϑ := by
    refine hDc.isCompact.eventually_forall_of_forall_eventually fun ϑ hϑ ↦ ?_
    by_cases h0 : M.targetKL (bestArm (M.target θ)) θ ϑ = 0
    · have hlt : 1 < M.information θ (fun k ↦ x k + ε) c ϑ := by
        have hsum : M.information θ (fun k ↦ x k + ε) c ϑ = M.information θ x c ϑ +
            ε * ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), M.targetKL k θ ϑ := by
          simp only [StructuredModel.information, ENNReal.coe_add, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum]
          ring
        have hpos : 0 < ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), M.targetKL k θ ϑ :=
          (ENNReal.ofReal_pos.2 (by have := minGap_pos hK hθ; positivity)).trans_le
            (information_ge hK hM hθ ⟨hD hϑ, h0⟩)
        rw [hsum]
        have hne : (ε : ℝ≥0∞) * ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            M.targetKL k θ ϑ ≠ 0 := mul_ne_zero (ENNReal.coe_pos.2 hε).ne' hpos.ne'
        exact (ENNReal.lt_add_right ENNReal.one_ne_top hne).trans_le
          (by gcongr; exact hx ϑ ⟨hϑ, h0⟩)
      exact (lowerSemicontinuousAt_information hM hθ _ c ϑ 1 hlt).mono fun _ h _ ↦ h
    · have hpair : Continuous fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦ (q.1.1, q.2) := by fun_prop
      have hcont : ContinuousAt (fun q : (Θ × (ι → ℝ≥0∞)) × Θ ↦
          M.targetKL (bestArm (M.target θ)) q.1.1 q.2) ((θ, c), ϑ) :=
        ((hM.continuous_targetKL _).comp hpair).continuousAt
      exact (hcont.eventually_ne h0).mono fun _ h h' ↦ absurd h' h
  filter_upwards [hfeas, continuous_fst.continuousAt.eventually hεa] with p hp hpa
  exact (iInf₂_le (fun k ↦ x k + ε) fun ϑ hϑ ↦ (hp ϑ hϑ.1 hϑ.2).le).trans_lt hpa

end Step

/-- [INC-P018, Lemma `lem:value`(d)] Let `θ ∈ Θ_1` and let `𝒟 ⊂ 𝓐̄_θ` be closed. The function
`W_θ(𝒟; ·)` is continuous on `[0, ∞]^𝒥`. -/
theorem value_continuous {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hD : D ⊆ M.closedAlternatives θ) (hDc : IsClosed D) :
    Continuous (M.programme θ D) := by
  refine continuous_iff_lower_upperSemicontinuous.2
    ⟨(value_convex hK hM hθ hD).2, fun c a ha ↦ ?_⟩
  have hDeq : {ϑ ∈ D | M.targetKL (bestArm (M.target θ)) θ ϑ = 0} = D :=
    Set.sep_eq_self_iff_mem_true.2 fun ϑ hϑ ↦ (hD hϑ).2
  have h := eventually_programme_lt hK hM hθ hDc (fun ϑ hϑ ↦ (hD hϑ).1) (c := c) (a := a)
    (by rwa [hDeq])
  have h' := (Continuous.prodMk_right (Y := ι → ℝ≥0∞) θ).continuousAt.eventually h
  simpa only [hDeq] using h'

/-- [INC-P018, Lemma `lem:usc`] Let `c ∈ [0, ∞)^𝒥` and `g ∈ [0, 1]`. The function `θ ↦ Φ^g_θ(c)` is
upper semicontinuous on `Θ_1`. In particular `θ ↦ V̄_θ(c)` is, and `V_θ(c) ≤ V^♯_θ(c) ≤ V̄_θ(c)` for
every `θ ∈ Θ_1`. The upper bound of `g` and the finiteness of `c` are not used. -/
theorem value_semicontinuous {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) (c : ι → ℝ≥0) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    UpperSemicontinuousOn (fun θ ↦ M.toleranceValue θ g fun j ↦ (c j : ℝ≥0∞)) M.uniqueOptimal ∧
      UpperSemicontinuousOn (fun θ ↦ M.closedValue θ fun j ↦ (c j : ℝ≥0∞)) M.uniqueOptimal ∧
      ∀ θ ∈ M.uniqueOptimal,
        (M.value θ fun j ↦ (c j : ℝ≥0∞)) ≤ M.valueEnvelope θ (fun j ↦ (c j : ℝ≥0∞)) ∧
        M.valueEnvelope θ (fun j ↦ (c j : ℝ≥0∞)) ≤ M.closedValue θ fun j ↦ (c j : ℝ≥0∞) := by
  have husc : ∀ g : ℝ, 0 ≤ g →
      UpperSemicontinuousOn (fun θ ↦ M.toleranceValue θ g fun j ↦ (c j : ℝ≥0∞))
        M.uniqueOptimal := by
    intro g hg θ hθ a ha
    have hclosed : IsClosed (M.toleranceSet θ g) := by
      unfold StructuredModel.toleranceSet
      split_ifs
      · exact isClosed_closure
      · exact isClosed_le continuous_const (continuous_gap hM _)
    have hsub : M.toleranceSet θ g ⊆ closure (M.suboptimalAt (bestArm (M.target θ))) := by
      unfold StructuredModel.toleranceSet
      split_ifs with h
      · exact subset_rfl
      · exact fun ϑ hϑ ↦ subset_closure ((lt_of_le_of_ne hg (Ne.symm h)).trans_le hϑ)
    have h := (Continuous.prodMk_left (X := Θ) fun j ↦ (c j : ℝ≥0∞)).continuousAt.eventually
      (eventually_programme_lt hK hM hθ hclosed hsub ha)
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [h, eventually_bestArm_eq hM hθ] with θ' hθ' hb
    simpa only [StructuredModel.toleranceValue, StructuredModel.toleranceSet, hb] using hθ'
  have hclosed : UpperSemicontinuousOn (fun θ ↦ M.closedValue θ fun j ↦ (c j : ℝ≥0∞))
      M.uniqueOptimal := by
    simpa only [StructuredModel.toleranceValue_zero] using husc 0 le_rfl
  refine ⟨husc g hg.1, hclosed, fun θ hθ ↦
    ⟨StructuredModel.value_le_valueEnvelope hθ _, le_of_forall_gt fun a ha ↦ ?_⟩⟩
  rw [StructuredModel.valueEnvelope_eq_limsup]
  obtain ⟨a', ha', haa'⟩ := exists_between ha
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) haa'
  exact (hclosed θ hθ a' ha').mono fun θ' h ↦
    (StructuredModel.value_le_closedValue θ' _).trans (le_of_lt h)

/-- [INC-P018, Lemma `lem:regular`] Let `θ ∈ Θ_1`. If, for every `S ⊂ 𝒥`, the alternatives of `𝓐_θ`
that keep the laws of the sources of `S` are dense in those of the closed set `𝓐̄_θ` that keep them,
then `θ` is regular. In particular `θ` is regular if `𝓐_θ = 𝓐̄_θ`, or if `Θ` is finite. -/
@[nolint unusedArguments]
theorem regular_of_dense {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) :
    ((∀ S : Set ι, {ϑ ∈ M.closedAlternatives θ | ∀ j ∈ S, M.sourceKL j θ ϑ = 0} ⊆
        closure {ϑ ∈ M.alternatives θ | ∀ j ∈ S, M.sourceKL j θ ϑ = 0}) → M.IsRegular θ) ∧
      (M.alternatives θ = M.closedAlternatives θ → M.IsRegular θ) ∧
      (Finite Θ → M.IsRegular θ) := by
  classical
  have heq : M.alternatives θ = M.closedAlternatives θ → M.IsRegular θ := fun h ↦
    ⟨hθ, fun c ↦ by rw [StructuredModel.value, StructuredModel.closedValue, h]⟩
  refine ⟨fun hdense ↦ ⟨hθ, fun c ↦ le_antisymm (StructuredModel.value_le_closedValue θ c) ?_⟩,
    heq, fun _ ↦ heq ?_⟩
  · refine le_iInf₂ fun x hx ↦ iInf₂_le x fun ϑ hϑ ↦ ?_
    by_cases hS : ∀ j ∈ {j | c j = ∞}, M.sourceKL j θ ϑ = 0
    · -- the constraint with the finite sizes only is closed, and holds on `𝓐_θ`
      set c' : ι → ℝ≥0∞ := fun j ↦ if c j = ∞ then 0 else c j with hc'
      have hcont : Continuous fun ϑ ↦ M.information θ x c' ϑ := by
        have hpair : Continuous fun ϑ : Θ ↦ (θ, ϑ) := Continuous.prodMk_right θ
        refine (continuous_finsetSum _ fun k _ ↦ ?_).add (continuous_finsetSum _ fun j _ ↦ ?_)
        · exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
            ((hM.continuous_targetKL k).comp hpair)
        · refine (ENNReal.continuous_const_mul ?_).comp ((hM.continuous_sourceKL j).comp hpair)
          by_cases h : c j = ∞ <;> simp [hc', h]
      have hinfo : ∀ ϑ, (∀ j ∈ {j | c j = ∞}, M.sourceKL j θ ϑ = 0) →
          M.information θ x c' ϑ = M.information θ x c ϑ := by
        intro ϑ h
        unfold StructuredModel.information
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : c j = ∞
        · rw [h j hj, mul_zero, mul_zero]
        · simp [hc', hj]
      have hsub : {ϑ ∈ M.alternatives θ | ∀ j ∈ {j | c j = ∞}, M.sourceKL j θ ϑ = 0} ⊆
          {ϑ | 1 ≤ M.information θ x c' ϑ} :=
        fun ϑ' h' ↦ (hx ϑ' h'.1).trans_eq (hinfo ϑ' h'.2).symm
      have hmem := closure_minimal hsub (isClosed_le continuous_const hcont)
        (hdense {j | c j = ∞} ⟨hϑ, hS⟩)
      exact le_of_le_of_eq hmem (hinfo ϑ hS)
    · push Not at hS
      obtain ⟨j, hj, hne⟩ := hS
      have htop : c j * M.sourceKL j θ ϑ = ∞ := by
        rw [show c j = ∞ from hj, ENNReal.top_mul hne]
      refine le_top.trans (le_trans (le_of_eq htop.symm) ?_)
      exact (Finset.single_le_sum (f := fun j ↦ c j * M.sourceKL j θ ϑ) (fun _ _ ↦ zero_le)
        (Finset.mem_univ j)).trans le_add_self
  · rw [StructuredModel.alternatives, StructuredModel.closedAlternatives,
      (Set.toFinite _).isClosed.closure_eq]

end Incognita.P018
