/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Value

/-! # P018, `lem:plan`: a plan that excludes all the alternatives

An optimal allocation for the alternatives that keep the law of the best arm, increased by a small
amount, excludes all the parameters of a closed set of limits of alternatives, once the best arm and
the sources are counted up to a large factor `w`. The factor does not depend on the sizes: the
sizes, the optimal allocations and the alternatives are in a compact space.

## Main statements

* `information_add_const`: the margin of `x + ε`.
* `robust_plan` [INC-P018, lem:plan]. -/

@[expose] public section

open MeasureTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Plan

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  [Fintype ι] {M : StructuredModel Θ α ι} {θ : Θ}

open Classical in
/-- The information of `x + ε`. -/
lemma information_add_const (x : α → ℝ≥0) (ε : ℝ≥0) (c : ι → ℝ≥0∞) (ϑ : Θ) :
    M.information θ (fun k ↦ x k + ε) c ϑ = M.information θ x c ϑ +
      ε * ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), M.targetKL k θ ϑ := by
  simp only [StructuredModel.information, ENNReal.coe_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring

/-- The left-hand side of the constraint of `lem:plan`, continuous for a finite factor `w`. -/
lemma continuous_mul_targetKL_add_information [TopologicalSpace Θ]
    (hM : M.HasContinuousDivergences) (θ : Θ) (ε w : ℝ≥0) :
    Continuous fun p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ ↦
      w * M.targetKL (bestArm (M.target θ)) θ p.2 +
        M.information θ (fun k ↦ p.1.1 k + ε) (fun j ↦ min (p.1.2 j) w) p.2 := by
  classical
  have hpair : Continuous fun p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ ↦ (θ, p.2) := by fun_prop
  have hκ (k : α) := (hM.continuous_targetKL k).comp hpair
  have hκ' (j : ι) := (hM.continuous_sourceKL j).comp hpair
  refine ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (hκ _)).add
    ((continuous_finsetSum _ fun k _ ↦ ?_).add (continuous_finsetSum _ fun j _ ↦ ?_))
  · have h1 : Continuous fun p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ ↦ ((p.1.1 k + ε : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (by fun_prop)
    exact continuous_iff_continuousAt.2 fun p ↦ ENNReal.Tendsto.mul h1.continuousAt
      (.inr (hM.targetKL_ne_top k _ _)) (hκ k).continuousAt (.inr ENNReal.coe_ne_top)
  · have h1 : Continuous fun p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ ↦ min (p.1.2 j) (w : ℝ≥0∞) :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).min continuous_const
    exact continuous_iff_continuousAt.2 fun p ↦ ENNReal.Tendsto.mul h1.continuousAt
      (.inr (hM.sourceKL_ne_top j _ _)) (hκ' j).continuousAt
      (.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)))

/-- The information with the sizes `c_j ∧ n` tends to the information, since the divergences are
finite. -/
lemma tendsto_information_min [TopologicalSpace Θ] (hM : M.HasContinuousDivergences)
    (x : α → ℝ≥0) (c : ι → ℝ≥0∞) (ϑ : Θ) :
    Tendsto (fun n : ℕ ↦ M.information θ x (fun j ↦ min (c j) ((n : ℝ≥0) : ℝ≥0∞)) ϑ) atTop
      (𝓝 (M.information θ x c ϑ)) := by
  refine (((continuous_information hM θ ϑ).comp (Continuous.prodMk_right x)).tendsto c).comp
    (tendsto_pi_nhds.2 fun j ↦ ?_)
  simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top

end Plan

/-- [INC-P018, Lemma `lem:plan`] Let `θ ∈ Θ_1`, let `𝒟 ⊂ cl 𝓑_{k⋆}` be closed and
`𝒟_0 = {ϑ ∈ 𝒟 : κ_{k⋆}(θ, ϑ) = 0}`. For every `ε > 0` there are `w_ε, X_ε, ζ_ε > 0` such that, for
every `w ≥ w_ε` and every `c ∈ [0, ∞]^𝒥`, there is `x ∈ [0, X_ε]^{[K] ∖ {k⋆}}` with
`∑_{k ≠ k⋆} Δ_k x_k ≤ W_θ(𝒟_0; c) + ε` and, for every `ϑ ∈ 𝒟`,
`w κ_{k⋆}(θ, ϑ) + ∑_{k ≠ k⋆} x_k κ_k(θ, ϑ) + ∑_j (c_j ∧ w) κ'_j(θ, ϑ) ≥ 1 + ζ_ε`. -/
theorem robust_plan {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ}
    (hD : D ⊆ closure (M.suboptimalAt (bestArm (M.target θ)))) (hDc : IsClosed D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ X ζ : ℝ, 0 < w₀ ∧ 0 < X ∧ 0 < ζ ∧ ∀ w ≥ w₀, ∀ c : ι → ℝ≥0∞, ∃ x : α → ℝ≥0,
      (∀ k ≠ bestArm (M.target θ), (x k : ℝ) ≤ X) ∧
      ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ)) ≤
        M.programme θ {ϑ ∈ D | M.targetKL (bestArm (M.target θ)) θ ϑ = 0} c +
          ENNReal.ofReal ε ∧
      ∀ ϑ ∈ D, 1 + ENNReal.ofReal ζ ≤
        ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ +
          M.information θ x (fun j ↦ min (c j) (ENNReal.ofReal w)) ϑ := by
  classical
  set s := bestArm (M.target θ) with hs
  set D₀ : Set Θ := {ϑ ∈ D | M.targetKL s θ ϑ = 0}
  have hD₀ : D₀ ⊆ M.closedAlternatives θ := fun ϑ hϑ ↦ ⟨hD hϑ.1, hϑ.2⟩
  have h0 := minGap_pos hK hθ
  -- the amount `ε'` added to an optimal allocation
  have hgap : 0 ≤ ∑ k, gap (M.target θ) k := Finset.sum_nonneg fun k _ ↦ gap_nonneg
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ≥0, 0 < ε' ∧ (ε' : ℝ) * ∑ k, gap (M.target θ) k ≤ ε := by
    refine ⟨(ε / (∑ k, gap (M.target θ) k + 1)).toNNReal, Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set ζ : ℝ := ε' * minGap (M.target θ) ^ 2 with hζ
  have hζ0 : 0 < ζ := mul_pos (by exact_mod_cast hε'0) (by positivity)
  set b : α → ℝ≥0 := fun _ ↦ (M.valueBound θ / minGap (M.target θ)).toNNReal with hb
  -- the compact set of the sizes, of the allocations that satisfy the constraints and of `𝒟`
  let C : Set (((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ) :=
    {p | (p.1.1 ∈ Set.Icc 0 b ∧ ∀ ϑ ∈ D₀, 1 ≤ M.information θ p.1.1 p.1.2 ϑ) ∧ p.2 ∈ D}
  have hCclosed : IsClosed {p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ |
      (∀ ϑ ∈ D₀, 1 ≤ M.information θ p.1.1 p.1.2 ϑ) ∧ p.2 ∈ D} := by
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ (hDc.preimage (continuous_snd (X := (α → ℝ≥0) × (ι → ℝ≥0∞))))
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun ϑ _ ↦ isClosed_le continuous_const
      ((continuous_information hM θ ϑ).comp continuous_fst)
  have hC : IsCompact C := by
    convert ((isCompact_Icc (a := (0 : α → ℝ≥0)) (b := b)).prod
      (isCompact_univ (X := ι → ℝ≥0∞))).prod (isCompact_univ (X := Θ)) |>.inter_right hCclosed
      using 1
    ext p
    simp only [C, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    tauto
  -- the constraint holds with a margin for a large factor, at each point, hence uniformly
  let F (n : ℕ) (p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ) : ℝ≥0∞ :=
    ((n : ℝ≥0) : ℝ≥0∞) * M.targetKL s θ p.2 +
      M.information θ (fun k ↦ p.1.1 k + ε') (fun j ↦ min (p.1.2 j) ((n : ℝ≥0) : ℝ≥0∞)) p.2
  have hcover : ∀ p ∈ C, ∃ n, 1 + ENNReal.ofReal ζ < F n p := by
    rintro ⟨⟨x, c⟩, ϑ⟩ ⟨⟨-, hx⟩, hϑ⟩
    by_cases hκ : M.targetKL s θ ϑ = 0
    · have h1 : 1 + ENNReal.ofReal ζ < M.information θ (fun k ↦ x k + ε') c ϑ := by
        rw [information_add_const]
        refine ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top (hx ϑ ⟨hϑ, hκ⟩) ?_
        refine lt_of_lt_of_le ?_ (mul_le_mul_right (information_ge hK hM hθ (hD₀ ⟨hϑ, hκ⟩)) _)
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by rw [hζ]; nlinarith)
      exact (((tendsto_information_min hM _ c ϑ).eventually_const_lt h1).mono
        fun n hn ↦ hn.trans_le le_add_self).exists
    · have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : ℝ≥0∞) * M.targetKL s θ ϑ) atTop (𝓝 ∞) := by
        have := ENNReal.Tendsto.mul_const (b := M.targetKL s θ ϑ) ENNReal.tendsto_nat_nhds_top
          (.inl ENNReal.top_ne_zero)
        simpa [ENNReal.top_mul hκ] using this
      exact ((h1.eventually_const_lt (by simp [ENNReal.add_lt_top])).mono
        fun n hn ↦ hn.trans_le le_self_add).exists
  have hFmono {n : ℕ} {w : ℝ} (hw : (n : ℝ) ≤ w) (p : ((α → ℝ≥0) × (ι → ℝ≥0∞)) × Θ) :
      F n p ≤ ENNReal.ofReal w * M.targetKL s θ p.2 +
        M.information θ (fun k ↦ p.1.1 k + ε') (fun j ↦ min (p.1.2 j) (ENNReal.ofReal w)) p.2 := by
    have h1 : ((n : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal w := by
      simpa using ENNReal.ofReal_le_ofReal hw
    unfold F StructuredModel.information
    gcongr with j
    exact min_le_min_left _ h1
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n ↦ {p | 1 + ENNReal.ofReal ζ < F n p})
    (fun n ↦ isOpen_lt continuous_const (continuous_mul_targetKL_add_information hM θ ε' n))
    (fun p hp ↦ Set.mem_iUnion.2 (hcover p hp)) (Monotone.directed_le fun n n' h p hp ↦
      lt_of_lt_of_le hp (by simpa using hFmono (w := (n' : ℝ)) (by exact_mod_cast h) p))
  have hbox : 0 ≤ M.valueBound θ / minGap (M.target θ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg gap_nonneg (by positivity)) h0.le
  refine ⟨n + 1, M.valueBound θ / minGap (M.target θ) + ε', ζ, by positivity,
    add_pos_of_nonneg_of_pos hbox (by exact_mod_cast hε'0), hζ0, fun w hw c ↦ ?_⟩
  obtain ⟨-, x, hxb, hxf, hxc⟩ := exists_mem_box_programme_eq hK hM hθ hD₀ c
  refine ⟨fun k ↦ x k + ε', fun k _ ↦ ?_, ?_, fun ϑ hϑ ↦ ?_⟩
  · rw [NNReal.coe_add]
    gcongr
    exact (NNReal.coe_le_coe.2 (hxb.2 k)).trans_eq (Real.coe_toNNReal _ hbox)
  · have hcost : 0 ≤ allocationCost x (M.target θ) := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (x k).coe_nonneg gap_nonneg
    rw [← hxc, ← ENNReal.ofReal_add hcost hε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : allocationCost (fun k ↦ x k + ε') (M.target θ) =
        allocationCost x (M.target θ) + ε' * ∑ k, gap (M.target θ) k := by
      simp only [allocationCost, NNReal.coe_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  · exact (hn (show ((x, c), ϑ) ∈ C from ⟨⟨hxb, hxf⟩, hϑ⟩)).le.trans
      (hFmono (by linarith) ((x, c), ϑ))

end Incognita.P018
