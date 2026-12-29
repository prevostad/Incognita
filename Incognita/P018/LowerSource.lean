/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Exchange
public import Incognita.P018.ValueContinuity

/-! # P018, `lem:truncated` and `lem:lower`: the lower bounds for source data

The proofs follow the paper. If the regret is too small, the pulls violate a constraint of the
programme with a fixed margin (`exists_alternative_lt`); up to half this margin, the violated
constraint is one of finitely many (`exists_finite_net`), and `lem:exchange`(b) applies to each. For
a regular parameter the value is continuous on the compact space `[0, ∞]^𝒥`, so that truncating the
sizes at a large level hardly changes it (`exists_level_value_le`).

## Main statements

* `lower_truncated` [INC-P018, lem:truncated], `lower_source` [INC-P018, lem:lower]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost minGap_le)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Deterministic

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSpace ι] {M : StructuredModel Θ α ι} {θ : Θ}

omit [MetricSpace Θ] [CompactSpace Θ] in
/-- The pulls of an arm `k ≠ k⋆` are at most `R_T / Δ_min`. -/
lemma onlineCount_mul_minGap_le (hθ : θ ∈ M.uniqueOptimal) {T : ℕ} (h : Fin T → α × ℝ) {k : α}
    (hk : k ≠ bestArm (M.target θ)) :
    onlineCount k h * minGap (M.target θ) ≤ onlineRegret (M.target θ) h := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ gap (M.target θ) k * (onlineCount k h : ℝ))
    (fun _ _ ↦ mul_nonneg gap_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ k))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (minGap_le (hθ k hk)) (Nat.cast_nonneg _)

open Classical in
/-- `lem:value`(a) for an alternative, in real numbers. -/
lemma two_mul_minGap_sq_le_sum [MeasurableSingletonClass α] [Finite ι] [MeasurableSingletonClass ι]
    (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) {ϑ : Θ}
    (hϑ : ϑ ∈ M.alternatives θ) : 2 * minGap (M.target θ) ^ 2 ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal := by
  rw [← ENNReal.toReal_sum fun k _ ↦ hM.targetKL_ne_top k θ ϑ]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.sum_ne_top.2 fun k _ ↦ hM.targetKL_ne_top k θ ϑ)).1
      (information_ge hK hM hθ ⟨subset_closure hϑ.1, hϑ.2⟩)

variable [Fintype ι] [MeasurableSingletonClass α] [MeasurableSingletonClass ι]

open Classical in
/-- **A violated constraint** [INC-P018, proof of Lemma `lem:truncated`, Step 1]: if the allocation
`x + ζ` costs less than `V_θ(c)`, then `x` violates the constraint of some alternative with the
margin `2 ζ Δ_min²`, and this alternative keeps the laws of the sources of infinite size. -/
lemma exists_alternative_lt (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) {x : α → ℝ} (hx : ∀ k, 0 ≤ x k) {ζ : ℝ} (hζ : 0 ≤ ζ)
    {c : ι → ℝ≥0∞} (hV : ∑ k, (x k + ζ) * gap (M.target θ) k < (M.value θ c).toReal) :
    ∃ ϑ ∈ M.alternatives θ, (∀ j, c j = ∞ → M.sourceKL j θ ϑ = 0) ∧
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal * x k +
        ∑ j, (M.sourceKL j θ ϑ).toReal * (c j).toReal ≤ 1 - 2 * ζ * minGap (M.target θ) ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : α → ℝ≥0, ∀ k, (y k : ℝ) = x k + ζ :=
    ⟨fun k ↦ ⟨x k + ζ, add_nonneg (hx k) hζ⟩, fun _ ↦ rfl⟩
  have hex : ∃ ϑ ∈ M.alternatives θ, M.information θ y c ϑ < 1 := by
    by_contra! h
    refine hV.not_ge (ENNReal.toReal_le_of_le_ofReal
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (add_nonneg (hx k) hζ) gap_nonneg) ?_)
    simp only [← hy]
    exact iInf₂_le y h
  obtain ⟨ϑ, hϑ, hlt⟩ := hex
  have hne : ∀ j, c j * M.sourceKL j θ ϑ ≠ ∞ := fun j ↦ by
    refine ((Finset.single_le_sum (f := fun j ↦ c j * M.sourceKL j θ ϑ) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j)).trans_lt (lt_of_le_of_lt le_add_self (hlt.trans ENNReal.one_lt_top))).ne
  refine ⟨ϑ, hϑ, fun j hj ↦ ?_, ?_⟩
  · by_contra h0
    exact hne j (by rw [hj, ENNReal.top_mul h0])
  have hne' : ∀ k, (y k : ℝ≥0∞) * M.targetKL k θ ϑ ≠ ∞ := fun k ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hM.targetKL_ne_top k θ ϑ)
  have h1 := (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hlt
  rw [StructuredModel.information, ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun k _ ↦ hne' k)
    (ENNReal.sum_ne_top.2 fun j _ ↦ hne j), ENNReal.toReal_sum fun k _ ↦ hne' k,
    ENNReal.toReal_sum fun j _ ↦ hne j] at h1
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, hy, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ENNReal.toReal_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (two_mul_minGap_sq_le_sum hK hM hθ hϑ) hζ
  simp only [mul_comm (M.targetKL _ θ ϑ).toReal, mul_comm (M.sourceKL _ θ ϑ).toReal]
  linarith

omit [Fintype α] [Nonempty α] [Fintype ι] [MeasurableSingletonClass α]
  [MeasurableSingletonClass ι] in
/-- **Finitely many alternatives** [INC-P018, proof of Lemma `lem:truncated`, Step 2]: a set of
parameters has a finite subset whose divergences approach those of all its elements. -/
lemma exists_finite_net [Finite α] [Finite ι] (hM : M.HasContinuousDivergences) (θ : Θ)
    (D : Set Θ) {r : ℝ} (hr : 0 < r) : ∃ t : Finset Θ, (∀ ϑ ∈ t, ϑ ∈ D) ∧ ∀ ϑ ∈ D, ∃ ϑ' ∈ t,
      (∀ k, (M.targetKL k θ ϑ').toReal ≤ (M.targetKL k θ ϑ).toReal + r) ∧
        ∀ j, (M.sourceKL j θ ϑ').toReal ≤ (M.sourceKL j θ ϑ).toReal + r := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite ι
  have hcont : Continuous fun ϑ ↦ ((fun k ↦ (M.targetKL k θ ϑ).toReal : α → ℝ),
      (fun j ↦ (M.sourceKL j θ ϑ).toReal : ι → ℝ)) :=
    (continuous_pi fun k ↦ ENNReal.continuousOn_toReal.comp_continuous
      ((hM.continuous_targetKL k).comp (Continuous.prodMk_right θ))
        fun ϑ ↦ hM.targetKL_ne_top k θ ϑ).prodMk
    (continuous_pi fun j ↦ ENNReal.continuousOn_toReal.comp_continuous
      ((hM.continuous_sourceKL j).comp (Continuous.prodMk_right θ))
        fun ϑ ↦ hM.sourceKL_ne_top j θ ϑ)
  have hunif := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hcont) r hr
  obtain ⟨d, hd, hdr⟩ := hunif
  have htb : TotallyBounded D := isCompact_univ.totallyBounded.subset (Set.subset_univ D)
  obtain ⟨t, htD, htf, hcov⟩ := totallyBounded_iff_subset.1 htb _ (Metric.dist_mem_uniformity hd)
  refine ⟨htf.toFinset, fun ϑ hϑ ↦ htD (htf.mem_toFinset.1 hϑ), fun ϑ hϑ ↦ ?_⟩
  obtain ⟨ϑ', hϑ', hlt⟩ := Set.mem_iUnion₂.1 (hcov hϑ)
  have h := hdr (a := ϑ) (b := ϑ') hlt
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr, dist_pi_lt_iff hr] at h
  refine ⟨ϑ', htf.mem_toFinset.2 hϑ', fun k ↦ ?_, fun j ↦ ?_⟩
  · have := (abs_lt.1 (h.1 k)).1
    linarith
  · have := (abs_lt.1 (h.2 j)).1
    linarith

/-- For a regular parameter, replacing by `∞` the sizes above a large level `B` decreases the value
by at most `ε`, uniformly in the sizes. -/
lemma exists_level_value_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : M.IsRegular θ) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 < B ∧ ∀ c c' : ι → ℝ≥0∞,
      (∀ j, c' j = c j ∨ (ENNReal.ofReal B < c j ∧ c' j = ∞)) →
        M.value θ c ≤ M.value θ c' + ENNReal.ofReal ε := by
  classical
  have hclosed : IsClosed (M.closedAlternatives θ) := isClosed_closure.inter
    (isClosed_singleton.preimage ((hM.continuous_targetKL _).comp (Continuous.prodMk_right θ)))
  have hW : Continuous (M.value θ) := by
    rw [show M.value θ = M.programme θ (M.closedAlternatives θ) from funext hθ.2]
    exact value_continuous hK hM hθ.1 subset_rfl hclosed
  have hfin : ∀ c, M.value θ c ≠ ∞ := fun c ↦ (((value_attained hK hM hθ.1
    (D := M.alternatives θ) fun _ h ↦ ⟨subset_closure h.1, h.2⟩).2 c).1.trans_lt
      ENNReal.ofReal_lt_top).ne
  -- the truncation `g (b, c)` at the level `b` tends to `c₀` as `(b, c) → (∞, c₀)`
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0∞ × (ι → ℝ≥0∞) → ι → ℝ≥0∞,
      g = fun p j ↦ if p.2 j ≤ p.1 then p.2 j else ∞ := ⟨_, rfl⟩
  have hglim : ∀ c₀, Tendsto g (𝓝 (∞, c₀)) (𝓝 c₀) := fun c₀ ↦ by
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    have hj : Tendsto (fun p : ℝ≥0∞ × (ι → ℝ≥0∞) ↦ p.2 j) (𝓝 (∞, c₀)) (𝓝 (c₀ j)) :=
      ((continuous_apply j).comp continuous_snd).tendsto _
    rcases eq_or_ne (c₀ j) ∞ with h0 | h0
    · rw [h0] at hj ⊢
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hj tendsto_const_nhds (fun p ↦ ?_)
        fun _ ↦ le_top
      rw [hg]
      dsimp only
      split_ifs
      exacts [le_rfl, le_top]
    · obtain ⟨b, hb, hbt⟩ := exists_between (lt_top_iff_ne_top.2 h0)
      refine hj.congr' ?_
      filter_upwards [hj.eventually_lt_const hb,
        (continuous_fst.tendsto (∞, c₀)).eventually_const_lt hbt] with p h1 h2
      rw [hg]
      exact (ite_eq_left (h1.trans h2).le).symm
  have hev : ∀ᶠ b : ℝ≥0∞ in 𝓝 ∞, ∀ c ∈ (Set.univ : Set (ι → ℝ≥0∞)),
      M.value θ c < M.value θ (g (b, c)) + ENNReal.ofReal ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun c₀ _ ↦ ?_
    exact ((hW.tendsto c₀).comp (continuous_snd.tendsto (∞, c₀))).eventually_lt
      (((hW.tendsto c₀).comp (hglim c₀)).add_const _)
      (ENNReal.lt_add_right (hfin c₀) (ENNReal.ofReal_pos.2 hε).ne')
  obtain ⟨B, hB, hB0⟩ := ((ENNReal.tendsto_ofReal_atTop.eventually hev).and
    (eventually_gt_atTop 0)).exists
  refine ⟨B, hB0, fun c c' hcc' ↦ ?_⟩
  refine (hB c (Set.mem_univ c)).le.trans (add_le_add (StructuredModel.programme_antitone θ _
    fun j ↦ ?_) le_rfl)
  rw [hg]
  rcases hcc' j with h | ⟨h1, h2⟩
  · rw [h]
    dsimp only
    split_ifs
    exacts [le_rfl, le_top]
  · simp [h1.not_ge]

end Deterministic

/-- If the coefficients grow by at most `r` and the variables are in `[0, B]`, a linear form of `n`
variables grows by at most `n r B`. -/
lemma sum_mul_le_sum_mul_add {κ : Type*} [Fintype κ] (s : Finset κ) {a a' y : κ → ℝ} {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (ha : ∀ i, a' i ≤ a i + r) (hy : ∀ i ∈ s, y i ∈ Set.Icc 0 B) :
    ∑ i ∈ s, a' i * y i ≤ ∑ i ∈ s, a i * y i + Fintype.card κ * (r * B) := by
  have h : ∀ i ∈ s, a' i * y i ≤ a i * y i + r * B := fun i hi ↦ by
    have h1 := mul_le_mul_of_nonneg_right (ha i) (hy i hi).1
    have h2 := mul_le_mul_of_nonneg_left (hy i hi).2 hr
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact Finset.card_le_univ _

open Classical in
/-- [INC-P018, Lemma `lem:truncated`] Let the sizes be size rules and `θ ∈ Θ_1`. For `B > 0` let
`c^B_T` be the vector with the coordinates `c_{T,j}` if `c_{T,j} ≤ B` and `∞` otherwise. For every
consistent learner and every `ε > 0`, `ℙ_θ(R_T < (V_θ(c^B_T) - ε) log T) → 0` as `T → ∞`. -/
theorem lower_truncated {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
      {x | onlineRegret (M.target θ) x.2 < ((M.value θ fun j ↦
          if sizeRatio T x.1 j ≤ ENNReal.ofReal B then sizeRatio T x.1 j else ∞).toReal - ε) *
        Real.log T}) atTop (𝓝 0) := by
  have hΔ : 0 < minGap (M.target θ) := minGap_pos hK hθ
  have hH : 0 ≤ M.valueBound θ :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg gap_nonneg (by positivity)
  have hVH : ∀ c, (M.value θ c).toReal ≤ M.valueBound θ := fun c ↦
    ENNReal.toReal_le_of_le_ofReal hH ((value_attained hK hM hθ
      (D := M.alternatives θ) fun _ h ↦ ⟨subset_closure h.1, h.2⟩).2 c).1
  -- the constants: the bound `B'` of the pulls and sizes, the margin `ζ Δ_min²`, the radius `r`
  obtain ⟨B', hB'⟩ : ∃ B', B' = max (M.valueBound θ / minGap (M.target θ)) B := ⟨_, rfl⟩
  have hB'0 : 0 < B' := hB' ▸ lt_max_of_lt_right hB
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ k, gap (M.target θ) k := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ Finset.sum_nonneg fun k _ ↦ gap_nonneg
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ε / (G + 1) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := hζ ▸ by positivity
  have hζG : ζ * G ≤ ε := by
    rw [hζ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ζ * minGap (M.target θ) ^ 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  have hn0 : (0 : ℝ) < Fintype.card α + Fintype.card ι :=
    add_pos_of_pos_of_nonneg (by exact_mod_cast (by omega : 0 < Fintype.card α)) (Nat.cast_nonneg _)
  obtain ⟨r, hr⟩ : ∃ r, r = m / ((Fintype.card α + Fintype.card ι) * B') := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ by positivity
  have hrm : Fintype.card α * (r * B') + Fintype.card ι * (r * B') = m := by
    rw [hr]
    field_simp
  have hδ : min m (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hm0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  -- the union bound over the set `S` of the infinite sizes and the net of the alternatives
  choose t htD htr using fun S : Finset ι ↦
    exists_finite_net hM θ {ϑ ∈ M.alternatives θ | ∀ j ∈ S, M.sourceKL j θ ϑ = 0} hr0
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Finset ι)) fun S _ ↦
    tendsto_finsetSum (t S) fun ϑ hϑ ↦
      exchange_source hK hM hθ hρ hπ (htD S ϑ hϑ).1 hδ hB'0 (htD S ϑ hϑ).2
  simp only [Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  refine (measure_mono fun x hx ↦ ?_).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun S _ ↦ measure_biUnion_finset_le _ _))
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ≥0∞, c = fun j ↦
    if sizeRatio T x.1 j ≤ ENNReal.ofReal B then sizeRatio T x.1 j else ∞ := ⟨_, rfl⟩
  have hx' : onlineRegret (M.target θ) x.2 < ((M.value θ c).toReal - ε) * Real.log T := hc ▸ hx
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ j, j ∈ S ↔ ¬ sizeRatio T x.1 j ≤ ENNReal.ofReal B :=
    ⟨Finset.univ.filter fun j ↦ ¬ sizeRatio T x.1 j ≤ ENNReal.ofReal B, fun j ↦ by simp⟩
  have hN : ∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B' * Real.log T := fun k hk ↦ by
    have h1 : onlineRegret (M.target θ) x.2 ≤ M.valueBound θ * Real.log T :=
      hx'.le.trans (mul_le_mul_of_nonneg_right (by linarith [hVH c]) hl.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB' ▸ le_max_left _ _) hl.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hΔ]
    exact (onlineCount_mul_minGap_le hθ x.2 hk).trans h1
  have hN' : ∀ j ∉ S, (sourceCount j x.1 : ℝ) ≤ B' * Real.log T := fun j hj ↦ by
    have h1 := not_not.1 (mt (hS j).2 hj)
    rw [sizeRatio, ENNReal.ofReal_le_ofReal_iff hB.le, div_le_iff₀ hl] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hB' ▸ le_max_right _ _) hl.le)
  have hV : ∑ k, ((onlineCount k x.2 : ℝ) / Real.log T + ζ) * gap (M.target θ) k <
      (M.value θ c).toReal := by
    have h1 : ∑ k, ((onlineCount k x.2 : ℝ) / Real.log T + ζ) * gap (M.target θ) k =
        onlineRegret (M.target θ) x.2 / Real.log T + ζ * G := by
      rw [onlineRegret, hG, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 := (div_lt_iff₀ hl).2 hx'
    linarith
  obtain ⟨ϑ, hϑ, hinf, hle⟩ := exists_alternative_lt hK hM hθ
    (x := fun k ↦ (onlineCount k x.2 : ℝ) / Real.log T) (fun k ↦ by positivity) hζ0.le hV
  obtain ⟨ϑ', hϑ', hk', hj'⟩ := htr S ϑ
    ⟨hϑ, fun j hj ↦ hinf j (by rw [hc]; exact ite_eq_right ((hS j).1 hj))⟩
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ S))
    (Set.mem_biUnion (Finset.mem_coe.2 hϑ') ⟨?_, hN, hN'⟩)
  have h1 := sum_mul_le_sum_mul_add (Finset.univ.erase (bestArm (M.target θ))) hr0.le hB'0.le hk'
    (y := fun k ↦ (onlineCount k x.2 : ℝ) / Real.log T)
    fun k hk ↦ ⟨by positivity, (div_le_iff₀ hl).2 (hN k (Finset.ne_of_mem_erase hk))⟩
  have h2 := sum_mul_le_sum_mul_add Sᶜ hr0.le hB'0.le hj'
    (y := fun j ↦ (sourceCount j x.1 : ℝ) / Real.log T)
    fun j hj ↦ ⟨by positivity, (div_le_iff₀ hl).2 (hN' j (Finset.mem_compl.1 hj))⟩
  have h3 : ∑ j ∈ Sᶜ, (M.sourceKL j θ ϑ).toReal * ((sourceCount j x.1 : ℝ) / Real.log T) ≤
      ∑ j, (M.sourceKL j θ ϑ).toReal * (c j).toReal := by
    refine le_trans (Finset.sum_le_sum fun j hj ↦ le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun j _ _ ↦ by positivity)
    have h4 := not_not.1 (mt (hS j).2 (Finset.mem_compl.1 hj))
    simp only [hc, h4, ite_true]
    rw [sizeRatio, ENNReal.toReal_ofReal (by positivity)]
  have h5 : ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
      (M.targetKL k θ ϑ').toReal * ((onlineCount k x.2 : ℝ) / Real.log T) +
        ∑ j ∈ Sᶜ, (M.sourceKL j θ ϑ').toReal * ((sourceCount j x.1 : ℝ) / Real.log T) ≤
          1 - min m (1 / 2) := by
    have h6 := min_le_left m (1 / 2)
    have h7 : 2 * ζ * minGap (M.target θ) ^ 2 = 2 * m := by rw [hm]; ring
    linarith
  simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div] at h5
  exact (div_le_iff₀ hl).1 h5

/-- [INC-P018, Lemma `lem:lower`] Let the sizes be size rules, `θ ∈ Θ_1` and `ε > 0`. For every
consistent learner:
(a) for every `B > 0`, `ℙ_θ(R_T < (V_θ(c_T) - ε) log T and max_j c_{T,j} ≤ B) → 0` as `T → ∞`;
(b) if `θ` is regular, `ℙ_θ(R_T < (V_θ(c_T) - ε) log T) → 0` as `T → ∞`. -/
theorem lower_source {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ B : ℝ, 0 < B → Tendsto (fun T : ℕ ↦
      priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
        {x | onlineRegret (M.target θ) x.2 <
            ((M.value θ (sizeRatio T x.1)).toReal - ε) * Real.log T ∧
          ∀ j, sizeRatio T x.1 j ≤ ENNReal.ofReal B}) atTop (𝓝 0)) ∧
    (M.IsRegular θ → Tendsto (fun T : ℕ ↦
      priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
        {x | onlineRegret (M.target θ) x.2 <
          ((M.value θ (sizeRatio T x.1)).toReal - ε) * Real.log T}) atTop (𝓝 0)) := by
  classical
  refine ⟨fun B hB ↦ ?_, fun hreg ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lower_truncated hK hM hθ hρ hπ hB hε) (fun _ ↦ zero_le) fun T ↦ measure_mono fun x hx ↦ ?_
    have h : (fun j ↦ if sizeRatio T x.1 j ≤ ENNReal.ofReal B then sizeRatio T x.1 j else ∞) =
        sizeRatio T x.1 := funext fun j ↦ ite_eq_left (hx.2 j)
    rw [Set.mem_ofPred_eq, h]
    exact hx.1
  · obtain ⟨B, hB, hVB⟩ := exists_level_value_le hK hM hreg (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lower_truncated hK hM hθ hρ hπ hB (half_pos hε)) (fun _ ↦ zero_le)
        fun T ↦ measure_mono fun x hx ↦ ?_
    refine lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg T))
    obtain ⟨c, hc⟩ : ∃ c : ι → ℝ≥0∞, c = fun j ↦
      if sizeRatio T x.1 j ≤ ENNReal.ofReal B then sizeRatio T x.1 j else ∞ := ⟨_, rfl⟩
    rw [← hc]
    have h := hVB (sizeRatio T x.1) c fun j ↦ by
      rw [hc]
      by_cases hj : sizeRatio T x.1 j ≤ ENNReal.ofReal B
      · exact .inl (ite_eq_left hj)
      · exact .inr ⟨not_le.1 hj, ite_eq_right hj⟩
    have hne : M.value θ c ≠ ∞ := (((value_attained hK hM hθ (D := M.alternatives θ)
      fun _ h ↦ ⟨subset_closure h.1, h.2⟩).2 c).1.trans_lt ENNReal.ofReal_lt_top).ne
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (half_pos hε).le] at h'
    linarith

end Incognita.P018
