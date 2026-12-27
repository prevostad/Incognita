/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.GridOptimal
public import Incognita.P016.ConstantConvex
public import Incognita.P016.ExactAsymptotics

/-! # P016, cor:budget: deterministic sizes are best

Proof of `Incognita.Statements.P016.deterministic_sizes_best` [INC-P016, Corollary `cor:budget`],
following the paper.

* `lintegral_comp_sourceCount`: a function of a size, integrated under the law of the game.
* `hasTightRatio_of_lintegral_le` (Markov): sizes of mean at most `C log T` have tight ratios.
* `ofReal_le_lintegral_of_convexOn` (Jensen).
* `eventually_constant_mean_le`: `E[N_k(T)]/log T ≥ D_k(E[N'_k(T)]/log T) - o(1)`.
* `limsup_cappedTransfer_le`: the upper bound at the sizes `⌊c_k log T⌋`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

section Sizes

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]

/-- A function of the size `N'_j(T)`, integrated under the law of the game, is integrated over the
source. `lintegral_comp_sourceCount_constSize` is the case of deterministic sizes. -/
lemma lintegral_comp_sourceCount (ν : Kernel α ℝ) (ν' : Kernel ι ℝ) [IsMarkovKernel ν]
    [IsMarkovKernel ν'] {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : ∀ T, Measurable (ρ T))
    (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ) (j : ι) (f : ℕ → ℝ≥0∞) :
    ∫⁻ x, f (sourceCount j x.1) ∂(sourceGame ν' ρ ν π T) =
      ∫⁻ ω, f (ρ T ω j) ∂(sourceMeasure ν') := by
  have hf : Measurable fun d : Source ι ↦ f (sourceCount j d) :=
    measurable_from_top.comp ((measurable_pi_apply j).comp measurable_fst)
  rw [← lintegral_map hf measurable_fst, ← Measure.fst, sourceGame, priorGame,
    Measure.fst_compProd, sourceLaw, lintegral_map hf (measurable_sourceData (hρ T))]
  rfl

/-- [INC-P016, proof of Corollary `cor:budget`] By Markov's inequality, sizes of mean at most
`C log T` have tight ratios. -/
lemma hasTightRatio_of_lintegral_le (ν' : Kernel ι ℝ) {ρ : ℕ → SourceSpace ι → ι → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {j : ι} {C : ℝ} (hC : 0 < C)
    (h : ∀ T : ℕ, 2 ≤ T →
      ∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure ν') ≤ ENNReal.ofReal (C * Real.log T)) :
    HasTightRatio ν' ρ j := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  refine ⟨Set.Icc 0 (C / r), isCompact_Icc, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast (Set.mem_Ici.1 hT : 2 ≤ T))
  have hm : Measurable fun ω ↦ ρ T ω j := (measurable_pi_apply j).comp (hρ T)
  have hm1 : Measurable fun ω ↦ (ρ T ω j : ℝ) / Real.log T :=
    (measurable_from_top.comp hm).div_const _
  have hm2 : Measurable fun ω ↦ (ρ T ω j : ℝ≥0∞) := measurable_from_top.comp hm
  have hpos : 0 < C / r * Real.log T := by positivity
  rw [Measure.map_apply hm1 measurableSet_Icc.compl]
  calc sourceMeasure ν' ((fun ω ↦ (ρ T ω j : ℝ) / Real.log T) ⁻¹' (Set.Icc 0 (C / r))ᶜ)
      ≤ sourceMeasure ν' {ω | ENNReal.ofReal (C / r * Real.log T) ≤ (ρ T ω j : ℝ≥0∞)} := by
        refine measure_mono fun ω hω ↦ ?_
        have h1 : C / r < (ρ T ω j : ℝ) / Real.log T := by
          by_contra! h2
          exact hω ⟨by positivity, h2⟩
        change ENNReal.ofReal (C / r * Real.log T) ≤ (ρ T ω j : ℝ≥0∞)
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hl).1 h1).le
    _ ≤ (∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (C / r * Real.log T) :=
        meas_ge_le_lintegral_div hm2.aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.log T) / ENNReal.ofReal (C / r * Real.log T) := by
        gcongr
        exact h T hT
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_div_of_pos hpos]
        congr 1
        field_simp
    _ ≤ ε := hrε.le

end Sizes

/-- [INC-P016, proof of Corollary `cor:budget`] **Jensen's inequality** for a function `D` that is
nonnegative, continuous, nonincreasing and convex on `[0, ∞)`, at the ratio `N/l` of an integer
variable of finite mean. -/
lemma ofReal_le_lintegral_of_convexOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℕ} (hN : Measurable N) (hfin : ∫⁻ ω, (N ω : ℝ≥0∞) ∂μ ≠ ∞)
    {D : ℝ → ℝ} (hD0 : ∀ c, 0 ≤ D c) (hcont : ContinuousOn D (Set.Ici 0))
    (hanti : AntitoneOn D (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) D) {l : ℝ} (hl : 0 ≤ l) :
    ENNReal.ofReal (D ((∫⁻ ω, (N ω : ℝ≥0∞) ∂μ).toReal / l)) ≤
      ∫⁻ ω, ENNReal.ofReal (D (N ω / l)) ∂μ := by
  have hNm : Measurable fun ω ↦ (N ω : ℝ≥0∞) := measurable_from_top.comp hN
  have hX0 : ∀ ω, (0 : ℝ) ≤ N ω / l := fun ω ↦ by positivity
  have hXi : Integrable (fun ω ↦ (N ω : ℝ) / l) μ := by
    simpa using (integrable_toReal_of_lintegral_ne_top hNm.aemeasurable hfin).div_const l
  have hmean : ∫ ω, (N ω : ℝ) / l ∂μ = (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ).toReal / l := by
    rw [integral_div, ← integral_toReal hNm.aemeasurable (.of_forall fun ω ↦ by simp)]
    simp
  have hDm : Measurable fun ω ↦ D (N ω / l) :=
    (measurable_from_top (f := fun n : ℕ ↦ D (n / l))).comp hN
  have hDi : Integrable (fun ω ↦ D (N ω / l)) μ :=
    Integrable.of_bound hDm.aestronglyMeasurable (D 0) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hD0 _)]
      exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hX0 ω)) (hX0 ω))
  rw [← ofReal_integral_eq_lintegral_ofReal hDi (.of_forall fun _ ↦ hD0 _), ← hmean]
  exact ENNReal.ofReal_le_ofReal (hconv.map_integral_le hcont isClosed_Ici (.of_forall hX0) hXi hDi)

section Budget

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)} {ν ν' : Kernel α ℝ} {a : α}

/-- [INC-P016, proof of Corollary `cor:budget`, lower bound for one arm] For size rules with
`E[N'_a(T)] ≤ C log T`, every consistent learner satisfies
`liminf_T (E[N_a(T)]/log T - D_a(E[N'_a(T)]/log T)) ≥ 0`: Jensen's inequality and Theorem
`thm:main`(iii). -/
lemma eventually_constant_mean_le (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L)
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ) {C : ℝ}
    (hC : 0 < C) (h : ∀ T : ℕ, 2 ≤ T →
      ∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν') ≤ ENNReal.ofReal (C * Real.log T))
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hπ : IsConsistentUnder I ρ π)
    (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
        ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal / Real.log T)) ≤
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) / ENNReal.ofReal (Real.log T) +
        ENNReal.ofReal ε := by
  have hν := (class_subset hI hνν').1
  have hν' := (class_subset hI hνν').2
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ (hρ T).measurable
  obtain ⟨hcont, hanti⟩ := continuousOn_antitoneOn_unitArmConstant h𝓕 (hL a) hν hν' ha
  filter_upwards [(sample_path_lower_bound hK h𝓕 hL hI hνν' (.inl ⟨hρ, hπ⟩) ha).2.2
    (.inr (hasTightRatio_of_lintegral_le ν' hρm hC h)) ε hε, eventually_ge_atTop 2] with T hT hT2
  refine le_trans ?_ hT
  rw [lintegral_comp_sourceCount ν ν' hρm π T a fun n ↦
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n / Real.log T))]
  exact ofReal_le_lintegral_of_convexOn ((measurable_pi_apply a).comp (hρm T))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h T hT2)) unitArmConstant_nonneg hcont hanti
    (constant_convex hK h𝓕 hL hν hν' ha) (Real.log_natCast_nonneg T)

/-- [INC-P016, proof of Corollary `cor:budget`, attainment for one arm] With the sizes
`⌊c_k log T⌋`, Capped-Transfer pulls a suboptimal arm at most `(D_a(c_a) + o(1)) log T` times. -/
lemma limsup_cappedTransfer_le [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) (ha : (ν a)[id] < bestMean ν) {c : α → ℝ}
    (hc : 0 ≤ c a) :
    limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν'
        (fun T ↦ constSize fun k ↦ ⌊c k * Real.log T⌋₊) ν
          (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T)) / ENNReal.ofReal (Real.log T)) atTop ≤
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c a)) := by
  have hν1 : IsMarkovKernel ν := hνν'.1.1
  have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
  have hratio : Tendsto (fun T : ℕ ↦ (⌊c a * Real.log T⌋₊ : ℝ) / Real.log T) atTop (𝓝 (c a)) :=
    (tendsto_nat_floor_mul_div_atTop hc).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hD : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
      ((⌊c a * Real.log T⌋₊ : ℝ) / Real.log T))) atTop
        (𝓝 (ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c a)))) :=
    ENNReal.tendsto_ofReal ((((continuousOn_antitoneOn_unitArmConstant h𝓕 (hL a) hνν'.1 hνν'.2.1
      ha).1 (c a) hc).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hratio, .of_forall fun T ↦
        div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)⟩))
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη' : (0 : ℝ) < η / 2 := half_pos (NNReal.coe_pos.2 hη)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [(capped_upper_bound hK h𝓕 hL S hνν' ha).1
    (fun T ↦ constSize fun k ↦ ⌊c k * Real.log T⌋₊) (fun _ ↦ measurable_const) _ hη',
    hD.eventually_le_const (ENNReal.lt_add_right ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 hη').ne')] with T h1 h2
  rw [lintegral_comp_sourceCount_constSize ν ν' (fun T k ↦ ⌊c k * Real.log T⌋₊) _ T a fun n ↦
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n / Real.log T))] at h1
  refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
  rw [add_assoc, ← ENNReal.ofReal_add hη'.le hη'.le, add_halves, ENNReal.ofReal_coe_nnreal]

end Budget

/-- [INC-P016, Corollary `cor:budget`] Among all size rules of expected budget `C log T`, no
consistent learner has a regret below `(min_c V(c) - o(1)) log T`, where `c` ranges over the
deterministic budgets of total at most `C`; the sizes `⌊c⋆_k log T⌋` at a minimiser `c⋆`, with
Capped-Transfer, attain this value. -/
theorem deterministic_sizes_best {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {C : ℝ} (hC : 0 < C) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) (hbudget : ∀ T : ℕ, 2 ≤ T →
      ∑ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') ≤ ENNReal.ofReal (C * Real.log T)) :
    let R : (ℕ → SourceSpace α → α → ℕ) → (ℕ → PriorDataAlgorithm (Source α) α) → ℕ → ℝ≥0∞ :=
      fun ρ π T ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) *
        ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) / ENNReal.ofReal (Real.log T)
    let V : (α → ℝ) → ℝ≥0∞ := fun c ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
      ENNReal.ofReal (Bandits.gap ν k) * ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k (c k))
    let B : Set (α → ℝ) := {c | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ C}
    (∃ c ∈ B, IsMinOn V B c) ∧
    ∀ c ∈ B, IsMinOn V B c →
      (∀ π : ℕ → PriorDataAlgorithm (Source α) α, IsConsistentUnder I ρ π →
        V c ≤ liminf (R ρ π) atTop) ∧
      Tendsto (R (fun T ↦ constSize fun k ↦ ⌊c k * Real.log T⌋₊)
        fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) atTop (𝓝 (V c)) := by
  intro R V B
  have hΘ := class_subset_closed hI hνν'
  have hν1 : IsMarkovKernel ν := hΘ.1.1
  have hν'1 : IsMarkovKernel ν' := hΘ.2.1.1
  -- the lower bound, for every strategy within the budget
  have hlow : ∀ ρ : ℕ → SourceSpace α → α → ℕ, IsSourceStrategy ρ → (∀ T : ℕ, 2 ≤ T →
      ∑ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') ≤ ENNReal.ofReal (C * Real.log T)) →
      ∀ π : ℕ → PriorDataAlgorithm (Source α) α, IsConsistentUnder I ρ π →
        ∀ c, IsMinOn V B c → V c ≤ liminf (R ρ π) atTop := by
    intro ρ hρ hbudget π hπ c hmin
    have hone : ∀ k, ∀ T : ℕ, 2 ≤ T →
        ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') ≤ ENNReal.ofReal (C * Real.log T) :=
      fun k T hT ↦ (Finset.single_le_sum (f := fun k ↦ ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν'))
        (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans (hbudget T hT)
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
      Bandits.gap ν k := ⟨_, rfl⟩
    have hgap : ∀ k, 0 ≤ Bandits.gap ν k := fun k ↦
      sub_nonneg.2 (P008.integral_id_le_bestMean ν k)
    have hG0 : 0 ≤ G := hG ▸ Finset.sum_nonneg fun k _ ↦ hgap k
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    rw [← tsub_le_iff_right]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hall : ∀ᶠ T : ℕ in atTop, ∀ k, (ν k)[id] < bestMean ν →
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k
          ((∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal / Real.log T)) ≤
        (∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal (ε / (G + 1)) :=
      eventually_all.2 fun k ↦ by
        by_cases hk : (ν k)[id] < bestMean ν
        · filter_upwards [eventually_constant_mean_le hK h𝓕 hL hI hνν' hρ hC (hone k) hπ hk
            (ε := ε / (G + 1)) (by positivity)] with T hT _ using hT
        · exact .of_forall fun T h ↦ absurd h hk
    filter_upwards [hall, eventually_ge_atTop 2] with T hT hT2
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
    -- the mean sizes are an admissible budget
    have hmem : (fun k ↦ (∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal / Real.log T) ∈ B := by
      refine ⟨fun k ↦ by positivity, ?_⟩
      rw [← Finset.sum_div, div_le_iff₀ hlog, ← ENNReal.toReal_sum fun k _ ↦
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hone k T hT2)]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbudget T hT2)
    rw [tsub_le_iff_right]
    refine (isMinOn_iff.1 hmin _ hmem).trans ?_
    calc _ ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
          ENNReal.ofReal (Bandits.gap ν k) *
            ((∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
              ENNReal.ofReal (Real.log T) + ENNReal.ofReal (ε / (G + 1))) :=
          Finset.sum_le_sum fun k hk ↦ by
            gcongr
            exact hT k (Finset.mem_filter.1 hk).2
      _ = ∑ k ∈ Finset.univ.filter (fun k ↦ (ν k)[id] < bestMean ν),
            ENNReal.ofReal (Bandits.gap ν k) *
              (∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
                ENNReal.ofReal (Real.log T) + ENNReal.ofReal (G * (ε / (G + 1))) := by
          simp_rw [mul_add, mul_div_assoc]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hgap k, ← hG, ← ENNReal.ofReal_mul hG0]
      _ ≤ R ρ π T + ε := by
          refine add_le_add ?_ ?_
          · simp only [R, div_eq_mul_inv, Finset.sum_mul]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          · rw [← ENNReal.ofReal_coe_nnreal]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
  refine ⟨?_, fun c hc hmin ↦ ⟨fun π hπ ↦ hlow ρ hρ hbudget π hπ c hmin, ?_⟩⟩
  · -- the minimum exists: `V` is continuous on the compact set `B`
    have hBc : IsCompact B := by
      have hcl : IsClosed B := by
        refine IsClosed.inter (s₁ := {c : α → ℝ | ∀ k, 0 ≤ c k}) ?_
          (isClosed_le (f := fun c : α → ℝ ↦ ∑ k, c k) (by fun_prop) continuous_const)
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
      refine (isCompact_Icc (a := (0 : α → ℝ)) (b := fun _ ↦ C)).of_isClosed_subset hcl
        fun c hc ↦ ⟨hc.1, fun k ↦ ?_⟩
      exact (Finset.single_le_sum (fun i _ ↦ hc.1 i) (Finset.mem_univ k)).trans hc.2
    refine hBc.exists_isMinOn ⟨0, fun _ ↦ le_rfl, by simpa using hC.le⟩ ?_
    refine continuousOn_finsetSum _ fun k hk ↦ ?_
    refine ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp_continuousOn ?_
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_antitoneOn_unitArmConstant h𝓕 (hL k) hΘ.1 hΘ.2.1
        (Finset.mem_filter.1 hk).2).1.comp (continuous_apply k).continuousOn fun c hc ↦ hc.1 k)
  · refine tendsto_of_le_liminf_of_limsup_le (hlow _ (fun _ ↦ isSizeRule_constSize _) ?_ _
      (cappedTransfer_isConsistentUnder hK h𝓕 hL S hI fun _ ↦ measurable_const) c hmin)
      (P013.limsup_regret_le_sum_gap ν fun k hk ↦
        limsup_cappedTransfer_le hK h𝓕 hL S hΘ hk (hc.1 k))
    intro T _
    have hlog := Real.log_natCast_nonneg T
    calc ∑ k, ∫⁻ _, ((⌊c k * Real.log T⌋₊ : ℕ) : ℝ≥0∞) ∂(sourceMeasure ν')
        = ENNReal.ofReal (∑ k, (⌊c k * Real.log T⌋₊ : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]
          simp
      _ ≤ ENNReal.ofReal (C * Real.log T) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ k, (⌊c k * Real.log T⌋₊ : ℝ) ≤ ∑ k, c k * Real.log T :=
                Finset.sum_le_sum fun k _ ↦ Nat.floor_le (mul_nonneg (hc.1 k) hlog)
            _ ≤ C * Real.log T := by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right hc.2 hlog

end Incognita.P016
