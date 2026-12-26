/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule
public import Incognita.P011.Witnesses
public import Incognita.P015.ConfirmLearner
public import Incognita.P015.PriceLearner

/-! # Joint satisfiability of the hypotheses of the frozen statements of P015

For each frozen statement `Incognita.Statements.P015.<name>`, the lemma
`Incognita.P015.<name>_satisfiable` exhibits an explicit instance that satisfies all its hypotheses
at once.

The arms are `Bool`, the family is that of `𝒩(0, 1)` with `J = [0, 1]`, the grid is
`t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, whose ratios tend to `x = 2`, and the learner is `confirmAlg`, which is
`2`-uniform (`isGapUniform_confirmAlg`). The instance is `(0, 1/2)` (`exampleMeans`), with the
sub-optimal arm `false`. For Theorem `thm:price` the learner is `priceAlg`, which is consistent and
has the constant `x²` at this instance. For Corollary `cor:incompatible`, `q = 2` and
`φ(t) = 3072² (log t)⁴ + 1` (`logFour`). For the guarantees of `NAP`, `β = 4` and `ω = 1/2`; for
Theorem `thm:boundary`(ii), `Ψ(u) = exp((log u)²)`. The lemmas of the upper bound use the constant
sequences `4` and `1/2`, except the two that assume the conclusion of Lemma `lem:onestep`
(`noisy_paths_satisfiable`), whose degrees are `β_ℓ = t_{ℓ+1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.BatchedBandits

namespace Incognita.P015

/-- The means `(0, 1/2)`: the arm `false` is sub-optimal. -/
noncomputable def exampleMeans : Bool → ℝ := fun b ↦ if b then 1 / 2 else 0

lemma iSup_exampleMeans : ⨆ b, exampleMeans b = 1 / 2 := by
  have hb : BddAbove (Set.range exampleMeans) := (Set.finite_range _).bddAbove
  have h : exampleMeans false < ⨆ b, exampleMeans b :=
    lt_of_lt_of_le (by norm_num [exampleMeans]) (le_ciSup hb true)
  rw [(iSup_eq_not h).1]
  simp [exampleMeans]

lemma exampleMeans_mem (b : Bool) : exampleMeans b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> norm_num [exampleMeans]

lemma tendsto_ratio_dexpSixteen : Tendsto dexpSixteen.ratio atTop (nhds 2) :=
  Incognita.P011.tendsto_ratio_doublyExp _

lemma subset_expFamilyMeans (J : Set ℝ) : J ⊆ (gaussianReal 0 1).expFamilyMeans id :=
  fun m _ ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero m

/-! ### Theorem `thm:lower` -/

/-- `Incognita.Statements.P015.path_cost_lower`: the family of `𝒩(0, 1)`, `J = [0, 1]`, `x = 2`, the
learner `confirmAlg` with `β = 2`, the means `(0, 1/2)`, the arm `false`, `r = 1/2` and
`ξ = 1/4`. -/
lemma path_cost_lower_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ x : ℝ) (g : Grid (Fintype.card Bool)) (β : ℝ)
      (alg : Algorithm Unit Bool ℝ) (μ : Bool → ℝ) (_ : IsMarkovKernel (meanBandit ρ μ))
      (a : Bool) (r ξ : ℝ), 2 ≤ Fintype.card Bool ∧ j₀ < j₁ ∧
      Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ 0 < β ∧
      IsBatched alg g ∧ IsGapUniform alg g (meanClass ρ (Set.Icc j₀ j₁)) β ∧
      (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧ ⨆ c, μ c < j₁ ∧ μ a < ⨆ c, μ c ∧
      r ∈ Set.Icc (μ a) (⨆ c, μ c) ∧ ξ ∈ Set.Ico (μ a) (⨆ c, μ c) := by
  refine ⟨gaussianReal 0 1, 0, 1, 2, dexpSixteen, 2, confirmAlg, exampleMeans, inferInstance, false,
    1 / 2, 1 / 4, Incognita.P006.two_le_card_bool, zero_lt_one, subset_expFamilyMeans _,
    one_lt_two, tendsto_ratio_dexpSixteen, two_pos, isBatched_confirmAlg, isGapUniform_confirmAlg,
    exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  norm_num [exampleMeans]

/-- `Incognita.Statements.P015.lower_limsup` has the hypotheses of `path_cost_lower`, without `r`
and `ξ`. -/
alias lower_limsup_satisfiable := path_cost_lower_satisfiable

/-- `Incognita.Statements.P015.lower_sup_gaussian`: `x = β = 2`, the means `(0, 1/2)` and the arm
`false`. -/
lemma lower_sup_gaussian_satisfiable :
    ∃ (x β : ℝ) (μ : Bool → ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 < x ∧ 0 < β ∧
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) ∧ ⨆ c, μ c < 1 ∧ μ a < ⨆ c, μ c := by
  refine ⟨2, 2, exampleMeans, false, Incognita.P006.two_le_card_bool, one_lt_two, two_pos,
    exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  norm_num [exampleMeans]

/-! ### Theorem `thm:price` -/

/-- `Incognita.Statements.P015.price_of_optimality`: `x = 2`, the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, the
learner `priceAlg`, the means `(0, 1/2)` and the arm `false`, whose constant is
`2 x² / Δ² = 32`, and `β = η = 1`. -/
lemma price_of_optimality_satisfiable :
    ∃ (x : ℝ) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (μ : Bool → ℝ)
      (a : Bool) (β η : ℝ), 2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧
      IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) ∧
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) ∧ ⨆ c, μ c < 1 ∧ μ a < ⨆ c, μ c ∧
      (∀ b > 2 * x ^ 2 / ((⨆ c, μ c) - μ a) ^ 2, ∀ᶠ ℓ in atTop,
        (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
            Real.log (g.t ℓ) < b) ∧ 0 < β ∧ 0 < η := by
  refine ⟨2, dexpSixteen, priceAlg, exampleMeans, false, 1, 1, Incognita.P006.two_le_card_bool,
    one_lt_two, tendsto_ratio_dexpSixteen, isBatched_priceAlg, isConsistentAtBatchEnds_priceAlg,
    exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  refine ⟨by norm_num, by norm_num [exampleMeans], fun b hb ↦ ?_, one_pos, one_pos⟩
  simp only [meanBandit_gaussianReal]
  exact eventually_integral_div_log_lt (by simp [exampleMeans]) (by simp [exampleMeans])
    (lt_of_eq_of_lt (by norm_num [exampleMeans]) hb)

/-! ### Corollaries `cor:incompatible` and `cor:hy` -/

/-- The function `φ` of Corollary `cor:incompatible` for the learner `confirmAlg`. -/
noncomputable def logFour (t : ℝ) : ℝ := 3072 ^ 2 * Real.log t ^ 4 + 1

lemma one_le_logFour (t : ℝ) : 1 ≤ logFour t :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (Even.pow_nonneg (by decide) _))

lemma tendsto_logFour_div {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t ↦ logFour t / t ^ p) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.log t ^ 4 / t ^ p) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 4 hp).tendsto_div_nhds_zero
    exact h.congr fun t ↦ by norm_cast
  have h2 := (h1.const_mul (3072 ^ 2)).add (tendsto_rpow_neg_atTop hp)
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [logFour, Real.rpow_neg ht, add_div, mul_div_assoc, one_div]

lemma exists_logFour_le (T : ℝ) : ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, logFour t ≤ B := by
  refine ⟨logFour T, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
  have h1 : Real.log t ≤ Real.log T := Real.log_le_log (by linarith [ht.1]) ht.2
  unfold logFour
  gcongr

/-- `Incognita.Statements.P015.incompatible`: the family of `𝒩(0, 1)`, `J = [0, 1]`, `x = 2`,
`q = 2`, `φ = logFour`, the learner `confirmAlg`, the means `(0, 1/2)` and the arm `false`. -/
lemma incompatible_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ x : ℝ) (g : Grid (Fintype.card Bool)) (q : ℝ) (φ : ℝ → ℝ)
      (alg : Algorithm Unit Bool ℝ) (μ : Bool → ℝ) (_ : IsMarkovKernel (meanBandit ρ μ)) (a : Bool),
      2 ≤ Fintype.card Bool ∧ j₀ < j₁ ∧ Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id ∧ 1 < x ∧
      Tendsto g.ratio atTop (nhds x) ∧ 0 < q ∧ (∀ t, 2 ≤ t → 1 ≤ φ t) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (nhds 0)) ∧
      (∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B) ∧ IsBatched alg g ∧
      (∀ m : Bool → ℝ, (∀ c, m c ∈ Set.Icc j₀ j₁) → ∀ [IsMarkovKernel (meanBandit ρ m)],
        ∀ c, m c < ⨆ b, m b → ∀ ℓ : ℕ, 1 ≤ ℓ →
          ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (meanBandit ρ m))) ≤
              φ (g.t ℓ) * ((⨆ b, m b) - m c) ^ (-2 * q)) ∧
      (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧ ⨆ c, μ c < j₁ ∧ μ a < ⨆ c, μ c := by
  refine ⟨gaussianReal 0 1, 0, 1, 2, dexpSixteen, 2, logFour, confirmAlg, exampleMeans,
    inferInstance, false, Incognita.P006.two_le_card_bool, zero_lt_one, subset_expFamilyMeans _,
    one_lt_two, tendsto_ratio_dexpSixteen, two_pos, fun t _ ↦ one_le_logFour t,
    fun p hp ↦ tendsto_logFour_div hp, exists_logFour_le, isBatched_confirmAlg,
    fun m hm _ c hc ℓ hℓ ↦ (integral_pullCount_meanBandit_le hm hc hℓ).trans ?_,
    exampleMeans_mem, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (sub_pos.mpr hc).le _)
  · rw [iSup_exampleMeans]
    norm_num [exampleMeans]

/-- `Incognita.Statements.P015.hy_remainder`: `x = 2`, the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, `q = 2`
and `φ = logFour`. -/
lemma hy_remainder_satisfiable :
    ∃ (_ : Nonempty Bool) (x : ℝ) (g : Grid (Fintype.card Bool)) (q : ℝ) (φ : ℝ → ℝ),
      2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ 0 < q ∧
      (∀ t, 2 ≤ t → 1 ≤ φ t) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (nhds 0)) ∧
      (∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B) :=
  ⟨inferInstance, 2, dexpSixteen, 2, logFour, Incognita.P006.two_le_card_bool, one_lt_two,
    tendsto_ratio_dexpSixteen, two_pos, fun t _ ↦ one_le_logFour t,
    fun _ hp ↦ tendsto_logFour_div hp, exists_logFour_le⟩

/-! ### Proposition `prop:threshold` -/

/-- `Incognita.Statements.P015.uniform_degree`: its hypotheses are among those of
`path_cost_lower`. -/
alias uniform_degree_satisfiable := path_cost_lower_satisfiable

/-- `Incognita.Statements.P015.worst_regret_lower`: the family of `𝒩(0, 1)`, `J = [0, 1]`, `x = 2`,
the learner `confirmAlg` and `p = 1/8`. -/
lemma worst_regret_lower_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ x : ℝ) (g : Grid (Fintype.card Bool))
      (alg : Algorithm Unit Bool ℝ) (p : ℝ), 2 ≤ Fintype.card Bool ∧ j₀ < j₁ ∧
      Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧
      IsBatched alg g ∧ 0 < p :=
  ⟨gaussianReal 0 1, 0, 1, 2, dexpSixteen, confirmAlg, 1 / 8, Incognita.P006.two_le_card_bool,
    zero_lt_one, subset_expFamilyMeans _, one_lt_two, tendsto_ratio_dexpSixteen,
    isBatched_confirmAlg, by norm_num⟩

/-! ### The lemmas of the lower bounds -/

/-- `Incognita.Statements.P015.family_regularity`: the family of `𝒩(0, 1)` and `J = [0, 1]`. -/
lemma family_regularity_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ : ℝ), j₀ < j₁ ∧ Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id :=
  ⟨gaussianReal 0 1, 0, 1, zero_lt_one, subset_expFamilyMeans _⟩

/-- In the Gaussian family the log-likelihood ratio of the laws of means `m` and `m'` has the
variance `(m - m')²` under every law of the family: the constant of Lemma `lem:family`(iii)
is `1`. -/
lemma variance_llr_gaussianReal (r m m' : ℝ) :
    variance (llr ((gaussianReal 0 1).expFamily id ((gaussianReal 0 1).natParam id m))
        ((gaussianReal 0 1).expFamily id ((gaussianReal 0 1).natParam id m')))
      ((gaussianReal 0 1).expFamily id ((gaussianReal 0 1).natParam id r)) = (m - m') ^ 2 := by
  have hmem : ∀ θ : ℝ, θ ∈ integrableExpSet id (gaussianReal 0 1) := fun θ ↦ by
    simp [integrableExpSet_id_gaussianReal]
  have h := (Measure.expFamily_absolutelyContinuous_expFamily (T := id)
    ((gaussianReal 0 1).natParam id r) (hmem ((gaussianReal 0 1).natParam id m))).ae_eq
      (Measure.llr_expFamily (T := id) (η := (gaussianReal 0 1).natParam id m)
        (hmem ((gaussianReal 0 1).natParam id m')))
  rw [variance_congr h, LMLExplore.expFamily_natParam_gaussianReal 0 one_ne_zero]
  simp only [LMLExplore.natParam_gaussianReal 0 one_ne_zero, add_sub_assoc]
  rw [variance_add_const (by fun_prop), variance_const_mul, variance_id_gaussianReal]
  simp

/-- `Incognita.Statements.P015.llr_deviation`: the family of `𝒩(0, 1)`, `J = [0, 1]`, `C = 1`, the
learner `confirmAlg`, the means `(0, 1/2)`, the arm `false`, the constant sequences `0` and `1/4`,
`u = 0`, `v = 1`, `n = 1` and `y = 1`. -/
lemma llr_deviation_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ C : ℝ) (_ : Algorithm Unit Bool ℝ) (μ : Bool → ℝ) (a : Bool)
      (r m : ℕ → ℝ) (_ : ∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n))))
      (u v n : ℕ) (y : ℝ), 2 ≤ Fintype.card Bool ∧ j₀ < j₁ ∧
      Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id ∧ 1 ≤ C ∧
      (∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
        variance (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')))
          (ρ.expFamily id (ρ.natParam id r)) ≤ C * (m - m') ^ 2) ∧
      (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧ (∀ n, r n ∈ Set.Icc j₀ j₁) ∧ (∀ n, m n ∈ Set.Icc j₀ j₁) ∧
      u < v ∧ 1 ≤ n ∧ 0 < y :=
  ⟨gaussianReal 0 1, 0, 1, 1, confirmAlg, exampleMeans, false, fun _ ↦ 0, fun _ ↦ 1 / 4,
    fun _ ↦ inferInstance, 0, 1, 1, 1, Incognita.P006.two_le_card_bool, zero_lt_one,
    subset_expFamilyMeans _, le_rfl,
    fun r _ m _ m' _ ↦ by rw [variance_llr_gaussianReal, one_mul], exampleMeans_mem,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, zero_lt_one, le_rfl, zero_lt_one⟩

/-- `Incognita.Statements.P015.llr_change_measure`: the data of `llr_deviation_satisfiable`, the
grid of `confirmAlg`, `j = 1` and the sure event. -/
lemma llr_change_measure_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ : ℝ) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ)
      (μ : Bool → ℝ) (a : Bool) (r m : ℕ → ℝ)
      (_ : ∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (r n))))
      (_ : ∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a (m n))))
      (j : ℕ) (E : Set (ℕ → Round Unit Bool ℝ)), 2 ≤ Fintype.card Bool ∧ j₀ < j₁ ∧
      Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id ∧ IsBatched alg g ∧ (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧
      (∀ n, r n ∈ Set.Icc j₀ j₁) ∧ (∀ n, m n ∈ Set.Icc j₀ j₁) ∧ 1 ≤ j ∧
      MeasurableSet[MeasurableSpace.comap
        (batchObs IT.action IT.feedback (g.t j) (g.t (j + 1))) inferInstance] E :=
  ⟨gaussianReal 0 1, 0, 1, dexpSixteen, confirmAlg, exampleMeans, false, fun _ ↦ 0,
    fun _ ↦ 1 / 4, fun _ ↦ inferInstance, fun _ ↦ inferInstance, 1, Set.univ,
    Incognita.P006.two_le_card_bool, zero_lt_one, subset_expFamilyMeans _, isBatched_confirmAlg,
    exampleMeans_mem, fun _ ↦ by norm_num, fun _ ↦ by norm_num, le_rfl, MeasurableSet.univ⟩

/-- `Incognita.Statements.P015.gaussian_min`: `β = 2`, `n' = 1`, `n = 2`, the means `(0, 1/2)` and
the arm `false`. -/
lemma gaussian_min_satisfiable :
    ∃ (β n n' : ℝ) (μ : Bool → ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ 0 < β ∧ 0 < n' ∧ n' < n ∧
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) ∧ μ a < ⨆ c, μ c := by
  refine ⟨2, 2, 1, exampleMeans, false, Incognita.P006.two_le_card_bool, two_pos, one_pos,
    one_lt_two, exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  norm_num [exampleMeans]

/-- `Incognita.Statements.P015.middle_batch`: the data of `path_cost_lower_satisfiable`, whose
learner is consistent since it is `2`-uniform, and `p = η = 1/2`. -/
lemma middle_batch_satisfiable :
    ∃ (ρ : Measure ℝ) (j₀ j₁ x : ℝ) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ)
      (μ : Bool → ℝ) (_ : IsMarkovKernel (meanBandit ρ μ)) (a : Bool) (β r ξ : ℝ)
      (_ : ∀ ℓ n, IsMarkovKernel (meanBandit ρ (batchTiltedMeans g μ a r ℓ n))) (p η : ℝ),
      2 ≤ Fintype.card Bool ∧ j₀ < j₁ ∧ Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id ∧ 1 < x ∧
      Tendsto g.ratio atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)) ∧ (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧
      0 < β ∧ p ∈ Set.Ioo 0 1 ∧ η ∈ Set.Ioo 0 1 ∧ ⨆ c, μ c < j₁ ∧ μ a < ⨆ c, μ c ∧
      r ∈ Set.Icc (μ a) (⨆ c, μ c) ∧ ξ ∈ Set.Ico (μ a) (⨆ c, μ c) := by
  refine ⟨gaussianReal 0 1, 0, 1, 2, dexpSixteen, confirmAlg, exampleMeans, inferInstance, false,
    2, 1 / 2, 1 / 4, fun _ _ ↦ inferInstance, 1 / 2, 1 / 2, Incognita.P006.two_le_card_bool,
    zero_lt_one, subset_expFamilyMeans _, one_lt_two, tendsto_ratio_dexpSixteen,
    isBatched_confirmAlg, isGapUniform_confirmAlg.isConsistentAtBatchEnds, exampleMeans_mem,
    two_pos, by norm_num, by norm_num, ?_⟩
  rw [iSup_exampleMeans]
  norm_num [exampleMeans]

/-- `Incognita.Statements.P015.cheap_path`: its hypotheses are among those of `middle_batch`. -/
alias cheap_path_satisfiable := middle_batch_satisfiable

/-! ### The lemmas of the upper bound -/

/-- `Incognita.Statements.P015.rank_constants`: two arms, `x = 2`, the grid
`t_ℓ = 16 ^ 2 ^ (ℓ - 1)` and the pair `(4, 1/2)`. -/
lemma rank_constants_satisfiable :
    ∃ (K : ℕ) (x : ℝ) (g : Grid K) (b w : ℝ), 2 ≤ K ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧
      w ∈ Set.Ioc 0 1 ∧ (1 + w) * x ≤ b :=
  ⟨_, 2, dexpSixteen, 4, 1 / 2, Incognita.P006.two_le_card_bool, one_lt_two,
    tendsto_ratio_dexpSixteen, by norm_num, by norm_num⟩

/-- `Incognita.Statements.P015.noise_evidence`: the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, an order of the
two arms, the means `(0, 1/2)`, the run where the arm `false` always gives the reward `0`, and
`ℓ = 2`. -/
lemma noise_evidence_satisfiable :
    ∃ (_ : Nonempty Bool) (_ : Grid (Fintype.card Bool)) (_ : Fin (Fintype.card Bool) ≃ Bool)
      (_ : Bool → ℝ) (_ : ℕ → Round Unit Bool ℝ) (ℓ : ℕ), 2 ≤ Fintype.card Bool ∧ 1 ≤ ℓ :=
  ⟨inferInstance, dexpSixteen, (Fintype.equivFin Bool).symm, exampleMeans, fun _ ↦ ⟨(), false, 0⟩,
    2, Incognita.P006.two_le_card_bool, one_le_two⟩

/-- `Incognita.Statements.P015.dispersion_least`: its hypotheses are among those of
`noise_evidence`. -/
alias dispersion_least_satisfiable := noise_evidence_satisfiable

/-- `Incognita.Statements.P015.calm_batch`: `x = 2`, the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, the constant
sequences `4` and `1/2`, which have the pairs `(b, w) = (b', w') = (4, 1/2)` at every rank, an order
of the two arms, the means `(0, 1/2)`, the arm `false` and `g₀ = 1/2`. The condition on `b` in
Lemmas `lem:net`(ii) and `lem:onestep` holds too. -/
lemma calm_batch_satisfiable :
    ∃ (_ : Nonempty Bool) (x : ℝ) (g : Grid (Fintype.card Bool)) (b w b' w' g₀ : ℝ)
      (_ : Fin (Fintype.card Bool) ≃ Bool) (β ω : ℕ → ℝ) (μ : Bool → ℝ) (c : Bool),
      2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ g₀ ∈ Set.Ioc 0 1 ∧
      NAP.IsSchedule x β ω ∧
      (∀ ℓ : ℕ, β ℓ = b ∧ ω ℓ = w ∧ β (ℓ - 1) = b' ∧ ω (ℓ - 1) = w') ∧
      (1 + w) * x ^ 2 / (x - 1 / 2) ≤ b ∧ (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) ∧ μ c < ⨆ i, μ i := by
  refine ⟨inferInstance, 2, dexpSixteen, 4, 1 / 2, 4, 1 / 2, 1 / 2, (Fintype.equivFin Bool).symm,
    fun _ ↦ 4, fun _ ↦ 1 / 2, exampleMeans, false, Incognita.P006.two_le_card_bool, one_lt_two,
    tendsto_ratio_dexpSixteen, by norm_num,
    NAP.isSchedule_const (by norm_num) (by norm_num) (by norm_num), fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    by norm_num, exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  refine ⟨fun i hi ↦ ?_, by norm_num [exampleMeans]⟩
  cases i
  · norm_num [exampleMeans]
  · norm_num [exampleMeans] at hi

/-- The hypotheses of `Incognita.Statements.P015.noise_exp_moment` (at any rank `ℓ ≥ 1`) are among
those of `calm_batch`; the same holds for the aliases below. -/
alias noise_exp_moment_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias noise_ceiling_moment_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias targets_served_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias plan_springs_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias poorly_sampled_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias two_alternatives_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias suboptimal_leader_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias suboptimal_net_satisfiable := calm_batch_satisfiable

/-- See `noise_exp_moment_satisfiable`. -/
alias one_batch_satisfiable := calm_batch_satisfiable

lemma one_le_exp_min_information {n : ℕ} (i : ℕ) (h : Hist Unit Bool ℝ n) (u : Bool → ℝ) :
    1 ≤ Real.exp (min (NAP.information dexpSixteen i h u) (NAP.ceiling dexpSixteen (1 / 2) i)) := by
  refine Real.one_le_exp (le_min ?_ ?_)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (NAP.batchCount_nonneg _ _ _ _) (sq_nonneg _))
  · have h1 := dexpSixteen.one_le_ratio i
    have h2 : (16 : ℝ) ≤ dexpSixteen.t (i + 1) := by exact_mod_cast sixteen_le_t (by omega)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

/-- `Incognita.Statements.P015.noisy_paths` and `Incognita.Statements.P015.unroll_batches`: `x = 2`,
the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, the sequences `β_ℓ = t_{ℓ+1}` and `ω_ℓ = 1/2`, the means
`(0, 1/2)`, the arm `false`, `ℓ₀ = 1`, `g₀ = 1/2`, `η = 1` and `δ = 1`. The degrees grow so fast
that both claims of Lemma `lem:onestep` hold at every rank and for every outcome, because their last
term is at least `t_{ℓ+1}`. -/
lemma noisy_paths_satisfiable :
    ∃ (_ : Nonempty Bool) (x : ℝ) (g : Grid (Fintype.card Bool)) (ℓ₀ : ℕ) (g₀ η b w : ℝ)
      (e : Fin (Fintype.card Bool) ≃ Bool) (β ω : ℕ → ℝ) (μ : Bool → ℝ) (c : Bool) (δ : ℕ → ℝ),
      2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ 1 ≤ ℓ₀ ∧
      g₀ ∈ Set.Ioc 0 1 ∧ 0 < η ∧ NAP.IsSchedule x β ω ∧ (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) ∧ μ c < ⨆ i, μ i ∧
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i))) ∧
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t (i + 1)) ω' ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 *
              (((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t i) ω') +
            Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
              (g.t i : ℝ) ^ (x - 1 / 2 + ω (max (i - 1) 1) / 8 +
                (ω (max (i - 1) 1) - ω i) / 4 + δ i)) ∧
      ∃ ℓ, ℓ₀ ≤ ℓ ∧ β ℓ = b ∧ ω ℓ = w := by
  refine ⟨inferInstance, 2, dexpSixteen, 1, 1 / 2, 1, dexpSixteen.t (1 + 1), 1 / 2,
    (Fintype.equivFin Bool).symm, fun ℓ ↦ dexpSixteen.t (ℓ + 1), fun _ ↦ 1 / 2, exampleMeans, false,
    fun _ ↦ 1, Incognita.P006.two_le_card_bool, one_lt_two, tendsto_ratio_dexpSixteen, le_rfl,
    by norm_num, one_pos, ?_, exampleMeans_mem, ?_⟩
  · refine ⟨fun i j _ hij ↦ dexpSixteen.t_le_t (by omega), fun _ _ _ _ ↦ le_rfl,
      fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_⟩
    have h2 : (16 : ℝ) ≤ dexpSixteen.t (1 + 1) := by exact_mod_cast sixteen_le_t (by omega)
    linarith
  rw [iSup_exampleMeans]
  have hΔ : (1 / 2 : ℝ) - exampleMeans false = 1 / 2 := by norm_num [exampleMeans]
  refine ⟨fun i hi ↦ ?_, by norm_num [exampleMeans], fun i hi ↦ ae_of_all _ fun ω' ↦ ?_,
    fun i hi ↦ ae_of_all _ fun ω' ↦ ?_, 1, le_rfl, rfl, rfl⟩
  · cases i
    · norm_num [exampleMeans]
    · norm_num [exampleMeans] at hi
  · have hE := one_le_exp_min_information i (IT.hist (dexpSixteen.t i) ω') exampleMeans
    have hN : (pullCount IT.action false (dexpSixteen.t (i + 1)) ω' : ℝ) ≤
        dexpSixteen.t (i + 1) := Nat.cast_le.mpr (pullCount_le _ _ _)
    have h16 : (16 : ℝ) ≤ dexpSixteen.t i := by exact_mod_cast sixteen_le_t hi
    have hle : (dexpSixteen.t i : ℝ) ≤ dexpSixteen.t (i + 1) := dexpSixteen.t_le_t (by omega)
    rw [hΔ]
    set E := Real.exp (min (NAP.information dexpSixteen i (IT.hist (dexpSixteen.t i) ω')
      exampleMeans) (NAP.ceiling dexpSixteen (1 / 2) i))
    set T := dexpSixteen.t (i + 1)
    have hT : (0 : ℝ) < T := by linarith
    have h1 : (T : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ (-2 * (T : ℝ)) := by
      have h3 : (T : ℝ) ≤ 2 ^ T := by exact_mod_cast Nat.lt_two_pow_self.le
      have h4 : (1 / 2 : ℝ) ^ (-2 * (T : ℝ)) = (2 ^ T) ^ 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← pow_mul,
          ← Real.rpow_natCast]
        push_cast
        ring_nf
      rw [h4]
      gcongr
    have h2 : (T : ℝ)⁻¹ ≤ (dexpSixteen.t i : ℝ) ^ (-NAP.driftRate 2 T (1 / 2)) := by
      have h5 : NAP.driftRate 2 T (1 / 2) ≤ 1 := by
        rw [NAP.driftRate, div_le_one (by positivity)]
        linarith
      calc (T : ℝ)⁻¹ ≤ (dexpSixteen.t i : ℝ)⁻¹ := by gcongr
        _ = (dexpSixteen.t i : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h6 : (T : ℝ) ≤ (1 / 2 : ℝ) ^ (-2 * (T : ℝ)) * E *
        (dexpSixteen.t i : ℝ) ^ (-NAP.driftRate 2 T (1 / 2)) := by
      calc (T : ℝ) = (T : ℝ) ^ 2 * 1 * (T : ℝ)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    have h7 : 0 ≤ 3 * Real.log (2 * T) ^ 2 *
        (pullCount IT.action false (dexpSixteen.t i) ω' : ℝ) := by positivity
    linarith
  · have hE := one_le_exp_min_information i (IT.hist (dexpSixteen.t i) ω') exampleMeans
    have hN : (pullCount IT.action false (dexpSixteen.t (i + 1)) ω' : ℝ) ≤
        dexpSixteen.t (i + 1) := Nat.cast_le.mpr (pullCount_le _ _ _)
    have h16 : (16 : ℝ) ≤ dexpSixteen.t i := by exact_mod_cast sixteen_le_t hi
    have hs : (dexpSixteen.t (i + 1) : ℝ) = (dexpSixteen.t i : ℝ) ^ 2 := by
      exact_mod_cast t_succ hi
    rw [hΔ]
    have h1 : (dexpSixteen.t i : ℝ) ^ 2 ≤
        (dexpSixteen.t i : ℝ) ^ ((2 : ℝ) - 1 / 2 + 1 / 2 / 8 + (1 / 2 - 1 / 2) / 4 + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 := mul_le_mul hE h1 (by positivity) (by linarith)
    have h3 : 0 ≤ 3 * Real.log (2 * dexpSixteen.t (i + 1)) ^ 2 *
        (1 / 2 * (pullCount IT.action false (dexpSixteen.t i) ω' : ℝ)) := by positivity
    linarith

/-- `Incognita.Statements.P015.unroll_batches`: its hypotheses are among those of
`noisy_paths_satisfiable`, which also contains the two claims of Lemma `lem:onestep`. -/
alias unroll_batches_satisfiable := noisy_paths_satisfiable

/-! ### The limiting recursion -/

/-- `Incognita.Statements.P015.rec_fixed_point`: `x = 2`, `β = 4` and `ω = 1/2`. -/
lemma rec_fixed_point_satisfiable :
    ∃ (x : ℝ) (β : ENNReal) (w : ℝ), 1 < x ∧ ENNReal.ofReal x < β ∧ w ∈ Set.Icc 0 1 ∧
      ENNReal.ofReal ((1 + w) * x) ≤ β :=
  ⟨2, ENNReal.ofReal 4, 1 / 2, one_lt_two,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num), by norm_num,
    ENNReal.ofReal_le_ofReal (by norm_num)⟩

/-- `Incognita.Statements.P015.rec_converges` has the hypotheses of `rec_fixed_point`. -/
alias rec_converges_satisfiable := rec_fixed_point_satisfiable

/-! ### Theorem `thm:upper` and Corollary `cor:minimax` -/

/-- `Incognita.Statements.P015.upper_regret`: `x = 2`, `β = 4`, `ω = 1/2` and the grid
`t_ℓ = 16 ^ 2 ^ (ℓ - 1)`; the last condition is an equality. -/
lemma upper_regret_satisfiable :
    ∃ (_ : Nonempty Bool) (x β ω : ℝ) (g : Grid (Fintype.card Bool)), 2 ≤ Fintype.card Bool ∧
      1 < x ∧ x < β ∧ ω ∈ Set.Ioc 0 1 ∧ (1 + ω) * x ≤ β ∧ Tendsto g.ratio atTop (nhds x) ∧
      (1 + ω) * x ^ 2 / (x - 1 / 2) ≤ β :=
  ⟨inferInstance, 2, 4, 1 / 2, dexpSixteen, Incognita.P006.two_le_card_bool, one_lt_two,
    by norm_num, by norm_num, by norm_num, tendsto_ratio_dexpSixteen, by norm_num⟩

/-- `Incognita.Statements.P015.upper_finite_time`: its hypotheses are among those of
`upper_regret`. -/
alias upper_finite_time_satisfiable := upper_regret_satisfiable

/-- `Incognita.Statements.P015.upper_limit`: the data of `upper_regret_satisfiable`, an order of the
two arms, the means `(0, 1/2)` and the arm `false`. -/
lemma upper_limit_satisfiable :
    ∃ (_ : Nonempty Bool) (x β ω : ℝ) (g : Grid (Fintype.card Bool))
      (_ : Fin (Fintype.card Bool) ≃ Bool) (μ : Bool → ℝ) (c : Bool), 2 ≤ Fintype.card Bool ∧
      1 < x ∧ x < β ∧ ω ∈ Set.Ioc 0 1 ∧ (1 + ω) * x ≤ β ∧ Tendsto g.ratio atTop (nhds x) ∧
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) ∧ μ c < ⨆ b, μ b := by
  refine ⟨inferInstance, 2, 4, 1 / 2, dexpSixteen, (Fintype.equivFin Bool).symm, exampleMeans,
    false, Incognita.P006.two_le_card_bool, one_lt_two, by norm_num, by norm_num, by norm_num,
    tendsto_ratio_dexpSixteen, exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  norm_num [exampleMeans]

/-- `Incognita.Statements.P015.minimax_constant`: `x = 2` and `ε = 1/2`. -/
lemma minimax_constant_satisfiable :
    ∃ x ε : ℝ, 2 ≤ Fintype.card Bool ∧ 1 < x ∧ ε ∈ Set.Ioo 0 1 :=
  ⟨2, 1 / 2, Incognita.P006.two_le_card_bool, one_lt_two, by norm_num⟩

/-! ### Theorem `thm:boundary` -/

/-- `Incognita.Statements.P015.boundary_uniform`: `x = 2`, the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)` and
`β = 4`. -/
lemma boundary_uniform_satisfiable :
    ∃ (_ : Nonempty Bool) (x : ℝ) (g : Grid (Fintype.card Bool)) (β : ℝ),
      2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ x < β :=
  ⟨inferInstance, 2, dexpSixteen, 4, Incognita.P006.two_le_card_bool, one_lt_two,
    tendsto_ratio_dexpSixteen, by norm_num⟩

/-- `Incognita.Statements.P015.boundary_superpolynomial`: `x = 2`, the grid
`t_ℓ = 16 ^ 2 ^ (ℓ - 1)` and `Ψ(u) = exp((log u)²)`. -/
lemma boundary_superpolynomial_satisfiable :
    ∃ (_ : Nonempty Bool) (x : ℝ) (g : Grid (Fintype.card Bool)) (Ψ : ℝ → ℝ),
      2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ (∀ u, 1 ≤ u → 1 ≤ Ψ u) ∧
      Tendsto (fun u ↦ Real.log (Ψ u) / Real.log u) atTop atTop := by
  refine ⟨inferInstance, 2, dexpSixteen, fun u ↦ Real.exp (Real.log u ^ 2),
    Incognita.P006.two_le_card_bool, one_lt_two, tendsto_ratio_dexpSixteen,
    fun u _ ↦ Real.one_le_exp (sq_nonneg _), ?_⟩
  simpa only [Real.log_exp, sq, mul_self_div_self] using Real.tendsto_log_atTop

/-! ### Theorem `thm:main` -/

/-- `Incognita.Statements.P015.main_lower`: the data of `path_cost_lower_satisfiable`. -/
lemma main_lower_satisfiable :
    ∃ (x : ℝ) (g : Grid (Fintype.card Bool)) (β : ℝ) (alg : Algorithm Unit Bool ℝ) (μ : Bool → ℝ)
      (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ 0 < β ∧
      IsBatched alg g ∧ IsGapUniform alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β ∧
      (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) ∧ ⨆ c, μ c < 1 ∧ μ a < ⨆ c, μ c := by
  refine ⟨2, dexpSixteen, 2, confirmAlg, exampleMeans, false, Incognita.P006.two_le_card_bool,
    one_lt_two, tendsto_ratio_dexpSixteen, two_pos, isBatched_confirmAlg, isGapUniform_confirmAlg,
    exampleMeans_mem, ?_⟩
  rw [iSup_exampleMeans]
  norm_num [exampleMeans]

/-- `Incognita.Statements.P015.main_degree`: `x = 2`, `β = 1` and the learner `confirmAlg`. -/
lemma main_degree_satisfiable :
    ∃ (x : ℝ) (g : Grid (Fintype.card Bool)) (β : ℝ) (alg : Algorithm Unit Bool ℝ),
      2 ≤ Fintype.card Bool ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧ β ∈ Set.Ioo 0 x ∧
      IsBatched alg g :=
  ⟨2, dexpSixteen, 1, confirmAlg, Incognita.P006.two_le_card_bool, one_lt_two,
    tendsto_ratio_dexpSixteen, by norm_num, isBatched_confirmAlg⟩

end Incognita.P015
