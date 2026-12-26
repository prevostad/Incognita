/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Witnesses
public import Incognita.P015.ConfirmLearner

/-! # Joint satisfiability of the hypotheses of the frozen statements of P015

For each frozen statement `Incognita.Statements.P015.<name>`, the lemma
`Incognita.P015.<name>_satisfiable` exhibits an explicit instance that satisfies all its hypotheses
at once.

The arms are `Bool`, the family is that of `𝒩(0, 1)` with `J = [0, 1]`, the grid is
`t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, whose ratios tend to `x = 2`, and the learner is `confirmAlg`, which is
`2`-uniform (`isGapUniform_confirmAlg`). The instance is `(0, 1/2)` (`exampleMeans`), with the
sub-optimal arm `false`. For Corollary `cor:incompatible`, `q = 2` and
`φ(t) = 3072² (log t)⁴ + 1` (`logFour`).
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

end Incognita.P015
