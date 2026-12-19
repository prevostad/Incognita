/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import LMLExplore.InformationTheory.KullbackLeibler.Gaussian
public import LMLExplore.InformationTheory.KullbackLeibler.Pinsker
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import LMLExplore.SequentialLearning.DivergenceDecomposition

/-! # P009, `lem:continuity`: the expected counts at a fixed horizon

[INC-P009, Lemma `lem:continuity`]: for a learner used with the horizon `T` and an arm `k`,
`|E_θ[N_k(T)] - E_{θ'}[N_k(T)]| ≤ T (T/2 ∑_j I(θ_j, θ'_j))^{1/2}`; hence `θ ↦ E_θ[N_k(T)]` is
continuous on `Θ^K`, and Lipschitz in each coordinate with the constant `T^{3/2}/2` for the
Gaussian family.

The paper writes the count as a function of the first `T` samples of each stack and applies
Pinsker's inequality to the laws of these samples, at the divergence `T ∑_j I(θ_j, θ'_j)`. The Lean
proof works on the law of the history of the first `T` rounds instead: the count is a function of
the history with values in `[0, T]`, so the two expectations differ by at most `T/2` times the total
variation distance of the two laws of the history (LMLExplore's
`abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc`), Pinsker's inequality bounds that distance
(`LMLExplore.tvDist_div_two_le_sqrt_toReal_klDiv_div_two`), and the divergence decomposition
(`IsAlgEnvSeq.klDiv_map_history_eq_sum_pullCount`) gives the divergence
`∑_j E_θ[N_j(T)] I(θ_j, θ'_j) ≤ T ∑_j I(θ_j, θ'_j)`, the paper's bound.

## Main statements

* `abs_integral_pullCount_sub_le`: the bound for any two bandits with finite divergences arm by arm.
* `counts_continuity_bound`, `counts_continuous`, `counts_lipschitz_gaussian`: the three frozen
  statements of `lem:continuity`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Filter Topology

open scoped ENNReal

namespace Incognita.P009

open Incognita.StochasticBandits

section Lemmas

variable {α : Type*} [MeasurableSpace α] [Fintype α] [DecidableEq α] [MeasurableSingletonClass α]

/-- **Pinsker's inequality for the expected counts.** For a learner run up to the horizon `T` on two
bandits `κ`, `κ'` with finite divergences `KL(κ_a, κ'_a)`, the expected numbers of pulls of an arm
`k` differ by at most `T √(T/2 ∑_a KL(κ_a, κ'_a))`. -/
lemma abs_integral_pullCount_sub_le (alg : Algorithm Unit α ℝ) (κ κ' : Kernel α ℝ)
    [IsMarkovKernel κ] [IsMarkovKernel κ'] (hκ : ∀ a, klDiv (κ a) (κ' a) ≠ ∞) (k : α) (T : ℕ) :
    |∫ ω, (pullCount IT.action k T ω : ℝ) ∂(trajMeasure alg (Environment.bandit κ)) -
      ∫ ω, (pullCount IT.action k T ω : ℝ) ∂(trajMeasure alg (Environment.bandit κ'))| ≤
      T * √(T / 2 * ∑ a, (klDiv (κ a) (κ' a)).toReal) := by
  set P := trajMeasure alg (Environment.bandit κ)
  set P' := trajMeasure alg (Environment.bandit κ')
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit κ)
  have h' := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit κ')
  have hH := h.measurable_history T
  have hH' := h'.measurable_history T
  set μ := P.map (history IT.obs IT.action IT.feedback T)
  set μ' := P'.map (history IT.obs IT.action IT.feedback T)
  have : IsProbabilityMeasure μ := inferInstance
  have : IsProbabilityMeasure μ' := inferInstance
  -- the count is a function of the history, with values in `[0, T]`
  set F : Hist Unit α ℝ T → ℝ := fun x ↦ (pullCount' T x k : ℝ)
  have hF : Measurable F := by fun_prop
  have hint (Q : Measure (ℕ → Round Unit α ℝ)) (hQ : Measurable
      (history IT.obs IT.action IT.feedback T : (ℕ → Round Unit α ℝ) → Hist Unit α ℝ T)) :
      ∫ ω, (pullCount IT.action k T ω : ℝ) ∂Q =
        ∫ x, F x ∂(Q.map (history IT.obs IT.action IT.feedback T)) := by
    rw [integral_map hQ.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp only [F]; rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)])
  have hFT (x : Hist Unit α ℝ T) : F x ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    simp only [F, pullCount'_eq_sum, Nat.cast_le]
    exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> simp).trans (by simp)
  have htv := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc (μ := μ) (ν := μ') (by simp)
    hF.aestronglyMeasurable hF.aestronglyMeasurable (ae_of_all _ hFT) (ae_of_all _ hFT)
  rw [← hint P hH, ← hint P' hH', sub_zero] at htv
  -- the divergence between the laws of the histories is at most `T ∑_a KL(κ_a, κ'_a)`
  set S := ∑ a, (klDiv (κ a) (κ' a)).toReal
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hKL : klDiv μ μ' ≤ ENNReal.ofReal (T * S) := by
    rw [h.klDiv_map_history_eq_sum_pullCount h' T, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [ENNReal.ofReal_toReal (hκ a), ENNReal.ofReal_natCast]
    gcongr
    calc ∫⁻ ω, (pullCount IT.action a T ω : ℝ≥0∞) ∂P ≤ ∫⁻ _, (T : ℝ≥0∞) ∂P :=
          lintegral_mono fun ω ↦ by exact_mod_cast pullCount_le a T ω
      _ = T := by simp
  have hKLfin : klDiv μ μ' ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hKLreal : (klDiv μ μ').toReal ≤ T * S :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hKL
  -- Pinsker's inequality
  have hpin := LMLExplore.tvDist_div_two_le_sqrt_toReal_klDiv_div_two hKLfin
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  calc _ ≤ T / 2 * tvDist μ μ' := htv
    _ = T * (tvDist μ μ' / 2) := by ring
    _ ≤ T * √((klDiv μ μ').toReal / 2) := mul_le_mul_of_nonneg_left hpin hT0
    _ ≤ T * √(T / 2 * S) := by
      gcongr
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hKLreal zero_le_two

end Lemmas

/-- [INC-P009, Lemma `lem:continuity`, the bound] Fix a horizon `T`, a learner used with the
horizon `T` and an arm `k`. For all `θ, θ' ∈ Θ^K`,
`|E_θ[N_k(T)] - E_{θ'}[N_k(T)]| ≤ T (T/2 ∑_{j ≤ K} I(θ_j, θ'_j))^{1/2}`: by
`abs_integral_pullCount_sub_le`, the divergences `I(θ_j, θ'_j)` being finite on `Θ`
(`klDiv_expFamily`). The hypotheses that `𝔪` is σ-finite, non-zero and not supported on a single
point, and `K ≥ 2`, are not used (the instances are Markov by hypothesis). -/
@[nolint unusedArguments]
theorem counts_continuity_bound (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) :
    ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, ∀ k : α,
      ∀ θ θ' : α → ℝ, (∀ j, θ j ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) →
      (∀ j, θ' j ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
        [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ')],
        |∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) -
          ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ')))| ≤
          T * √(T / 2 * ∑ j, (InformationTheory.klDiv (𝔪.expFamily id (θ j))
            (𝔪.expFamily id (θ' j))).toReal) := by
  intro α _ _ _ _ _ T alg k θ θ' hθ hθ' _ _
  have h := abs_integral_pullCount_sub_le alg (expFamilyBandit 𝔪 θ) (expFamilyBandit 𝔪 θ')
    (fun a ↦ ?_) k T
  · simpa only [expFamilyBandit_apply] using h
  · rw [expFamilyBandit_apply, expFamilyBandit_apply,
      Measure.klDiv_expFamily (hθ a) (interior_subset (hθ' a))]
    exact ENNReal.ofReal_ne_top

/-- [INC-P009, Lemma `lem:continuity`, continuity] Fix a horizon `T`, a learner used with the
horizon `T` and an arm `k`. Then `θ ↦ E_θ[N_k(T)]` is continuous on `Θ^K` (on the subtype of
`Θ^K`): by `counts_continuity_bound` at `θ₀` and `θ`, the divergence
`I(θ₀_j, θ_j) = ψ(θ_j) - ψ(θ₀_j) - ψ'(θ₀_j)(θ_j - θ₀_j)` being continuous in `θ_j` (`ψ` is analytic
on `Θ`) and zero at `θ₀_j`. The frozen text's projections `θ.1`, `θ.2` are written `θ.val`,
`θ.property` (the same terms), as the style linter of `Incognita/` asks. -/
theorem counts_continuous (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, ∀ k : α,
      Continuous fun θ : {θ : α → ℝ //
          ∀ j, θ j ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)} ↦
        letI : ProbabilityTheory.IsMarkovKernel
            (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ.val) :=
          Incognita.StochasticBandits.isMarkovKernel_expFamilyBandit
            fun j ↦ interior_subset (θ.property j)
        ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ.val))) := by
  intro α _ _ _ _ _ T alg k
  have := Fintype.ofFinite α
  rw [continuous_iff_continuousAt]
  intro θ₀
  -- the Bregman divergence from `θ₀_j`, continuous at `θ₀_j`
  set B : α → ℝ → ℝ := fun j x ↦
    cgf id 𝔪 x - cgf id 𝔪 (θ₀.val j) - deriv (cgf id 𝔪) (θ₀.val j) * (x - θ₀.val j)
  set g : {θ : α → ℝ // ∀ j, θ j ∈ interior (integrableExpSet id 𝔪)} → ℝ :=
    fun θ ↦ T * √(T / 2 * ∑ j, B j (θ.val j))
  have hg : ContinuousAt g θ₀ := by
    have hB (j : α) : ContinuousAt (fun θ : {θ : α → ℝ //
        ∀ j, θ j ∈ interior (integrableExpSet id 𝔪)} ↦ B j (θ.val j)) θ₀ := by
      have hc : ContinuousAt (cgf id 𝔪) (θ₀.val j) := (analyticAt_cgf (θ₀.property j)).continuousAt
      have hBj : ContinuousAt (B j) (θ₀.val j) :=
        (hc.sub continuousAt_const).sub (continuousAt_const.mul
          (continuousAt_id.sub continuousAt_const))
      have hcoord : Continuous fun θ : {θ : α → ℝ //
          ∀ j, θ j ∈ interior (integrableExpSet id 𝔪)} ↦ θ.val j :=
        (continuous_apply j).comp continuous_subtypeVal
      exact hBj.comp_of_eq hcoord.continuousAt rfl
    have hsum : ContinuousAt (fun θ : {θ : α → ℝ //
        ∀ j, θ j ∈ interior (integrableExpSet id 𝔪)} ↦ ∑ j, B j (θ.val j)) θ₀ :=
      tendsto_finsetSum _ fun j _ ↦ hB j
    exact continuousAt_const.mul ((continuousAt_const.mul hsum).sqrt)
  have hg0 : g θ₀ = 0 := by simp [g, B]
  have hlim := hg.tendsto
  rw [hg0] at hlim
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun θ ↦ ?_) hlim
  have : IsMarkovKernel (expFamilyBandit 𝔪 θ.val) :=
    isMarkovKernel_expFamilyBandit fun j ↦ interior_subset (θ.property j)
  have : IsMarkovKernel (expFamilyBandit 𝔪 θ₀.val) :=
    isMarkovKernel_expFamilyBandit fun j ↦ interior_subset (θ₀.property j)
  have hbound := counts_continuity_bound 𝔪 h𝔪 α T alg k θ₀.val θ.val θ₀.property θ.property
  have hsum : ∑ j, (klDiv (𝔪.expFamily id (θ₀.val j)) (𝔪.expFamily id (θ.val j))).toReal =
      ∑ j, B j (θ.val j) :=
    Finset.sum_congr rfl fun j _ ↦
      Measure.toReal_klDiv_expFamily (θ₀.property j) (interior_subset (θ.property j))
  rw [hsum] at hbound
  rw [Real.dist_eq, abs_sub_comm]
  exact hbound

/-- [INC-P009, Lemma `lem:continuity`, Gaussian family] Fix a horizon `T`, a learner used with the
horizon `T` and an arm `k`. For the Gaussian family, changing the parameter of one arm `j` from
`θ_j` to `x` changes `E_θ[N_k(T)]` by at most `T^{3/2} / 2 · |θ_j - x|`: by
`abs_integral_pullCount_sub_le`, with `I(θ_j, x) = (θ_j - x)² / 2` and `I = 0` at the other arms.
The hypothesis `K ≥ 2` is not used. -/
@[nolint unusedArguments]
theorem counts_lipschitz_gaussian :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, ∀ k : α,
      ∀ θ : α → ℝ, ∀ j : α, ∀ x : ℝ,
        |∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) -
          ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                (Function.update θ j x))))| ≤
          (T : ℝ) ^ (3 / 2 : ℝ) / 2 * |θ j - x| := by
  intro α _ _ _ _ _ T alg k θ j x
  have := Fintype.ofFinite α
  have hkl (a : α) : klDiv (expFamilyBandit (gaussianReal 0 1) θ a)
      (expFamilyBandit (gaussianReal 0 1) (Function.update θ j x) a) =
        ENNReal.ofReal ((θ a - Function.update θ j x a) ^ 2 / 2) := by
    rw [expFamilyBandit_gaussian, expFamilyBandit_gaussian,
      LMLExplore.klDiv_gaussianReal_gaussianReal_same_var one_ne_zero]
    simp
  have h := abs_integral_pullCount_sub_le alg (expFamilyBandit (gaussianReal 0 1) θ)
    (expFamilyBandit (gaussianReal 0 1) (Function.update θ j x))
    (fun a ↦ by rw [hkl]; exact ENNReal.ofReal_ne_top) k T
  refine h.trans (le_of_eq ?_)
  have hsum : ∑ a, (klDiv (expFamilyBandit (gaussianReal 0 1) θ a)
      (expFamilyBandit (gaussianReal 0 1) (Function.update θ j x) a)).toReal =
        (θ j - x) ^ 2 / 2 := by
    simp_rw [hkl]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Function.update_of_ne hb])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [Function.update_self]
    exact ENNReal.toReal_ofReal (by positivity)
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h32 : (T : ℝ) ^ (3 / 2 : ℝ) = T * √T := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hT (by norm_num), Real.rpow_one]
  rw [hsum, h32, show (T : ℝ) / 2 * ((θ j - x) ^ 2 / 2) = (√T * |θ j - x| / 2) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt hT, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  ring

end Incognita.P009
