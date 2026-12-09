/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.Appendix
public import Incognita.P008.Classes
public import Incognita.TransferBandits.LMLHistory
public import LMLExplore.Bandits.AsymptoticOptimality

/-! # P008: the verified statements on known cases

Checks of [INC-P008] on cases with a known answer: the frozen statements of the paper, used
through their proofs `Incognita.P008.<name>` (whose types are exactly those of
`Incognita.Statements.P008.<name>`), are instantiated on cases whose answer is known independently,
and the instances are proved.

* `lower_bound_lt_no_source`: [INC-P008, Theorem `thm:main`(i)] without source data
  (`N'^{(T)} ≡ 0`): the bound is the classical `1 / 𝒦_a`, for every learner of the class, whatever
  the source laws: with no source sample, the source law of the alternative costs nothing.
* `one_div_dInf_le_liminf_pullCount`: [INC-P008, Theorem `thm:main`(ii)] on a source-ignoring
  learner `π^σ` of a bandit algorithm `σ` consistent on `𝒫^K` [INC-P008, Lemma `lem:classes`],
  without source data: the Lai–Robbins bound `liminf_T E_σ[N_a(T)] / ln T ≥ 1 / 𝒦_inf(ν_a, μ⋆)`
  [LR85; BK96] on the bandits with rewards in `[0, 1]`.
* `eventually_mul_log_le_integral_pullCount`: the same bound in the form of LMLExplore's
  `LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_isConsistent` (Lai–Robbins,
  [LS, Theorem 16.2], proved there independently) at `M a = 𝒫` for every arm: for every real `c`
  with `c < 1 / 𝒦_inf(ν_a, μ⋆)`, eventually `c ln T ≤ E_σ[N_a(T)]`.
* `inv_dInf_le_inv_klBer_klucb`: **lower against upper bound**. On KL-UCB, the lower bound of
  [INC-P008, Theorem `thm:main`(ii)] above and LMLExplore's upper bound
  `limsup_T E[N_a(T)] / ln T ≤ 1 / kl(μ_a, μ⋆)`
  (`LMLExplore.Bandits.KLUCB.integral_pullCount_eventually_le`, [LS, Theorem 10.6]) do not
  contradict each other: together they give `1 / 𝒦_inf(ν_a, μ⋆) ≤ 1 / kl(μ_a, μ⋆)`, which is the
  inequality `kl(μ_a, μ⋆) ≤ 𝒦_inf(ν_a, μ⋆)` of [INC-P006, Proposition `prop:kinf`(iii)] (data
  processing), here obtained from two asymptotic results proved independently. On Bernoulli arms
  the two constants are equal ([INC-P006, Proposition `prop:kinf`(iv)]), so KL-UCB attains the
  bound of `thm:main`(ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P008.KnownCases

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The source strategy without source data, `N'^{(T)} ≡ 0`, is a source strategy whose expected
sizes are finite (zero). -/
lemma constSize_zero_strategy (ν' : Kernel α ℝ) :
    IsSourceStrategy (fun _ ↦ (constSize (0 : α → ℕ) : SourceSpace α → α → ℕ)) ∧
      ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, ((constSize (0 : α → ℕ) : SourceSpace α → α → ℕ) ω k : ℝ≥0∞)
        ∂(sourceMeasure ν') < ∞ :=
  ⟨fun _ ↦ isSizeRule_constSize 0, fun _ _ _ ↦ by simp [constSize]⟩

/-- **Known case** of [INC-P008, Theorem `thm:main`(i)]: without source data (`N'^{(T)} ≡ 0`, so
`x_a(T) = 0`), the right-hand side `(1 / 𝒦_a) liminf_T (1 - 𝒦'_a x_a(T))_+` is the classical
`1 / 𝒦_a`, for every learner of the class and every pair of the drift set with
`μ'_a < μ⋆ - L_a`. From `Incognita.P008.lower_bound_lt`. -/
lemma lower_bound_lt_no_source (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hμ' : (ν' a)[id] < bestMean ν - L a) :
    1 / dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize 0) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop := by
  obtain ⟨hρ, hfin⟩ := constSize_zero_strategy (α := α) ν'
  have h := (lower_bound_lt hK hL hI hπ hνν' hρ hfin ha hμ').2.2.2
  simpa [constSize] using h

/-- **Known case** of [INC-P008, Theorem `thm:main`(ii)]: the Lai–Robbins lower bound [LR85; BK96]
on the bandits with rewards in `[0, 1]`. For a bandit algorithm `σ` consistent on `𝒫^K`, an
instance `ν ∈ 𝒫^K` and a suboptimal arm `a`,
`liminf_T E_σ[N_a(T)] / ln T ≥ 1 / 𝒦_inf(ν_a, μ⋆)`.

From `Incognita.P008.lower_bound_gt` applied to the source-ignoring learner `π^σ`, which is in the
class of `𝒫_L` for every `L` (`Incognita.P008.ofAlgorithm_isConsistentOn_unitBandits`,
[INC-P008, Lemma `lem:classes`]), with `L ≡ 2` (so that `μ'_a > μ⋆ - L_a` for every source), the
source `ν' = ν` and no source data; the expected count of `π^σ` in the game is that of `σ`
(`Incognita.TransferBandits.integral_onlineCount_gameMeasure_ofAlgorithm`). -/
lemma one_div_dInf_le_liminf_pullCount [DecidableEq α] (hK : 2 ≤ Fintype.card α)
    {σ : Algorithm Unit α ℝ} (hσ : IsConsistentOnUnit σ) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) {a : α} (ha : (ν a)[id] < bestMean ν) :
    1 / dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦
        ENNReal.ofReal (∫ ω, (pullCount IT.action a T ω : ℝ)
            ∂(trajMeasure σ (Environment.bandit ν))) /
          ENNReal.ofReal (Real.log T)) atTop := by
  have : Nonempty α := ⟨a⟩
  obtain ⟨hρ, hfin⟩ := constSize_zero_strategy (α := α) ν
  have hπ : IsConsistentOn (meanBand fun _ : α ↦ (2 : ℝ)) (TransferAlgorithm.ofAlgorithm σ) :=
    isConsistentOn_anti (I₁ := meanBand fun _ : α ↦ (2 : ℝ))
      (I₂ := unitBandits α ×ˢ unitBandits α) (fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
      (ofAlgorithm_isConsistentOn_unitBandits hK hσ)
  have hνν : (ν, ν) ∈ meanBand fun _ : α ↦ (2 : ℝ) := ⟨hν, hν, fun _ ↦ by simp⟩
  have hμ' : bestMean ν - 2 < (ν a)[id] := by
    linarith [bestMean_le_one hν, (Incognita.BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws
      (Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν a)).1]
  have h := (lower_bound_gt hK (fun _ ↦ two_pos) (Or.inl rfl) hπ hνν hρ hfin ha hμ').2.2
  refine h.trans_eq (liminf_congr (Eventually.of_forall fun T ↦ ?_))
  rw [lintegral_onlineCount_eq_ofReal, integral_onlineCount_gameMeasure_ofAlgorithm]

/-- **Known case** of [INC-P008, Theorem `thm:main`(ii)], in the form of the conclusion of
LMLExplore's Lai–Robbins bound on the numbers of pulls
(`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_isConsistent`, [LS, Theorem 16.2],
proved there by its own change of measure) at `M a = 𝒫` for every arm, where `μ⋆` is
`⨆ b, (ν b)[id] = bestMean ν`: for every real `c` with `c < 1 / 𝒦_inf(ν_a, μ⋆)`, eventually
`c ln T ≤ E_σ[N_a(T)]`. From `one_div_dInf_le_liminf_pullCount`. -/
lemma eventually_mul_log_le_integral_pullCount [DecidableEq α] (hK : 2 ≤ Fintype.card α)
    {σ : Algorithm Unit α ℝ} (hσ : IsConsistentOnUnit σ) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) {a : α} (ha : (ν a)[id] < bestMean ν) {c : ℝ}
    (hc : ENNReal.ofReal c < (dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν))⁻¹) :
    ∀ᶠ T : ℕ in atTop, c * Real.log T ≤
      ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure σ (Environment.bandit ν)) := by
  rw [← one_div] at hc
  filter_upwards [eventually_lt_of_lt_liminf (hc.trans_le
    (one_div_dInf_le_liminf_pullCount hK hσ hν ha)), eventually_ge_atTop 2] with T hT hT2
  have hE : 0 ≤ ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure σ (Environment.bandit ν)) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 hl.le).trans hE
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hl)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg hc0.le hl.le)] at hT
  exact hT.le

/-- **Lower against upper bound** for [INC-P008, Theorem `thm:main`(ii)]: on LMLExplore's KL-UCB,
which is consistent on `𝒫^K` (`Incognita.TransferBandits.Relations.isConsistentOnUnit_klucb`), the
lower bound `eventually_mul_log_le_integral_pullCount` (from `Incognita.P008.lower_bound_gt`) and
the upper bound `limsup_T E[N_a(T)] / ln T ≤ 1 / kl(μ_a, μ⋆)` of
`LMLExplore.Bandits.KLUCB.integral_pullCount_eventually_le` hold together, and give
`1 / 𝒦_inf(ν_a, μ⋆) ≤ 1 / kl(μ_a, μ⋆)` (with `1 / ∞ = 0` on both sides): no contradiction, and
the inequality is that of [INC-P006, Proposition `prop:kinf`(iii)], `kl(μ_a, μ⋆) ≤ 𝒦_inf(ν_a, μ⋆)`
(`Incognita.BatchedBandits.klBer_le_dInf_unitLaws`), in inverse form. -/
lemma inv_dInf_le_inv_klBer_klucb [Nonempty α] [StandardBorelSpace α]
    (hK : 2 ≤ Fintype.card α) {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    (dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν))⁻¹ ≤
      ENNReal.ofReal (LMLExplore.klBer (ν a)[id] (bestMean ν)).toReal⁻¹ := by
  classical
  have hbest : bestMean ν = (ν (Bandits.bestArm ν))[id] := Relations.bestMean_eq_integral_bestArm ν
  have hgap : 0 < Bandits.gap ν a := by rw [Bandits.gap_eq_bestArm_sub, ← hbest]; linarith
  have hseq := IT.isAlgEnvSeq_trajMeasure klucb (Environment.bandit ν)
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨r, rfl⟩ : ∃ r, y = ENNReal.ofReal r :=
    ⟨y.toReal, (ENNReal.ofReal_toReal (ne_top_of_lt hy)).symm⟩
  refine ENNReal.ofReal_le_ofReal (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
  -- Eventually `y log T ≤ E[N_a(T)] ≤ c log T`, so `y ≤ c`.
  have hlow := eventually_mul_log_le_integral_pullCount hK
    Relations.isConsistentOnUnit_klucb hν ha hy
  have hup := KLUCB.integral_pullCount_eventually_le hseq hν.2 a hgap (c := c) (by rwa [← hbest])
  obtain ⟨T, h1, h2, hT⟩ := (hlow.and (hup.and (eventually_ge_atTop 2))).exists
  exact le_of_mul_le_mul_right (h1.trans h2) (Real.log_pos (by exact_mod_cast hT))

end Incognita.P008.KnownCases
