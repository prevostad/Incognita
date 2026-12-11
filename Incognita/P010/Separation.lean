/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.ClassesNested
public import Incognita.P010.SeparationGame
public import Incognita.P010.SeparationOnline
public import Mathlib.Probability.Distributions.Bernoulli

/-! # P010, `thm:main`(c): an earlier bandit game defeats `BC-UCB`

Proof of [INC-P010, Theorem `thm:main`(c)], following the paper. At the horizon `T ≥ 3`, with
`b = b_T` and `J = ⌈T w^{-b}⌉`, the prior game of `exists_switchGame` over `T' = J b` rounds pulls
the source of `a₁` until a block of `b` zeros (`Incognita.P010.SeparationGame`); some block of the
first `J` is all zero with probability at least `1 - e^{-T}` (`sourceMeasure_noZeroBlock`). On that
event the cap of `a₁` stays below the mean of `a₂` and
`N_{a₂}(T) ≥ x_T = T - 1 - (K - 2)(1 + 8 log T)` (`le_onlineCount_of_zeroBlock`) almost surely;
the mixture over the source (`lintegral_onlineCount_gameMeasure`) gives
`E[N_{a₂}(T)] ≥ (1 - e^{-T}) x_T`.

The paper's game checks the blocks `(j - 1) b + 1, …, j b` of its history; the game here checks the
same blocks (the windows `[m - b, m)` with `b ∣ m`). The paper's online argument runs in the stack
model; here it is applied to almost every history of the game, which follows the choices of
`BC-UCB` (`ae_onlineKernel_follows`) and whose rewards lie in the supports of the laws
(`ae_onlineKernel_reward_mem`).

## Main statements

* `ae_onlineKernel_reward_mem`: almost every online history has its rewards in sets of full
  measure under the laws of the arms.
* `integral_onlineCount_switchGame_ge`: the lower bound on `E[N_{a₂}(T)]` at one horizon.
* `Incognita.P010.separation`: the frozen statement `Incognita.Statements.P010.separation`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P010

section Steps

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

/-- Almost every online history of every learner against `ν` has, at every round, a reward in
the set `R a` of the arm `a` pulled, when `ν a (R a)ᶜ = 0` for every arm: the reward of each round
has the conditional law `ν_(A_n)` given the past and the action. -/
lemma ae_onlineKernel_reward_mem (π : TransferAlgorithm α) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (s : Source α) {R : α → Set ℝ} (hR : ∀ a, MeasurableSet (R a))
    (hν : ∀ a, ∀ᵐ x ∂(ν a), x ∈ R a) (T : ℕ) :
    ∀ᵐ h ∂(onlineKernel π ν T s), ∀ i : Fin T, (h i).2 ∈ R (h i).1 := by
  obtain ⟨alg, halg⟩ := exists_algorithm_section π s
  have hS : MeasurableSet {p : α × ℝ | p.2 ∈ R p.1} := by
    have : {p : α × ℝ | p.2 ∈ R p.1} = ⋃ a, {a} ×ˢ R a := by
      ext p
      simp
    rw [this]
    exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hR a)
  have hS' : MeasurableSet {h : Fin T → α × ℝ | ∀ i : Fin T, (h i).2 ∈ R (h i).1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ hS.preimage (measurable_pi_apply i)
  rw [onlineKernel_apply_eq_map_trajMeasure π ν s alg halg T, ae_map_iff (by fun_prop) hS']
  have h1 : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ n,
      IT.feedback n ω ∈ R (IT.action n ω) := by
    rw [ae_all_iff]
    intro n
    have hcd := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).hasCondDistrib_feedback n
    have hmem : ∀ᵐ p ∂((trajMeasure alg (Environment.bandit ν)).map
        (fun ω ↦ (((history IT.obs IT.action IT.feedback n ω, IT.obs n ω), IT.action n ω),
          IT.feedback n ω))), p.2 ∈ R p.1.2 := by
      have hp : MeasurableSet {p : ((Hist Unit α ℝ n × Unit) × α) × ℝ | p.2 ∈ R p.1.2} :=
        hS.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      rw [hcd.map_eq, Measure.ae_compProd_iff hp]
      refine ae_of_all _ fun x ↦ ?_
      rw [feedback_bandit, Kernel.prodMkLeft_apply]
      exact hν x.2
    exact ae_of_ae_map hcd.aemeasurable hmem
  filter_upwards [h1] with ω hω i
  exact hω i

variable [Fintype α] [DecidableEq α] [Nonempty α]

/-- [INC-P010, proof of Theorem `thm:main`(c), "The game" and "Conclusion"] At a horizon `T ≥ 3`,
with `b = b_T`, `J = ⌈T w^{-b}⌉` and the game `g` of `exists_switchGame` (block length `b`) over
`J b` rounds, on an instance `ν` with `ν_{a₁}({0}) = w`, rewards `1 - 2w` on `a₂` and `0` on the
other arms but `a₁`: `E[N_{a₂}(T)] ≥ (1 - e^{-T})(T - 1 - (K - 2)(1 + 8 log T))` for `BC-UCB`, the
source and the target being `ν`. -/
lemma integral_onlineCount_switchGame_ge (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {a₁ a₂ : α}
    (h₁₂ : a₁ ≠ a₂) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν₁ : ν a₁ {0} = ENNReal.ofReal (bcucbMargin L))
    (hν₂ : ∀ᵐ x ∂(ν a₂), x = 1 - 2 * bcucbMargin L)
    (hν₀ : ∀ k, k ≠ a₁ → k ≠ a₂ → ∀ᵐ x ∂(ν k), x = 0) {T : ℕ} (hT : 3 ≤ T)
    {g : PriorStrategy α}
    (hg : ∀ r p, g.act r p =
      if ∃ m ≤ r, bcucbBlock L T ∣ m ∧ bcucbBlock L T ≤ m ∧
          ∀ i : Fin r, m - bcucbBlock L T ≤ (i : ℕ) → (i : ℕ) < m → p.2 i = (a₁, (0 : ℝ))
      then a₂ else a₁) :
    (1 - Real.exp (-(T : ℝ))) *
        ((T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T)) ≤
      ∫ p, (onlineCount a₂ p.2 : ℝ) ∂(gameMeasure ν
        (g.counts (⌈(T : ℝ) / bcucbMargin L ^ bcucbBlock L T⌉₊ * bcucbBlock L T)) ν
        (TransferAlgorithm.bcucb e L) T) := by
  set w := bcucbMargin L with hw
  set b := bcucbBlock L T with hb
  set J := ⌈(T : ℝ) / w ^ b⌉₊ with hJ
  set xT := (T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T) with hxT
  have hw0 : 0 < w := bcucbMargin_pos hL
  have hw4 : w < 1 / 4 := by
    have h1 : L a₁ ≤ ⨆ k, L k := le_ciSup (Finite.bddAbove_range L) a₁
    have := (hL a₁).1
    rw [hw, bcucbMargin]
    linarith
  have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hint0 : 0 ≤ ∫ p, (onlineCount a₂ p.2 : ℝ) ∂(gameMeasure ν (g.counts (J * b)) ν
      (TransferAlgorithm.bcucb e L) T) := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hexp : 0 ≤ 1 - Real.exp (-(T : ℝ)) := by
    have := Real.exp_le_one_iff.mpr (by linarith : -(T : ℝ) ≤ 0)
    linarith
  rcases le_or_gt xT 0 with hx | hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hexp hx).trans hint0
  -- the good event: one of the first `J` blocks of the stack of `a₁` is all zero
  set G : Set (SourceSpace α) := {ω | ∃ j < J, ∀ i : Fin b, ω.2 a₁ (j * b + i) = 0} with hG
  have hGm : MeasurableSet G := by
    have : G = ⋃ j ∈ {j : ℕ | j < J},
        ⋂ i : Fin b, {ω : SourceSpace α | ω.2 a₁ (j * b + i) = 0} := by
      ext ω
      simp [hG]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ MeasurableSet.iInter fun i ↦
      (measurableSet_singleton 0).preimage (by fun_prop)
  have hGc : Gᶜ = {ω : SourceSpace α | ∀ j < J, ∃ i : Fin b, ω.2 a₁ (j * b + i) ≠ 0} := by
    ext ω
    simp [hG]
  have hJb : (T : ℝ) ≤ J * w ^ b := by
    have := Nat.le_ceil ((T : ℝ) / w ^ b)
    rw [div_le_iff₀ (by positivity)] at this
    exact this
  have hPG : ENNReal.ofReal (1 - Real.exp (-(T : ℝ))) ≤ sourceMeasure ν G := by
    have hc : sourceMeasure ν Gᶜ ≤ ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
      rw [hGc, sourceMeasure_noZeroBlock ν a₁ b J hw0.le (by linarith) hν₁]
      exact ENNReal.ofReal_le_ofReal (one_sub_pow_pow_le_exp hw0.le (by linarith) hJb)
    rw [← compl_compl G, prob_compl_eq_one_sub hGm.compl, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left hc 1
  -- almost surely, the stack of `a₂` is constant
  have hA : ∀ᵐ ω ∂(sourceMeasure ν), ∀ j, ω.2 a₂ j = 1 - 2 * w := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have h := hν₂
    rw [← map_eval_sourceMeasure ν a₂ j] at h
    exact ae_of_ae_map (by fun_prop) h
  have hN : Measurable (g.counts (J * b)) := (P003.priorCounts_isSizeRule hK g (J * b)).1.measurable
  set R : α → Set ℝ := fun a ↦ if a = a₂ then {1 - 2 * w} else if a = a₁ then Set.univ else {0}
    with hR
  have hRm : ∀ a, MeasurableSet (R a) := by
    intro a
    simp only [hR]
    split_ifs
    exacts [measurableSet_singleton _, MeasurableSet.univ, measurableSet_singleton _]
  have hνR : ∀ a, ∀ᵐ x ∂(ν a), x ∈ R a := by
    intro a
    simp only [hR]
    split_ifs with h2 h1
    · subst h2
      exact hν₂
    · exact ae_of_all _ fun _ ↦ Set.mem_univ _
    · exact hν₀ a h1 h2
  have hF : ∀ᵐ ω ∂(sourceMeasure ν), G.indicator (fun _ ↦ ENNReal.ofReal xT) ω ≤
      ∫⁻ h, (onlineCount a₂ h : ℝ≥0∞) ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T
        (sourceData (g.counts (J * b)) ω)) := by
    filter_upwards [hA] with ω hω
    by_cases hωG : ω ∈ G
    swap
    · rw [Set.indicator_of_notMem hωG]
      exact zero_le
    rw [Set.indicator_of_mem hωG]
    obtain ⟨j, hjJ, hj⟩ := hωG
    have hm : b ∣ (j + 1) * b ∧ b ≤ (j + 1) * b ∧
        ∀ i, (j + 1) * b - b ≤ i → i < (j + 1) * b → ω.2 a₁ i = 0 := by
      refine ⟨dvd_mul_left _ _, Nat.le_mul_of_pos_left _ (Nat.succ_pos _), fun i hi1 hi2 ↦ ?_⟩
      rw [Nat.succ_mul] at hi1 hi2
      have h1 : j * b ≤ i := by omega
      have h2 : i - j * b < b := by omega
      have := hj ⟨i - j * b, h2⟩
      simp only at this
      rwa [Nat.add_sub_cancel' h1] at this
    obtain ⟨hc1, hc2⟩ := counts_switchGame h₁₂ hg ω hm (Nat.mul_le_mul_right b hjJ)
    set s := sourceData (g.counts (J * b)) ω with hs
    have hs₁' : ∀ j', s.1 a₁ - b ≤ j' → j' < s.1 a₁ → s.2 a₁ j' = 0 := by
      intro j' h1 h2
      simp only [hs, sourceData] at h1 h2 ⊢
      simp only [h2, ↓reduceIte]
      exact hc2 j' h1 h2
    have hs₂ : ∀ j' < s.1 a₂, s.2 a₂ j' = 1 - 2 * w := by
      intro j' hj'
      simp only [hs, sourceData] at hj' ⊢
      simp only [hj', ↓reduceIte, hω]
    have hae1 := ae_onlineKernel_follows (ν := ν) (f := fun n x ↦ bcucbArm e L n (s, x))
      (fun n ↦ (measurable_bcucbArm e L n).comp (measurable_const.prodMk measurable_id))
      (fun n x ↦ bcucb_policy e L n (s, x)) T
    have hae2 := ae_onlineKernel_reward_mem (TransferAlgorithm.bcucb e L) s hRm hνR T
    calc ENNReal.ofReal xT
        = ∫⁻ _, ENNReal.ofReal xT ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae1, hae2] with h hh1 hh2
        have hr₂ : ∀ i, (h i).1 = a₂ → (h i).2 = 1 - 2 * w := by
          intro i hi
          have := hh2 i
          simpa [hR, hi] using this
        have hr₀ : ∀ i, (h i).1 ≠ a₁ → (h i).1 ≠ a₂ → (h i).2 = 0 := by
          intro i hi1 hi2
          have := hh2 i
          simpa [hR, hi1, hi2] using this
        have := le_onlineCount_of_zeroBlock hK e hL h₁₂ s (by omega) hc1 hs₁' hs₂ h hh1 hr₂ hr₀
        exact (ENNReal.ofReal_le_ofReal this).trans_eq (ENNReal.ofReal_natCast _)
  have hle : ENNReal.ofReal xT * sourceMeasure ν G ≤ ∫⁻ p, (onlineCount a₂ p.2 : ℝ≥0∞)
      ∂(gameMeasure ν (g.counts (J * b)) ν (TransferAlgorithm.bcucb e L) T) := by
    rw [lintegral_onlineCount_gameMeasure hN, ← lintegral_indicator_const hGm]
    exact lintegral_mono_ae hF
  have hfin : ENNReal.ofReal ((1 - Real.exp (-(T : ℝ))) * xT) ≤ ENNReal.ofReal
      (∫ p, (onlineCount a₂ p.2 : ℝ) ∂(gameMeasure ν (g.counts (J * b)) ν
        (TransferAlgorithm.bcucb e L) T)) := by
    rw [← P008.lintegral_onlineCount_eq_ofReal, mul_comm, ENNReal.ofReal_mul hx.le]
    exact (mul_le_mul_right hPG _).trans hle
  exact (ENNReal.ofReal_le_ofReal_iff hint0).mp hfin

end Steps

/-- [INC-P010, Theorem `thm:main`(c)] For every `K ≥ 2` and every `L ∈ (0,1)^K`, with
`w = (1 - max_k L_k) / 4`, `ν_{a₁} = Ber(1 - w)`, `ν_{a₂} = δ_{1-2w}` and `ν_k = δ_0` otherwise:
`(ν, ν) ∈ 𝒫_L`, `a₂` is suboptimal, prior games `g T` over `T' T` rounds (`0` for `T ≤ 2`) give
`E[N_{a₂}(T)] ≥ (1 - e^{-T})(T - 1 - (K - 2)(1 + 8 log T))` for `T ≥ 3`, `BC-UCB` belongs neither
to `𝒞^game_L` nor to `𝒞_L`, and `𝒞^game_L ⊊ 𝒞^det_L`, `𝒞_L ⊊ 𝒞^det_L`. The game is that of the
paper (`exists_switchGame`); the bound is `integral_onlineCount_switchGame_ge`; with `c = 1`,
`E[N_{a₂}(T)] / T ≥ 1/2` for large `T`, so `BC-UCB` is not consistent against prior games, while it
is consistent against deterministic sizes (`bcucb_fixed_sizes`); item (a) (`classes_nested`)
gives the inclusions. -/
theorem separation {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) (ν : Kernel α ℝ)
    (hν₁ : ν a₁ = bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 - bcucbMargin L)))
    (hν₂ : ν a₂ = Measure.dirac (1 - 2 * bcucbMargin L))
    (hν : ∀ k, k ≠ a₁ → k ≠ a₂ → ν k = Measure.dirac 0) :
    (ν, ν) ∈ meanBand L ∧ (∃ b, (ν a₂)[id] < (ν b)[id]) ∧
      (∃ (g : ℕ → PriorStrategy α) (T' : ℕ → ℕ), (∀ T ≤ 2, T' T = 0) ∧
        ∀ T : ℕ, 3 ≤ T →
          (1 - Real.exp (-(T : ℝ))) *
              ((T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T)) ≤
            ∫ p, (onlineCount a₂ p.2 : ℝ)
              ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T)) ∧
      ¬ IsConsistentAgainst L priorGameStrategies (TransferAlgorithm.bcucb e L) ∧
      ¬ IsConsistent L (TransferAlgorithm.bcucb e L) ∧
      {π : TransferAlgorithm α | IsConsistentAgainst L priorGameStrategies π} ⊂
        {π | IsConsistentAgainst L deterministicStrategies π} ∧
      {π : TransferAlgorithm α | IsConsistent L π} ⊂
        {π | IsConsistentAgainst L deterministicStrategies π} := by
  set w := bcucbMargin L with hw
  have hw0 : 0 < w := bcucbMargin_pos hL
  have hw4 : w < 1 / 4 := by
    have h1 : L a₁ ≤ ⨆ k, L k := le_ciSup (Finite.bddAbove_range L) a₁
    have := (hL a₁).1
    rw [hw, bcucbMargin]
    linarith
  have hp : (Set.projIcc 0 1 zero_le_one (1 - w) : ℝ) = 1 - w := by
    rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  -- the instance
  have hmk : IsMarkovKernel ν := ⟨fun a ↦ by
    by_cases h1 : a = a₁
    · rw [h1, hν₁]
      infer_instance
    by_cases h2 : a = a₂
    · rw [h2, hν₂]
      infer_instance
    rw [hν a h1 h2]
    infer_instance⟩
  have hm₁ : (ν a₁)[id] = 1 - w := by
    rw [hν₁, integral_bernoulliMeasure]
    simp [hp]
  have hm₂ : (ν a₂)[id] = 1 - 2 * w := by
    rw [hν₂, integral_dirac]
    rfl
  have hunit : ν ∈ unitBandits α := by
    refine ⟨hmk, fun a ↦ ?_⟩
    by_cases h1 : a = a₁
    · rw [h1, hν₁, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
        (by simp) (by simp)
    by_cases h2 : a = a₂
    · rw [h2, hν₂]
      exact (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr
        ⟨by linarith, by linarith⟩
    rw [hν a h1 h2]
    exact (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr (by simp)
  have hband : (ν, ν) ∈ meanBand L := ⟨hunit, hunit, fun a ↦ by simpa using (hL a).1.le⟩
  have hsub : ∃ b, (ν a₂)[id] < (ν b)[id] := ⟨a₁, by rw [hm₁, hm₂]; linarith⟩
  have hν0 : ν a₁ {0} = ENNReal.ofReal w := by
    rw [hν₁, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by simp)
      (by simp), ENNReal.ofReal]
    congr 1
    ext
    simp only [Real.coe_toNNReal _ hw0.le]
    simp only [hp, unitInterval.coe_symm_eq, unitInterval.coe_toNNReal]
    ring
  have hνa₂ : ∀ᵐ x ∂(ν a₂), x = 1 - 2 * w := by
    rw [hν₂]
    exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
  have hν₀ : ∀ k, k ≠ a₁ → k ≠ a₂ → ∀ᵐ x ∂(ν k), x = 0 := by
    intro k h1 h2
    rw [hν k h1 h2]
    exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
  -- the games
  choose g hg using fun T : ℕ ↦ exists_switchGame a₁ a₂ (bcucbBlock L T)
  set T' : ℕ → ℕ := fun T ↦
    if T ≤ 2 then 0 else ⌈(T : ℝ) / w ^ bcucbBlock L T⌉₊ * bcucbBlock L T with hT'
  have hbound : ∀ T : ℕ, 3 ≤ T →
      (1 - Real.exp (-(T : ℝ))) *
          ((T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T)) ≤
        ∫ p, (onlineCount a₂ p.2 : ℝ)
          ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T) := by
    intro T hT
    have : T' T = ⌈(T : ℝ) / w ^ bcucbBlock L T⌉₊ * bcucbBlock L T := by
      simp only [hT', show ¬ T ≤ 2 by omega, ↓reduceIte]
    rw [this]
    exact integral_onlineCount_switchGame_ge hK e hL h₁₂ ν hν0 hνa₂ hν₀ hT (hg T)
  -- `BC-UCB` is not consistent against prior games
  have hnotgame : ¬ IsConsistentAgainst L priorGameStrategies (TransferAlgorithm.bcucb e L) := by
    intro hc
    have ht := hc ν ν hband _ (priorCounts_mem_priorGameStrategies g T') a₂ hsub 1 one_pos
    set C : ℝ := (Fintype.card α : ℝ) - 2 with hC
    have hC0 : 0 ≤ C := by
      rw [hC, sub_nonneg]
      exact_mod_cast hK
    have hε : (0 : ℝ) < 1 / (128 * (C + 1)) := by positivity
    have hlog := tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.def hε)
    have hev : ∀ᶠ T : ℕ in atTop, (1 / 2 : ℝ) ≤
        (∫ p, (onlineCount a₂ p.2 : ℝ)
          ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T)) /
          (T : ℝ) ^ (1 : ℝ) := by
      filter_upwards [hlog, eventually_ge_atTop (max 8 ⌈16 * C⌉₊)] with T hlogT hT
      have hT8 : (8 : ℝ) ≤ T := by exact_mod_cast (le_max_left _ _).trans hT
      have hTC : 16 * C ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
      have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      simp only [Real.norm_eq_abs, id, abs_of_nonneg hlog0,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at hlogT
      have h1 := hbound T (by exact_mod_cast (by linarith : (3 : ℝ) ≤ T))
      have hexp : Real.exp (-(T : ℝ)) ≤ 1 / 4 := by
        have := Real.add_one_le_exp (T : ℝ)
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have hCl : C * (8 * Real.log T) ≤ T / 16 := by
        have : C * (8 * Real.log T) ≤ C * (8 * (1 / (128 * (C + 1)) * T)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
        refine this.trans ?_
        rw [show C * (8 * (1 / (128 * (C + 1)) * T)) = C / (C + 1) * (T / 16) by
          field_simp; ring]
        have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith
      have hx : 3 * (T : ℝ) / 4 ≤ (T : ℝ) - 1 - C * (1 + 8 * Real.log T) := by nlinarith
      have h2 : 3 / 4 * (3 * (T : ℝ) / 4) ≤
          (1 - Real.exp (-(T : ℝ))) * ((T : ℝ) - 1 - C * (1 + 8 * Real.log T)) :=
        mul_le_mul (by linarith) hx (by positivity) (by linarith)
      rw [Real.rpow_one, le_div_iff₀ (by linarith)]
      linarith
    obtain ⟨T, h1, h2⟩ :=
      (hev.and (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    linarith
  have hnot : ¬ IsConsistent L (TransferAlgorithm.bcucb e L) :=
    fun h ↦ hnotgame ((classes_nested hK hL).1 h)
  have hdet := (bcucb_fixed_sizes hK e hL).2
  refine ⟨hband, hsub, ⟨g, T', fun T hT ↦ by simp only [hT', hT, ↓reduceIte], hbound⟩, hnotgame,
    hnot, ?_, ?_⟩
  · exact (Set.ssubset_iff_of_subset (classes_nested hK hL).2).mpr ⟨_, hdet, hnotgame⟩
  · exact (Set.ssubset_iff_of_subset fun π hπ ↦
      (classes_nested hK hL).2 ((classes_nested hK hL).1 hπ)).mpr ⟨_, hdet, hnot⟩

end Incognita.P010
