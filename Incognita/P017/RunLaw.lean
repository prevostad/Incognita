/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Kernel.Pi
public import Incognita.P017.BlockLevels
public import Incognita.P017.UpperGaussian

/-! # P017, `lem:run`: the law of a run before the first outlier

Step 1 of the proof of [INC-P017, Lemma `lem:run`]: before the first outlier, the law of the arms
and of the virtual rewards of a run is dominated by the law of the requests of `Q`, with the
likelihood ratio of the instance and a factor close to `1`.

The paper first compares the run with the same run on Gaussian virtual rewards, and then changes the
measure. Here the two steps are done together, for convenience, by an induction on the number of
blocks: each block brings the factor `exp(C B^{-1/8})` and the likelihood ratio of its reward.

## Main statements

* `lintegral_blockLaw_le`: one block.
* `lintegral_run_le`: the first `n` blocks.
* `lintegral_run_arm_le`: these blocks and the arm of the next one, with one constant for all the
  factors of the blocks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- **One block**: a virtual reward that is not an outlier, divided by `ς`, is dominated by the
law `N(0, B)` with the likelihood ratio of the mean `μ / ς`, up to the factor `exp(C B^{-1/8})`. The
hypothesis `hdom` is `Incognita.P017.virtual_domination`. -/
lemma lintegral_blockLaw_le {σbar δ C μ : ℝ} (hς : 0 < σbar ^ 2 + δ) {ν : Measure ℝ}
    {B : ℕ} (hB : 1 ≤ B)
    (hdom : ∀ A : Set ℝ, MeasurableSet A →
      A ⊆ {z | |z - B * μ| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)} →
      virtualLaw ν σbar δ B A ≤ ENNReal.ofReal (1 + C * (B : ℝ) ^ (-(1 / 8) : ℝ)) *
        gaussianReal (B * μ) (B * (σbar ^ 2 + δ)).toNNReal A)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, {z | ¬ IsOutlier μ B z}.indicator (fun z ↦ ψ (z / √(σbar ^ 2 + δ)))
        (virtualReward σbar δ B x.1 x.2) ∂blockLaw ν ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (C * (B : ℝ) ^ (-(1 / 8) : ℝ) +
        (μ / √(σbar ^ 2 + δ) * y - (μ / √(σbar ^ 2 + δ)) ^ 2 * B / 2))) * ψ y
          ∂gaussianReal 0 (B : ℝ≥0) := by
  set ς : ℝ := √(σbar ^ 2 + δ) with hςdef
  have hς0 : 0 < ς := Real.sqrt_pos.2 hς
  have hςsq : ς ^ 2 = σbar ^ 2 + δ := Real.sq_sqrt hς.le
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hO : MeasurableSet {z | ¬ IsOutlier μ B z} := by
    simp only [IsOutlier, not_lt]
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hψ' : Measurable fun z ↦ ψ (z / ς) := by fun_prop
  -- the law of the virtual reward away from the outliers
  have hle : (virtualLaw ν σbar δ B).restrict {z | ¬ IsOutlier μ B z} ≤
      ENNReal.ofReal (Real.exp (C * (B : ℝ) ^ (-(1 / 8) : ℝ))) •
        gaussianReal (B * μ) (B * (σbar ^ 2 + δ)).toNNReal := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul]
    refine (hdom _ (hs.inter hO) fun z hz ↦ not_lt.1 hz.2).trans ?_
    gcongr
    · rw [add_comm]
      exact Real.add_one_le_exp _
    · exact Set.inter_subset_left
  -- the Gaussian law of the normalised reward
  have hmap : (gaussianReal (B * μ) (B * (σbar ^ 2 + δ)).toNNReal).map (· / ς) =
      (gaussianReal 0 (B : ℝ≥0)).withDensity fun y ↦
        ENNReal.ofReal (Real.exp ((B * (μ / ς) - 0) * (y - (0 + B * (μ / ς)) / 2) /
          (B : ℝ≥0))) := by
    rw [LMLExplore.withDensity_ofReal_exp_gaussianReal 0 (B * (μ / ς))
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hB)), gaussianReal_map_div_const]
    congr 1
    · ring
    · ext
      rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity), NNReal.coe_mk, hςsq,
        NNReal.coe_natCast]
      field_simp
  calc ∫⁻ x, {z | ¬ IsOutlier μ B z}.indicator (fun z ↦ ψ (z / ς))
        (virtualReward σbar δ B x.1 x.2) ∂blockLaw ν
      = ∫⁻ z in {z | ¬ IsOutlier μ B z}, ψ (z / ς) ∂virtualLaw ν σbar δ B := by
        rw [← lintegral_indicator hO, virtualLaw,
          lintegral_map (hψ'.indicator hO) (measurable_virtualReward σbar δ B)]
    _ ≤ ∫⁻ z, ψ (z / ς) ∂(ENNReal.ofReal (Real.exp (C * (B : ℝ) ^ (-(1 / 8) : ℝ))) •
          gaussianReal (B * μ) (B * (σbar ^ 2 + δ)).toNNReal) := lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal (Real.exp (C * (B : ℝ) ^ (-(1 / 8) : ℝ))) *
          ∫⁻ y, ψ y ∂(gaussianReal (B * μ) (B * (σbar ^ 2 + δ)).toNNReal).map (· / ς) := by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hψ (by fun_prop)]
    _ = _ := by
        rw [hmap, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hψ,
          ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun y ↦ ?_
        rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 4
        rw [NNReal.coe_natCast]
        field_simp
        ring

section Run

variable {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Q : Measure (OmegaHalfLine α)}

omit [Fintype α] [Nontrivial α] in
/-- The rank of the arm of the next block is a function of the arms of the past blocks: a function
of the past, of this arm and of its rank is measurable when it is for each arm and each rank. -/
lemma measurable_of_rank [Countable α] {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ}
    {F : ℕ → α → (Fin n → α × ℝ) × β → ℝ≥0∞} (hF : ∀ i a, Measurable (F i a))
    {X : Ω → Fin n → α × ℝ} (hX : Measurable X) {A : Ω → α} (hA : Measurable A)
    {Y : Ω → β} (hY : Measurable Y) :
    Measurable fun ω ↦
      F (pullCount' (𝓞 := Unit) n (fun j ↦ ((), X ω j)) (A ω)) (A ω) (X ω, Y ω) := by
  have h1 : Measurable fun q : (ℕ × α) × ((Fin n → α × ℝ) × β) ↦ F q.1.1 q.1.2 q.2 :=
    measurable_from_prod_countable_right fun q ↦ hF q.1 q.2
  have hH : Measurable fun ω ↦ ((fun j ↦ ((), X ω j) : Hist Unit α ℝ n), A ω) :=
    (Measurable.of_eval fun j ↦ measurable_const.prodMk ((measurable_pi_apply j).comp hX)).prodMk hA
  have h2 : Measurable fun ω ↦ pullCount' (𝓞 := Unit) n (fun j ↦ ((), X ω j)) (A ω) :=
    (measurable_uncurry_pullCount' (𝓞 := Unit) (R := ℝ) n).comp hH
  exact h1.comp ((h2.prodMk hA).prodMk (hX.prodMk hY))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The numbers of requests are the ranks computed from the past requests. -/
lemma requestCounts_eq_rank (M : ℕ → ℕ) (n : ℕ) (k : α)
    (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) :
    requestCounts M p.1.2 n k =
      pullCount' (𝓞 := Unit) n (fun j ↦ ((), requestHist M n p j)) k := by
  rw [requestCounts_eq_pullCount]
  exact pullCount_eq_pullCount' (O := fun _ _ ↦ ()) (R' := requestReward M)

/-- The likelihood ratio of the first `n` requests, with the factors `e` of the blocks, is a
function of these requests. -/
lemma exists_measurable_weight (M : ℕ → ℕ) (e B : ℕ → ℝ) (h : α → ℝ) (n : ℕ) :
    ∃ w : (Fin n → α × ℝ) → ℝ≥0∞, Measurable w ∧ ∀ p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)),
      ENNReal.ofReal (Real.exp (∑ i ∈ range n,
        (e (requestCounts M p.1.2 i (requestArm M i p)) +
          (h (requestArm M i p) * requestReward M i p - h (requestArm M i p) ^ 2 *
            B (requestCounts M p.1.2 i (requestArm M i p)) / 2)))) = w (requestHist M n p) := by
  induction n with
  | zero => exact ⟨fun _ ↦ 1, measurable_const, fun p ↦ by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hwe⟩ := ih
    let F : ℕ → α → (Fin n → α × ℝ) × ℝ → ℝ≥0∞ := fun i a q ↦
      ENNReal.ofReal (Real.exp (e i + (h a * q.2 - h a ^ 2 * B i / 2)))
    have hi : Measurable fun x : Fin (n + 1) → α × ℝ ↦ (fun i ↦ x i.castSucc : Fin n → α × ℝ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have hF := measurable_of_rank (F := F) (fun i a ↦ by fun_prop) hi
      (measurable_pi_apply (Fin.last n)).fst (measurable_pi_apply (Fin.last n)).snd
    refine ⟨_, (hw.comp hi).mul hF, fun p ↦ ?_⟩
    rw [sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, hwe,
      requestCounts_eq_rank M n (requestArm M n p) p]
    rfl

omit [Fintype α] [Nontrivial α] in
/-- The first `n` blocks of a run, reduced to their arms and to their virtual rewards divided by
`ς`, are a measurable function of the data. -/
lemma measurable_reduced [Countable α] (σbar δ : ℝ) (b n : ℕ) :
    Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) n ↦
      (fun i ↦ ((H i).action, runVirtual σbar δ b H i / √(σbar ^ 2 + δ)) : Fin n → α × ℝ) :=
  Measurable.of_eval fun i ↦
    Measurable.prodMk (by fun_prop) ((measurable_runVirtual σbar δ b i).div_const _)

omit [Fintype α] [Nontrivial α] in
/-- The event that none of the first `n` blocks is an outlier. -/
lemma measurableSet_not_isOutlier [Countable α] (σbar δ : ℝ) (b : ℕ) (μ : α → ℝ) (n : ℕ) :
    MeasurableSet {H : Hist Unit α ((ℕ → ℝ) × ℝ) n | ∀ i,
      ¬ IsOutlier (μ (H i).action) (runSize δ b H i) (runVirtual σbar δ b H i)} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  have h1 : Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) n ↦ (runSize δ b H i : ℝ) :=
    (measurable_of_countable fun j ↦ (blockSize δ b j : ℝ)).comp (measurable_blockRank i)
  have h2 := measurable_runVirtual (α := α) σbar δ b i
  have h3 : Measurable fun H : Hist Unit α ((ℕ → ℝ) × ℝ) n ↦ μ (H i).action :=
    (measurable_of_countable μ).comp (by fun_prop)
  simp only [IsOutlier, not_lt]
  exact measurableSet_le (h2.sub (h1.mul h3)).abs ((h1.pow_const _).const_mul 3)

variable [IsProbabilityMeasure Q]

/-- **The arm of the next block** is drawn from the same conditional law in the run and in the
requests: a domination for the first `n` blocks gives one for these blocks and the next arm. -/
lemma lintegral_run_arm_of_le (hQ : IsHalfLinePolicy α Q) {σbar δ : ℝ} {b : ℕ} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] {n : ℕ} {S : Set (Hist Unit α ((ℕ → ℝ) × ℝ) n)} (hS : MeasurableSet S)
    {w : (Fin n → α × ℝ) → ℝ≥0∞} (hw : Measurable w)
    (ih : ∀ φ : (Fin n → α × ℝ) → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, S.indicator (fun H ↦ φ fun i ↦ ((H i).action,
          runVirtual σbar δ b H i / √(σbar ^ 2 + δ))) (IT.hist n ω)
        ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
      ∫⁻ p, w (requestHist (blockLevel δ b) n p) * φ (requestHist (blockLevel δ b) n p) ∂gameLaw Q)
    {φ : (Fin n → α × ℝ) × α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, S.indicator (fun H ↦ φ (fun i ↦ ((H i).action,
        runVirtual σbar δ b H i / √(σbar ^ 2 + δ)), IT.action n ω)) (IT.hist n ω)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
    ∫⁻ p, w (requestHist (blockLevel δ b) n p) *
      φ (requestHist (blockLevel δ b) n p, requestArm (blockLevel δ b) n p) ∂gameLaw Q := by
  set M := blockLevel δ b
  let red : Hist Unit α ((ℕ → ℝ) × ℝ) n → Fin n → α × ℝ := fun H i ↦
    ((H i).action, runVirtual σbar δ b H i / √(σbar ^ 2 + δ))
  have hred : Measurable red := measurable_reduced σbar δ b n
  have hseq := IT.isAlgEnvSeq_trajMeasure (blockFollowTheGame Q σbar δ b)
    (Environment.bandit (blockKernel ν))
  -- the arm in the run
  have h1 := (hseq.hasCondDistrib_action n).lintegral_comp_prodMk_eq_lintegral_lintegral
    (g := fun q ↦ S.indicator (fun H ↦ φ (red H, q.2)) q.1.1) (by
      have h : Measurable fun q : (Hist Unit α ((ℕ → ℝ) × ℝ) n × Unit) × α ↦
          φ (red q.1.1, q.2) := by fun_prop
      exact h.indicator (measurable_fst.fst hS))
  -- the arm in the requests
  have h2 := (hasCondDistrib_of_condDistrib_ae_eq (κ := requestKernel Q M n)
    (aemeasurable_requestHist hQ M n) (aemeasurable_requestArm hQ M n)
      .rfl).lintegral_comp_prodMk_eq_lintegral_lintegral (g := fun q ↦ w q.1 * φ q) (by fun_prop)
  refine h1.trans_le (le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_))
    ((ih _ (hφ.lintegral_kernel_prod_right' (κ := requestKernel Q M n))).trans_eq
      ((lintegral_congr fun p ↦ ?_).trans h2.symm)))
  · by_cases hω : IT.hist n ω ∈ S
    · have hω' : history IT.obs IT.action IT.feedback n ω ∈ S := hω
      simp only [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
      rfl
    · have hω' : history IT.obs IT.action IT.feedback n ω ∉ S := hω
      simp only [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω', lintegral_zero]
  · exact (lintegral_const_mul _ (by fun_prop)).symm

/-- **The reward of the next request** is resampled from its conditional law, in the integral of a
function `G` of the rank of the request, of its arm, of the past requests and of the reward. -/
lemma lintegral_requestReward (hQ : IsHalfLinePolicy α Q) {M : ℕ → ℕ} (hM : Monotone M) {n : ℕ}
    {w : (Fin n → α × ℝ) → ℝ≥0∞} (hw : Measurable w)
    {G : ℕ → α → (Fin n → α × ℝ) × ℝ → ℝ≥0∞} (hG : ∀ i a, Measurable (G i a)) :
    ∫⁻ p, w (requestHist M n p) *
        G (requestCounts M p.1.2 n (requestArm M n p)) (requestArm M n p)
          (requestHist M n p, requestReward M n p) ∂gameLaw Q =
      ∫⁻ p, w (requestHist M n p) *
        ∫⁻ y, G (requestCounts M p.1.2 n (requestArm M n p)) (requestArm M n p)
          (requestHist M n p, y)
            ∂gaussianReal 0 ((M (requestCounts M p.1.2 n (requestArm M n p) + 1) : ℝ≥0) -
              (M (requestCounts M p.1.2 n (requestArm M n p)) : ℝ≥0)) ∂gameLaw Q := by
  let κ₀ : Kernel (α × (α → ℕ)) ℝ := Kernel.ofFunOfCountable fun q ↦
    gaussianReal 0 ((M (q.2 q.1 + 1) : ℝ≥0) - (M (q.2 q.1) : ℝ≥0))
  have : IsMarkovKernel κ₀ := ⟨fun q ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 _))⟩
  have h : Measurable fun q : (α × (α → ℕ)) × ((Fin n → α × ℝ) × ℝ) ↦
      G (q.1.2 q.1.1) q.1.1 q.2 := measurable_from_prod_countable_right fun q ↦ hG (q.2 q.1) q.1
  have h' : Measurable fun q : ((Fin n → α × ℝ) × α × (α → ℕ)) × ℝ ↦
      w q.1.1 * G (q.1.2.2 q.1.2.1) q.1.2.1 (q.1.1, q.2) :=
    (hw.comp measurable_fst.fst).mul
      (h.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
  refine ((hasCondDistrib_requestReward hQ hM n (κ := κ₀.comap Prod.snd measurable_snd)
    fun _ ↦ rfl).lintegral_comp_prodMk_eq_lintegral_lintegral h').trans
      (lintegral_congr fun p ↦ ?_)
  have hm : Measurable fun y ↦ G (requestCounts M p.1.2 n (requestArm M n p)) (requestArm M n p)
      (requestHist M n p, y) := (hG _ _).comp measurable_prodMk_left
  exact Eq.trans rfl (lintegral_const_mul (μ := gaussianReal 0
    ((M (requestCounts M p.1.2 n (requestArm M n p) + 1) : ℝ≥0) -
      (M (requestCounts M p.1.2 n (requestArm M n p)) : ℝ≥0))) (w (requestHist M n p)) hm)

variable {σbar δ C : ℝ} {b : ℕ} {ν : Kernel α ℝ} [IsMarkovKernel ν] {μ : α → ℝ}
  (hς : 0 < σbar ^ 2 + δ) (hB : ∀ i, 1 ≤ blockSize δ b i)
  (hdom : ∀ k, ∀ B : ℕ, 1 ≤ B → ∀ A : Set ℝ, MeasurableSet A →
    A ⊆ {z | |z - B * μ k| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)} →
    virtualLaw (ν k) σbar δ B A ≤ ENNReal.ofReal (1 + C * (B : ℝ) ^ (-(1 / 8) : ℝ)) *
      gaussianReal (B * μ k) (B * (σbar ^ 2 + δ)).toNNReal A)

include hς hB hdom

/-- **One more block of the run** [INC-P017, proof of Lemma `lem:run`, Step 1]: the data of the
block `n` are fresh, and its virtual reward is dominated by `lintegral_blockLaw_le`. -/
lemma lintegral_run_succ_le {n : ℕ} {φ : (Fin (n + 1) → α × ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {red : Hist Unit α ((ℕ → ℝ) × ℝ) n → Fin n → α × ℝ}
    (hred : red = fun H i ↦ ((H i).action, runVirtual σbar δ b H i / √(σbar ^ 2 + δ))) :
    ∫⁻ ω, {H : Hist Unit α ((ℕ → ℝ) × ℝ) (n + 1) | ∀ i, ¬ IsOutlier (μ (H i).action)
        (runSize δ b H i) (runVirtual σbar δ b H i)}.indicator (fun H ↦ φ fun i ↦ ((H i).action,
          runVirtual σbar δ b H i / √(σbar ^ 2 + δ))) (IT.hist (n + 1) ω)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
    ∫⁻ ω, {H : Hist Unit α ((ℕ → ℝ) × ℝ) n | ∀ i, ¬ IsOutlier (μ (H i).action)
        (runSize δ b H i) (runVirtual σbar δ b H i)}.indicator (fun H ↦
          ∫⁻ y, ENNReal.ofReal (Real.exp
            (C * (blockSize δ b (pullCount' (𝓞 := Unit) n (fun j ↦ ((), red H j))
                (IT.action n ω)) : ℝ) ^ (-(1 / 8) : ℝ) +
              (μ (IT.action n ω) / √(σbar ^ 2 + δ) * y -
                (μ (IT.action n ω) / √(σbar ^ 2 + δ)) ^ 2 *
                  blockSize δ b (pullCount' (𝓞 := Unit) n (fun j ↦ ((), red H j))
                    (IT.action n ω)) / 2))) * φ (Fin.snoc (red H) (IT.action n ω, y))
            ∂gaussianReal 0 (blockSize δ b (pullCount' (𝓞 := Unit) n (fun j ↦ ((), red H j))
              (IT.action n ω)) : ℝ≥0)) (IT.hist n ω)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) := by
  have hredm : Measurable red := hred ▸ measurable_reduced σbar δ b n
  set ς : ℝ := √(σbar ^ 2 + δ)
  let S : Set (Hist Unit α ((ℕ → ℝ) × ℝ) n) := {H | ∀ i,
    ¬ IsOutlier (μ (H i).action) (runSize δ b H i) (runVirtual σbar δ b H i)}
  have hS : MeasurableSet S := measurableSet_not_isOutlier σbar δ b μ n
  let θ : ℕ → α → (Fin n → α × ℝ) × ((ℕ → ℝ) × ℝ) → ℝ≥0∞ := fun i a q ↦
    {z | ¬ IsOutlier (μ a) (blockSize δ b i) z}.indicator
      (fun z ↦ φ (Fin.snoc q.1 (a, z / ς))) (virtualReward σbar δ (blockSize δ b i) q.2.1 q.2.2)
  have hθ : ∀ i a, Measurable (θ i a) := fun i a ↦ by
    have hO : MeasurableSet {z | ¬ IsOutlier (μ a) (blockSize δ b i) z} := by
      simp only [IsOutlier, not_lt]
      exact measurableSet_le (by fun_prop) (by fun_prop)
    have h1 : Measurable fun q : (Fin n → α × ℝ) × ℝ ↦ φ (Fin.snoc q.1 (a, q.2 / ς)) :=
      hφ.comp (measurable_snoc.comp (measurable_fst.prodMk
        (measurable_const.prodMk (measurable_snd.div_const ς))))
    exact (h1.indicator (measurable_snd hO)).comp
      (measurable_fst.prodMk ((measurable_virtualReward σbar δ _).comp measurable_snd))
  -- the law of the block
  have h1 := ((IT.isAlgEnvSeq_trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit
    (blockKernel ν))).hasCondDistrib_feedback n).lintegral_comp_prodMk_eq_lintegral_lintegral
    (g := fun q ↦ S.indicator (fun H ↦ θ (pullCount' (𝓞 := Unit) n (fun j ↦ ((), red H j)) q.1.2)
      q.1.2 (red H, q.2)) q.1.1.1)
    ((measurable_of_rank hθ (hredm.comp measurable_fst.fst.fst) measurable_fst.snd
      measurable_snd).indicator (measurable_fst.fst.fst hS))
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_))
    (h1.trans_le (lintegral_mono fun ω ↦ ?_))
  · classical
    -- the history with one more block
    have hr : (fun i ↦ ((IT.hist (n + 1) ω i).action,
        runVirtual σbar δ b (IT.hist (n + 1) ω) i / ς) : Fin (n + 1) → α × ℝ) =
        Fin.snoc (red (IT.hist n ω)) (IT.action n ω, virtualReward σbar δ (blockSize δ b
          (pullCount' n (IT.hist n ω) (IT.action n ω))) (IT.feedback n ω).1
            (IT.feedback n ω).2 / ς) := by
      subst hred
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl
    have hm : (∀ i, ¬ IsOutlier (μ (IT.hist (n + 1) ω i).action)
        (runSize δ b (IT.hist (n + 1) ω) i) (runVirtual σbar δ b (IT.hist (n + 1) ω) i)) ↔
        IT.hist n ω ∈ S ∧ ¬ IsOutlier (μ (IT.action n ω)) (blockSize δ b
          (pullCount' n (IT.hist n ω) (IT.action n ω))) (virtualReward σbar δ (blockSize δ b
            (pullCount' n (IT.hist n ω) (IT.action n ω))) (IT.feedback n ω).1
              (IT.feedback n ω).2) := Fin.forall_fin_succ'
    have hk : pullCount' (𝓞 := Unit) n (fun j ↦ ((), red (IT.hist n ω) j)) (IT.action n ω) =
        pullCount' n (IT.hist n ω) (IT.action n ω) := by
      subst hred
      rfl
    change _ = S.indicator _ (IT.hist n ω)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, hr, hk, θ, ite_and]
  · by_cases hω : IT.hist n ω ∈ S
    · have hω' : history IT.obs IT.action IT.feedback n ω ∈ S := hω
      rw [Set.indicator_of_mem hω]
      simp only [Set.indicator_of_mem hω']
      exact lintegral_blockLaw_le hς (hB _) (hdom _ _ (hB _)) (hφ.comp
        (measurable_snoc.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    · have hω' : history IT.obs IT.action IT.feedback n ω ∉ S := hω
      simp only [Set.indicator_of_notMem hω', lintegral_zero, zero_le]

/-- **Domination of the first `n` blocks** [INC-P017, proof of Lemma `lem:run`, Step 1]: when none
of them is an outlier, the arms and the normalised virtual rewards of the first `n` blocks have at
most the law of the first `n` requests of `Q`, times the likelihood ratio of the instance `μ / ς`
and the factors `exp(C B^{-1/8})` of the blocks. -/
lemma lintegral_run_le (hQ : IsHalfLinePolicy α Q) (n : ℕ) {φ : (Fin n → α × ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω, {H : Hist Unit α ((ℕ → ℝ) × ℝ) n | ∀ i, ¬ IsOutlier (μ (H i).action) (runSize δ b H i)
        (runVirtual σbar δ b H i)}.indicator (fun H ↦ φ fun i ↦ ((H i).action,
          runVirtual σbar δ b H i / √(σbar ^ 2 + δ))) (IT.hist n ω)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
    ∫⁻ p, ENNReal.ofReal (Real.exp (∑ i ∈ range n,
        (C * (blockSize δ b (requestCounts (blockLevel δ b) p.1.2 i
            (requestArm (blockLevel δ b) i p)) : ℝ) ^ (-(1 / 8) : ℝ) +
          (μ (requestArm (blockLevel δ b) i p) / √(σbar ^ 2 + δ) *
              requestReward (blockLevel δ b) i p -
            (μ (requestArm (blockLevel δ b) i p) / √(σbar ^ 2 + δ)) ^ 2 *
              blockSize δ b (requestCounts (blockLevel δ b) p.1.2 i
                (requestArm (blockLevel δ b) i p)) / 2)))) *
      φ (requestHist (blockLevel δ b) n p) ∂gameLaw Q := by
  induction n with
  | zero =>
    have h : ∀ x : Fin 0 → α × ℝ, φ x = φ default := fun x ↦ congrArg φ (Subsingleton.elim _ _)
    simp only [h, range_zero, sum_empty, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      lintegral_const, measure_univ, mul_one]
    refine (lintegral_mono fun ω ↦ Set.indicator_le_self _ _ _).trans_eq ?_
    simp
  | succ n ih =>
    set M := blockLevel δ b
    set ς : ℝ := √(σbar ^ 2 + δ)
    obtain ⟨w, hw, hwe⟩ := exists_measurable_weight M
      (fun i ↦ C * (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ)) (fun i ↦ (blockSize δ b i : ℝ))
      (fun k ↦ μ k / ς) n
    let F : ℕ → α → (Fin n → α × ℝ) × ℝ → ℝ≥0∞ := fun i a q ↦ ENNReal.ofReal (Real.exp
      (C * (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ) + (μ a / ς * q.2 -
        (μ a / ς) ^ 2 * blockSize δ b i / 2))) * φ (Fin.snoc q.1 (a, q.2))
    have hF : ∀ i a, Measurable (F i a) := fun i a ↦ Measurable.mul (by fun_prop)
      (hφ.comp (measurable_snoc.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))))
    let J : ℕ → α → (Fin n → α × ℝ) × Unit → ℝ≥0∞ := fun i a q ↦
      ∫⁻ y, F i a (q.1, y) ∂gaussianReal 0 (blockSize δ b i : ℝ≥0)
    have hJm : ∀ i a, Measurable (J i a) := fun i a ↦
      (hF i a).lintegral_prod_right'.comp measurable_fst
    have hJ : Measurable fun q : (Fin n → α × ℝ) × α ↦
        J (pullCount' (𝓞 := Unit) n (fun j ↦ ((), q.1 j)) q.2) q.2 (q.1, ()) :=
      measurable_of_rank hJm measurable_fst measurable_snd measurable_const
    refine (lintegral_run_succ_le hς hB hdom hφ rfl).trans
      ((lintegral_run_arm_of_le hQ (measurableSet_not_isOutlier σbar δ b μ n) hw
        (fun φ hφ ↦ (ih hφ).trans_eq (lintegral_congr fun p ↦ congrArg (· * _) (hwe p)))
          hJ).trans_eq ?_)
    have hv : ∀ i, (blockSize δ b i : ℝ≥0) = (M (i + 1) : ℝ≥0) - (M i : ℝ≥0) := fun i ↦
      Nat.cast_tsub _ _
    simp only [J, ← requestCounts_eq_rank, hv]
    refine (lintegral_requestReward hQ (monotone_blockLevel δ b) hw hF).symm.trans
      (lintegral_congr fun p ↦ ?_)
    have hr : requestHist M (n + 1) p =
        Fin.snoc (requestHist M n p) (requestArm M n p, requestReward M n p) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl
    rw [sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, hr, mul_assoc]
    exact congrArg (· * _) (hwe p).symm

/-- **Domination of the first `n` blocks and of the next arm** [INC-P017, proof of Lemma `lem:run`,
Step 1], with the likelihood ratio of the first `n + 1` requests and one constant for the factors of
all the blocks. -/
lemma lintegral_run_arm_le (hQ : IsHalfLinePolicy α Q) {D : ℝ}
    (hD : ∀ N, ∑ i ∈ range N, C * (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ) ≤ D)
    (n : ℕ) {φ : (Fin n → α × ℝ) × α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, {H : Hist Unit α ((ℕ → ℝ) × ℝ) n | ∀ i, ¬ IsOutlier (μ (H i).action) (runSize δ b H i)
        (runVirtual σbar δ b H i)}.indicator (fun H ↦ φ (fun i ↦ ((H i).action,
          runVirtual σbar δ b H i / √(σbar ^ 2 + δ)), IT.action n ω)) (IT.hist n ω)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
    ENNReal.ofReal (Real.exp (Fintype.card α * D)) *
      ∫⁻ p, ENNReal.ofReal (Real.exp (∑ k, (μ k / √(σbar ^ 2 + δ) *
          extendedArm p k (blockLevel δ b (requestCounts (blockLevel δ b) p.1.2 (n + 1) k)) -
            (μ k / √(σbar ^ 2 + δ)) ^ 2 *
              blockLevel δ b (requestCounts (blockLevel δ b) p.1.2 (n + 1) k) / 2))) *
        φ (requestHist (blockLevel δ b) n p, requestArm (blockLevel δ b) n p) ∂gameLaw Q := by
  set M := blockLevel δ b
  set ς : ℝ := √(σbar ^ 2 + δ)
  let e : ℕ → ℝ := fun i ↦ C * (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ)
  let h : α → ℝ := fun k ↦ μ k / ς
  obtain ⟨w, hw, hwe⟩ := exists_measurable_weight M e (fun i ↦ (blockSize δ b i : ℝ)) h n
  let G : ℕ → α → (Fin n → α × ℝ) × ℝ → ℝ≥0∞ := fun i a q ↦
    ENNReal.ofReal (Real.exp (h a * q.2 - h a ^ 2 * blockSize δ b i / 2)) * φ (q.1, a)
  have hG : ∀ i a, Measurable (G i a) := fun i a ↦ Measurable.mul (by fun_prop)
    (hφ.comp (measurable_fst.prodMk measurable_const))
  have hv : ∀ i, (M (i + 1) : ℝ≥0) - (M i : ℝ≥0) = (blockSize δ b i : ℝ≥0) := fun i ↦
    (Nat.cast_tsub _ _).symm
  -- the likelihood ratio of one reward has mean one
  have hone : ∀ i a x, ∫⁻ y, G i a (x, y) ∂gaussianReal 0 (blockSize δ b i : ℝ≥0) = φ (x, a) :=
    fun i a x ↦ by
      have h1 : ∀ y : ℝ, ENNReal.ofReal (Real.exp (h a * y - h a ^ 2 * blockSize δ b i / 2)) =
          ENNReal.ofReal (Real.exp (h a * y)) *
            ENNReal.ofReal (Real.exp (-(h a ^ 2 * blockSize δ b i / 2))) := fun y ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
      simp only [G, h1]
      rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop),
        LMLExplore.lintegral_ofReal_exp_mul_gaussianReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, NNReal.coe_natCast]
      have : 0 * h a + blockSize δ b i * h a ^ 2 / 2 + -(h a ^ 2 * blockSize δ b i / 2) = 0 := by
        ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine (lintegral_run_arm_of_le hQ (measurableSet_not_isOutlier σbar δ b μ n) hw
    (fun φ hφ ↦ (lintegral_run_le hς hB hdom hQ n hφ).trans_eq
      (lintegral_congr fun p ↦ congrArg (· * _) (hwe p))) hφ).trans ?_
  have hreq := lintegral_requestReward hQ (monotone_blockLevel δ b) hw hG
  simp only [hv, M, hone] at hreq
  rw [← hreq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_extendedArm_clock hQ, Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem]
    with p hX hτ
  have hY0 : ∀ k, extendedArm p k 0 = 0 := fun k ↦ by
    have := hX k 0
    simpa [hτ.1, hτ.2.2.1] using this
  -- the factors of the blocks
  have hfac : ∑ i ∈ range n, e (requestCounts M p.1.2 i (requestArm M i p)) ≤
      Fintype.card α * D := by
    have := Incognita.P001.sum_range_lengths_eq (requestArm M) p
      (fun _ j ↦ ∑ l ∈ range j, e l) (by simp) n
    simp only [← requestCounts_eq_pullCount, sum_range_succ, add_sub_cancel_left] at this
    rw [this]
    refine (sum_le_sum fun k _ ↦ hD (requestCounts M p.1.2 n k)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  -- the likelihood ratios telescope
  have hlik : ∑ i ∈ range (n + 1), (h (requestArm M i p) * requestReward M i p -
      h (requestArm M i p) ^ 2 * blockSize δ b (requestCounts M p.1.2 i (requestArm M i p)) / 2) =
      ∑ k, (h k * extendedArm p k (M (requestCounts M p.1.2 (n + 1) k)) -
        h k ^ 2 * M (requestCounts M p.1.2 (n + 1) k) / 2) := by
    have := Incognita.P001.sum_range_lengths_eq (requestArm M) p
      (fun k j ↦ h k * extendedArm p k (M j) - h k ^ 2 * M j / 2)
      (by simp [M, blockLevel, hY0]) (n + 1)
    simp only [← requestCounts_eq_pullCount] at this
    rw [← this]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [cast_blockSize, requestReward]
    ring
  rw [← hwe, ← mul_assoc, ← mul_assoc]
  gcongr ?_ * _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← hlik, sum_range_succ, sum_add_distrib]
  linarith

end Run

end Incognita.P017
