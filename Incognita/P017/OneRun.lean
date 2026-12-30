/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.RunLaw
public import Incognita.P017.VirtualReward

/-! # P017, `lem:run`: the regret of a run before the first outlier

The proof of the frozen statement `Incognita.Statements.P017.one_run` [INC-P017, Lemma `lem:run`],
with the paper's argument.

* Step 1 (`lintegral_run_arm_le`, in `Incognita.P017.RunLaw`): before
  the first outlier, the run is dominated by the requests of `Q`, with the likelihood ratio of the
  instance.
* Step 2 (`Incognita.P017.BlockLevels`): the pulls of an arm exceed its clock by a factor `1 + δ`
  and one first block (`earlyPulls_le`, `sum_level_sub_le`).
* Step 3: the likelihood ratio at the time of a request that begins before the round `T` can be
  replaced by the likelihood ratio at the time `T` (`lintegral_request_eq`), which gives the risk of
  `Q` at the time `T` (`lintegral_earlyPulls_le`).

## Main statements

* `Incognita.P017.one_run` [INC-P017, Lemma `lem:run`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Regret

variable {α : Type*} [Fintype α] [Nontrivial α]

/-- **Optional sampling on an event**: `lintegral_likelihoodAt_stopped` for a function of the past
of `θ` that vanishes almost surely when `θ > T`. -/
lemma lintegral_likelihoodAt_stopped_of_eq_zero [DecidableEq α] {Q : Measure (OmegaHalfLine α)}
    (hQ : IsHalfLinePolicy α Q) (h : α → ℝ) {θ : OmegaHalfLine α → ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (θ ω : WithTop ℝ≥0)) {T T' : ℝ≥0} (hT : ∀ᵐ ω ∂Q, θ ω ≤ T') (hTT' : T ≤ T')
    {f : OmegaHalfLine α → ℝ≥0∞} (hf : Measurable[hθ.measurableSpace] f)
    (h0 : ∀ᵐ ω ∂Q, T < θ ω → f ω = 0) :
    ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (θ ω) ω) * f ω ∂Q =
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt h T ω) * f ω ∂Q := by
  have hc := isStoppingTime_const ((halfLineFiltration α).rightCont.nullAugment Q) T
  -- `f` is known at the time `T`
  have key : ∀ s : Set ℝ≥0∞, MeasurableSet s → 0 ∉ s →
      MeasurableSet[(halfLineFiltration α).rightCont.nullAugment Q T] (f ⁻¹' s) := fun s hs h0s ↦ by
    have h := (hf hs).2 T
    rw [Filtration.nullAugment_apply] at h ⊢
    refine EventuallyMeasurableSet.congr h ?_
    filter_upwards [h0] with ω hω
    change f ω ∈ s ↔ f ω ∈ s ∧ (θ ω : WithTop ℝ≥0) ≤ T
    refine iff_self_and.2 fun hs ↦ WithTop.coe_le_coe.2 (not_lt.1 fun hlt ↦ h0s ?_)
    rwa [← hω hlt]
  have hf' : Measurable[hc.measurableSpace] f := fun s hs ↦ by
    rw [IsStoppingTime.measurableSpace_const]
    by_cases h0s : 0 ∈ s
    · rw [← compl_compl s, Set.preimage_compl]
      exact (key _ hs.compl fun h ↦ h h0s).compl
    · exact key s hs h0s
  exact (lintegral_likelihoodAt_stopped hQ h hθ hT hf).trans
    (lintegral_likelihoodAt_stopped hQ h (θ := fun _ ↦ T) hc (ae_of_all _ fun _ ↦ hTT') hf').symm

variable [LinearOrder α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Q : Measure (OmegaHalfLine α)}

/-- **One request** [INC-P017, proof of Lemma `lem:run`, Step 3]: against a function of the numbers
of the past requests and of the arm of the request `n`, which vanishes when the block `n` does not
begin before the round `T`, the likelihood ratio of the first `n + 1` requests can be replaced by
the likelihood ratio of the anytime game at the time `T`. -/
lemma lintegral_request_eq (hQ : IsHalfLinePolicy α Q) {δ : ℝ} {b : ℕ} (h : α → ℝ) (T n : ℕ)
    {f : (α → ℕ) × α → ℝ≥0∞} (hf : ∀ c a,
      T ≤ ∑ j, ∑ l ∈ range (c j), blockLength δ (blockSize δ b l) → f (c, a) = 0) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (∑ k, (h k *
        extendedArm p k (blockLevel δ b (requestCounts (blockLevel δ b) p.1.2 (n + 1) k)) -
          h k ^ 2 * blockLevel δ b (requestCounts (blockLevel δ b) p.1.2 (n + 1) k) / 2))) *
        f (requestCounts (blockLevel δ b) p.1.2 n, requestArm (blockLevel δ b) n p) ∂gameLaw Q =
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) *
        f (requestCounts (blockLevel δ b) ω.2 n,
          nextArm (blockLevel δ b) (requestCounts (blockLevel δ b) ω.2 n) ω.2) ∂Q := by
  have hM := monotone_blockLevel δ b
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  have hθ := isStoppingTime_requestTime hclk hM n
  have hfm := (measurable_of_countable f).comp (measurable_request_of_le hclk hM (le_refl n))
  refine (lintegral_exp_extendedArm_mul hQ hM n h hθ hfm).trans
    (lintegral_likelihoodAt_stopped_of_eq_zero hQ h hθ (T := T)
      (T' := T + ∑ _k : α, (blockLevel δ b n : ℝ≥0)) ?_ (le_add_of_nonneg_right zero_le) hfm ?_)
  · filter_upwards [hclk] with ω hω
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    refine (requestTime_le_sum hω _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [NNReal.coe_natCast]
    refine Nat.cast_le.2 (hM ?_)
    exact (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans_eq
      (sum_requestCounts (blockLevel δ b) ω.2 n)
  · filter_upwards [hclk] with ω hω hlt
    refine hf _ _ ?_
    have h1 := requestTime_le_sum_blockLength (δ := δ) (b := b) hω
      (requestCounts (blockLevel δ b) ω.2 n)
    have h2 : (T : ℝ) <
        requestTime (blockLevel δ b) (requestCounts (blockLevel δ b) ω.2 n) ω.2 := by
      exact_mod_cast hlt
    exact_mod_cast (h2.trans_le h1).le

variable [IsProbabilityMeasure Q]

/-- **The pulls of an arm before the first outlier, in the anytime game** [INC-P017, proof of Lemma
`lem:run`, (`eq:blockgauss`) and Step 3]. -/
lemma lintegral_earlyPulls_le (hQ : IsHalfLinePolicy α Q) {σbar δ C D : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {b : ℕ} (hb : 2 / δ ^ 2 ≤ b) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    {μ : α → ℝ}
    (hdom : ∀ k, ∀ B : ℕ, 1 ≤ B → ∀ A : Set ℝ, MeasurableSet A →
      A ⊆ {z | |z - B * μ k| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)} →
      virtualLaw (ν k) σbar δ B A ≤ ENNReal.ofReal (1 + C * (B : ℝ) ^ (-(1 / 8) : ℝ)) *
        gaussianReal (B * μ k) (B * (σbar ^ 2 + δ)).toNNReal A)
    (hD : ∀ N, ∑ i ∈ range N, C * (blockSize δ b i : ℝ) ^ (-(1 / 8) : ℝ) ≤ D) (k : α) (T : ℕ) :
    ∫⁻ ω, (earlyPulls σbar δ b μ k T (IT.hist T ω) : ℝ≥0∞)
      ∂(trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))) ≤
    ENNReal.ofReal ((1 + 3 * δ) * Real.exp (Fintype.card α * D)) *
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt (fun k ↦ μ k / √(σbar ^ 2 + δ)) (T : ℝ≥0) ω) *
        ENNReal.ofReal ((1 + δ) * ω.2 (T : ℝ≥0) k + b) ∂Q := by
  have hδ0 := hδ.1
  have hς : 0 < σbar ^ 2 + δ := by positivity
  have hb1 : 1 ≤ b := by
    have := one_le_blockSize hδ hb 0
    rwa [blockSize_zero] at this
  have hM := monotone_blockLevel δ b
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  set M := blockLevel δ b
  set h : α → ℝ := fun k ↦ μ k / √(σbar ^ 2 + δ)
  set P := trajMeasure (blockFollowTheGame Q σbar δ b) (Environment.bandit (blockKernel ν))
  -- the size of the block, if it is a block of `k` that begins before the round `T`
  let f : (α → ℕ) × α → ℝ≥0∞ := fun q ↦
    if q.2 = k ∧ ∑ j, ∑ l ∈ range (q.1 j), blockLength δ (blockSize δ b l) < T
      then (blockSize δ b (q.1 q.2) : ℝ≥0∞) else 0
  let g : ℕ → OmegaHalfLine α → ℝ≥0∞ := fun n ω ↦
    f (requestCounts M ω.2 n, nextArm M (requestCounts M ω.2 n) ω.2)
  let φ : ∀ n, (Fin n → α × ℝ) × α → ℝ≥0∞ := fun n q ↦
    f (fun j ↦ pullCount' (𝓞 := Unit) n (fun i ↦ ((), q.1 i)) j, q.2)
  have hφ : ∀ n, Measurable (φ n) := fun n ↦ by
    refine (measurable_of_countable f).comp (Measurable.prodMk (Measurable.of_eval fun j ↦ ?_)
      measurable_snd)
    exact (measurable_uncurry_pullCount' (𝓞 := Unit) (R := ℝ) n).comp
      (f := fun q : (Fin n → α × ℝ) × α ↦ ((fun i ↦ ((), q.1 i) : Hist Unit α ℝ n), j))
        (by fun_prop)
  let ind : ℕ → (ℕ → Round Unit α ((ℕ → ℝ) × ℝ)) → ℝ≥0∞ := fun n ω ↦
    {H : Hist Unit α ((ℕ → ℝ) × ℝ) n | ∀ i, ¬ IsOutlier (μ (H i).action) (runSize δ b H i)
      (runVirtual σbar δ b H i)}.indicator (fun H ↦ φ n (fun i ↦ ((H i).action,
        runVirtual σbar δ b H i / √(σbar ^ 2 + δ)), IT.action n ω)) (IT.hist n ω)
  have hind : ∀ n, Measurable (ind n) := fun n ↦
    ((hφ n).comp (((measurable_reduced σbar δ b n).comp (IT.measurable_hist n)).prodMk
      (IT.measurable_action n))).indicator
        (IT.measurable_hist n (measurableSet_not_isOutlier σbar δ b μ n))
  -- each block
  have hterm : ∀ n, ∫⁻ ω, ind n ω ∂P ≤ ENNReal.ofReal (Real.exp (Fintype.card α * D)) *
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) * g n ω ∂Q := fun n ↦ by
    refine (lintegral_run_arm_le hς (one_le_blockSize hδ hb) hdom hQ hD n (hφ n)).trans_eq ?_
    have hreq := lintegral_request_eq hQ (δ := δ) (b := b) h T n (f := f)
      fun c a hT ↦ ite_eq_right fun hc ↦ absurd hc.2 hT.not_gt
    refine congrArg _ ((lintegral_congr fun p ↦ ?_).trans hreq)
    simp only [φ, ← requestCounts_eq_rank]
    rfl
  -- the blocks of `k` that begin before the round `T`
  have hpath : ∀ᵐ ω ∂Q, ∑ n ∈ range T, g n ω ≤
      ENNReal.ofReal ((1 + δ) * ω.2 (T : ℝ≥0) k + b) := by
    filter_upwards [hclk] with ω hω
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (sum_level_sub_le hδ0 hb1 hω T k T))
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ?_]
    · refine sum_congr rfl fun n _ ↦ ?_
      by_cases hk : nextArm M (requestCounts M ω.2 n) ω.2 = k
      · have hc : requestCounts M ω.2 (n + 1) k = requestCounts M ω.2 n k + 1 := by
          simp [requestCounts, hk]
        simp only [g, f, hk, true_and]
        split_ifs
        · rw [hc, ← cast_blockSize, ENNReal.ofReal_natCast]
        · rw [ENNReal.ofReal_zero]
      · have hc : requestCounts M ω.2 (n + 1) k = requestCounts M ω.2 n k := by
          simp [requestCounts, Pi.single_eq_of_ne (Ne.symm hk)]
        simp only [g, f, hk, false_and, ite_false]
        split_ifs
        · rw [hc, sub_self, ENNReal.ofReal_zero]
        · rw [ENNReal.ofReal_zero]
    · split_ifs
      · exact sub_nonneg.2 (Nat.cast_le.2 (hM (requestCounts_mono M ω.2 n.le_succ k)))
      · exact le_rfl
  have hgm : ∀ n, AEMeasurable (g n) Q := fun n ↦ NullMeasurable.aemeasurable fun s hs ↦
    (isStoppingTime_requestTime hclk hM n).measurableSpace_le _ (((measurable_of_countable f).comp
      (measurable_request_of_le hclk hM (le_refl n))) hs)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 + 3 * δ) * ∑ n ∈ range T, ind n ω ∂P :=
        lintegral_mono fun ω ↦ earlyPulls_le hδ hb μ k T ω
    _ = ENNReal.ofReal (1 + 3 * δ) * ∑ n ∈ range T, ∫⁻ ω, ind n ω ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun n _ ↦ hind n]
    _ ≤ ENNReal.ofReal (1 + 3 * δ) * ∑ n ∈ range T,
        ENNReal.ofReal (Real.exp (Fintype.card α * D)) *
          ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) * g n ω ∂Q := by
        gcongr with n
        exact hterm n
    _ = ENNReal.ofReal ((1 + 3 * δ) * Real.exp (Fintype.card α * D)) *
        ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) * ∑ n ∈ range T, g n ω ∂Q := by
        rw [← mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        simp only [mul_sum]
        rw [← mul_sum, lintegral_finsetSum' (f := fun n ω ↦
          ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) * g n ω) _ fun n _ ↦
            (measurable_ofReal_likelihoodAt' h _).aemeasurable.mul (hgm n)]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        exact lintegral_mono_ae (hpath.mono fun ω hω ↦ mul_le_mul_right hω _)

end Regret

/-- [INC-P017, Lemma `lem:run`] The regret of a run of `Block-follow-the-game` before the first
outlier: the frozen statement `Incognita.Statements.P017.one_run`. -/
theorem one_run
    {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {a b σbar σp δ : ℝ} (hσ : 0 < σbar) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 / δ ^ 2 ≤ m → ∀ r : ℕ,
      ∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α))
        [MeasureTheory.IsProbabilityMeasure Q],
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q →
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
          Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValue α →
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
      (∀ k, ν k ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp) →
      ∀ T : ℕ, 1 ≤ T →
        ∑ k, ENNReal.ofReal (Bandits.gap ν k) *
            ∫⁻ ω, (Incognita.StochasticBandits.LimitGame.earlyPulls σbar δ (2 ^ r * m)
                (fun j ↦ ∫ x, x ∂(ν j)) k T (Learning.IT.hist T ω) : ENNReal)
              ∂(Learning.trajMeasure
                (Incognita.StochasticBandits.LimitGame.blockFollowTheGame Q σbar δ (2 ^ r * m))
                (Learning.Environment.bandit
                  (Incognita.StochasticBandits.LimitGame.blockKernel ν))) ≤
          ENNReal.ofReal ((1 + 3 * δ) *
              Real.exp (C * ((2 : ℝ) ^ r * m) ^ (-(1 / 8) : ℝ))) *
            (ENNReal.ofReal ((1 + δ) * Real.sqrt (σbar ^ 2 + δ)) *
                Incognita.StochasticBandits.LimitGame.anytimeValue α *
                ENNReal.ofReal (Real.sqrt T) +
              ENNReal.ofReal ((2 : ℝ) ^ r * m * ∑ k, Bandits.gap ν k)) := by
  obtain ⟨C₀, hC₀, hdom⟩ := virtual_domination (a := a) (b := b) (σp := σp) hσ hδ
  obtain ⟨Cs, hCs, hsum⟩ := exists_sum_rpow_blockSize_le hδ.1
  have hδ0 := hδ.1
  refine ⟨Fintype.card α * (C₀ * Cs), by positivity, fun m hm r Q _ hQ hmin ν _ hν T hT ↦ ?_⟩
  set B : ℕ := 2 ^ r * m with hBdef
  have hBcast : (2 : ℝ) ^ r * m = B := by rw [hBdef]; push_cast; rfl
  have hB : 2 / δ ^ 2 ≤ (B : ℝ) := by
    rw [← hBcast]
    exact hm.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  have hB1 : 1 ≤ B := by
    have := one_le_blockSize hδ hB 0
    rwa [blockSize_zero] at this
  set μ : α → ℝ := fun j ↦ ∫ x, x ∂(ν j)
  set ς : ℝ := √(σbar ^ 2 + δ)
  have hς : 0 < ς := Real.sqrt_pos.2 (by positivity)
  let h : α → ℝ := fun k ↦ μ k / ς
  have hgap : ∀ k, 0 ≤ Bandits.gap ν k := fun k ↦ Bandits.gap_nonneg
  have hgapς : ∀ k, Bandits.gap ν k = ς * ((⨆ i, h i) - h k) := fun k ↦ by
    have h1 : ∀ i, (ν i)[id] = μ i := fun i ↦ rfl
    simp only [Bandits.gap, h, h1, mul_sub, Real.mul_iSup_of_nonneg hς.le,
      mul_div_cancel₀ _ hς.ne']
  have hD : ∀ N, ∑ i ∈ range N, C₀ * (blockSize δ B i : ℝ) ^ (-(1 / 8) : ℝ) ≤
      C₀ * Cs * (B : ℝ) ^ (-(1 / 8) : ℝ) := fun N ↦ by
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum B hB1 N) hC₀.le
  have hk := lintegral_earlyPulls_le hQ (σbar := σbar) hδ hB (ν := ν) (μ := μ)
    (fun k ↦ hdom (ν k) (hν k)) hD
  have hexp : (Fintype.card α : ℝ) * (C₀ * Cs * (B : ℝ) ^ (-(1 / 8) : ℝ)) =
      Fintype.card α * (C₀ * Cs) * (B : ℝ) ^ (-(1 / 8) : ℝ) := by ring
  rw [hexp] at hk
  rw [hBcast]
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  have hmeas : ∀ k, Measurable fun ω : OmegaHalfLine α ↦
      ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) *
        ENNReal.ofReal ((1 + δ) * ω.2 (T : ℝ≥0) k + B) := fun k ↦
    (measurable_ofReal_likelihoodAt' h _).mul
      (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop)))
  -- the regret of the clocks at the time `T`
  have hloss : ∀ᵐ ω ∂Q, ∑ k, ENNReal.ofReal (Bandits.gap ν k) *
      (ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) *
        ENNReal.ofReal ((1 + δ) * ω.2 (T : ℝ≥0) k + B)) ≤
      ENNReal.ofReal ((1 + δ) * ς) *
          ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω * lossAt h (T : ℝ≥0) ω) +
        ENNReal.ofReal (B * ∑ k, Bandits.gap ν k) *
          ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) := by
    filter_upwards [hclk] with ω hω
    have hl : 0 ≤ likelihoodAt h (T : ℝ≥0) ω := (Real.exp_pos _).le
    have hpos : ∀ k, 0 ≤ (1 + δ) * ω.2 (T : ℝ≥0) k + B := fun k ↦ by
      have := clock_nonneg hω (T : ℝ≥0) k
      positivity
    simp only [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul (hgap _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hgap k) (mul_nonneg hl (hpos k)),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _ ↦ hgap k))]
    refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans ENNReal.ofReal_add_le
    simp only [lossAt, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hgapς]
    ring
  -- the risk at the time `T`
  have hrisk : riskAt Q h (T : ℝ≥0) ≤ anytimeValue α * ENNReal.ofReal √T := by
    have hT0 : (0 : ℝ≥0) < T := by exact_mod_cast hT
    have hs : ENNReal.ofReal √((T : ℝ≥0) : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hT0))).ne'
    rw [← NNReal.coe_natCast, ← ENNReal.div_le_iff hs ENNReal.ofReal_ne_top, ← hmin]
    exact le_iSup₂_of_le (T : ℝ≥0) hT0 (le_iSup (fun h : α → ℝ ↦
      riskAt Q h (T : ℝ≥0) / ENNReal.ofReal √((T : ℝ≥0) : ℝ)) h)
  calc _ ≤ ∑ k, ENNReal.ofReal (Bandits.gap ν k) *
        (ENNReal.ofReal ((1 + 3 * δ) * Real.exp (Fintype.card α * (C₀ * Cs) *
          (B : ℝ) ^ (-(1 / 8) : ℝ))) * ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) *
            ENNReal.ofReal ((1 + δ) * ω.2 (T : ℝ≥0) k + B) ∂Q) :=
        sum_le_sum fun k _ ↦ mul_le_mul_right (hk k T) _
    _ = ENNReal.ofReal ((1 + 3 * δ) * Real.exp (Fintype.card α * (C₀ * Cs) *
          (B : ℝ) ^ (-(1 / 8) : ℝ))) * ∫⁻ ω, ∑ k, ENNReal.ofReal (Bandits.gap ν k) *
            (ENNReal.ofReal (likelihoodAt h (T : ℝ≥0) ω) *
              ENNReal.ofReal ((1 + δ) * ω.2 (T : ℝ≥0) k + B)) ∂Q := by
        rw [lintegral_finsetSum _ fun k _ ↦ (hmeas k).const_mul _, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_const_mul _ (hmeas k), mul_left_comm]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        refine (lintegral_mono_ae hloss).trans ?_
        rw [lintegral_add_right _ ((measurable_ofReal_likelihoodAt' h _).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_likelihoodAt_halfLine hQ,
          mul_one, mul_assoc]
        gcongr
        exact hrisk

end Incognita.P017
