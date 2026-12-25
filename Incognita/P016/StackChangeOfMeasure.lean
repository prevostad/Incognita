/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Kernel.Pi
public import Incognita.P000.ChangeOfMeasure
public import Incognita.P003.PriorGame
public import Incognita.P010.StackModel
public import Incognita.TransferBandits.LMLHistory
public import Incognita.TransferBandits.PriorData
public import Incognita.TransferBandits.SourceLaw

/-! # P016: the change of measure on the target stacks, for fixed prior data

The step of the proof of [INC-P016, Lemma `lem:change`] that concerns the target stacks. For fixed
prior data and randomisation the learner is a deterministic strategy of a prior game
[INC-P003, def:prior-game], so its numbers of pulls form a size rule, and the density of the law of
the values read is that of [INC-P003, lem:source-law] (`sourceLaw_eq_withDensity`): this replaces
the induction on the rounds of the paper.

## Main statements

* `sourceLaw_eq_withDensity_prod`: the density of the source data when every `ν'_k ≪ ν̃'_k`.
* `infinitePi_stackHist_change`: for two bandits that differ at `a` only, the probability that the
  history is in `F` and that `∏_{i < N_a(T)} e^{llr(X_{a,i})} ≤ w` is at most `w` times the
  probability of `F` under the second bandit.
* `measurable_priorStackHist`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

variable {α : Type*} [MeasurableSpace α]

/-- A finite product of densities is at most the exponential of the sum of their logarithms:
`Incognita.P000.prod_mul_ofReal_exp_neg_sum_log_le_one` with the exponential on the other side. -/
lemma prod_le_ofReal_exp_sum_log {ι : Type*} (s : Finset ι) {x : ι → ℝ≥0∞}
    (hx : ∀ i ∈ s, x i < ∞) :
    ∏ i ∈ s, x i ≤ ENNReal.ofReal (Real.exp (∑ i ∈ s, Real.log (x i).toReal)) := by
  have h := P000.prod_mul_ofReal_exp_neg_sum_log_le_one s hx
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← div_eq_mul_inv] at h
  simpa using (ENNReal.div_le_iff (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 h

/-- [INC-P003, lem:source-law] for `ν'_k ≪ ν̃'_k` on every stack: the law of the source data of a
size rule has the product density `∏_k ∏_{j < n_k} (dν'_k/dν̃'_k)(x_{k,j})`, which is measurable. -/
lemma sourceLaw_eq_withDensity_prod [Fintype α] {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' νt' : Kernel α ℝ} [IsMarkovKernel ν'] [IsMarkovKernel νt'] (hac : ∀ k, ν' k ≪ νt' k) :
    (Measurable fun s : Source α ↦
      ∏ k, ∏ j ∈ Finset.range (s.1 k), (ν' k).rnDeriv (νt' k) (s.2 k j)) ∧
    sourceLaw ν' N = (sourceLaw νt' N).withDensity fun s ↦
      ∏ k, ∏ j ∈ Finset.range (s.1 k), (ν' k).rnDeriv (νt' k) (s.2 k j) :=
  ⟨by simpa using measurable_sourceDensity ν' νt' ∅,
    by simpa using sourceLaw_eq_withDensity hN ν' νt' ∅ (by simp) fun k _ ↦ hac k⟩

/-- **Change of measure on the target stacks** [INC-P016, proof of `lem:change`], for a
deterministic learner with choice functions `f` and two bandits that differ at `a` only. -/
lemma infinitePi_stackHist_change [Fintype α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {ν νt : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel νt] {a : α}
    (hoff : ∀ k, k ≠ a → νt k = ν k) (hac : ν a ≪ νt a) {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) (T : ℕ) {F : Set (Fin T → α × ℝ)} (hF : MeasurableSet F)
    (w : ℝ≥0∞) :
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
        {X | stackHist f X T ∈ F ∧ ENNReal.ofReal (Real.exp
          (∑ i ∈ Finset.range (onlineCount a (stackHist f X T)), llr (ν a) (νt a) (X a i))) ≤ w} ≤
      w * (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ νt k)
        {X | stackHist f X T ∈ F} := by
  classical
  -- the learner as a strategy `g` of a prior game, whose counts form a size rule
  let g : PriorStrategy α := ⟨fun r p ↦ f r p.2, fun r ↦ (hf r).comp measurable_snd⟩
  have hsize : IsSizeRule (g.counts T) := (P003.priorCounts_isSizeRule hK g T).1
  have hhist : ∀ ω : SourceSpace α, (g.state ω T).2 = stackHist f ω.2 T := fun ω ↦
    P010.state_snd_eq_stackHist g f (fun _ _ ↦ rfl) ω T
  have hcount : ∀ (ω : SourceSpace α) k, g.counts T ω k = onlineCount k (stackHist f ω.2 T) :=
    fun ω k ↦ by rw [PriorStrategy.counts, PriorStrategy.state_fst_eq_card, hhist, onlineCount]
  -- the history is a function of the source data of this size rule
  have hdata' : ∀ ω : SourceSpace α,
      stackHist f (sourceData (g.counts T) ω).2 T = stackHist f ω.2 T := fun ω ↦ by
    have h := PriorStrategy.state_eq_of_eqOn_box g (n := g.counts T ω) (ω := ω)
      (ω' := (ω.1, (sourceData (g.counts T) ω).2)) rfl
      (fun k j hj ↦ by simp [sourceData, hj]) T fun _ ↦ le_rfl
    rw [← hhist ω, h, hhist]
  have hHm : Measurable fun X : α → ℕ → ℝ ↦ stackHist f X T :=
    P010.measurable_stackHist hf T
  -- the event, on the source data
  obtain ⟨S, hSdef⟩ : ∃ S : Source α → ℝ,
      S = fun s ↦ ∑ i ∈ Finset.range (s.1 a), llr (ν a) (νt a) (s.2 a i) := ⟨_, rfl⟩
  have hS : Measurable S := by
    rw [hSdef]
    refine measurable_from_prod_countable_right fun m ↦ ?_
    dsimp only
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_llr (ν a) (νt a)).comp
      (by fun_prop : Measurable fun x : α → ℕ → ℝ ↦ x a i)
  have hSdata : ∀ ω : SourceSpace α, S (sourceData (g.counts T) ω) =
      ∑ i ∈ Finset.range (onlineCount a (stackHist f ω.2 T)), llr (ν a) (νt a) (ω.2 a i) :=
    fun ω ↦ by
      simp only [hSdef, sourceData, hcount]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_range.1 hi)]
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Source α), B = {s | stackHist f s.2 T ∈ F} := ⟨_, rfl⟩
  have hB : MeasurableSet B := hBdef ▸ (hHm.comp measurable_snd) hF
  obtain ⟨A, hAdef⟩ : ∃ A : Set (Source α),
      A = B ∩ {s | ENNReal.ofReal (Real.exp (S s)) ≤ w} := ⟨_, rfl⟩
  have hA : MeasurableSet A := hAdef ▸ hB.inter
    (measurableSet_le (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hS))
      measurable_const)
  have hD := measurable_sourceData hsize.measurable
  have hstack : ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ] {C : Set (α → ℕ → ℝ)}
      {C' : Set (Source α)}, MeasurableSet C' →
      (∀ ω : SourceSpace α, sourceData (g.counts T) ω ∈ C' ↔ ω.2 ∈ C) →
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ θ k) C =
        sourceLaw θ (g.counts T) C' := by
    intro θ _ C C' hC' h
    have hpre : sourceData (g.counts T) ⁻¹' C' = Set.univ ×ˢ C := by
      ext ω
      simp [h]
    rw [sourceLaw, Measure.map_apply hD hC', hpre, sourceMeasure, Measure.prod_prod, measure_univ,
      one_mul]
  rw [hstack ν hA fun ω ↦ by
      simp only [hAdef, hBdef, Set.mem_inter_iff, Set.mem_ofPred_eq, hdata', hSdata],
    hstack νt hB fun ω ↦ by simp only [hBdef, Set.mem_ofPred_eq, hdata']]
  -- the density of the source data
  have hack : ∀ k, ν k ≪ νt k := fun k ↦ by
    by_cases hk : k = a
    · rw [hk]; exact hac
    · rw [hoff k hk]
  obtain ⟨hDm, hlaw⟩ := sourceLaw_eq_withDensity_prod hsize hack
  rw [hlaw, withDensity_apply _ hA]
  have hval : ∀ᵐ ω ∂(sourceMeasure νt), ∀ k j, (ν k).rnDeriv (νt k) (ω.2 k j) < ∞ ∧
      (k ≠ a → (ν k).rnDeriv (νt k) (ω.2 k j) = 1) := by
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ ?_
    have hk : ∀ᵐ y ∂(νt k), (ν k).rnDeriv (νt k) y < ∞ ∧
        (k ≠ a → (ν k).rnDeriv (νt k) y = 1) := by
      by_cases hka : k = a
      · filter_upwards [Measure.rnDeriv_lt_top (ν k) (νt k)] with y hy
        exact ⟨hy, fun h ↦ absurd hka h⟩
      · rw [hoff k hka]
        filter_upwards [Measure.rnDeriv_self (ν k)] with y h1
        exact ⟨h1.trans_lt ENNReal.one_lt_top, fun _ ↦ h1⟩
    exact (MeasurePreserving.mk (f := fun ω : SourceSpace α ↦ ω.2 k j) (by fun_prop)
      (map_eval_sourceMeasure νt k j)).quasiMeasurePreserving.ae hk
  have hae : ∀ᵐ s ∂(sourceLaw νt (g.counts T)), s ∈ A →
      ∏ k, ∏ j ∈ Finset.range (s.1 k), (ν k).rnDeriv (νt k) (s.2 k j) ≤ w := by
    have hgoal : MeasurableSet {s : Source α | s ∈ A →
        ∏ k, ∏ j ∈ Finset.range (s.1 k), (ν k).rnDeriv (νt k) (s.2 k j) ≤ w} :=
      MeasurableSet.imp hA (measurableSet_le hDm measurable_const)
    rw [sourceLaw, ae_map_iff hD.aemeasurable hgoal]
    filter_upwards [hval] with ω hω hωA
    rw [hAdef] at hωA
    have hle : ENNReal.ofReal (Real.exp (S (sourceData (g.counts T) ω))) ≤ w := hωA.2
    rw [hSdef] at hle
    refine le_trans ?_ hle
    have hin : ∀ k, ∀ j ∈ Finset.range ((sourceData (g.counts T) ω).1 k),
        (sourceData (g.counts T) ω).2 k j = ω.2 k j := fun k j hj ↦ by
      simp only [sourceData] at hj ⊢
      rw [ite_eq_left (Finset.mem_range.1 hj)]
    rw [Finset.prod_eq_single a (fun k _ hk ↦ Finset.prod_eq_one fun j hj ↦ by
      rw [hin k j hj]; exact (hω k j).2 hk) fun h ↦ absurd (Finset.mem_univ a) h]
    exact prod_le_ofReal_exp_sum_log _ fun j hj ↦ by rw [hin a j hj]; exact (hω a j).1
  refine (lintegral_mono_ae ((ae_restrict_iff' hA).2 hae)).trans ?_
  rw [setLIntegral_const]
  gcongr
  exact hAdef ▸ Set.inter_subset_left

/-- The history of the stack model with prior data is measurable. -/
@[fun_prop]
lemma measurable_priorStackHist {𝒵 𝒱 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒱] [Finite α]
    [MeasurableSingletonClass α] {f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) : ∀ T, Measurable (priorStackHist (α := α) f T)
  | 0 => measurable_const
  | T + 1 => by
    have ih := measurable_priorStackHist hf T
    have ha : Measurable fun x : 𝒵 × 𝒱 × (α → ℕ → ℝ) ↦
        f T (x.1, x.2.1, priorStackHist f T x) :=
      (hf T).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk ih))
    have hread : Measurable fun q : (α → ℕ → ℝ) × (α × ℕ) ↦ q.1 q.2.1 q.2.2 :=
      measurable_from_prod_countable_left fun y ↦ by
        dsimp only
        exact (measurable_pi_apply y.1).eval
    have hn : Measurable fun x : 𝒵 × 𝒱 × (α → ℕ → ℝ) ↦
        onlineCount (f T (x.1, x.2.1, priorStackHist f T x)) (priorStackHist f T x) :=
      (measurable_from_prod_countable_right (f := fun p : α × (Fin T → α × ℝ) ↦
        onlineCount p.1 p.2) fun k ↦ measurable_onlineCount k).comp (ha.prodMk ih)
    exact measurable_snoc.comp (ih.prodMk (ha.prodMk
      (hread.comp (measurable_snd.snd.prodMk (ha.prodMk hn)))))

end Incognita.P016
