/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.OptimalArm
public import Incognita.P013.Rounding
public import Incognita.P013.RoundedRun
public import Incognita.P013.TypesDeviation

/-! # P013: one round of the optimal arm on a refined grid

The common part of the proofs of [INC-P013, Lemmas `lem:opt-sched` and `lem:opt-fast`]: the
probability that, at a round `t`, the index of the optimal arm `i` is below `μ⋆ - ε`, for the
rounded learner with any grids `M` and any rates `δ`. With `m = M_t`,
`C₂(m) = 1/(1 - e^{-2θ³})^{m+1} - 1` and `Λ_m` the source cost of `lem:types-source` at the
random size `N'_i`,

`P(U_i(t) < μ⋆ - ε) ≤ E[𝟙(δ_t ≤ Λ_m) + e^{Λ_m} e^{-δ_t} C₂(m)]` and `E e^{Λ_m} ≤ C₁(m)`

(`exists_sourceCost`). Steps 1 and 2 of the paper are pathwise (`measure_gridIndex_lt_le`, with
`Incognita.P002.lt_mul_iInf_vecKL_of_lawIndex_lt`). The seed of the target is integrated first, for
fixed source data and a fixed seed of the source (`lintegral_onlineKernel_gridIndex_lt_le`): this is
the paper's conditioning on `𝒮`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P013

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)}
  {L : α → ℝ} {M : ℕ → ℕ} {δ : ℕ → ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν] {i : α}

/-- [INC-P013, proof of Lemma `lem:opt-sched`, Steps 1 and 2], for a fixed seed `w`, fixed source
data `s` and **a set `J` of rounds** on which the grid `S_m` and the drift bound `l` of the arm `i`
do not change and the rate is at least `d`. Along a run of any algorithm, let `p` be a law on `S_m`,
and `q'` a law on `S_m` with `d(p, q') ≤ l - ϱ` whose source cost is at most `Λ < d`. If the index
of `i` is below `m(p) - ε` at some round of `J`, then `s H_ϱ(ν̂^m_{i,s}) > d - Λ` for the number `s`
of pulls of `i`; the union bound over `1 ≤ s ≤ T` is read on the stream of the rewards, so it is the
same for one round and for all the rounds of `J` (used in [INC-P016, Lemma `lem:opt`]). -/
lemma measure_exists_gridIndex_lt_le [Countable α] (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {alg : Algorithm Unit α ℝ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (w : RoundingSeed α) (s : Source α)
    {J : Set ℕ} {B : ℕ → α → ℝ} {m : ℕ} {l d : ℝ} (hM : ∀ t ∈ J, M t = m) (hB : ∀ t ∈ J, B t i = l)
    (hδ : ∀ t ∈ J, d ≤ δ t) (T : ℕ) {p q' : unitGrid m → ℝ} (hp : p ∈ probVecs (unitGrid m))
    (hq' : q' ∈ probVecs (unitGrid m)) {ε ϱ Λ : ℝ} (hε : 0 ≤ ε) (hϱ : 0 ≤ ϱ)
    (hd : ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) p q' ≤ l - ϱ) (hΛ : 0 ≤ Λ) (hΛd : Λ < d)
    (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun y : unitGrid m ↦ ∑ j ∈ range (s.1 i),
      if roundPoint m (s.2 i j) (w.1 i j) = (y : ℝ) then 1 else 0) (s.1 i)) q' ≤
        ENNReal.ofReal Λ) :
    P {ω | ∃ t ∈ J, t ≤ T ∧ gridIndex 𝓕 (B t) M δ w t (s, histPairs (history O A R t ω)) i <
        ((vecMean p - ε : ℝ) : EReal)} ≤
      ∑ n ∈ range T, Bandits.streamMeasure ν {x | ENNReal.ofReal (d - Λ) <
        ((n + 1 : ℕ) : ℝ≥0∞) * ⨅ q ∈ {q ∈ probVecs (unitGrid m) | vecMean p - ε ≤ vecMean q ∧
          ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) q p ≤ ϱ},
          vecKL (empVec (fun y : unitGrid m ↦ ∑ j ∈ range (n + 1),
            if roundPoint m (x j i) (w.2 i j) = (y : ℝ) then 1 else 0) (n + 1)) q} := by
  classical
  set C := {q ∈ probVecs (unitGrid m) | vecMean p - ε ≤ vecMean q ∧
    ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) q p ≤ ϱ}
  -- the deviation event on `n` observations
  set D : (n : ℕ) → (Fin n → ℝ) → Prop := fun n x ↦ ENNReal.ofReal (d - Λ) <
    n * ⨅ q ∈ C, vecKL (empVec (fun y : unitGrid m ↦ ∑ j : Fin n,
      if roundPoint m (x j) (w.2 i j) = (y : ℝ) then 1 else 0) n) q with hD
  calc P {ω | ∃ t ∈ J, t ≤ T ∧ gridIndex 𝓕 (B t) M δ w t (s, histPairs (history O A R t ω)) i <
        ((vecMean p - ε : ℝ) : EReal)}
  _ ≤ P {ω | ∃ t' < T + 1, D (pullCount A i t' ω) (LMLExplore.armObs A R i t' ω)} := by
    refine measure_mono fun ω ⟨t, htJ, htT, hω⟩ ↦ ⟨t, Nat.lt_succ_of_le htT, ?_⟩
    rw [gridIndex_history, hM t htJ, hB t htJ] at hω
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right (hδ t htJ) Λ)).trans_lt
      (P002.lt_mul_iInf_vecKL_of_lawIndex_lt (isTestClass_image_unitGrid m h𝓕) hp hq'
        (fun y ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hε hϱ hd hΛ
          (hΛd.trans_le (hδ t htJ)) hsrc hω)
  _ ≤ Bandits.streamMeasure ν {x | ∃ n < T + 1, D n fun j ↦ x j i} :=
    LMLExplore.measure_exists_lt_pullCount_armObs_le h i (T + 1) D
  _ ≤ ∑ n ∈ range (T + 1), Bandits.streamMeasure ν {x | D n fun j ↦ x j i} := by
    refine le_trans (measure_mono fun x hx ↦ ?_) (measure_biUnion_finset_le _ _)
    obtain ⟨n, hn, hx⟩ := hx
    exact Set.mem_biUnion (mem_range.2 hn) hx
  _ = ∑ n ∈ range T, Bandits.streamMeasure ν {x | D (n + 1) fun j ↦ x j i} := by
    have h0 : {x : ℕ → α → ℝ | D 0 fun j ↦ x j i} = ∅ := by
      ext x
      simp [hD]
    rw [sum_range_succ', h0, measure_empty, add_zero]
  _ = _ := by simp only [hD, Finset.sum_range]

/-- [INC-P013, proof of Lemma `lem:opt-sched`, Steps 1 and 2], for a fixed seed `w` and fixed source
data `s`: `measure_exists_gridIndex_lt_le` for one round `t`, with `m = M_t` and `d = δ_t`. -/
lemma measure_gridIndex_lt_le [Countable α] (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {alg : Algorithm Unit α ℝ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (w : RoundingSeed α) (s : Source α)
    {t : ℕ} {p q' : unitGrid (M t) → ℝ} (hp : p ∈ probVecs (unitGrid (M t)))
    (hq' : q' ∈ probVecs (unitGrid (M t))) {ε ϱ Λ : ℝ} (hε : 0 ≤ ε) (hϱ : 0 ≤ ϱ)
    (hd : ipm ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕) p q' ≤ L i - ϱ) (hΛ : 0 ≤ Λ)
    (hδ : Λ < δ t)
    (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun y : unitGrid (M t) ↦ ∑ j ∈ range (s.1 i),
      if roundPoint (M t) (s.2 i j) (w.1 i j) = (y : ℝ) then 1 else 0) (s.1 i)) q' ≤
        ENNReal.ofReal Λ) :
    P {ω | gridIndex 𝓕 L M δ w t (s, histPairs (history O A R t ω)) i <
        ((vecMean p - ε : ℝ) : EReal)} ≤
      ∑ n ∈ range t, Bandits.streamMeasure ν {x | ENNReal.ofReal (δ t - Λ) <
        ((n + 1 : ℕ) : ℝ≥0∞) * ⨅ q ∈ {q ∈ probVecs (unitGrid (M t)) | vecMean p - ε ≤ vecMean q ∧
          ipm ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕) q p ≤ ϱ},
          vecKL (empVec (fun y : unitGrid (M t) ↦ ∑ j ∈ range (n + 1),
            if roundPoint (M t) (x j i) (w.2 i j) = (y : ℝ) then 1 else 0) (n + 1)) q} := by
  refine le_trans (measure_mono fun ω hω ↦ ?_) (measure_exists_gridIndex_lt_le (M := M) (δ := δ)
    (J := {t}) (B := fun _ ↦ L) h𝓕 h w s (fun _ ht ↦ congrArg M ht) (fun _ _ ↦ rfl)
      (fun _ ht ↦ (congrArg δ ht).ge) t hp hq' hε hϱ hd hΛ hδ hsrc)
  exact ⟨t, rfl, le_rfl, hω⟩

/-- Tonelli for a finite sum of events on the empirical frequencies of a stack that reads a point of
a product space. -/
private lemma lintegral_sum_measure_empVec {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [SFinite μ'] {S : Finset ℝ} (Q : ℕ → (S → ℝ) → Prop)
    {X : ℕ → Ω × Ω' → ℝ} (hX : ∀ j, Measurable (X j)) (t : ℕ) :
    ∫⁻ W, ∑ n ∈ range t, μ' {x | Q n (empVec (fun y : S ↦
      ∑ j ∈ range (n + 1), if X j (W, x) = (y : ℝ) then 1 else 0) (n + 1))} ∂μ =
    ∑ n ∈ range t, (μ.prod μ') {z | Q n (empVec (fun y : S ↦
      ∑ j ∈ range (n + 1), if X j z = (y : ℝ) then 1 else 0) (n + 1))} := by
  have hS (n : ℕ) := measurableSet_setOfPred.2 (measurable_comp_empVec (S := S) hX (n + 1) (Q n))
  refine (lintegral_finsetSum _ fun n _ ↦ measurable_measure_prodMk_left (hS n)).trans ?_
  exact sum_congr rfl fun n _ ↦ (Measure.prod_apply (hS n)).symm

omit [MeasurableSingletonClass α] in
/-- [INC-P013, proof of Lemma `lem:opt-sched`, third fact] The bound of `lem:types-dev` for the
target stack of `i` rounded to `S_m` with the seed, integrated over the seed of the target. -/
lemma lintegral_sum_streamMeasure_le (h𝓕 : 𝓕 ∈ unitDistanceClasses) {m : ℕ} (hm : 1 ≤ m)
    {ε ϱ θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1) (hθ : θ = min ε ϱ)
    {u : ℝ} (hu : 0 ≤ u) (t : ℕ) :
    let p := lawVec (unitGrid m) (roundLaw m (ν i))
    ∫⁻ W, ∑ n ∈ range t, Bandits.streamMeasure ν {x | ENNReal.ofReal u <
        ((n + 1 : ℕ) : ℝ≥0∞) * ⨅ q ∈ {q ∈ probVecs (unitGrid m) | vecMean p - ε ≤ vecMean q ∧
          ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) q p ≤ ϱ},
          vecKL (empVec (fun y : unitGrid m ↦ ∑ j ∈ range (n + 1),
            if roundPoint m (x j i) (W i j) = (y : ℝ) then 1 else 0) (n + 1)) q}
      ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ≤
    ENNReal.ofReal (Real.exp (-u) * (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1)) := by
  intro p
  have := isProbabilityMeasure_roundLaw m (ν i)
  have hXm (j : ℕ) : Measurable fun x : ℕ → α → ℝ ↦ x j i := by fun_prop
  have hXm' (j : ℕ) : Measurable fun z : (α → ℕ → I) × (ℕ → α → ℝ) ↦
      roundPoint m (z.2 j i) (z.1 i j) :=
    measurable_roundPoint_comp m (by fun_prop) (by fun_prop)
  have hlaw := map_roundPoint_stack m i hXm
    fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j i).map_eq
  have hind := iIndepFun_roundPoint_stack m i hXm (Bandits.iIndepFun_eval_streamMeasure'' ν i)
  have hdev := types_dev (P := roundLaw m (ν i)) hm h𝓕 (roundLaw_compl_unitGrid m (ν i)) hXm' hlaw
    hind hε hϱ hθ hu
  dsimp only at hdev
  refine le_trans (le_of_eq ?_) ((_root_.sum_le_tsum (range t)).trans hdev)
  exact lintegral_sum_measure_empVec (fun n r ↦ ENNReal.ofReal u < ((n + 1 : ℕ) : ℝ≥0∞) *
      ⨅ q ∈ {q ∈ probVecs (unitGrid m) | vecMean p - ε ≤ vecMean q ∧
        ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) q p ≤ ϱ}, vecKL r q) hXm' t

/-- If `d ≤ Λ`, then `1 ≤ e^Λ e^{-d}`. -/
lemma one_le_exp_mul_exp_neg {d : ℝ} {Λ : ℝ≥0∞} (h : ENNReal.ofReal d ≤ Λ) :
    1 ≤ EReal.exp ((Λ : ℝ≥0∞) : EReal) * ENNReal.ofReal (Real.exp (-d)) := by
  have hle : ((d : ℝ) : EReal) ≤ ((Λ : ℝ≥0∞) : EReal) := by
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp d) * ENNReal.ofReal (Real.exp (-d)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          ENNReal.ofReal_one]
    _ ≤ _ := by
        gcongr
        rw [← EReal.exp_coe]
        exact EReal.exp_monotone hle

/-- [INC-P013, proof of Lemma `lem:opt-fast`] The bound of `exists_sourceCost_rounds`, integrated:
if `E e^Λ ≤ C`, then `E[𝟙(d ≤ Λ) + e^Λ e^{-d} (c - 1)] ≤ C e^{-d} c`. -/
lemma lintegral_ite_add_exp_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Λ : Ω → ℝ≥0∞} {C : ℝ≥0∞} (hΛ : ∫⁻ p, EReal.exp ((Λ p : ℝ≥0∞) : EReal) ∂μ ≤ C) {c : ℝ}
    (hc : 1 ≤ c) (d : ℝ) :
    ∫⁻ p, ((if ENNReal.ofReal d ≤ Λ p then 1 else 0) + EReal.exp ((Λ p : ℝ≥0∞) : EReal) *
      ENNReal.ofReal (Real.exp (-d) * (c - 1))) ∂μ ≤ C * ENNReal.ofReal (Real.exp (-d) * c) := by
  refine (lintegral_mono fun p ↦ ?_).trans ((lintegral_mul_const' _ _
    ENNReal.ofReal_ne_top).trans_le (mul_le_mul_left hΛ _))
  rw [show Real.exp (-d) * c = Real.exp (-d) + Real.exp (-d) * (c - 1) by ring,
    ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hc)),
    mul_add]
  refine add_le_add ?_ le_rfl
  split_ifs with h
  · exact one_le_exp_mul_exp_neg h
  · exact bot_le

section Game

/-- The event that the index of `k` at round `t` is below `c`, on the seed and on the game of
`T ≥ t` rounds, is measurable: it reads the counts `gridStat`. -/
lemma measurableSet_gridIndex_lt [Finite α] {T t : ℕ} (ht : t ≤ T) (k : α) (c : EReal) :
    MeasurableSet {p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) |
      gridIndex 𝓕 L M δ p.1 t (p.2.1, Fin.take t ht p.2.2) k < c} := by
  have hf : Measurable fun p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) ↦
      gridStat (M t) t p.1 (p.2.1, Fin.take t ht p.2.2) :=
    (measurable_gridStat (M t) t).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (Fin.castLE ht j)).comp
        measurable_snd.snd)))
  exact (Set.to_countable {z | rateIndex ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕) L (δ t) z k
    < c}).measurableSet.preimage hf

/-- The event that the index of `k`, for the bounds `B t`, is below `c` at some round `t ≤ T` of
`J`, on the seed and on the game of `T` rounds, is measurable. -/
lemma measurableSet_exists_gridIndex_lt [Finite α] (T : ℕ) (J : Set ℕ) (B : ℕ → α → ℝ) (k : α)
    (c : EReal) :
    MeasurableSet {p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) | ∃ t ∈ J, ∃ ht : t ≤ T,
      gridIndex 𝓕 (B t) M δ p.1 t (p.2.1, Fin.take t ht p.2.2) k < c} := by
  have h : {p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) | ∃ t ∈ J, ∃ ht : t ≤ T,
      gridIndex 𝓕 (B t) M δ p.1 t (p.2.1, Fin.take t ht p.2.2) k < c} = ⋃ (t : ℕ) (_ : t ∈ J)
        (ht : t ≤ T), {p | gridIndex 𝓕 (B t) M δ p.1 t (p.2.1, Fin.take t ht p.2.2) k < c} := by
    ext p
    simp
  rw [h]
  exact .iUnion fun t ↦ .iUnion fun _ ↦ .iUnion fun ht ↦ measurableSet_gridIndex_lt ht k c

variable [Fintype α] [Nonempty α]

omit [Fintype α] [Nonempty α] in
/-- [INC-P013, proof of Lemma `lem:opt-sched`] **A set of rounds, given the source**, for any
learner `π w` that reads the seed `w`: for fixed source data `s` and a fixed seed `W'` of the
source, if a law `q'` with `d(p, q') ≤ l - ϱ` has source cost at most `Λ`, then the index of `i` is
below `m(p) - ε` at some round of `J` with probability at most `𝟙(d ≤ Λ) + e^Λ e^{-d} C₂(m)`, over
the seed of the target and the game. On `J`, the grid is `S_m`, the drift bound of `i` is `l` and
the rate is at least `d`. -/
lemma lintegral_onlineKernel_exists_gridIndex_lt_le [Finite α] (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (π : RoundingSeed α → TransferAlgorithm α) (W' : α → ℕ → I) (s : Source α) (T : ℕ) {J : Set ℕ}
    {B : ℕ → α → ℝ} {m : ℕ} {l d : ℝ} (hM : ∀ t ∈ J, M t = m) (hB : ∀ t ∈ J, B t i = l)
    (hδ : ∀ t ∈ J, d ≤ δ t) (hm : 1 ≤ m) {ε ϱ θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1) (hθ : θ = min ε ϱ) {q' : unitGrid m → ℝ}
    (hq' : q' ∈ probVecs (unitGrid m))
    (hd : ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕)
      (lawVec (unitGrid m) (roundLaw m (ν i))) q' ≤ l - ϱ) {Λ : ℝ≥0∞}
    (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun y : unitGrid m ↦ ∑ j ∈ range (s.1 i),
      if roundPoint m (s.2 i j) (W' i j) = (y : ℝ) then 1 else 0) (s.1 i)) q' ≤ Λ) :
    ∫⁻ W, onlineKernel (π (W', W)) ν T s
        {h | ∃ t ∈ J, ∃ ht : t ≤ T, gridIndex 𝓕 (B t) M δ (W', W) t (s, Fin.take t ht h) i <
          ((vecMean (lawVec (unitGrid m) (roundLaw m (ν i))) - ε : ℝ) : EReal)}
      ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ≤
    (if ENNReal.ofReal d ≤ Λ then 1 else 0) + EReal.exp ((Λ : ℝ≥0∞) : EReal) *
      ENNReal.ofReal (Real.exp (-d) * (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1)) := by
  classical
  by_cases hdΛ : ENNReal.ofReal d ≤ Λ
  · rw [ite_eq_left hdΛ]
    refine le_trans ?_ le_self_add
    refine (lintegral_mono fun W ↦ prob_le_one).trans ?_
    simp
  rw [ite_eq_right hdΛ, zero_add]
  rw [not_le] at hdΛ
  have hΛtop : Λ ≠ ∞ := hdΛ.ne_top
  set lam := Λ.toReal with hlam
  have hlam0 : 0 ≤ lam := ENNReal.toReal_nonneg
  have hlamd : lam < d := (ENNReal.lt_ofReal_iff_toReal_lt hΛtop).1 hdΛ
  have hΛ : ENNReal.ofReal lam = Λ := ENNReal.ofReal_toReal hΛtop
  have hexp : EReal.exp ((Λ : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp lam) := by
    rw [← hΛ, EReal.coe_ennreal_ofReal, max_eq_left hlam0, EReal.exp_coe]
  have := isProbabilityMeasure_roundLaw m (ν i)
  have hp : lawVec (unitGrid m) (roundLaw m (ν i)) ∈ probVecs (unitGrid m) :=
    lawVec_mem_probVecs (roundLaw_compl_unitGrid m (ν i))
  refine le_trans (lintegral_mono fun W ↦ ?_) ((lintegral_sum_streamMeasure_le (ν := ν) (i := i)
    h𝓕 hm hε hϱ hθ (sub_nonneg.2 hlamd.le) T).trans_eq ?_)
  · obtain ⟨alg, halg⟩ := exists_algorithm_section (π (W', W)) s
    have hE : MeasurableSet {h : Fin T → α × ℝ | ∃ t ∈ J, ∃ ht : t ≤ T,
        gridIndex 𝓕 (B t) M δ (W', W) t (s, Fin.take t ht h) i <
          ((vecMean (lawVec (unitGrid m) (roundLaw m (ν i))) - ε : ℝ) : EReal)} :=
      (measurableSet_exists_gridIndex_lt T J B i _).preimage
        (f := fun h : Fin T → α × ℝ ↦ ((W', W), (s, h))) (by fun_prop)
    have hle := measure_exists_gridIndex_lt_le h𝓕
      (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)) (W', W) s hM hB hδ T hp hq' hε.1.le
        hϱ.1.le hd hlam0 hlamd (hsrc.trans_eq hΛ.symm)
    rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg T]
    refine (Measure.map_apply ((measurable_histPairs T).comp (IT.measurable_hist T)) hE).trans_le
      (le_trans (measure_mono ?_) hle)
    rintro ω ⟨t, htJ, ht, h⟩
    exact ⟨t, htJ, ht, h⟩
  · rw [hexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    congr 4
    ring

/-- [INC-P013, proof of Lemma `lem:opt-sched`] **One round, given the source**: for fixed source
data `s` and a fixed seed `W'` of the source, if a law `q'` with `d(p, q') ≤ L_i - ϱ` has source
cost at most `Λ`, then the index of `i` at round `t` is below `m(p) - ε` with probability at most
`𝟙(δ_t ≤ Λ) + e^Λ e^{-δ_t} C₂(M_t)`, over the seed of the target and the game. -/
lemma lintegral_onlineKernel_gridIndex_lt_le (h𝓕 : 𝓕 ∈ unitDistanceClasses) (W' : α → ℕ → I)
    (s : Source α) {T t : ℕ} (ht : t ≤ T) (hm : 1 ≤ M t) {ε ϱ θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1) (hθ : θ = min ε ϱ) {q' : unitGrid (M t) → ℝ}
    (hq' : q' ∈ probVecs (unitGrid (M t)))
    (hd : ipm ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕)
      (lawVec (unitGrid (M t)) (roundLaw (M t) (ν i))) q' ≤ L i - ϱ) {Λ : ℝ≥0∞}
    (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun y : unitGrid (M t) ↦ ∑ j ∈ range (s.1 i),
      if roundPoint (M t) (s.2 i j) (W' i j) = (y : ℝ) then 1 else 0) (s.1 i)) q' ≤ Λ) :
    ∫⁻ W, onlineKernel (seededTransfer 𝓕 L M δ (W', W)) ν T s
        {h | gridIndex 𝓕 L M δ (W', W) t (s, Fin.take t ht h) i <
          ((vecMean (lawVec (unitGrid (M t)) (roundLaw (M t) (ν i))) - ε : ℝ) : EReal)}
      ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ≤
    (if ENNReal.ofReal (δ t) ≤ Λ then 1 else 0) + EReal.exp ((Λ : ℝ≥0∞) : EReal) *
      ENNReal.ofReal (Real.exp (-δ t) *
        (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (M t + 1) - 1)) := by
  refine le_trans (lintegral_mono fun W ↦ measure_mono fun h hh ↦ ?_)
    (lintegral_onlineKernel_exists_gridIndex_lt_le (M := M) (δ := δ) (J := {t}) (B := fun _ ↦ L)
      h𝓕 (seededTransfer 𝓕 L M δ) W' s T (fun _ ht ↦ congrArg M ht) (fun _ _ ↦ rfl)
        (fun _ ht ↦ (congrArg δ ht).ge) hm hε hϱ hθ hq' hd hsrc)
  exact ⟨t, rfl, ht, hh⟩

omit [Fintype α] [Nonempty α] in
/-- The conditional probability of an event on the seed and the game, given the seed and the source
space, is measurable, for any learner that reads the seed measurably. -/
lemma measurable_onlineKernel_seeded [Finite α] {π : RoundingSeed α → TransferAlgorithm α}
    (hπ : ∀ n a, Measurable fun x : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      (π x.1).policy n x.2 {a})
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B) :
    Measurable fun q : RoundingSeed α × SourceSpace α ↦
      onlineKernel (π q.1) ν T (sourceData N q.2) {h | (q.1, (sourceData N q.2, h)) ∈ B} := by
  have h := (measurable_lintegral_onlineKernel hπ ν T (measurable_one.indicator hB)).comp
    (measurable_fst.prodMk ((measurable_sourceData hN).comp measurable_snd))
  convert h using 1
  funext q
  exact (lintegral_indicator_one (hB.preimage (f := fun h : Fin T → α × ℝ ↦
    (q.1, (sourceData N q.2, h))) (by fun_prop))).symm

/-- `measurable_onlineKernel_seeded` for the rounded learner. -/
lemma measurable_onlineKernel_seededTransfer {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B) :
    Measurable fun q : RoundingSeed α × SourceSpace α ↦
      onlineKernel (seededTransfer 𝓕 L M δ q.1) ν T (sourceData N q.2)
        {h | (q.1, (sourceData N q.2, h)) ∈ B} :=
  measurable_onlineKernel_seeded (measurable_seededTransfer 𝓕 L M δ) hN hB

omit [Fintype α] [Nonempty α] [MeasurableSingletonClass α] in
/-- The probability, in the game of a learner `π`, of the section at `w` of an event on the seed and
the game, given the source space. -/
lemma gameMeasure_section_apply (π : TransferAlgorithm α) {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B)
    (w : RoundingSeed α) :
    gameMeasure ν' N ν π T {x | (w, x) ∈ B} =
      ∫⁻ ω, onlineKernel π ν T (sourceData N ω) {h | (w, (sourceData N ω, h)) ∈ B}
        ∂(sourceMeasure ν') := by
  have hBw : MeasurableSet {x | (w, x) ∈ B} := measurable_prodMk_left hB
  rw [gameMeasure, Measure.compProd_apply hBw, sourceLaw,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hBw) (measurable_sourceData hN)]
  rfl

/-- The probability of an event in the game with the seed `w`, given the source space. -/
lemma gameMeasure_seededTransfer_apply {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B)
    (w : RoundingSeed α) :
    gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T {x | (w, x) ∈ B} =
      ∫⁻ ω, onlineKernel (seededTransfer 𝓕 L M δ w) ν T (sourceData N ω)
        {h | (w, (sourceData N ω, h)) ∈ B} ∂(sourceMeasure ν') :=
  gameMeasure_section_apply _ hN hB w

omit [Fintype α] [Nonempty α] in
/-- The probability, in the game of a learner that reads the seed measurably, of the section of an
event on the seed and the game, is a measurable function of the seed. -/
lemma measurable_gameMeasure_section [Finite α] {π : RoundingSeed α → TransferAlgorithm α}
    (hπ : ∀ n a, Measurable fun x : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      (π x.1).policy n x.2 {a})
    {ν' : Kernel α ℝ} [IsMarkovKernel ν'] {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B) :
    Measurable fun w ↦ gameMeasure ν' N ν (π w) T {x | (w, x) ∈ B} := by
  simp_rw [gameMeasure_section_apply (ν' := ν') _ hN hB]
  exact (measurable_onlineKernel_seeded hπ hN hB).lintegral_prod_right'

omit [Fintype α] [Nonempty α] in
/-- Tonelli for the game of a learner that reads the seed: the seed of the target is integrated
first, for a fixed seed of the source and fixed source data. -/
lemma lintegral_gameMeasure_seeded_eq [Finite α] {π : RoundingSeed α → TransferAlgorithm α}
    (hπ : ∀ n a, Measurable fun x : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      (π x.1).policy n x.2 {a})
    {ν' : Kernel α ℝ} [IsMarkovKernel ν'] {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B) :
    ∫⁻ w, gameMeasure ν' N ν (π w) T {x | (w, x) ∈ B} ∂(seedMeasure α) =
      ∫⁻ p : (α → ℕ → I) × SourceSpace α, ∫⁻ W, onlineKernel (π (p.1, W)) ν T
          (sourceData N p.2) {h | ((p.1, W), (sourceData N p.2, h)) ∈ B}
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
        ∂((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
          (volume : Measure I)).prod (sourceMeasure ν')) := by
  have hG := measurable_onlineKernel_seeded (ν := ν) hπ hN hB
  simp_rw [gameMeasure_section_apply (ν' := ν') _ hN hB]
  rw [seedMeasure, lintegral_prod _ hG.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right' (f := fun z : ((α → ℕ → I) ×
      SourceSpace α) × (α → ℕ → I) ↦ onlineKernel (π (z.1.1, z.2)) ν T
        (sourceData N z.1.2) {h | ((z.1.1, z.2), (sourceData N z.1.2, h)) ∈ B})
          (hG.comp (f := fun z : ((α → ℕ → I) × SourceSpace α) × (α → ℕ → I) ↦
            ((z.1.1, z.2), z.1.2)) (by fun_prop))).aemeasurable]
  exact lintegral_congr fun W' ↦ lintegral_lintegral_swap
    (hG.comp (f := fun z : (α → ℕ → I) × SourceSpace α ↦ ((W', z.1), z.2))
      (by fun_prop)).aemeasurable

/-- `lintegral_gameMeasure_seeded_eq` for the rounded learner. -/
lemma lintegral_gameMeasure_seededTransfer_eq {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {T : ℕ}
    {B : Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hB : MeasurableSet B) :
    ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T {x | (w, x) ∈ B} ∂(seedMeasure α) =
      ∫⁻ p : (α → ℕ → I) × SourceSpace α, ∫⁻ W, onlineKernel (seededTransfer 𝓕 L M δ (p.1, W)) ν T
          (sourceData N p.2) {h | ((p.1, W), (sourceData N p.2, h)) ∈ B}
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
        ∂((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
          (volume : Measure I)).prod (sourceMeasure ν')) :=
  lintegral_gameMeasure_seeded_eq (measurable_seededTransfer 𝓕 L M δ) hN hB

/-- The expectation of the count `𝒜_T` is the sum over `t ∈ [K, T)` of the probabilities that the
index is below the level at round `t`. -/
lemma lintegral_lowIndexCount_le {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (c : ℝ) {T : ℕ} {f : ℕ → ℝ≥0∞}
    (hf : ∀ t, ∀ ht : t ≤ T, Fintype.card α ≤ t →
      ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T
        {x | gridIndex 𝓕 L M δ w t (x.1, Fin.take t ht x.2) i < (c : EReal)} ∂(seedMeasure α) ≤
          f t) :
    ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M δ w i c x : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α) ≤
      ∑ t ∈ Ico (Fintype.card α) T, f t := by
  classical
  set B : Fin T → Set (RoundingSeed α × (Source α × (Fin T → α × ℝ))) := fun t ↦
    {p | gridIndex 𝓕 L M δ p.1 t (p.2.1, Fin.take t t.isLt.le p.2.2) i < (c : EReal)} with hB_def
  have hB (t : Fin T) : MeasurableSet (B t) := measurableSet_gridIndex_lt t.isLt.le i _
  have hcount (w : RoundingSeed α) : ∫⁻ x, (lowIndexCount 𝓕 L M δ w i c x : ℝ≥0∞)
      ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) =
        ∑ t : Fin T, if Fintype.card α ≤ (t : ℕ) then
          gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T {x | (w, x) ∈ B t} else 0 := by
    have hBw (t : Fin T) : MeasurableSet {x | (w, x) ∈ B t} := measurable_prodMk_left (hB t)
    have h (x : Source α × (Fin T → α × ℝ)) : (lowIndexCount 𝓕 L M δ w i c x : ℝ≥0∞) =
        ∑ t : Fin T, if Fintype.card α ≤ (t : ℕ) then
          {x | (w, x) ∈ B t}.indicator (1 : Source α × (Fin T → α × ℝ) → ℝ≥0∞) x else 0 := by
      rw [lowIndexCount, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      simp only [Set.indicator_apply, hB_def, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp_all
    simp_rw [h]
    rw [lintegral_finsetSum _ fun t _ ↦ by
      split_ifs
      exacts [measurable_one.indicator (hBw t), measurable_const]]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs
    exacts [lintegral_indicator_one (hBw t), lintegral_zero]
  have hmeas (t : Fin T) : Measurable fun w ↦
      gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T {x | (w, x) ∈ B t} :=
    measurable_gameMeasure_section (measurable_seededTransfer 𝓕 L M δ) hN (hB t)
  simp_rw [hcount]
  rw [lintegral_finsetSum _ fun t _ ↦ by
    split_ifs
    exacts [hmeas t, measurable_const]]
  calc ∑ t : Fin T, ∫⁻ w, (if Fintype.card α ≤ (t : ℕ) then
        gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T {x | (w, x) ∈ B t} else 0) ∂(seedMeasure α)
  _ ≤ ∑ t : Fin T, (fun m : ℕ ↦ if Fintype.card α ≤ m then f m else 0) t := by
    refine sum_le_sum fun t _ ↦ ?_
    by_cases htK : Fintype.card α ≤ (t : ℕ)
    · simp only [htK, ite_true]
      exact hf t t.isLt.le htK
    · simp [htK]
  _ = ∑ m ∈ range T, if Fintype.card α ≤ m then f m else 0 :=
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ if Fintype.card α ≤ m then f m else 0) T
  _ = ∑ t ∈ Ico (Fintype.card α) T, f t := by
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter, mem_range, mem_Ico]
    omega

omit [Fintype α] [Nonempty α] in
/-- [INC-P013, proofs of Lemmas `lem:opt-sched` and `lem:opt-fast`] **A set of rounds of an arm**
for random source sizes and any learner `π w` that reads the seed `w` measurably. For each grid size
`m ≥ 1` there is a source cost `Λ`, a function of the seed `W'` of the source and of the source
space, with `E e^Λ ≤ C₁(m)`, such that, for every set `J` of rounds on which the grid is `S_m`, the
drift bound of `i` is `l` and the rate is at least `d`, the index of `i` is below `μ_i - ε` at some
round of `J` with probability at most `E[𝟙(d ≤ Λ) + e^Λ e^{-d} C₂(m)]`. The bound of
`lem:types-source` is uniform in the size, so `N'_i` may be random. -/
lemma exists_sourceCost_rounds [Finite α] (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {π : RoundingSeed α → TransferAlgorithm α}
    (hπ : ∀ n a, Measurable fun x : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      (π x.1).policy n x.2 {a})
    {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    (hν : ∀ᵐ x ∂(ν i), x ∈ Set.Icc (0 : ℝ) 1) (hν' : ∀ᵐ x ∂(ν' i), x ∈ Set.Icc (0 : ℝ) 1)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {ε η θ l : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : unitIpm 𝓕 (ν i) (ν' i) ≤ l - η) (hθ : θ = min ε (η / 2))
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ Λ : (α → ℕ → I) × SourceSpace α → ℝ≥0∞, Measurable Λ ∧
      (∫⁻ p, EReal.exp ((Λ p : ℝ≥0∞) : EReal)
        ∂((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
          (volume : Measure I)).prod (sourceMeasure ν')) ≤
        ENNReal.ofReal (1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1))) ∧
      ∀ (T : ℕ) (J : Set ℕ) (B : ℕ → α → ℝ) (d : ℝ), (∀ t ∈ J, M t = m) → (∀ t ∈ J, B t i = l) →
        (∀ t ∈ J, d ≤ δ t) →
        ∫⁻ w, gameMeasure ν' N ν (π w) T {x | ∃ t ∈ J, ∃ ht : t ≤ T,
            gridIndex 𝓕 (B t) M δ w t (x.1, Fin.take t ht x.2) i < (((ν i)[id] - ε : ℝ) : EReal)}
          ∂(seedMeasure α) ≤
        ∫⁻ p, ((if ENNReal.ofReal d ≤ Λ p then 1 else 0) +
            EReal.exp ((Λ p : ℝ≥0∞) : EReal) * ENNReal.ofReal (Real.exp (-d) *
              (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1)))
          ∂((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
            (volume : Measure I)).prod (sourceMeasure ν')) := by
  classical
  -- the rounded source stack of `i`, its frequencies and the analysis law `q̄'`
  set X : ℕ → (α → ℕ → I) × SourceSpace α → ℝ := fun j p ↦
    roundPoint m (p.2.2 i j) (p.1 i j) with hX_def
  set ph : ℕ → (α → ℕ → I) × SourceSpace α → unitGrid m → ℝ := fun n p ↦
    empVec (fun y : unitGrid m ↦ ∑ j ∈ range n, if X j p = (y : ℝ) then 1 else 0) n with hph_def
  set p' : unitGrid m → ℝ := lawVec (unitGrid m) (roundLaw m (ν' i)) with hp'_def
  set qb : ℕ → (unitGrid m → ℝ) → unitGrid m → ℝ := fun n r ↦
    if n = 0 then p'
    else if ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) r p' ≤ η / 2 then r
    else (1 - η / 2) • p' + (η / 2) • r with hqb_def
  have hXm (j : ℕ) : Measurable (X j) := measurable_roundPoint_comp m (by fun_prop) (by fun_prop)
  have := isProbabilityMeasure_roundLaw m (ν i)
  have := isProbabilityMeasure_roundLaw m (ν' i)
  have hsource := by
    have hXs (j : ℕ) : Measurable fun ω : SourceSpace α ↦ ω.2 i j := by fun_prop
    have hlaw := map_roundPoint_stack m i hXs fun j ↦ map_eval_sourceMeasure ν' i j
    have hind := iIndepFun_roundPoint_stack m i hXs (iIndepFun_stack_sourceMeasure ν' i)
    exact types_source (P := roundLaw m (ν' i)) hm h𝓕 (roundLaw_compl_unitGrid m (ν' i)) hXm
      hlaw hind hη hη1
  refine ⟨fun p ↦ (N p.2 i : ℝ≥0∞) * vecKL (ph (N p.2 i) p) (qb (N p.2 i) (ph (N p.2 i) p)), ?_,
    (lintegral_mono fun p ↦ le_iSup (fun n : ℕ ↦ EReal.exp (((n : ℝ≥0∞) *
      vecKL (ph n p) (qb n (ph n p)) : ℝ≥0∞) : EReal)) (N p.2 i)).trans hsource.2,
    fun T J B d hM hB hδ ↦ ?_⟩
  · have h (n : ℕ) : Measurable fun p ↦ (n : ℝ≥0∞) * vecKL (ph n p) (qb n (ph n p)) :=
      measurable_comp_empVec (S := unitGrid m) hXm n fun r ↦ (n : ℝ≥0∞) * vecKL r (qb n r)
    exact (measurable_from_prod_countable_right (f := fun z : ℕ × ((α → ℕ → I) × SourceSpace α) ↦
      (z.1 : ℝ≥0∞) * vecKL (ph z.1 z.2) (qb z.1 (ph z.1 z.2))) h).comp
        (((measurable_pi_apply i).comp (hN.comp measurable_snd)).prodMk measurable_id)
  have h𝓖 := isTestClass_image_unitGrid m h𝓕
  have hPi := roundLaw_compl_unitGrid m (ν i)
  have hPi' := roundLaw_compl_unitGrid m (ν' i)
  -- the rounded laws keep the mean and do not increase the distance
  have hmean : vecMean (lawVec (unitGrid m) (roundLaw m (ν i))) = (ν i)[id] :=
    (integral_id_eq_vecMean hPi).symm.trans
      (integral_id_roundLaw hm (P := ⟨ν i, inferInstance⟩) (mem_unitIntervalLaws_iff.2 hν))
  have hdist : ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕)
      (lawVec (unitGrid m) (roundLaw m (ν i))) p' ≤ l - η :=
    (unitIpm_eq_ipm_lawVec hPi hPi' 𝓕).symm.trans_le ((unitIpm_roundLaw_le hm h𝓕
      (P := ⟨ν i, inferInstance⟩) (Q := ⟨ν' i, inferInstance⟩) (mem_unitIntervalLaws_iff.2 hν)
        (mem_unitIntervalLaws_iff.2 hν')).trans hd)
  refine (lintegral_gameMeasure_seeded_eq (ν := ν) (ν' := ν') hπ hN
    (measurableSet_exists_gridIndex_lt (𝓕 := 𝓕) (M := M) (δ := δ) T J B i
      (((ν i)[id] - ε : ℝ) : EReal))).trans_le ?_
  refine lintegral_mono_ae (hsource.1.mono fun p hp ↦ ?_)
  set n := N p.2 i with hn_def
  have hqb : qb n (ph n p) ∈ probVecs (unitGrid m) := by
    have hp'm : p' ∈ probVecs (unitGrid m) := lawVec_mem_probVecs hPi'
    have hph : n ≠ 0 → ph n p ∈ probVecs (unitGrid m) := fun hn ↦
      empVec_mem_probVecs hn fun j ↦ ⟨⟨_, roundPoint_mem_unitGrid m _ _⟩, rfl⟩
    simp only [hqb_def]
    split_ifs with hn _
    · exact hp'm
    · exact hph hn
    · exact smul_add_smul_mem_probVecs hp'm (hph hn) (by positivity) (by linarith)
  have hcomm (q r : unitGrid m → ℝ) : ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) q r =
      ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) r q := by
    refine iSup_congr fun f ↦ ?_
    rw [← abs_neg, ← sum_neg_distrib]
    exact congrArg _ (sum_congr rfl fun y _ ↦ by ring)
  have hdq : ipm ((fun f (y : unitGrid m) ↦ f y) '' 𝓕)
      (lawVec (unitGrid m) (roundLaw m (ν i))) (qb n (ph n p)) ≤ l - η / 2 := by
    have h1 := ipm_triangle h𝓖 (lawVec (unitGrid m) (roundLaw m (ν i))) p' (qb n (ph n p))
    have h2 := (hcomm p' (qb n (ph n p))).trans_le (hp n)
    linarith
  -- the source data keep the first `N'_i` values
  have hsrc : (((sourceData N p.2).1 i : ℕ) : ℝ≥0∞) * vecKL (empVec (fun y : unitGrid m ↦
      ∑ j ∈ range ((sourceData N p.2).1 i),
        if roundPoint m ((sourceData N p.2).2 i j) (p.1 i j) = (y : ℝ) then 1 else 0)
          ((sourceData N p.2).1 i)) (qb n (ph n p)) ≤ n * vecKL (ph n p) (qb n (ph n p)) := by
    refine le_of_eq ?_
    have h : (fun y : unitGrid m ↦ ∑ j ∈ range n,
        if roundPoint m ((sourceData N p.2).2 i j) (p.1 i j) = (y : ℝ) then 1 else 0) =
          fun y : unitGrid m ↦ ∑ j ∈ range n, if X j p = (y : ℝ) then 1 else 0 :=
      funext fun y ↦ sum_congr rfl fun j hj ↦ by
        simp [sourceData, hX_def, ← hn_def, mem_range.1 hj]
    exact congrArg (fun c ↦ (n : ℝ≥0∞) * vecKL (empVec c n) (qb n (ph n p))) h
  have hround := lintegral_onlineKernel_exists_gridIndex_lt_le (M := M) (δ := δ) h𝓕 π p.1
    (sourceData N p.2) T hM hB hδ hm hε ⟨half_pos hη, by linarith⟩ hθ hqb hdq hsrc
  rw [hmean] at hround
  exact hround

/-- [INC-P013, proofs of Lemmas `lem:opt-sched` and `lem:opt-fast`] **One round of the optimal arm**
for random source sizes. There are source costs `Λ_m`, `m ≥ 1`, functions of the seed `W'` of the
source and of the source space, with `E e^{Λ_m} ≤ C₁(m)`, such that at every round `t` the index of
`i` is below `μ_i - ε` with probability at most `E[𝟙(δ_t ≤ Λ_m) + e^{Λ_m} e^{-δ_t} C₂(m)]`, with
`m = M_t`. The bound of `lem:types-source` is uniform in the size, so `N'_i` may be random. -/
lemma exists_sourceCost (h𝓕 : 𝓕 ∈ unitDistanceClasses) {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    (hν : ∀ᵐ x ∂(ν i), x ∈ Set.Icc (0 : ℝ) 1) (hν' : ∀ᵐ x ∂(ν' i), x ∈ Set.Icc (0 : ℝ) 1)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {ε η θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : unitIpm 𝓕 (ν i) (ν' i) ≤ L i - η) (hθ : θ = min ε (η / 2)) :
    ∃ Λ : ℕ → (α → ℕ → I) × SourceSpace α → ℝ≥0∞,
      (∀ m, 1 ≤ m → Measurable (Λ m)) ∧
      (∀ m, 1 ≤ m → ∫⁻ p, EReal.exp ((Λ m p : ℝ≥0∞) : EReal)
        ∂((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
          (volume : Measure I)).prod (sourceMeasure ν')) ≤
        ENNReal.ofReal (1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1))) ∧
      ∀ T t : ℕ, ∀ ht : t ≤ T, 1 ≤ M t →
        ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T
            {x | gridIndex 𝓕 L M δ w t (x.1, Fin.take t ht x.2) i < (((ν i)[id] - ε : ℝ) : EReal)}
          ∂(seedMeasure α) ≤
        ∫⁻ p, ((if ENNReal.ofReal (δ t) ≤ Λ (M t) p then 1 else 0) +
            EReal.exp ((Λ (M t) p : ℝ≥0∞) : EReal) * ENNReal.ofReal (Real.exp (-δ t) *
              (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (M t + 1) - 1)))
          ∂((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
            (volume : Measure I)).prod (sourceMeasure ν')) := by
  choose! Λ h1 h2 h3 using fun m (hm : 1 ≤ m) ↦ exists_sourceCost_rounds (M := M) (δ := δ) h𝓕
    (measurable_seededTransfer 𝓕 L M δ) hν hν' hN hε hη hη1 hd hθ hm
  refine ⟨Λ, h1, h2, fun T t ht hm ↦ le_trans (lintegral_mono fun w ↦ measure_mono fun x hx ↦ ?_)
    (h3 (M t) hm T {t} (fun _ ↦ L) (δ t) (fun _ ht ↦ congrArg M ht) (fun _ _ ↦ rfl)
      fun _ ht ↦ (congrArg δ ht).ge)⟩
  exact ⟨t, rfl, ht, hx⟩

end Game

end Incognita.P013
