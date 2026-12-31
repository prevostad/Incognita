/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.ForMathlib.Probability.Independence.CountEvents
public import Incognita.ForMathlib.Probability.StrongLawDeviation
public import LMLExplore.Probability.ProductMeasure.Blocks
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import LeanMachineLearning.Online.Bandit.Regret

/-! # P019, `prop:free`: the leader by votes of blocks

The learner of [INC-P019, Proposition `prop:free`] compares two arms by the votes of `M` disjoint
blocks of `H` samples of each: the arm `c` beats the arm `b` if more than half of the blocks have a
larger sum for `c`. The leader is an arm that beats the largest number of arms. With laws that only
have finite means, a block votes for the wrong arm with a probability that tends to `0` as
`H → ∞`, without a rate; the majority of the `M` votes is then wrong with probability at most `4⁻ᴹ`,
for a block length `H` that depends on the instance but not on `M`.

The paper takes medians of block means (Definition `def:medians`) in place of the votes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Bandits Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P019

variable {α : Type*} [MeasurableSpace α]

/-- **One block** [INC-P019, proof of Proposition `prop:free`]. If the law of `a` has a smaller mean
than the law of `o`, the probability that the sum of `H` samples of `a` is at least that of `H`
samples of `o` tends to `0` as `H → ∞`. -/
lemma tendsto_streamMeasure_sum_le_sum (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ∀ c, Integrable id (ν c)) {a o : α} (h : (ν a)[id] < (ν o)[id]) :
    Tendsto (fun H : ℕ ↦ streamMeasure ν
      {x | ∑ j ∈ range H, x j o ≤ ∑ j ∈ range H, x j a}) atTop (𝓝 0) := by
  set g := (ν o)[id] - (ν a)[id] with hg
  have hg0 : 0 < g := sub_pos.2 h
  let F : (α → ℝ) → ℝ := fun y ↦ y a - y o
  have hF : Measurable F := by fun_prop
  let X : ℕ → (ℕ → α → ℝ) → ℝ := fun j x ↦ F (x j)
  have hint : Integrable (X 0) (streamMeasure ν) :=
    (integrable_eval_streamMeasure ν 0 a (hν a)).sub (integrable_eval_streamMeasure ν 0 o (hν o))
  have hmean : ∫ x, X 0 x ∂streamMeasure ν = -g := by
    change ∫ x, (x 0 a - x 0 o) ∂streamMeasure ν = -g
    rw [integral_sub (integrable_eval_streamMeasure ν 0 a (hν a))
      (integrable_eval_streamMeasure ν 0 o (hν o)), integral_eval_streamMeasure,
      integral_eval_streamMeasure, hg]
    ring
  have hind : iIndepFun X (streamMeasure ν) :=
    (iIndepFun_eval_streamMeasure' ν).comp (fun _ ↦ F) fun _ ↦ hF
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) (streamMeasure ν) (streamMeasure ν) :=
    IdentDistrib.comp ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hasLaw_eval_streamMeasure ν i).map_eq.trans (hasLaw_eval_streamMeasure ν 0).map_eq.symm⟩ hF
  have key := (tendsto_measure_exists_mul_add_lt_sum_range hint (fun i j hij ↦ hind.indepFun hij)
    hid (half_pos hg0)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (show (0 : ℝ) < g / 4 by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  refine measure_mono fun x hx ↦ ⟨H, ?_⟩
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hx' : 0 ≤ ∑ i ∈ range H, X i x := by
    change 0 ≤ ∑ i ∈ range H, (x i a - x i o)
    rw [sum_sub_distrib]
    exact sub_nonneg.2 hx
  rw [hmean]
  nlinarith

/-- **The votes of the blocks** [INC-P019, proof of Proposition `prop:free`]. If the law of `a` has
a smaller mean than the law of `o`, then for `H` large, whatever `M`, at least half of the `M`
blocks of `H` samples vote for `a` against `o` with probability at most `4⁻ᴹ`. -/
lemma eventually_streamMeasure_votes_le (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ∀ c, Integrable id (ν c)) {a o : α} (h : (ν a)[id] < (ν o)[id]) :
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, streamMeasure ν {x | M ≤ 2 * #{i ∈ range M |
      ∑ j ∈ range H, x (i * H + j) o ≤ ∑ j ∈ range H, x (i * H + j) a}} ≤ (4⁻¹ : ℝ≥0∞) ^ M := by
  classical
  have h4 : (0 : ℝ≥0∞) < 4⁻¹ ^ 4 := by
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_pos.2 (by norm_num)
  filter_upwards [(tendsto_streamMeasure_sum_le_sum ν hν h).eventually_le_const h4] with H hH M
  let S : Set (Fin H → α → ℝ) := {y | ∑ j, y j o ≤ ∑ j, y j a}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  let E : ℕ → Set (ℕ → α → ℝ) := fun i ↦ seqBlock H i ⁻¹' S
  have hE (i : ℕ) (x : ℕ → α → ℝ) : x ∈ E i ↔
      ∑ j ∈ range H, x (i * H + j) o ≤ ∑ j ∈ range H, x (i * H + j) a := by
    simp only [E, S, Set.mem_preimage, Set.mem_ofPred_eq, seqBlock_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ x (i * H + j) o),
      Fin.sum_univ_eq_sum_range (fun j ↦ x (i * H + j) a)]
  have hlaw (i : ℕ) : streamMeasure ν (E i) = streamMeasure ν (E 0) := by
    have h1 (i : ℕ) := (measurePreserving_seqBlock (fun _ : ℕ ↦ Measure.infinitePi ν) H
      i).measure_preimage hS.nullMeasurableSet
    exact (h1 i).trans (h1 0).symm
  have hp (i : ℕ) : streamMeasure ν (E i) ≤ (4⁻¹ : ℝ≥0∞) ^ 4 := by
    rw [hlaw i]
    refine le_trans (measure_mono fun x hx ↦ ?_) hH
    simpa using (hE 0 x).1 hx
  have hind : iIndepSet E (streamMeasure ν) := by
    rw [iIndepSet_iff_meas_biInter fun i ↦ measurable_seqBlock H i hS]
    exact fun s ↦ (iIndepFun_seqBlock (fun _ : ℕ ↦ Measure.infinitePi ν) H).meas_biInter
      fun i _ ↦ ⟨S, hS, rfl⟩
  have key := measure_card_le_two_mul_card_filter_mem_le hind hp (range M)
  simpa only [card_range, hE] using key

/-- **The leader by votes of blocks** [INC-P019, proof of Proposition `prop:free`]. There is a rule
`L H M` that chooses an arm from the first `M H` samples of every arm, and that chooses a given
sub-optimal arm with probability at most `K² 4⁻ᴹ`, for `H` large and every `M`, when all the laws
have finite means: the arm that beats the largest number of arms by a majority of the votes of the
`M` blocks of `H` samples. -/
lemma exists_blockLeader [Fintype α] [Nonempty α] :
    ∃ L : ℕ → ℕ → (α → ℕ → ℝ) → α, (∀ H M, Measurable (L H M)) ∧
      (∀ H M X X', (∀ c, ∀ i < M * H, X c i = X' c i) → L H M X = L H M X') ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], (∀ c, Integrable id (ν c)) → ∀ a, 0 < gap ν a →
        ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, streamMeasure ν {x | L H M (fun c i ↦ x i c) = a} ≤
          (Fintype.card α : ℝ≥0∞) ^ 2 * (4⁻¹ : ℝ≥0∞) ^ M := by
  classical
  let e := (Fintype.equivFin α).symm
  -- the number of the blocks that vote for `c` against `b`
  let V : ℕ → ℕ → (α → ℕ → ℝ) → α → α → ℕ := fun H M X c b ↦
    #{i ∈ range M | ∑ j ∈ range H, X b (i * H + j) < ∑ j ∈ range H, X c (i * H + j)}
  let score : ℕ → ℕ → (α → ℕ → ℝ) → α → ℝ := fun H M X c ↦ (#{b | M < 2 * V H M X c b} : ℕ)
  have hVm (H M : ℕ) (c b : α) : Measurable fun X ↦ V H M X c b := by
    simp only [V, card_filter]
    exact Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const
  have hscore (H M : ℕ) (c : α) : Measurable fun X ↦ score H M X c := by
    simp only [score, card_filter]
    refine measurable_from_nat.comp (Finset.measurable_fun_sum _ fun b _ ↦ Measurable.ite
      (measurableSet_lt measurable_const ((hVm H M c b).const_mul 2)) measurable_const
      measurable_const)
  refine ⟨fun H M X ↦ firstArgmax e (score H M X), fun H M ↦ measurable_firstArgmax e (hscore H M),
    fun H M X X' hX ↦ ?_, fun ν _ hν a ha ↦ ?_⟩
  · have hsum (c : α) (i : ℕ) (hi : i ∈ range M) :
        ∑ j ∈ range H, X c (i * H + j) = ∑ j ∈ range H, X' c (i * H + j) :=
      sum_congr rfl fun j hj ↦ hX c _ <| by
        have h1 : (i + 1) * H ≤ M * H := Nat.mul_le_mul_right H (mem_range.1 hi)
        have h2 := mem_range.1 hj
        rw [Nat.succ_mul] at h1
        omega
    have hV (c b : α) : V H M X c b = V H M X' c b :=
      congrArg card (filter_congr fun i hi ↦ by rw [hsum c i hi, hsum b i hi])
    have : score H M X = score H M X' := by
      funext c
      simp only [score, hV]
    simp only [this]
  · -- for `H` large, all the comparisons of an optimal arm with a sub-optimal arm are right
    have hev : ∀ᶠ H : ℕ in atTop, ∀ p : α × α, (ν p.2)[id] < (ν p.1)[id] → ∀ M : ℕ,
        streamMeasure ν {x | M ≤ 2 * #{i ∈ range M | ∑ j ∈ range H, x (i * H + j) p.1 ≤
          ∑ j ∈ range H, x (i * H + j) p.2}} ≤ (4⁻¹ : ℝ≥0∞) ^ M :=
      eventually_all.2 fun p ↦ by
        by_cases hp : (ν p.2)[id] < (ν p.1)[id]
        · filter_upwards [eventually_streamMeasure_votes_le ν hν hp] with H hH _ using hH
        · exact .of_forall fun _ h ↦ absurd h hp
    filter_upwards [hev] with H hH M
    let W : α × α → Set (ℕ → α → ℝ) := fun p ↦ {x | (ν p.2)[id] < (ν p.1)[id] ∧
      M ≤ 2 * #{i ∈ range M | ∑ j ∈ range H, x (i * H + j) p.1 ≤ ∑ j ∈ range H, x (i * H + j) p.2}}
    have hW (p : α × α) : streamMeasure ν (W p) ≤ (4⁻¹ : ℝ≥0∞) ^ M := by
      by_cases hp : (ν p.2)[id] < (ν p.1)[id]
      · exact (measure_mono fun x (hx : x ∈ W p) ↦ hx.2).trans (hH p hp M)
      · have : W p = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hp hx.1
        simp [this]
    obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun c ↦ (ν c)[id])
    have hle (c : α) : (ν c)[id] ≤ (ν o)[id] := by
      rw [ho]
      exact le_ciSup (f := fun c ↦ (ν c)[id]) (Set.finite_range _).bddAbove c
    have hao : (ν a)[id] < (ν o)[id] := by
      rw [ho]
      exact sub_pos.1 ha
    have hsub : {x : ℕ → α → ℝ | firstArgmax e (score H M fun c i ↦ x i c) = a} ⊆ ⋃ p, W p := by
      intro x hx
      by_contra hno
      -- the arms of larger mean win their comparisons
      have hwin (c b : α) (hcb : (ν b)[id] < (ν c)[id]) : M < 2 * V H M (fun c i ↦ x i c) c b := by
        by_contra hlt
        refine hno (Set.mem_iUnion.2 ⟨(c, b), hcb, ?_⟩)
        have hsplit := card_filter_add_card_filter_not (s := range M) (fun i ↦
          ∑ j ∈ range H, x (i * H + j) b < ∑ j ∈ range H, x (i * H + j) c)
        simp only [not_lt, card_range] at hsplit
        simp only [V] at hlt
        change M ≤ 2 * #{i ∈ range M | ∑ j ∈ range H, x (i * H + j) c ≤
          ∑ j ∈ range H, x (i * H + j) b}
        omega
      -- two arms do not beat each other
      have hanti (c b : α) (hcb : M < 2 * V H M (fun c i ↦ x i c) c b) :
          ¬ M < 2 * V H M (fun c i ↦ x i c) b c := by
        intro hbc
        have hdisj : Disjoint
            {i ∈ range M | ∑ j ∈ range H, x (i * H + j) b < ∑ j ∈ range H, x (i * H + j) c}
            {i ∈ range M | ∑ j ∈ range H, x (i * H + j) c < ∑ j ∈ range H, x (i * H + j) b} :=
          disjoint_filter.2 fun i _ h1 h2 ↦ h1.not_gt h2
        have hcard := card_union_of_disjoint hdisj
        have hM := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
            {i ∈ range M | ∑ j ∈ range H, x (i * H + j) b < ∑ j ∈ range H, x (i * H + j) c} ∪
            {i ∈ range M | ∑ j ∈ range H, x (i * H + j) c < ∑ j ∈ range H, x (i * H + j) b} ⊆
              range M)
        rw [card_range] at hM
        simp only [V] at hcb hbc
        omega
      -- so `a` beats fewer arms than `o`
      have hlt : #{b | M < 2 * V H M (fun c i ↦ x i c) a b} <
          #{b | M < 2 * V H M (fun c i ↦ x i c) o b} := by
        refine card_lt_card (ssubset_iff_of_subset (fun b hb ↦ ?_) |>.2 ⟨a, ?_, ?_⟩)
        · rw [mem_filter_univ] at hb ⊢
          refine hwin o b (lt_of_le_of_ne (hle b) fun hbo ↦ ?_)
          exact hanti a b hb (hwin b a (hbo ▸ hao))
        · rw [mem_filter_univ]
          exact hwin o a hao
        · rw [mem_filter_univ]
          exact fun h ↦ hanti a a h h
      have hmax := firstArgmax_spec e (score H M fun c i ↦ x i c) o
      rw [show firstArgmax e (score H M fun c i ↦ x i c) = a from hx] at hmax
      exact absurd (Nat.cast_le.1 hmax) (not_le.2 hlt)
    calc streamMeasure ν {x | firstArgmax e (score H M fun c i ↦ x i c) = a}
      _ ≤ ∑ p, streamMeasure ν (W p) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _p : α × α, (4⁻¹ : ℝ≥0∞) ^ M := sum_le_sum fun p _ ↦ hW p
      _ = (Fintype.card α : ℝ≥0∞) ^ 2 * (4⁻¹ : ℝ≥0∞) ^ M := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, sq, Nat.cast_mul]

end Incognita.P019
