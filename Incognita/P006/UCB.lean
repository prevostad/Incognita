/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.P006.Main
public import Incognita.P007.UCB
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.ZetaValues

/-! # P006, `cor:ucb`: `UCB` is batched on `𝖲_K` and consistent at its batch ends on `𝒫`

Proof of the frozen statement `Incognita.Statements.P006.ucb_sequential`
[INC-P006, Corollary `cor:ucb`], with exactly its type.

The paper derives the sequential consistency of `UCB` from the regret bound of [ACF02, Theorem 1]
(Step 2), after identifying the law of ACF02's stack model with that of the canonical interaction
(Step 1). The Lean proof replaces both steps by a direct analysis on the canonical interaction, as
[INC-P007, Proposition `prop:ucb`] does for its index `√(2 log (n + 1) / N)`: the index of `UCB` at
the round `n ≥ K` is `√(2 log n / N)` and its first `K` rounds are fixed, so the lemmas of P007
that read the index do not apply as they stand; those that do not read it are reused
(`prob_exists_pullCount_eq_and_le_sumRewards_sub_le`, `sum_filter_action_le`, `sum_Ico_exp_le`).

* `ae_action_eq_ucbArm`: along almost every run, the arm of each round is `ucbArm`; so the first
  `K` rounds pull `c_1, …, c_K`, every arm has been pulled at every round `n ≥ K`, and the arm of
  such a round has maximal index (`pullCount_ne_zero_of_ucbRun`, `ucbIndex_le_of_ucbRun`).
* `pullCount_le_add_sum_indicator_of_forall`: if, whenever `a` is pulled with `N_a(t) ≥ u`, the run
  is in `E_t` or in `B_{N_a(t)}`, then `N_a(T) ≤ u + ∑_{t<T} 1(E_t) + ∑_{s ∈ [u, T)} 1(B_s)`.
* `ucb_pullCount_le`: `E[N_a(T)] ≤ u + π² / 6 + 2 / Δ_a²` with `u = max(K, ⌈8 log T / Δ_a²⌉)`,
  where `E_t` (an optimal arm underestimated at the round `t`) has probability at most `1 / t²`.
* `isUniformlySuperFastConvergent_ucbAlg`, then consistency through P007's
  `IsUniformlySuperFastConvergent.isConsistent`, and `thm:main`(iii) for the two claims.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits

open scoped ENNReal NNReal

namespace Incognita.P006

open Incognita.BatchedBandits Incognita.StochasticBandits

section Lemmas

variable {α : Type*} [DecidableEq α]

/-! ### Counting the pulls -/

section Counting

variable {Ω : Type*} {A : ℕ → Ω → α} {ω : Ω}

/-- Counting the pulls of `a` [INC-P007, proof of Lemma `lem:ucb-decomp`, in the form used here]:
if, at every round `t < T` at which `a` is pulled and has at least `u` samples, the run is in `E t`
or in `B (N_a(t))`, then `N_a(T) ≤ u + ∑_{t < T} 1(E_t) + ∑_{s ∈ [u, T)} 1(B_s)`. -/
lemma pullCount_le_add_sum_indicator_of_forall {a : α} {T u : ℕ} (E B : ℕ → Set Ω)
    (h : ∀ t < T, A t ω = a → u ≤ pullCount A a t ω →
      ω ∈ E t ∨ ω ∈ B (pullCount A a t ω)) :
    (pullCount A a T ω : ℝ) ≤ u + ∑ t ∈ range T, (E t).indicator 1 ω +
      ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
  set F := (range T).filter fun t ↦ A t ω = a with hF
  have hind : ∀ (S : Set Ω), 0 ≤ S.indicator (1 : Ω → ℝ) ω :=
    fun S ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  let f₁ : ℕ → ℝ := fun s ↦ if s < u then 1 else 0
  let g : ℕ → ℝ := fun s ↦ if u ≤ s then (B s).indicator 1 ω else 0
  have hf₁ : ∀ s, 0 ≤ f₁ s := fun s ↦ by simp only [f₁]; split_ifs <;> norm_num
  have hg : ∀ s, 0 ≤ g s := fun s ↦ by simp only [g]; split_ifs; exacts [hind _, le_rfl]
  have hpt : ∀ t ∈ F, (1 : ℝ) ≤
      f₁ (pullCount A a t ω) + (E t).indicator 1 ω + g (pullCount A a t ω) := by
    intro t ht
    simp only [hF, mem_filter, mem_range] at ht
    by_cases h1 : pullCount A a t ω < u
    · have : f₁ (pullCount A a t ω) = 1 := by simp [f₁, h1]
      linarith [hind (E t), hg (pullCount A a t ω)]
    · rcases h t ht.1 ht.2 (not_lt.mp h1) with h2 | h2
      · rw [Set.indicator_of_mem h2, Pi.one_apply]
        linarith [hf₁ (pullCount A a t ω), hg (pullCount A a t ω)]
      · have : g (pullCount A a t ω) = 1 := by
          simp [g, not_lt.mp h1, Set.indicator_of_mem h2]
        linarith [hf₁ (pullCount A a t ω), hind (E t)]
  have hN : (pullCount A a T ω : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp [pullCount, hF]
  have hsum₁ : ∑ s ∈ range T, f₁ s ≤ u := by
    simp only [f₁]
    rw [Finset.sum_boole]
    have : ((range T).filter (· < u)) ⊆ range u := fun s hs ↦ by simp at hs ⊢; omega
    simpa using (Nat.cast_le (α := ℝ)).mpr ((card_le_card this).trans_eq (card_range u))
  have hsum₂ : ∑ s ∈ range T, g s = ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
    simp only [g]
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc (pullCount A a T ω : ℝ) = ∑ t ∈ F, (1 : ℝ) := hN
    _ ≤ ∑ t ∈ F, (f₁ (pullCount A a t ω) + (E t).indicator 1 ω + g (pullCount A a t ω)) :=
        sum_le_sum hpt
    _ = ∑ t ∈ F, f₁ (pullCount A a t ω) + ∑ t ∈ F, (E t).indicator 1 ω +
          ∑ t ∈ F, g (pullCount A a t ω) := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ ∑ s ∈ range T, f₁ s + ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ range T, g s :=
        add_le_add (add_le_add (P007.sum_filter_action_le a T hf₁)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦ hind _))
          (P007.sum_filter_action_le a T hg)
    _ ≤ u + ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
        rw [hsum₂]
        linarith

end Counting

/-! ### Along a run of `UCB` -/

section Run

variable [Nonempty α] {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {ω : Ω}
  {K : ℕ} {e : Fin K ≃ α}

omit [Nonempty α] in
/-- Along a run, the index of `UCB` of an arm already pulled is its empirical mean plus
`√(2 log n / N_b(n))`. -/
lemma ucbIndex_history_of_ne_zero {n : ℕ} {b : α} (hb : pullCount A b n ω ≠ 0) :
    ucbIndex (history O A R n ω) b =
      empMean A R b n ω + √(2 * Real.log n / pullCount A b n ω) := by
  have h1 : (1 : ℝ) ≤ pullCount A b n ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
  rw [ucbIndex, ← empMean_eq_empMean' (O := O), ← pullCount_eq_pullCount' (O := O) (R' := R),
    max_eq_left h1]

/-- Along a run of `UCB` (the arm of each round is `ucbArm`), every arm has been pulled at every
round `n ≥ K`: the arm `c_{i+1}` is pulled at the round `i < K`. -/
lemma pullCount_ne_zero_of_ucbRun (hrun : ∀ n, A n ω = ucbArm e n (history O A R n ω))
    {n : ℕ} (hn : K ≤ n) (b : α) : pullCount A b n ω ≠ 0 := by
  set i := e.symm b with hi
  have hA : A i ω = b := by
    rw [hrun, ucbArm]
    simp [hi]
  have h1 := pullCount_action_eq_pullCount_add_one (A := A) (i : ℕ) ω
  rw [hA] at h1
  have h2 := pullCount_mono (A := A) b (show (i : ℕ) + 1 ≤ n by omega) ω
  omega

/-- Along a run of `UCB`, the arm of a round `n ≥ K` has maximal index. -/
lemma ucbIndex_le_of_ucbRun (hrun : ∀ n, A n ω = ucbArm e n (history O A R n ω))
    {n : ℕ} (hn : K ≤ n) (b : α) :
    ucbIndex (history O A R n ω) b ≤ ucbIndex (history O A R n ω) (A n ω) := by
  rw [hrun n, ucbArm]
  simp only [not_lt.mpr hn, ↓reduceDIte]
  exact firstArgmax_spec e _ b

/-- [INC-P007, proof of Lemma `lem:ucb-decomp`, second sum, for the index of `UCB`] Along a run of
`UCB`, if `a` is pulled at a round `t < T` at which it has `s ≥ max(K, 1)` samples,
`8 log T ≤ s Δ²` with `Δ = m⋆ - m ≥ 0`, and the arm `a⋆` is not underestimated at the round `t`,
then the sum of the `s` rewards of `a` exceeds `s m` by at least `s Δ / 2`. -/
lemma le_sumRewards_sub_of_ucbRun (hrun : ∀ n, A n ω = ucbArm e n (history O A R n ω))
    {a aStar : α} {mStar m : ℝ} (hm : m ≤ mStar) {T t : ℕ} (ht : t < T) (hA : A t ω = a)
    (hKs : K ≤ pullCount A a t ω) (hs0 : pullCount A a t ω ≠ 0)
    (hsT : 8 * Real.log T ≤ pullCount A a t ω * (mStar - m) ^ 2)
    (hE : ¬ (pullCount A aStar t ω ≠ 0 ∧
      empMean A R aStar t ω + √(2 * Real.log t / pullCount A aStar t ω) ≤ mStar)) :
    pullCount A a t ω * (mStar - m) / 2 ≤ sumRewards A R a t ω - pullCount A a t ω * m := by
  set s := pullCount A a t ω with hs
  have hst : s ≤ t := pullCount_le a t ω
  have hKt : K ≤ t := hKs.trans hst
  have hle := ucbIndex_le_of_ucbRun hrun hKt aStar
  have hStar := pullCount_ne_zero_of_ucbRun hrun hKt aStar
  rw [hA, ucbIndex_history_of_ne_zero hs0, ucbIndex_history_of_ne_zero hStar] at hle
  have hlt : mStar < empMean A R aStar t ω +
      √(2 * Real.log t / pullCount A aStar t ω) := by
    by_contra h
    exact hE ⟨hStar, not_lt.mp h⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
  have hlog : Real.log t ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast ht.le)
  have hsqrt : √(2 * Real.log t / s) ≤ (mStar - m) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ hs']
    nlinarith
  have hmean : empMean A R a t ω = sumRewards A R a t ω / s := by rw [empMean, hs]
  have h1 : mStar - (mStar - m) / 2 < sumRewards A R a t ω / s := by
    rw [← hmean]; linarith
  rw [lt_div_iff₀ hs'] at h1
  linarith

end Run

/-! ### The expected number of pulls of a suboptimal arm -/

section Bound

variable [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Along almost every run of `UCB`, the arm of every round is `ucbArm`. -/
lemma ae_action_eq_ucbArm [Countable α] {K : ℕ} (e : Fin K ≃ α) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] :
    ∀ᵐ ω ∂(trajMeasure (ucbAlg e) (Environment.bandit ν)),
      ∀ n, IT.action n ω = ucbArm e n (history IT.obs IT.action IT.feedback n ω) := by
  rw [ae_all_iff]
  exact fun n ↦ (IT.isAlgEnvSeq_trajMeasure _ _).action_ae_eq_deterministic n

/-- For every natural `t`, `t e^(-4 log t) ≤ 1 / t²` (both sides are `0` at `t = 0`). -/
lemma mul_exp_neg_four_mul_log_le (t : ℕ) :
    (t : ℝ) * Real.exp (-(4 * Real.log t)) ≤ 1 / (t : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · simp [h0]
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast h0
  rw [show 4 * Real.log t = Real.log ((t : ℝ) ^ 4) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_right₀ ht (show 3 ≤ 4 by norm_num), pow_pos (by linarith : (0 : ℝ) < t) 3]

/-- [INC-P007, Lemma `lem:ucb-basic`(b), for the index of `UCB`] For a law `ν_b` on `[0, 1]`, the
probability that `b` has been pulled before the round `t` and that `ȳ_b + √(2 log t / N_b(t))` is
at most its mean is at most `1 / t²`, for every learner. -/
lemma prob_underestimate_log_le [Countable α] {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] {b : α} (hνb : ν b ∈ unitLaws) (t : ℕ) :
    trajMeasure alg (Environment.bandit ν) {ω | pullCount IT.action b t ω ≠ 0 ∧
        empMean IT.action IT.feedback b t ω +
          √(2 * Real.log t / pullCount IT.action b t ω) ≤ (ν b)[id]} ≤
      ENNReal.ofReal (1 / (t : ℝ) ^ 2) := by
  have hsub : HasSubgaussianMGF (fun x ↦ x - (ν b)[id]) (1 / 4) (ν b) :=
    LMLExplore.hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id hνb.2
  have h := prob_exists_empMean_sub_le_neg_sqrt_le (IT.isAlgEnvSeq_trajMeasure alg _) hsub
    (by norm_num) (4 * Real.log t) (t + 1)
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨h0, hle⟩
    refine ⟨t, t.lt_add_one, h0, ?_⟩
    have : 2 * ((1 / 4 : ℝ≥0) : ℝ) * (4 * Real.log t) / pullCount IT.action b t ω =
        2 * Real.log t / pullCount IT.action b t ω := by
      push_cast
      ring
    rw [this]
    linarith
  · push_cast
    simpa using mul_exp_neg_four_mul_log_le t

variable [Fintype α]

/-- [INC-P006, proof of Corollary `cor:ucb`, Step 2, in the form of INC-P007 Proposition
`prop:ucb`] For every instance with laws on `[0, 1]`, every suboptimal arm `a` and every `T`,
`E[N_a(T)] ≤ u + π² / 6 + 2 / Δ_a²`, with `u = max(K, ⌈8 log T / Δ_a²⌉)`. -/
lemma ucb_pullCount_le (e : Fin (Fintype.card α) ≃ α) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ productClass fun _ : α ↦ unitLaws) {a : α} (ha : 0 < gap ν a) (T : ℕ) :
    ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure (ucbAlg e) (Environment.bandit ν)) ≤
      max (Fintype.card α) ⌈8 * Real.log T / gap ν a ^ 2⌉₊ + Real.pi ^ 2 / 6 +
        2 / gap ν a ^ 2 := by
  set P := trajMeasure (ucbAlg e) (Environment.bandit ν) with hP
  have hA := (IT.isAlgEnvSeq_trajMeasure (ucbAlg e) (Environment.bandit ν)).measurable_action
  have hR := (IT.isAlgEnvSeq_trajMeasure (ucbAlg e) (Environment.bandit ν)).measurable_feedback
  set aStar := bestArm ν
  set Δ := gap ν a with hΔ
  have hΔeq : Δ = (ν aStar)[id] - (ν a)[id] := gap_eq_bestArm_sub
  have hm : (ν a)[id] ≤ (ν aStar)[id] := le_bestArm a
  set u : ℕ := max (Fintype.card α) ⌈8 * Real.log T / Δ ^ 2⌉₊ with hu_def
  have hK1 : 1 ≤ Fintype.card α := Fintype.card_pos
  have hKu : Fintype.card α ≤ u := le_max_left _ _
  have huT : 8 * Real.log T ≤ u * ((ν aStar)[id] - (ν a)[id]) ^ 2 := by
    rw [← hΔeq]
    have : 8 * Real.log T / Δ ^ 2 ≤ u :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rwa [div_le_iff₀ (by positivity)] at this
  set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω | pullCount IT.action aStar t ω ≠ 0 ∧
    empMean IT.action IT.feedback aStar t ω +
      √(2 * Real.log t / pullCount IT.action aStar t ω) ≤ (ν aStar)[id]} with hE
  set B : ℕ → Set (ℕ → Round Unit α ℝ) := fun s ↦ {ω | ∃ n, pullCount IT.action a n ω = s ∧
    s * Δ / 2 ≤ sumRewards IT.action IT.feedback a n ω - s * (ν a)[id]} with hB
  have hEm : ∀ t, MeasurableSet (E t) := fun t ↦ by
    simp only [hE, measurableSet_setOfPred]
    fun_prop
  have hBm : ∀ s, MeasurableSet (B s) := fun s ↦ by
    simp only [hB, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ ?_
    simp only [measurableSet_setOfPred]
    fun_prop
  have hbound : ∀ᵐ ω ∂P, (pullCount IT.action a T ω : ℝ) ≤ u +
      ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
    filter_upwards [ae_action_eq_ucbArm e ν] with ω hω
    refine pullCount_le_add_sum_indicator_of_forall E B fun t ht hAt hut ↦ ?_
    by_cases hEt : ω ∈ E t
    · exact Or.inl hEt
    · refine Or.inr ⟨t, rfl, ?_⟩
      have h := le_sumRewards_sub_of_ucbRun hω hm ht hAt (hKu.trans hut) (by omega)
        (huT.trans (by gcongr)) hEt
      rwa [← hΔeq] at h
  have hintE : ∀ t, Integrable ((E t).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    fun t ↦ (integrable_const 1).indicator (hEm t)
  have hintB : ∀ s, Integrable ((B s).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    fun s ↦ (integrable_const 1).indicator (hBm s)
  have hint : ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P ≤ ∫ ω, ((u : ℝ) +
      ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ Ico u T, (B s).indicator 1 ω) ∂P :=
    integral_mono_ae (integrable_pullCount hA a T)
      (((integrable_const (u : ℝ)).add (integrable_finsetSum _ fun t _ ↦ hintE t)).add
        (integrable_finsetSum _ fun s _ ↦ hintB s)) hbound
  have heq : ∫ ω, ((u : ℝ) + ∑ t ∈ range T, (E t).indicator 1 ω +
      ∑ s ∈ Ico u T, (B s).indicator 1 ω) ∂P =
      u + ∑ t ∈ range T, P.real (E t) + ∑ s ∈ Ico u T, P.real (B s) := by
    rw [integral_add, integral_add, integral_finsetSum, integral_finsetSum, integral_const]
    · simp only [integral_indicator_one (hEm _), integral_indicator_one (hBm _), probReal_univ,
        smul_eq_mul, one_mul]
    · exact fun s _ ↦ hintB s
    · exact fun t _ ↦ hintE t
    · exact integrable_const _
    · exact integrable_finsetSum _ fun t _ ↦ hintE t
    · exact (integrable_const _).add (integrable_finsetSum _ fun t _ ↦ hintE t)
    · exact integrable_finsetSum _ fun s _ ↦ hintB s
  rw [heq] at hint
  -- the underestimation of `a⋆`
  have hE' : ∑ t ∈ range T, P.real (E t) ≤ Real.pi ^ 2 / 6 := by
    have h1 : ∀ t, P.real (E t) ≤ 1 / (t : ℝ) ^ 2 := fun t ↦
      ENNReal.toReal_le_of_le_ofReal (by positivity) (prob_underestimate_log_le (hν aStar) t)
    refine (sum_le_sum fun t _ ↦ h1 t).trans ?_
    exact hasSum_zeta_two.summable.sum_le_tsum _ (fun t _ ↦ by positivity) |>.trans_eq
      hasSum_zeta_two.tsum_eq
  -- the overestimation of `a`
  have hB' : ∑ s ∈ Ico u T, P.real (B s) ≤ 2 / Δ ^ 2 := by
    have h1 : ∀ s, P.real (B s) ≤ Real.exp (-2 * (s * Δ / 2) ^ 2 / s) := fun s ↦
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        (P007.prob_exists_pullCount_eq_and_le_sumRewards_sub_le (hν a) s (by positivity))
    exact (sum_le_sum fun s _ ↦ h1 s).trans (P007.sum_Ico_exp_le ha (hK1.trans hKu) T)
  linarith

/-- `UCB` is uniformly super-fast convergent on `𝒫[0, 1]^α` with the constant `2K + 18`: for
`T ≥ 2`, since `Δ_a ≤ 1`, `π² / 6 ≤ 2` and `log T ≥ log 2 > 1 / 2`,
`u + π² / 6 + 2 / Δ_a² ≤ 8 log T / Δ_a² + (K + 5) / Δ_a² ≤ (2K + 18) log T / Δ_a²`. -/
lemma isUniformlySuperFastConvergent_ucbAlg (e : Fin (Fintype.card α) ≃ α) :
    IsUniformlySuperFastConvergent (ucbAlg e) (productClass fun _ : α ↦ unitLaws)
      (2 * Fintype.card α + 18) := by
  intro ν hν _ a ha T hT
  have h := ucb_pullCount_le e hν ha T
  have hΔ1 : gap ν a ≤ 1 := by
    rw [gap_eq_bestArm_sub]
    have h1 := integral_id_mem_Icc_of_mem_unitLaws (hν (bestArm ν))
    have h2 := integral_id_mem_Icc_of_mem_unitLaws (hν a)
    linarith [h1.2, h2.1]
  set Δ := gap ν a
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hsq : Δ ^ 2 ≤ 1 := by nlinarith
  have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hx : 0 ≤ 8 * Real.log T / Δ ^ 2 := by positivity
  have hK0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hu : ((max (Fintype.card α) ⌈8 * Real.log T / Δ ^ 2⌉₊ : ℕ) : ℝ) ≤
      Fintype.card α + 8 * Real.log T / Δ ^ 2 + 1 := by
    rw [Nat.cast_max]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one hx).le.trans (by linarith))
  have e1 : (8 * Real.log T / Δ ^ 2) * Δ ^ 2 = 8 * Real.log T := div_mul_cancel₀ _ hΔ2.ne'
  have e2 : (2 / Δ ^ 2) * Δ ^ 2 = 2 := div_mul_cancel₀ _ hΔ2.ne'
  have hle := mul_le_mul_of_nonneg_right hu hΔ2.le
  rw [add_mul, add_mul, e1] at hle
  have hpi' : Real.pi ^ 2 / 6 * Δ ^ 2 ≤ 2 := by nlinarith
  have hK1 : (Fintype.card α : ℝ) * Δ ^ 2 ≤ Fintype.card α := by nlinarith
  have hKL : (Fintype.card α : ℝ) * (1 / 2) ≤ Fintype.card α * Real.log T :=
    mul_le_mul_of_nonneg_left (by linarith) hK0
  refine h.trans ?_
  rw [le_div_iff₀ hΔ2, add_mul, add_mul, e2]
  linarith

/-- [INC-P006, proof of Corollary `cor:ucb`, Step 2] `UCB` is sequentially consistent on `𝒫`:
it is consistent on `𝒫[0, 1]^α ⊇ 𝒫` (P007's `IsUniformlySuperFastConvergent.isConsistent`). -/
lemma isConsistent_ucbAlg (e : Fin (Fintype.card α) ≃ α) :
    LMLExplore.Bandits.IsConsistent (ucbAlg e) (unitBandits α) :=
  (isUniformlySuperFastConvergent_ucbAlg e).isConsistent.mono fun _ hν a ↦ hν.1 a

end Bound

end Lemmas

/-! ### Corollary `cor:ucb` -/

/-- [INC-P006, Corollary `cor:ucb`] Let `K ≥ 2`. The learner `UCB` is batched on `𝖲_K` and
consistent at the batch ends of `𝖲_K` on `𝒫`. By Theorem `thm:main`(iii) with `s = K`: `UCB`
pulls `c_{n+1}` at the rounds `n < K` whatever the history, and it is sequentially consistent on
`𝒫` (`isConsistent_ucbAlg`). -/
theorem ucb_sequential {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    Incognita.BatchedBandits.IsBatched (Incognita.BatchedBandits.ucbAlg e)
        (Incognita.BatchedBandits.Grid.sequential (Fintype.card α) (max_le hK le_rfl)) ∧
      Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.ucbAlg e)
        (Incognita.BatchedBandits.Grid.sequential (Fintype.card α) (max_le hK le_rfl))
        (Incognita.BatchedBandits.unitBandits α) := by
  refine ⟨(isBatched_sequential_iff hK _ _).2 fun n hn h h' _ _ ↦ ?_,
    (isConsistentAtBatchEnds_sequential_iff hK _ subset_rfl _).2 (isConsistent_ucbAlg e)⟩
  simp [ucbAlg_policy, ucbArm, hn]

end Incognita.P006
