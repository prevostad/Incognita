/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P006.UCB
public import Incognita.P007.UCB
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P007, `lem:ucb-decomp`: the decomposition of the count of a suboptimal arm of `UCB`

Proof of the frozen statement `Incognita.Statements.P007.ucb_pullCount_decomp` of [INC-P007,
Lemma `lem:ucb-decomp`], with exactly its type, on the enlarged run of Lemma `lem:stack`
(`trajMeasure ⊗ streamMeasure`, rewards by count `Y_{a,j}` from LML's `rewardByCount`).

The counting is `Incognita.P006.pullCount_le_add_sum_indicator_of_forall`; at a round `t < T` at
which `a` is pulled with `s = N_a(t) ≥ u` samples and `E_t` fails, the strict inequality
`s Δ / 2 < S_a(t) - s m_a` is `lt_sumRewards_sub_of_not_underestimate`, and
`S_a(t) = Y_{a,1} + ⋯ + Y_{a,s}` is LML's `sum_rewardByCount_eq_sumRewards`. The real inequality
is then read in `ℝ≥0∞`, the sum over `s ∈ [u, T)` being at most the series over `s ≥ u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Incognita.StochasticBandits

open scoped ENNReal

namespace Incognita.P007

/-- The indicator of a set with value `1`, read in `ℝ≥0∞`. -/
lemma ofReal_indicator_one {X : Type*} (S : Set X) (x : X) :
    ENNReal.ofReal (S.indicator (1 : X → ℝ) x) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- [INC-P007, Lemma `lem:ucb-decomp`] For `UCB` with any tie rule, an instance `ν ∈ 𝒫[0, 1]^α`,
a suboptimal arm `a` with `Δ = Δ_a`, an optimal arm `a⋆`, `T ≥ 1` and
`u = max {1, ⌈8 log T / Δ²⌉}`, almost surely on the enlarged run of Lemma `lem:stack`,
`N_a(T) ≤ u + ∑_{t=1}^{T-1} 1(E_t) + ∑_{s ≥ u} 1(Ȳ_{a,s} - m_a > Δ / 2)`. Neither the laws on
`[0, 1]` (`_hν`) nor the optimality of `a⋆` (`_haStar`) are used: the decomposition holds for every
arm `a⋆`, along every run whose pulled arms maximise the index. -/
@[nolint unusedArguments]
theorem ucb_pullCount_decomp {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {a : α} (ha : 0 < Bandits.gap ν a) {aStar : α} (_haStar : Bandits.gap ν aStar = 0)
    {T : ℕ} (hT : 1 ≤ T) {u : ℕ} (hu : u = max 1 ⌈8 * Real.log T / Bandits.gap ν a ^ 2⌉₊) :
    ∀ᵐ ω ∂((Learning.trajMeasure alg (Learning.Environment.bandit ν)).prod
        (Bandits.streamMeasure ν)),
      (Learning.pullCount Learning.IT.action a T ω.1 : ENNReal) ≤ u +
        ∑ t ∈ Finset.Ico 1 T, Set.indicator
          {ω' | 1 ≤ Learning.pullCount Learning.IT.action aStar t ω'.1 ∧
            Incognita.StochasticBandits.hoeffdingIndex t (Learning.history Learning.IT.obs
                Learning.IT.action Learning.IT.feedback t ω'.1) aStar ≤
              ((⨆ b, ∫ x, id x ∂(ν b) : ℝ) : EReal)} (fun _ ↦ (1 : ENNReal)) ω +
        ∑' i : ℕ, Set.indicator
          {ω' | Bandits.gap ν a / 2 <
            (∑ j ∈ Finset.Icc 1 (u + i),
                Learning.rewardByCount Learning.IT.action Learning.IT.feedback a j ω') /
              ((u + i : ℕ) : ℝ) - ∫ x, id x ∂(ν a)} (fun _ ↦ (1 : ENNReal)) ω := by
  set mStar : ℝ := ⨆ b, ∫ x, id x ∂(ν b) with hmStar
  have hm : (ν a)[id] ≤ mStar := le_ciSup (f := fun b ↦ ∫ x, id x ∂(ν b))
    (Set.finite_range _).bddAbove a
  have hgap : gap ν a = mStar - (ν a)[id] := rfl
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hu1 : 1 ≤ u := hu ▸ le_max_left _ _
  have huT : 8 * Real.log T ≤ u * (mStar - (ν a)[id]) ^ 2 := by
    rw [← hgap]
    have : 8 * Real.log T / gap ν a ^ 2 ≤ u := by
      rw [hu]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rwa [div_le_iff₀ (by positivity)] at this
  have hae := (Measure.quasiMeasurePreserving_fst (μ := trajMeasure alg (Environment.bandit ν))
    (ν := streamMeasure ν)).ae (ae_hoeffdingIndex_le_action halg (Environment.bandit ν))
  filter_upwards [hae] with ω hω
  set E : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun t ↦
    {ω' | 1 ≤ pullCount IT.action aStar t ω'.1 ∧ hoeffdingIndex t
      (history IT.obs IT.action IT.feedback t ω'.1) aStar ≤ (mStar : EReal)} with hE
  set B : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦
    {ω' | gap ν a / 2 < (∑ j ∈ Icc 1 s, rewardByCount IT.action IT.feedback a j ω') / (s : ℝ) -
      (ν a)[id]} with hB
  have key := Incognita.P006.pullCount_le_add_sum_indicator_of_forall (A := fun n ω' ↦ IT.action n
    (ω' : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)).1) (ω := ω) (a := a) (T := T) (u := u)
    E B fun t ht hAt hs ↦ or_iff_not_imp_left.2 fun hEt ↦ by
      have hs' : u ≤ pullCount IT.action a t ω.1 := hs
      have hs0 : pullCount IT.action a t ω.1 ≠ 0 := by omega
      have hnot : ¬ (pullCount IT.action aStar t ω.1 ≠ 0 ∧
          empMean IT.action IT.feedback aStar t ω.1 +
            √(2 * Real.log (t + 1) / pullCount IT.action aStar t ω.1) ≤ mStar) := by
        rintro ⟨h0, hle⟩
        refine hEt ⟨Nat.one_le_iff_ne_zero.mpr h0, ?_⟩
        rw [hoeffdingIndex_history_of_ne_zero h0]
        exact EReal.coe_le_coe_iff.mpr hle
      have hlt := lt_sumRewards_sub_of_not_underestimate hω hm ht hAt rfl hs0
        (huT.trans (by gcongr)) hnot
      have hsum := sum_rewardByCount_eq_sumRewards (A := IT.action) (R := IT.feedback) a t ω
      have hpos : (0 : ℝ) < pullCount IT.action a t ω.1 := by exact_mod_cast Nat.pos_of_ne_zero hs0
      change gap ν a / 2 < (∑ j ∈ Icc 1 (pullCount IT.action a t ω.1),
        rewardByCount IT.action IT.feedback a j ω) / (pullCount IT.action a t ω.1 : ℝ) - (ν a)[id]
      rw [hsum, lt_sub_iff_add_lt, lt_div_iff₀ hpos, hgap]
      linarith
  have hind : ∀ S : Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)), (0 : ℝ) ≤ S.indicator 1 ω :=
    fun S ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hE0 : ∑ t ∈ range T, (E t).indicator
      (1 : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ) ω =
      ∑ t ∈ Ico 1 T, (E t).indicator 1 ω := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < T)]
    have : ω ∉ E 0 := fun h ↦ by simp [hE] at h
    simp [Set.indicator_of_notMem this]
  rw [hE0] at key
  have hB' : ∑ s ∈ Ico u T, (B s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      ∑' i, (B (u + i)).indicator (fun _ ↦ 1) ω := by
    rw [sum_Ico_eq_sum_range]
    exact sum_le_tsum _
  calc (pullCount IT.action a T ω.1 : ℝ≥0∞) =
        ENNReal.ofReal (pullCount IT.action a T ω.1 : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (u + ∑ t ∈ Ico 1 T, (E t).indicator 1 ω +
          ∑ s ∈ Ico u T, (B s).indicator 1 ω) := ENNReal.ofReal_le_ofReal key
    _ = u + ∑ t ∈ Ico 1 T, (E t).indicator (fun _ ↦ 1) ω +
          ∑ s ∈ Ico u T, (B s).indicator (fun _ ↦ 1) ω := by
        rw [ENNReal.ofReal_add (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun t _ ↦ hind _))
            (sum_nonneg fun s _ ↦ hind _),
          ENNReal.ofReal_add (Nat.cast_nonneg _) (sum_nonneg fun t _ ↦ hind _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hind _),
          ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hind _)]
        simp only [ofReal_indicator_one]
    _ ≤ _ := add_le_add le_rfl hB'

end Incognita.P007
