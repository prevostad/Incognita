/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.P014.TwoAheadExplicit

/-! # P014, `lem:kdev` and `lem:tail`: wrong estimates of TwoAhead are rare

Proofs of the frozen statements, with exactly their types (up to the names of unused binders):

* `Incognita.P014.empirical_divergence_tail` [INC-P014, Lemma `lem:kdev`];
* `Incognita.P014.wrong_estimates_rare` [INC-P014, Lemma `lem:tail`].

The second one follows the paper: the four causes of `TwoAhead.wrong_estimate_cases`, and one union
bound for each, over the ranks (`measure_exists_subopt_leader_le`) or over the counts
(`measure_iUnion_subtype_le`). The first one is marked `nolint unusedArguments`: its signature is
fixed by the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- **Deviations of the empirical divergence** [INC-P014, Lemma `lem:kdev`]:
`measure_lt_abs_toReal_dInf_sub_le` for the law of the arm `a` at the level `m⋆`. -/
@[nolint unusedArguments]
theorem empirical_divergence_tail {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (ν a) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | TwoAhead.zetaBar Ka * (TwoAhead.kappaBar ms * n) ^ (-(1 / 3) : ℝ) / 8 <
        |(LMLExplore.Bandits.dInf unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Y i ω)) ms).toReal - Ka|} ≤
      TwoAhead.devConst ms Ka * (n : ℝ) ^ (2 / 3 : ℝ) *
        Real.exp (-(TwoAhead.devRate ms Ka * (n : ℝ) ^ (1 / 4 : ℝ))) := by
  obtain ⟨-, hma, -, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν a
  have hms0 : 0 ≤ ms := hms ▸ hma.1.trans
    (le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove a)
  have hms1 : ms < 1 := hms ▸ hν.2
  have hk : 0 < Ka := by rw [hKa, hms]; exact P000.toReal_dInf_pos hν ha
  have h := measure_lt_abs_toReal_dInf_sub_le (hν.1 a) hind hlaw hn hms0 hms1 hk hKa
  have hD : 0 ≤ TwoAhead.devConst ms Ka := by
    have := TwoAhead.kappaBar_pos hms0 hms1
    have : 0 < 1 - ms := by linarith
    unfold TwoAhead.devConst
    positivity
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa only [mul_div_right_comm, neg_mul] using h

/-- A union bound over the integers `n > x`, `x ≥ 0`, with a summable bound of the terms. -/
private lemma measure_iUnion_subtype_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Set Ω} {q : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hq : ∀ n, 0 ≤ q n)
    (hs : Summable fun n ↦ q (n + 1)) (hP : ∀ n, 1 ≤ n → P (S n) ≤ ENNReal.ofReal (q n)) :
    P (⋃ n : {n : ℕ // x < n}, S n) ≤ ENNReal.ofReal (∑' n : {n : ℕ // x < n}, q n) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hq _)
    (((summable_nat_add_iff 1).mp hs).comp_injective Subtype.val_injective)]
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦
    hP n (Nat.cast_pos.mp (hx.trans_lt n.property)))

/-- [INC-P014, proof of Lemma `lem:tail`, Step 1] The probability that the leader is sub-optimal at
some `t_ℓ`, `ℓ ≥ i₀ + 2`, with `h_ℓ > y`. -/
lemma measure_exists_subopt_leader_le {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ c, 0 < gap ν c)
    (e : Fin (Fintype.card α) ≃ α) {g : Grid (Fintype.card α)} {lev : ℕ → ℝ} {U : ℕ → ℕ}
    (hin : TwoAhead.IsInput g lev U) {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    (hC : 0 ≤ TwoAhead.leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν)) (y : ℝ) :
    trajMeasure (twoAhead e g lev U) (Environment.bandit ν)
      (⋃ m, {ω | i₀ ≤ m ∧ y < lev (g.t (m + 2)) ∧
        0 < gap ν (TwoAhead.leader e g U (m + 2) (IT.hist (g.t (m + 2)) ω))}) ≤
      ENNReal.ofReal (6 * TwoAhead.leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) /
        minGap ν * Real.exp (-(minGap ν * y / (12 * X)))) := by
  have hΔ := (TwoAhead.minGap_pos_le_one hν hsub).1
  set P := trajMeasure (twoAhead e g lev U) (Environment.bandit ν)
  set C := TwoAhead.leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν)
  set Δ := minGap ν
  set E := Real.exp (-(Δ * y / (12 * X))) with hE
  let f : ℕ → ℝ := fun i ↦ ((g.t i : ℝ) - g.t (i - 1)) * (g.t i : ℝ) ^ (-(1 + Δ / 6))
  have hf (i : ℕ) : 0 ≤ f i :=
    mul_nonneg (sub_nonneg.mpr (g.t_le_t (Nat.sub_le i 1))) (by positivity)
  refine (measure_iUnion_le _).trans ((tsum_le_tsum (g := fun m ↦
    ENNReal.ofReal (C * E * f (m + 3))) fun m ↦ ?_).trans
      (ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_))
  · by_cases hm : i₀ ≤ m ∧ y < lev (g.t (m + 2))
    swap
    · refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) zero_le
      rintro ω ⟨h1, h2, -⟩
      exact hm ⟨h1, h2⟩
    obtain ⟨hm1, hm2⟩ := hm
    refine le_trans (measure_mono (t := {ω | 0 < gap ν (TwoAhead.leader e g U (m + 2)
      (IT.hist (g.t (m + 2)) ω))}) (by rintro ω ⟨-, -, h⟩; exact h)) ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((TwoAhead.measureReal_subopt_leader_le hν hsub e hin hfit
      (hi₀.trans hm1) hm1).trans ?_)
    have h1 : Real.exp (-(Δ * lev (g.t (m + 1)) / 12)) ≤ E := by
      rw [hE, Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have := hm2.le.trans (hfit.level_succ_le (m + 1) (by omega))
      nlinarith [mul_le_mul_of_nonneg_left this hΔ.le]
    have h2 : 1 ≤ (g.t (m + 3) : ℝ) - g.t (m + 3 - 1) := by
      have : g.t (m + 2) + 1 ≤ g.t (m + 3) := g.strictMono (Nat.lt_succ_self _)
      have : (g.t (m + 2) : ℝ) + 1 ≤ g.t (m + 3) := by exact_mod_cast this
      simp only [show m + 3 - 1 = m + 2 by omega]
      linarith
    have h3 : (g.t (m + 3) : ℝ) ^ (-(1 + Δ / 6)) ≤ f (m + 3) :=
      le_mul_of_one_le_left (by positivity) h2
    gcongr
  · rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (by positivity) (hf _),
      ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∑ m ∈ Finset.range N, f (m + 3) ≤ 6 / Δ := by
      have h2 := (g.sum_mul_rpow_le (θ := Δ / 6) (by positivity) (N + 3)).trans
        (g.rpow_neg_div_le (θ := Δ / 6) (by positivity))
      rw [one_div_div] at h2
      refine le_trans ?_ h2
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 N 3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
        fun i _ _ ↦ hf i
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- **The cost of wrong estimates** [INC-P014, Lemma `lem:tail`]: by `TwoAhead.wrong_estimate_cases`
a wrong estimate has four causes; `measure_exists_subopt_leader_le` bounds the first one, and a
union bound over the counts each of the three others. -/
theorem wrong_estimates_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal)
    {y : ℝ} (hy : 0 ≤ y) :
    (trajMeasure (twoAhead e g lev U) (Environment.bandit ν)).real
        {ω | ∃ ℓ, i₀ + 2 ≤ ℓ ∧ y < lev (g.t ℓ) ∧
          TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω) ≠ a ∧
            (TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω) a = ⊤ ∨
              TwoAhead.margin g lev ℓ * Ka / 4 <
                |(TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω) a).toReal - Ka|)} ≤
      6 * TwoAhead.leaderConst (Fintype.card α) ms (minGap ν) / minGap ν *
          Real.exp (-(minGap ν * y / (12 * X))) +
        2 * Fintype.card α * ∑' n : {n : ℕ // y < n},
          Real.exp (-(2 * TwoAhead.rhoBar ms Ka ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) +
        TwoAhead.devConst ms Ka * ∑' n : {n : ℕ // y / TwoAhead.kappaBar ms < n},
          (n : ℝ) ^ (2 / 3 : ℝ) *
            Real.exp (-(TwoAhead.devRate ms Ka * (n : ℝ) ^ (1 / 4 : ℝ))) +
        Fintype.card α * ∑' n : {n : ℕ // y / X < n},
          Real.exp (-((1 - ms) ^ 2 * (n : ℝ) / 2)) := by
  obtain ⟨hΔ, hΔ1⟩ := TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩
  obtain ⟨-, hma, -, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν a
  have hm (c : α) : ∫ y, id y ∂(ν c) ≤ ms :=
    hms ▸ le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c
  have hms0 : 0 ≤ ms := hma.1.trans (hm a)
  have hms1 : ms < 1 := hms ▸ hν.2
  have hk : 0 < Ka := by rw [hKa, hms]; exact P000.toReal_dInf_pos hν ha
  have hκ := TwoAhead.kappaBar_pos hms0 hms1
  obtain ⟨hr1, hr2, hr3⟩ := TwoAhead.rates_pos hms0 hms1 hk
  have hρ : 0 < TwoAhead.rhoBar ms Ka := by
    have : 0 < TwoAhead.zetaBar Ka := lt_min hk one_pos
    have : 0 < 1 - ms := by linarith
    unfold TwoAhead.rhoBar
    positivity
  have hD : 0 ≤ TwoAhead.devConst ms Ka := by
    have : 0 < 1 - ms := by linarith
    unfold TwoAhead.devConst
    positivity
  have hC : 0 ≤ TwoAhead.leaderConst (Fintype.card α) ms (minGap ν) := by
    unfold TwoAhead.leaderConst
    positivity
  set P := trajMeasure (twoAhead e g lev U) (Environment.bandit ν)
  -- the four union bounds
  have h1 := measure_exists_subopt_leader_le hν ⟨a, ha⟩ e hin hX hi₀ hfit (hms ▸ hC) y
  rw [← hms] at h1
  have h2 := measure_iUnion_subtype_le (P := P) hy (fun n ↦ by positivity)
    (((TwoAhead.summable_series 0 hr1 three_pos).mul_left (Fintype.card α * 2 : ℝ)).congr
      fun n ↦ by rw [Real.rpow_zero, one_mul, mul_assoc])
    fun n hn ↦ TwoAhead.measure_exists_mean_dev_le hν hρ hn
  have h3 := measure_iUnion_subtype_le (P := P) (div_nonneg hy hκ.le) (fun n ↦ by positivity)
    (((TwoAhead.summable_series (2 / 3) hr2 four_pos).mul_left (TwoAhead.devConst ms Ka)).congr
      fun n ↦ (mul_assoc _ _ _).symm)
    fun n hn ↦ measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le hν a hn hms0 hms1 hk hKa
  have h4 := measure_iUnion_subtype_le (P := P) (div_nonneg hy (zero_le_one.trans hX))
    (fun n ↦ by positivity)
    (((TwoAhead.summable_series 0 hr3 one_pos).mul_left (Fintype.card α : ℝ)).congr
      fun n ↦ by rw [Real.rpow_zero, one_mul, div_one, Real.rpow_one])
    fun n hn ↦ TwoAhead.measure_exists_mean_over_le hν hms1 hn
  have e2 : ∑' n : {n : ℕ // y < n}, (Fintype.card α : ℝ) * (2 *
      Real.exp (-(2 * TwoAhead.rhoBar ms Ka ^ 2) * (n : ℝ) ^ (1 / 3 : ℝ))) =
      2 * Fintype.card α * ∑' n : {n : ℕ // y < n},
        Real.exp (-(2 * TwoAhead.rhoBar ms Ka ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [neg_mul]; ring
  have e3 : ∑' n : {n : ℕ // y / TwoAhead.kappaBar ms < n}, TwoAhead.devConst ms Ka *
      (n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-TwoAhead.devRate ms Ka * (n : ℝ) ^ (1 / 4 : ℝ)) =
      TwoAhead.devConst ms Ka * ∑' n : {n : ℕ // y / TwoAhead.kappaBar ms < n},
        (n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(TwoAhead.devRate ms Ka * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [neg_mul]; ring
  have e4 : ∑' n : {n : ℕ // y / X < n}, (Fintype.card α : ℝ) *
      Real.exp (-((1 - ms) ^ 2 / 2) * n) = Fintype.card α * ∑' n : {n : ℕ // y / X < n},
        Real.exp (-((1 - ms) ^ 2 * (n : ℝ) / 2)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring_nf
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add h1 h2)) h3)) h4))
  -- the four causes
  filter_upwards [TwoAhead.ae_run e g lev U hν] with ω ⟨hrun, hY⟩ ⟨ℓ, hℓ, hyℓ, hne, hbad⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ ℓ by omega)
  have hG : ¬ (TwoAhead.kinfHat e g U (m + 2) (IT.hist (g.t (m + 2)) ω) a ≠ ⊤ ∧
      |(TwoAhead.kinfHat e g U (m + 2) (IT.hist (g.t (m + 2)) ω) a).toReal - Ka| ≤
        TwoAhead.margin g lev (m + 2) / 4 * Ka) := by
    rintro ⟨h5, h6⟩
    rcases hbad with h | h
    · exact h5 h
    · exact absurd (h6.trans_eq (by ring)) (not_le.mpr h)
  rcases TwoAhead.wrong_estimate_cases hrun hY hin hfit hΔ hΔ1 hX hms0 hms1 hm hk (by omega)
    (by omega) hG with h | ⟨n, -, ⟨c, h, h'⟩ | ⟨h, h'⟩ | ⟨c, h, h'⟩⟩
  · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨m, by omega, hyℓ, sub_pos.mpr (hms ▸ h)⟩)))
  · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨n, hyℓ.trans_le h⟩, c, h'⟩)))
  · exact Or.inl (Or.inr (Set.mem_iUnion.mpr
      ⟨⟨n, (div_lt_iff₀' hκ).mpr (hyℓ.trans_le h)⟩, h'⟩))
  · exact Or.inr (Set.mem_iUnion.mpr
      ⟨⟨n, (div_lt_iff₀' (zero_lt_one.trans_le hX)).mpr (hyℓ.trans_le h)⟩, c, h'⟩)

end Incognita.P014
