/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.P014.TwoAheadLimits

/-! # P014, `thm:explicit` and its lemmas on the runs of TwoAhead

Proofs of the frozen statements, with exactly their types (up to the names of unused binders), from
the lemmas of `TwoAheadRun.lean`, `TwoAheadLeader.lean`, `TwoAheadExplicit.lean` and
`TwoAheadLimits.lean`:

* `Incognita.P014.every_target_reached` [INC-P014, Lemma `lem:service`];
* `Incognita.P014.suboptimal_leader_rare` [INC-P014, Lemma `lem:leader`];
* `Incognita.P014.count_decomposition` [INC-P014, Lemma `lem:decomp`];
* `Incognita.P014.targets_le` [INC-P014, Lemma `lem:targets`];
* `Incognita.P014.explicit_bound` [INC-P014, Theorem `thm:explicit`];
* `Incognita.P014.twoAhead_limsup` [INC-P014, Lemma `lem:asym`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- The targets of an arm grow with the round, as the levels do. -/
lemma TwoAhead.target_mono {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] {e : Fin K ≃ α}
    {g : Grid K} {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U) {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : Hist Unit α ℝ n) (c : α) {u v : ℕ} (hu : g.t 1 ≤ u) (huv : u ≤ v) :
    TwoAhead.target e g lev U ℓ h u c ≤ TwoAhead.target e g lev U ℓ h v c := by
  have hω : 0 ≤ TwoAhead.margin g lev ℓ :=
    Real.rpow_nonneg (zero_le_one.trans (hin.one_le_level _ (g.strictMono.monotone hℓ))) _
  have hl := hin.level_mono u v hu huv
  unfold TwoAhead.target
  split_ifs
  · gcongr
  · exact le_rfl

/-- **Every target is reached** [INC-P014, Lemma `lem:service`]: along almost every run, from the
rule at a late round of the batch where the leader is pulled. -/
theorem every_target_reached {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (_hsub : ∃ a : α, 0 < gap ν a)
    {X : ℝ} (_hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)), ∀ ℓ, i₀ ≤ ℓ →
      (∀ c, ¬ TwoAhead.IsRejected e g lev U ℓ (IT.hist (g.t ℓ) ω) c →
        U (ℓ + 1) ≤ pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (U (ℓ + 1) ≤
          pullCount IT.action (TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω)) (g.t (ℓ + 1)) ω ∨
        ∀ c, pullCount IT.action c (g.t (ℓ + 1)) ω < U (ℓ + 1)) ∧
      ∀ c, TwoAhead.IsRejected e g lev U ℓ (IT.hist (g.t ℓ) ω) c →
        min (U (ℓ + 1) : ℝ) ((1 + TwoAhead.margin g lev ℓ) * lev (g.t (ℓ + 1)) /
            (TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω) c).toReal) ≤
          pullCount IT.action c (g.t (ℓ + 1)) ω := by
  filter_upwards [TwoAhead.ae_run e g lev U hν] with ω ⟨hrun, _⟩ ℓ hℓ
  have hL := TwoAhead.net_le_pullCount_leader hrun hfit (hi₀.trans hℓ) hℓ
  refine ⟨fun c hc ↦ ?_, Or.inl hL, fun c hc ↦ ?_⟩
  · by_cases hb : c = TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω)
    · exact hb ▸ hL
    · exact (TwoAhead.net_or_le_pullCount hrun hfit hin (hi₀.trans hℓ) hℓ hb).resolve_right
        fun h ↦ hc h.1
  · rcases TwoAhead.net_or_le_pullCount hrun hfit hin (hi₀.trans hℓ) hℓ hc.1 with h | h
    · exact (min_le_left _ _).trans (Nat.cast_le.mpr h)
    · exact (min_le_right _ _).trans h.2

/-- **The leader is rarely wrong** [INC-P014, Lemma `lem:leader`]:
`TwoAhead.measureReal_subopt_leader_le` at the rank `ℓ - 2`. -/
theorem suboptimal_leader_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a)
    {X : ℝ} (_hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {ℓ : ℕ} (hℓ : i₀ + 2 ≤ ℓ) :
    (trajMeasure (twoAhead e g lev U) (Environment.bandit ν)).real
        {ω | 0 < gap ν (TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω))} ≤
      TwoAhead.leaderConst (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν) *
        Real.exp (-(minGap ν * lev (g.t (ℓ - 1)) / 12)) *
        (g.t (ℓ + 1) : ℝ) ^ (-(1 + minGap ν / 6)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ ℓ by omega)
  exact TwoAhead.measureReal_subopt_leader_le hν hsub e hin hfit (by omega) (by omega)

/-- **Decomposition of the count** [INC-P014, Lemma `lem:decomp`]:
`TwoAhead.pullCount_le_add_sum_add` with the largest target for the bound of the
targets, which grow with the round. -/
theorem count_decomposition {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (_ha : 0 < gap ν a)
    {X : ℝ} (_hX : 1 ≤ X) {i₀ : ℕ} (_hi₀ : 1 ≤ i₀)
    (_hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)),
      ∀ j, i₀ + 3 ≤ j → ∀ t, g.t j < t → t ≤ g.t (j + 1) →
        pullCount IT.action a t ω ≤ g.t (i₀ + 3) +
          ∑ i ∈ Finset.Icc (i₀ + 3) j,
            (if TwoAhead.leader e g U i (IT.hist (g.t i) ω) = a then g.t (i + 1) - g.t i else 0) +
          ((Finset.Icc (i₀ + 3) j).filter
            fun i ↦ TwoAhead.leader e g U i (IT.hist (g.t i) ω) ≠ a).sup
              fun i ↦ TwoAhead.target e g lev U i (IT.hist (g.t i) ω) (min t (g.t (i + 1))) a := by
  filter_upwards [TwoAhead.ae_run e g lev U hν] with ω ⟨hrun, _⟩ j hj t _ ht
  rw [← Finset.Ico_add_one_right_eq_Icc]
  refine TwoAhead.pullCount_le_add_sum_add hrun (by omega) (by omega : i₀ + 3 ≤ j + 1)
    (fun i hi hne u hu1 hu2 hut ↦ ?_) t le_rfl ht
  have hij : i < j + 1 := g.strictMono.lt_iff_lt.mp (hu1.trans_le (hut.trans ht))
  have h1 : g.t 1 ≤ g.t i := g.strictMono.monotone (by omega)
  exact (TwoAhead.target_mono hin (by omega) _ a (by omega) (le_min hut hu2)).trans
    (Finset.le_sup (f := fun i ↦
      TwoAhead.target e g lev U i (IT.hist (g.t i) ω) (min t (g.t (i + 1))) a)
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, hij⟩, hne.symm⟩))

/-- **The targets of a sub-optimal arm** [INC-P014, Lemma `lem:targets`]: `TwoAhead.target_le` when
the estimates at `t_{i-1}` and `t_i` are right, and `U_{i+1}` otherwise. -/
theorem targets_le {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (_hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)),
      ∀ i, i₀ + 3 ≤ i → ∀ u, g.t i < u → u ≤ g.t (i + 1) →
        TwoAhead.leader e g U i (IT.hist (g.t i) ω) ≠ a →
          (TwoAhead.target e g lev U i (IT.hist (g.t i) ω) u a : ℝ) ≤
            lev u / Ka + 2 * X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) / Ka + 3 +
              {ω' | ∃ ℓ ∈ ({i - 1, i} : Set ℕ),
                TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω') ≠ a ∧
                  (TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω') a = ⊤ ∨
                    TwoAhead.margin g lev ℓ * Ka / 4 <
                      |(TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω') a).toReal - Ka|)}.indicator
                (fun _ ↦ (U (i + 1) : ℝ)) ω := by
  have hΔ := (TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩).1
  have hk : 2 * minGap ν ^ 2 ≤ Ka := by
    obtain ⟨hgap, -, hka, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν a
    rw [hKa, hms]
    refine le_trans ?_ hka
    rw [← hgap]
    have := minGap_le ha
    gcongr
  have hk0 : 0 < Ka := lt_of_lt_of_le (by positivity) hk
  filter_upwards [TwoAhead.ae_run e g lev U hν] with ω ⟨hrun, _⟩ i hi u hu1 hu2 hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  have h1 : g.t 1 ≤ g.t (m + 1) := g.strictMono.monotone (by omega)
  have hl := hin.one_le_level u (by omega)
  have hmain : 0 ≤ lev u / Ka + 2 * X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) / Ka + 3 := by positivity
  classical
  rw [Set.indicator_apply]
  split_ifs with hE
  · have : (TwoAhead.target e g lev U (m + 1) (IT.hist (g.t (m + 1)) ω) u a : ℝ) ≤ U (m + 1 + 1) :=
      Nat.cast_le.mpr (TwoAhead.target_le_net _ _ _ _)
    linarith
  · rw [add_zero]
    refine TwoAhead.target_le hrun hfit hin hΔ hk (by omega) (by omega) hne.symm
      (fun j hj hja ↦ ?_) hu1 hu2
    by_contra hbad
    refine hE ⟨j, by simpa using hj, hja.symm, ?_⟩
    by_contra! hgood
    exact hbad ⟨hgood.1, hgood.2.trans_eq (by ring)⟩

/-- **The explicit bound at every round** [INC-P014, Theorem `thm:explicit`]:
`TwoAhead.integral_pullCount_le`. -/
theorem explicit_bound {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {t : ℕ} (ht : g.t 1 ≤ t) :
    ∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)) ≤
      lev t / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        2 * X ^ (1 / 3 : ℝ) * lev t ^ (2 / 3 : ℝ) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        g.t (i₀ + 3) + TwoAhead.instanceRemainder ν a X :=
  TwoAhead.integral_pullCount_le hν ha e hin hX hi₀ hfit ht

/-- **Asymptotic form of the explicit bound** [INC-P014, Lemma `lem:asym`]:
`TwoAhead.eventually_integral_pullCount_div_lt`, multiplied by `𝒦_a > 0`. -/
theorem twoAhead_limsup {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hfit : ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧ TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {a : α} (ha : 0 < gap ν a) :
    ∀ c > (1 : ℝ), ∀ᶠ t in atTop,
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
        (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν))) / lev t < c := by
  intro c hc
  obtain ⟨X, hX, i₀, hi₀, hfit⟩ := hfit
  have hd := P000.toReal_dInf_pos hν ha
  filter_upwards [TwoAhead.eventually_integral_pullCount_div_lt hν ha e hin hX hi₀ hfit _
    (div_lt_div_of_pos_right hc hd)] with t ht
  rwa [lt_div_iff₀' hd, ← mul_div_assoc] at ht

end Incognita.P014
