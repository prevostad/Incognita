/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.GoodBatch
public import Incognita.BatchedBandits.Prepare
public import Incognita.BatchedBandits.Queue

/-! # P014, `lem:prep-service`: the runs of the learners that follow Prepare

The pathwise lemmas on a run that follows the rules (a)-(d) of [INC-P014, Definition `def:prepare`]
from the starting rank (`Prepare.Input.Follows`), for any inputs of the rules whose ends are
non-decreasing.

* `Prepare.action_eq_iff_isTurn`, `Prepare.action_eq_played`: the arm pulled at a round of batch
  `ℓ + 1`, from the statistics at `t_ℓ`.
* `Prepare.pullCount_eq_max`: the arms other than the played one, Lemma `lem:prep-service`(iv).
* `Prepare.net_le_pullCount_played`: the played arm.
* `Prepare.net_le_or_isRejected`, `Prepare.net_le_pullCount_reference_succ`: the other claims.
* `prepare_requests_met`: Lemma `lem:prep-service`, the frozen statement. -/

@[expose] public section

open Learning Finset Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P014

namespace Prepare

variable {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] {P : Prepare.Input} {e : Fin K ≃ α}
  {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ}

/-- The rules of batch `ℓ + 1` read the history of a round `n ≥ t_ℓ` through the history of length
`t_ℓ` only: the played arm, the numbers of pulls in the last rounds and the turns. -/
lemma played_missing_isTurn_hist {n : ℕ} (hn : P.t ℓ ≤ n) :
    P.played e ℓ (IT.hist n ω) = P.played e ℓ (IT.hist (P.t ℓ) ω) ∧
      P.missing e ℓ (IT.hist n ω) = P.missing e ℓ (IT.hist (P.t ℓ) ω) ∧
      ∀ c, P.IsTurn e ℓ (IT.hist n ω) c ↔
        LastRounds.IsTurn e (HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ))
          (P.missing e ℓ (IT.hist (P.t ℓ) ω)) (P.t (ℓ + 1) - n) c := by
  have h1 : HY.pseudoMean 0 (IT.hist n ω) (P.t ℓ) =
      HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ) := funext fun c ↦
    HY.pseudoMean_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hn 0 c
  have h2 : HY.count (IT.hist n ω) (P.t ℓ) = HY.count (IT.hist (P.t ℓ) ω) (P.t ℓ) := funext fun c ↦
    HY.count_history_eq (O := IT.obs) (A := IT.action) (Y := IT.feedback) hn c
  have h3 : P.reference e ℓ (IT.hist n ω) = P.reference e ℓ (IT.hist (P.t ℓ) ω) := by
    rw [Prepare.Input.reference, Prepare.Input.reference, bestSampled, bestSampled, h1, h2]
  have h4 : P.played e ℓ (IT.hist n ω) = P.played e ℓ (IT.hist (P.t ℓ) ω) := by
    rw [Prepare.Input.played, Prepare.Input.played, h1, h3]
  have h5 : P.kinfHat e ℓ (IT.hist n ω) = P.kinfHat e ℓ (IT.hist (P.t ℓ) ω) := funext fun c ↦ by
    have h (μ : ℝ) := HY.pseudoKinf_history (O := IT.obs) (A := IT.action) (Y := IT.feedback)
      (ω := ω) hn 0 c μ
    simp only [IT.history_obs_action_feedback] at h
    simp only [Prepare.Input.kinfHat, empKinf, h1, h3, h]
  have h6 : P.missing e ℓ (IT.hist n ω) = P.missing e ℓ (IT.hist (P.t ℓ) ω) := funext fun c ↦ by
    unfold Prepare.Input.missing Prepare.Input.request Prepare.Input.IsRejected
    rw [h2, h3, h4, h5]
  exact ⟨h4, h6, fun c ↦ by rw [Prepare.Input.IsTurn, h1, h6]⟩

section Follows

variable (hω : P.Follows e ω) (hℓ : P.k₀ ≤ ℓ)

include hω hℓ

/-- An arm `c` other than the played one is pulled at a round of batch `ℓ + 1` exactly when it is
its turn [INC-P014, Definition `def:prepare`, (d)]. -/
lemma action_eq_iff_isTurn {n : ℕ} (h1 : P.t ℓ ≤ n) (h2 : n < P.t (ℓ + 1)) {c : α}
    (hc : c ≠ P.played e ℓ (IT.hist (P.t ℓ) ω)) :
    IT.action n ω = c ↔ LastRounds.IsTurn e (HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ))
      (P.missing e ℓ (IT.hist (P.t ℓ) ω)) (P.t (ℓ + 1) - n) c := by
  obtain ⟨h3, -, h5⟩ := played_missing_isTurn_hist (e := e) (ω := ω) h1
  rw [hω.2 ℓ hℓ n h1 h2, ← h5]
  refine ⟨fun h ↦ ?_, P.arm_of_isTurn e⟩
  by_cases hex : ∃ b, P.IsTurn e ℓ (IT.hist n ω) b
  · obtain ⟨b, hb⟩ := hex
    rwa [← h, P.arm_of_isTurn e hb]
  · rw [Prepare.Input.arm, ite_eq_right hex, h3] at h
    exact absurd h.symm hc

/-- The played arm is pulled first [INC-P014, Definition `def:prepare`, (d)]. -/
lemma action_eq_played {n : ℕ} (h1 : P.t ℓ ≤ n) (h2 : n < P.t (ℓ + 1))
    (hn : ∑ i, P.missing e ℓ (IT.hist (P.t ℓ) ω) (e i) < P.t (ℓ + 1) - n) :
    IT.action n ω = P.played e ℓ (IT.hist (P.t ℓ) ω) := by
  obtain ⟨h3, h4, -⟩ := played_missing_isTurn_hist (e := e) (ω := ω) h1
  rw [hω.2 ℓ hℓ n h1 h2, ← h3]
  exact P.arm_of_lt e (h4 ▸ hn)

variable (hmono : Monotone P.t)

include hmono

/-- Every arm has a pull at `t_ℓ`, `ℓ ≥ k₀`. -/
lemma one_le_pullCount (c : α) : 1 ≤ pullCount IT.action c (P.t ℓ) ω :=
  (hω.1 c).trans (pullCount_mono _ (hmono hℓ) _)

/-- The pulls of the last rounds take at most half of batch `ℓ + 1`. -/
lemma two_mul_sum_missing_le :
    2 * ∑ i, P.missing e ℓ (IT.hist (P.t ℓ) ω) (e i) ≤ P.t (ℓ + 1) - P.t ℓ :=
  P.sum_missing_le e fun c ↦ (one_le_pullCount hω hℓ hmono c).trans_eq
    (HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) le_rfl c).symm

/-- [INC-P014, Lemma `lem:prep-service`(iv)] At `t_{ℓ+1}` an arm `c ≠ d_ℓ` has exactly
`max(N_c(t_ℓ), ζ_ℓ(c))` pulls. -/
lemma pullCount_eq_max {c : α} (hc : c ≠ P.played e ℓ (IT.hist (P.t ℓ) ω)) :
    pullCount IT.action c (P.t (ℓ + 1)) ω =
      max (pullCount IT.action c (P.t ℓ) ω) (P.request e ℓ (IT.hist (P.t ℓ) ω) c) := by
  classical
  have hle : P.t ℓ ≤ P.t (ℓ + 1) := hmono ℓ.le_succ
  have h1 := card_filter_mem_eq_sum (A := IT.action) (ω := ω) {c} hle
  have h2 := LastRounds.card_isTurn (e := e) (f := HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ))
    (m := P.missing e ℓ (IT.hist (P.t ℓ) ω)) (B := P.t (ℓ + 1) - P.t ℓ)
    (by have := two_mul_sum_missing_le hω hℓ hmono; omega) c
  have h3 : ((Finset.Ico (P.t ℓ) (P.t (ℓ + 1))).filter
      fun u ↦ IT.action u ω ∈ ({c} : Finset α)).card = P.missing e ℓ (IT.hist (P.t ℓ) ω) c := by
    rw [← h2]
    refine card_bij (fun n _ ↦ P.t (ℓ + 1) - n) (fun n hn ↦ ?_) (fun n hn n' hn' h ↦ ?_)
      fun r hr ↦ ?_
    · obtain ⟨hn, hA⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),
        (action_eq_iff_isTurn hω hℓ hn1 hn2 hc).mp (mem_singleton.mp hA)⟩
    · have := mem_Ico.mp (mem_filter.mp hn).1
      have := mem_Ico.mp (mem_filter.mp hn').1
      omega
    · obtain ⟨hr, hT⟩ := mem_filter.mp hr
      have hr := mem_Icc.mp hr
      have hr' : P.t (ℓ + 1) - (P.t (ℓ + 1) - r) = r := by omega
      exact ⟨P.t (ℓ + 1) - r, mem_filter.mpr ⟨mem_Ico.mpr (by omega), mem_singleton.mpr
        ((action_eq_iff_isTurn hω hℓ (by omega) (by omega) hc).mpr (hr'.symm ▸ hT))⟩, hr'⟩
  have h4 := pullCount_mono (A := IT.action) c hle ω
  have h5 := HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) (ω := ω)
    (le_refl (P.t ℓ)) c
  rw [IT.history_obs_action_feedback] at h5
  rw [h3, sum_singleton, Prepare.Input.missing, ite_eq_right hc, h5] at h1
  omega

/-- [INC-P014, Lemma `lem:prep-service`(i), the played arm] At `t_{ℓ+1}` the played arm `d_ℓ` has at
least `V_{ℓ+1}` pulls. -/
lemma net_le_pullCount_played :
    P.net K (ℓ + 1) ≤
      pullCount IT.action (P.played e ℓ (IT.hist (P.t ℓ) ω)) (P.t (ℓ + 1)) ω := by
  have hle : P.t ℓ ≤ P.t (ℓ + 1) := hmono ℓ.le_succ
  have hS := two_mul_sum_missing_le hω hℓ hmono
  set d := P.played e ℓ (IT.hist (P.t ℓ) ω)
  set S := ∑ i, P.missing e ℓ (IT.hist (P.t ℓ) ω) (e i)
  have h1 := card_filter_mem_eq_sum (A := IT.action) (ω := ω) {d}
    (show P.t ℓ ≤ P.t (ℓ + 1) - S by omega)
  rw [filter_true_of_mem fun n hn ↦ ?_, Nat.card_Ico, sum_singleton] at h1
  swap
  · have := mem_Ico.mp hn
    exact mem_singleton.mpr (action_eq_played hω hℓ this.1 (by omega) (by omega))
  have h2 := one_le_pullCount hω hℓ hmono d
  have h3 := pullCount_mono (A := IT.action) d (Nat.sub_le (P.t (ℓ + 1)) S) ω
  have h4 := pullCount_mono (A := IT.action) d (show P.t ℓ ≤ P.t (ℓ + 1) - S by omega) ω
  rcases Nat.lt_or_ge (P.net K (ℓ + 1)) 2 with h | h
  · omega
  have h5 := P.mul_net_le h
  rw [Nat.add_sub_cancel] at h5
  have hK : 1 ≤ K := (e.symm d).pos
  have h6 : 1 * P.net K (ℓ + 1) ≤ K * P.net K (ℓ + 1) := Nat.mul_le_mul_right _ hK
  rw [mul_assoc] at h5
  omega

/-- [INC-P014, Lemma `lem:prep-service`(i)-(ii)] At `t_{ℓ+1}` every arm `c` has at least `V_{ℓ+1}`
pulls, or it was rejected at `t_ℓ`, it is not `d_ℓ`, and it has at least
`(1 + ψ_ℓ^(-1/3)) ψ_{ℓ+1} / q̂_ℓ(c)` pulls. -/
lemma net_le_or_isRejected (c : α) :
    P.net K (ℓ + 1) ≤ pullCount IT.action c (P.t (ℓ + 1)) ω ∨
      (P.IsRejected e ℓ (IT.hist (P.t ℓ) ω) c ∧ c ≠ P.played e ℓ (IT.hist (P.t ℓ) ω) ∧
        (1 + P.ψ ℓ ^ (-(1 / 3 : ℝ))) * P.ψ (ℓ + 1) /
          (P.kinfHat e ℓ (IT.hist (P.t ℓ) ω) c).toReal ≤
            pullCount IT.action c (P.t (ℓ + 1)) ω) := by
  by_cases hc : c = P.played e ℓ (IT.hist (P.t ℓ) ω)
  · exact Or.inl (hc ▸ net_le_pullCount_played hω hℓ hmono)
  have h := pullCount_eq_max hω hℓ hmono hc
  by_cases hrej : P.IsRejected e ℓ (IT.hist (P.t ℓ) ω) c
  swap
  · rw [Prepare.Input.request, ite_eq_right hrej] at h
    exact Or.inl (h ▸ le_max_right _ _)
  rw [Prepare.Input.request, ite_eq_left hrej] at h
  set x := (1 + P.ψ ℓ ^ (-(1 / 3 : ℝ))) * P.ψ (ℓ + 1) /
    (P.kinfHat e ℓ (IT.hist (P.t ℓ) ω) c).toReal
  rcases le_total (P.net K (ℓ + 1)) ⌈x⌉₊ with h1 | h1
  · rw [min_eq_left h1] at h
    omega
  · rw [min_eq_right h1] at h
    exact Or.inr ⟨hrej, hc, (Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega))⟩

/-- [INC-P014, Lemma `lem:prep-service`(iii)] If `t_ℓ` is hurried, every arm has at least
`V⁻_{ℓ+1}` pulls at `t_{ℓ+1}`. -/
lemma hurriedNet_le_pullCount (hh : ℓ ∈ P.hurried) (c : α) :
    P.hurriedNet K (ℓ + 1) ≤ pullCount IT.action c (P.t (ℓ + 1)) ω := by
  have h1 := P.hurriedNet_le_net K (ℓ + 1)
  by_cases hc : c = P.played e ℓ (IT.hist (P.t ℓ) ω)
  · exact h1.trans (hc ▸ net_le_pullCount_played hω hℓ hmono)
  rw [pullCount_eq_max hω hℓ hmono hc, Prepare.Input.request]
  split_ifs <;> omega

variable [Finite α]

/-- [INC-P014, Lemma `lem:prep-service`, last claim] The reference at `t_{ℓ+1}` has at least
`V_{ℓ+1}` pulls there, and it maximises the empirical mean over the arms with at least `V_{ℓ+1}`
pulls. -/
lemma reference_succ_spec :
    P.net K (ℓ + 1) ≤ pullCount IT.action
        (P.reference e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω)) (P.t (ℓ + 1)) ω ∧
      ∀ c, P.net K (ℓ + 1) ≤ pullCount IT.action c (P.t (ℓ + 1)) ω →
        HY.pseudoMean 0 (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) c ≤
          HY.pseudoMean 0 (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1))
            (P.reference e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω)) := by
  have h (c : α) : HY.count (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) c =
      pullCount IT.action c (P.t (ℓ + 1)) ω :=
    HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) le_rfl c
  obtain ⟨h1, h2, -⟩ := bestSampled_spec e (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1))
    (P.net K (ℓ + 1)) ⟨_, (net_le_pullCount_played hω hℓ hmono).trans_eq (h _).symm⟩
  simp only [h] at h1 h2
  exact ⟨h1, h2⟩

end Follows

end Prepare

/-- **What every arm receives** [INC-P014, Lemma `lem:prep-service`]: the lemmas of this file on the
grid `g`. The plan enters through no condition: the claims hold for all sequences. -/
@[nolint unusedArguments]
theorem prepare_requests_met {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (_hplan : IsPlan ψ γ) {k₀ : ℕ} (_hk₀ : 1 ≤ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀) :
    IsBatched (prepare e g ψ γ) g ∧
    ∀ ω : ℕ → Round Unit α ℝ, P.Follows e ω → ∀ ℓ, k₀ ≤ ℓ →
      (∀ c, c = P.played e ℓ (IT.hist (g.t ℓ) ω) ∨ ¬ P.IsRejected e ℓ (IT.hist (g.t ℓ) ω) c →
        P.net (Fintype.card α) (ℓ + 1) ≤ pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (∀ c, P.IsRejected e ℓ (IT.hist (g.t ℓ) ω) c →
        min (P.net (Fintype.card α) (ℓ + 1) : ℝ) ((1 + ψ ℓ ^ (-(1 / 3 : ℝ))) * ψ (ℓ + 1) /
            (P.kinfHat e ℓ (IT.hist (g.t ℓ) ω) c).toReal) ≤
          pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (g.IsHurried ψ ℓ → ∀ c,
        P.hurriedNet (Fintype.card α) (ℓ + 1) ≤ pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (∀ c, c ≠ P.played e ℓ (IT.hist (g.t ℓ) ω) →
        pullCount IT.action c (g.t (ℓ + 1)) ω =
          max (pullCount IT.action c (g.t ℓ) ω) (P.request e ℓ (IT.hist (g.t ℓ) ω) c)) ∧
      P.net (Fintype.card α) (ℓ + 1) ≤
        pullCount IT.action (P.reference e (ℓ + 1) (IT.hist (g.t (ℓ + 1)) ω)) (g.t (ℓ + 1)) ω := by
  subst hP
  refine ⟨isBatched_prepare e g ψ γ, fun ω hω ℓ hℓ ↦ ?_⟩
  have hmono : Monotone (Prepare.gridInput g ψ γ k₀).t := g.strictMono.monotone
  have h := Prepare.net_le_or_isRejected hω hℓ hmono
  refine ⟨fun c hc ↦ (h c).resolve_right fun h' ↦ hc.elim h'.2.1 (· h'.1), fun c _ ↦ ?_,
    fun hh ↦ Prepare.hurriedNet_le_pullCount hω hℓ hmono hh,
    fun c ↦ Prepare.pullCount_eq_max hω hℓ hmono, (Prepare.reference_succ_spec hω hℓ hmono).1⟩
  rcases h c with h | h
  · exact (min_le_left _ _).trans (Nat.cast_le.mpr h)
  · exact (min_le_right _ _).trans h.2.2

end Incognita.P014
