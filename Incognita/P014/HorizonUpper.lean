/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.HorizonPlan
public import Incognita.P014.PreparePath

/-! # P014, `thm:horizon`(ii): the price of a horizon is attained up to `ε`

For `Y > 1` the learner is `Prepare_{Y,Z}` with `Z > X`, except that the arms are pulled in turn up
to the round `t₀` of `lem:sees`.

* `horizonInput_follows`: from some rank on, a run of this learner follows the rules of `Prepare` on
  the grid of the ends `r_k` [INC-P014, proof of Theorem `thm:horizon`(ii), Step 5];
* `eventually_integral_pullCount_le_of_follows`: the counts of a learner that follows `Prepare`,
  when no end is hurried;
* `exists_horizon_learner`: the learner sees up to the power `Y`, is consistent, and its factor is
  at most `max(1, Z² / Y)`;
* `horizon_upper`: the frozen statement of [INC-P014, Theorem `thm:horizon`(ii)]. For `Y = 1` the
  learner is `TA₀^X`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

section Follows

variable {K : ℕ} {g r : Grid K} {Y Z : ℝ}

/-- The index `k` of a round `n` with `r_k ≤ n < r_{k+1}`. -/
lemma longIndex_eq (hinf : {ℓ | g.IsLongEnd ℓ}.Infinite) {n k : ℕ}
    (h1 : 1 ≤ k → g.longEnd k ≤ n) (h2 : n < g.longEnd (k + 1)) : g.longIndex n = k := by
  classical
  have h3 : g.longIndex n = Nat.count g.IsLongEnd (g.batchOf n) := by
    unfold Grid.longIndex; congr
  rw [h3]
  refine le_antisymm ((Nat.count_le_iff_le_nth hinf).2 (not_lt.1 fun h ↦ ?_)) ?_
  · have h4 := (g.strictMono.monotone (Nat.le_sub_one_of_lt h)).trans (g.t_batchOf_sub_one_le n)
    exact absurd h2 (not_lt.2 h4)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · have h4 : k - 1 < Nat.count g.IsLongEnd (g.batchOf n) := (Nat.lt_nth_iff_count_lt hinf).2
        (g.strictMono.lt_iff_lt.1 ((h1 hk).trans_lt (g.lt_t_batchOf n)))
      omega

variable (hinf : {ℓ | g.IsLongEnd ℓ}.Infinite) (hr : ∀ k, 1 ≤ k → r.t k = g.longEnd k)

include hinf hr

lemma longIndex_eq_of_mem {n k : ℕ} (h1 : r.t k ≤ n) (h2 : n < r.t (k + 1)) :
    g.longIndex n = k :=
  longIndex_eq hinf (fun hk ↦ hr k hk ▸ h1) (hr (k + 1) (by omega) ▸ h2)

variable {α : Type*} [DecidableEq α] [Nonempty α]

/-- The learner reads the rewards of the batches of `(r_k)` before the current one only. -/
lemma horizonNext_congr_longGrid (e : Fin K ≃ α) {n : ℕ} {h h' : Hist Unit α ℝ n}
    (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < r.t (r.batchOf n - 1) → (h i).feedback = (h' i).feedback) :
    horizonNext e g Y Z n h = horizonNext e g Y Z n h' := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (r.one_le_batchOf n)
  obtain ⟨h1, h2⟩ := r.batchOf_eq_iff.1 hk
  rw [hk, Nat.add_sub_cancel] at hy
  unfold horizonNext
  rw [longIndex_eq_of_mem hinf hr h1 h2]
  split_ifs with h0 h3
  · rfl
  all_goals
    have hy' (i : Fin n) (hi : (i : ℕ) < (horizonInput g Y Z).t k) :
        (h i).feedback = (h' i).feedback := hy i (hi.trans_eq (hr k (by omega)).symm)
  · exact (horizonInput g Y Z).arm_congr e ha hy'
  · exact (horizonInput g Y Z).played_congr e ha hy'

omit hinf in
/-- [INC-P014, proof of Theorem `thm:horizon`(ii), Step 5] At a rank `k ≥ k₀`, if no end is hurried
from `k₀` on, the played arm and the arm of the rule (d) are the same for the inputs of
`Prepare_{Y,Z}` on `g` and for those of `Prepare` on the grid `(r_k)`. -/
lemma played_arm_horizonInput_eq (e : Fin K ≃ α) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput r (g.horizonPlan Y Z) g.horizonSpeed k₀)
    (hcalm : ∀ k, k₀ ≤ k → k ∉ P.hurried) {k : ℕ} (hk : k₀ ≤ k) {n : ℕ} (h : Hist Unit α ℝ n) :
    (horizonInput g Y Z).played e k h = P.played e k h ∧
      (horizonInput g Y Z).arm e k h = P.arm e k h := by
  classical
  have ht (j : ℕ) (hj : 1 ≤ j) : (horizonInput g Y Z).t j = P.t j := by
    rw [hP]; exact (hr j hj).symm
  have hψ : (horizonInput g Y Z).ψ = P.ψ := by rw [hP]; rfl
  have hγ : (horizonInput g Y Z).γ = P.γ := by rw [hP]; rfl
  have hk' : P.k₀ = k₀ := by rw [hP]; rfl
  have hnet (j : ℕ) (hj : 1 ≤ j) : (horizonInput g Y Z).net K j = P.net K j := by
    unfold Prepare.Input.net
    split_ifs with h
    · rfl
    · rw [hψ, hγ, ht j hj, ht (j - 1) (by omega)]
  have hplayed : (horizonInput g Y Z).played e k h = P.played e k h := by
    have h3 : k = P.k₀ ∨ k - 1 ∉ P.hurried := by
      rcases hk.eq_or_lt with h | h
      · exact Or.inl (h.symm.trans hk'.symm)
      · exact Or.inr (hcalm _ (by omega))
    rw [played_horizonInput, Prepare.Input.played, ite_eq_left h3, Prepare.Input.reference,
      Prepare.Input.reference, hnet k (hk₀.trans hk), ht k (hk₀.trans hk)]
  exact ⟨hplayed, Prepare.arm_eq_of_played_eq e (ht k (hk₀.trans hk)) (ht (k + 1) (by omega))
    (congrFun hψ k) (congrFun hψ (k + 1)) (hnet k (hk₀.trans hk)) (hnet (k + 1) (by omega))
    (iff_of_false (Set.notMem_empty _) (hcalm k hk)) (fun h ↦ absurd h (Set.notMem_empty _))
    hplayed⟩

/-- [INC-P014, proof of Theorem `thm:horizon`(ii), Step 5] A run of `Prepare_{Y,Z}`, with the arms
pulled in turn up to the round `t₀`, follows the rules of `Prepare` on the grid `(r_k)` from a rank
`k₀` such that `r_{k₀} ≥ t₀` and, from `k₀` on, no end is hurried and
`r_{k+1} ≤ ½ (r_{k+1} / 2)^Y`. -/
lemma horizonInput_follows (e : Fin K ≃ α) (hY : 0 ≤ Y) {k₀ t₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (ht₀ : t₀ ≤ r.t k₀) (hcalm : ∀ k, k₀ ≤ k → r.logEnd (k + 2) ≤ g.horizonPlan Y Z k)
    (hT : ∀ k, k₀ ≤ k → (r.t (k + 1) : ℝ) ≤ 1 / 2 * ((r.t (k + 1) : ℝ) / 2) ^ Y)
    {ω : ℕ → Round Unit α ℝ} (hω : ∀ n, IT.action n ω = if n + 1 < t₀ then roundRobinArm e n else
      horizonNext e g Y Z n (IT.hist n ω)) :
    (Prepare.gridInput r (g.horizonPlan Y Z) g.horizonSpeed k₀).Follows e ω := by
  classical
  have hpull (c : α) : 1 ≤ pullCount IT.action c (r.t k₀) ω := by
    -- the arm of index `j` is pulled at the round `j < K ≤ r_1`
    have hj : (e.symm c : ℕ) < r.t 1 := (e.symm c).isLt.trans_le r.card_le_t_one
    have h0 : g.longIndex (e.symm c : ℕ) = 0 :=
      longIndex_eq_of_mem hinf hr (by simp) hj
    have h1 : IT.action (e.symm c : ℕ) ω = c := by
      rw [hω, horizonNext, ite_eq_left h0, ite_self]
      simp [roundRobinArm, Nat.mod_eq_of_lt (e.symm c).isLt]
    have h2 := pullCount_mono (A := IT.action) c
      ((Nat.succ_le_of_lt hj).trans (r.strictMono.monotone hk₀)) ω
    rw [Nat.succ_eq_add_one, pullCount_add_one] at h2
    simp only [h1, ite_true] at h2
    exact (Nat.le_add_left 1 _).trans h2
  refine ⟨hpull, fun k (hk : k₀ ≤ k) n (h1 : r.t k ≤ n) (h2 : n < r.t (k + 1)) ↦ ?_⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Prepare.gridInput r (g.horizonPlan Y Z) g.horizonSpeed k₀ := ⟨_, rfl⟩
  have hPt : P.t = r.t := by rw [hP]; rfl
  have hk1 : 1 ≤ k := hk₀.trans hk
  obtain ⟨hplayed, harm⟩ := played_arm_horizonInput_eq hr e hk₀ hP
    (fun j hj ↦ by rw [hP]; exact not_lt.2 (hcalm j hj)) hk (IT.hist n ω)
  have hindex := longIndex_eq_of_mem hinf hr h1 h2
  have h3 : r.t k₀ ≤ r.t k := r.strictMono.monotone hk
  rw [← hP, hω, ite_eq_right (by omega), horizonNext, hindex, ite_eq_right (by omega)]
  split_ifs with huse
  · exact harm
  -- the first half of the batch: the pulls asked for take at most the second half
  rw [hplayed]
  refine (P.arm_of_lt e ?_).symm
  have h4 := P.sum_missing_le e (ℓ := k) (h := IT.hist n ω) fun c ↦ by
    rw [hPt]
    exact ((hpull c).trans (pullCount_mono _ h3 _)).trans_eq
      (HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) h1 c).symm
  have h5 : ((n + 1 : ℕ) : ℝ) ≤ r.t (k + 1) - 1 / 2 * ((r.t (k + 1) : ℝ) - r.t k) := by
    by_contra! h6
    refine huse ?_
    rw [Grid.UsesRequests, Grid.LongEndLE, hindex, ← hr k hk1, ← hr (k + 1) (by omega)]
    refine ⟨⟨by omega, (hT k hk).trans ?_⟩, h6⟩
    have h7 : (0 : ℝ) ≤ r.t k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hY)
      (by norm_num)
  have h6 : 2 * (n + 1) ≤ r.t (k + 1) + r.t k := by
    have : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ r.t (k + 1) + r.t k := by linarith
    exact_mod_cast this
  rw [hPt] at h4 ⊢
  omega

end Follows

section Learner

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The counts of a learner that follows `Prepare` from the rank `k₀`, when no end of rank at least
`k₀` is hurried: `E[N_a(t_ℓ)] ≤ (1 + o(1)) ψ_ℓ / 𝒦_a`. -/
lemma eventually_integral_pullCount_le_of_follows (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {g : Grid (Fintype.card α)} {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀) (hcalm : ∀ ℓ, k₀ ≤ ℓ → ¬ g.IsHurried ψ ℓ)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {alg : Algorithm Unit α ℝ} (hb : IsBatched alg g)
    (hfol : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)),
      (Prepare.gridInput g ψ γ k₀).Follows e ω) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ ℓ in atTop, (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        c * ψ ℓ := by
  obtain ⟨W, hW, -, hWo, hN⟩ := prepare_count_le hK g hplan hk₀ hfit rfl ν hν ha e alg hb hfol
  have hd := P000.toReal_dInf_pos hν ha
  set d := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  filter_upwards [hWo.def (div_pos (sub_pos.2 hc) hd), eventually_ge_atTop k₀] with ℓ h1 hℓ
  have hψ := hplan.horizon_pos ℓ (hk₀.trans hℓ)
  have hempty : {j | k₀ < j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj ↦ hcalm (j - 1) (by have := hj.1; omega) hj.2.2
  have h2 := integral_mono_ae (integrable_pullCount IT.measurable_action a (g.t ℓ))
    ((integrable_const (ψ ℓ / d)).add (hW ℓ)) (hN.mono fun ω h ↦ by
      have h3 := h ℓ hℓ
      rwa [hempty, Set.image_empty, Real.sSup_empty, max_eq_left (div_pos hψ hd).le] at h3)
  simp only [Pi.add_apply] at h2
  rw [integral_add (integrable_const _) (hW ℓ), integral_const, probReal_univ, one_smul] at h2
  rw [Real.norm_of_nonneg hψ.le] at h1
  calc _ ≤ d * (ψ ℓ / d + (c - 1) / d * ψ ℓ) :=
        mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right ((le_abs_self _).trans h1) _)) hd.le
    _ = c * ψ ℓ := by field_simp; ring

/-- [INC-P014, proof of Theorem `thm:horizon`(ii), Steps 4 to 6] For `Y > 1` and `Z > X ≥ 1`, a
learner that sees up to the power `Y`, is consistent on `𝒢°_X` and has a factor at most
`max(1, Z² / Y)`. -/
lemma exists_horizon_learner (hK : 2 ≤ Fintype.card α) {X Y Z : ℝ} (hX : 1 ≤ X) (hY : 1 < Y)
    (hXZ : X < Z) : ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, SeesUpToPower Y π ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor π ν a X ≤ ENNReal.ofReal (max 1 (Z ^ 2 / Y)) := by
  have hY0 : 0 < Y := by linarith
  have hZ0 : 0 < Z := by linarith
  set e := (Fintype.equivFin α).symm
  obtain ⟨t₀, ht₀⟩ := exists_two_mul_le_rpow hY
  have hmeas (g : Grid (Fintype.card α)) (n : ℕ) : Measurable fun h : Hist Unit α ℝ n ↦
      if n + 1 < t₀ then roundRobinArm e n else horizonNext e g Y Z n h :=
    Measurable.ite (MeasurableSet.const _) measurable_const (measurable_horizonNext e g Y Z n)
  obtain ⟨π, hπ⟩ : ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, ∀ g, π g =
      Algorithm.deterministic (fun n x ↦ if n + 1 < t₀ then roundRobinArm e n else
        horizonNext e g Y Z n x.1) fun n ↦ (hmeas g n).comp measurable_fst := ⟨_, fun _ ↦ rfl⟩
  have hbatched {g g' : Grid (Fintype.card α)} (h : ∀ (n : ℕ) (h h' : Hist Unit α ℝ n),
      (∀ i, (h i).action = (h' i).action) →
      (∀ i : Fin n, (i : ℕ) < g'.t (g'.batchOf n - 1) → (h i).feedback = (h' i).feedback) →
        horizonNext e g Y Z n h = horizonNext e g Y Z n h') : IsBatched (π g) g' := by
    intro n h1 h2 ha hy
    simp [hπ, Kernel.deterministic_apply, h n h1 h2 ha hy]
  have hsees : SeesUpToPower Y π := by
    refine ⟨fun g ↦ hbatched fun n _ _ ↦ horizonNext_congr e g Y Z, fun g g' n hu ↦ ?_⟩
    ext x : 1
    simp only [hπ, Algorithm.deterministic, Kernel.deterministic_apply]
    by_cases hn : n + 1 < t₀
    · rw [ite_eq_left hn, ite_eq_left hn]
    · rw [horizonNext_eq_of_range_iff e hY0.le Z (ht₀ _ (not_lt.1 hn)) hu]
  -- the counts at the ends `r_k`, and the plan
  have hcount (g : Grid (Fintype.card α)) (hg : g ∈ groupedGridClass (Fintype.card α) X) :
      ∃ (r : Grid (Fintype.card α)) (m : ℕ → ℕ), (∀ k, r.t k = g.t (m k)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ℓ in atTop,
          r.logEnd (sInf {k | g.t ℓ ≤ r.t k}) ≤ C * g.logEnd ℓ) ∧
        (∀ ℓ, 1 ≤ ℓ → g.longEnd (g.groupIndex ℓ + 2) = r.t (sInf {k | g.t ℓ ≤ r.t k} + 2)) ∧
        (∀ᶠ k in atTop, g.horizonPlan Y Z k ≤ Z ^ 2 * r.logEnd k) ∧
        (∀ c > max 1 (Z ^ 2 / Y), ∀ᶠ k in atTop, g.horizonPlan Y Z k ≤ c * r.logEnd (k + 2)) ∧
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
          ∀ c > (1 : ℝ), ∀ᶠ k in atTop,
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
              ∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
                ∂(trajMeasure (π g) (Environment.bandit ν)) ≤ c * g.horizonPlan Y Z k := by
    obtain ⟨r, m, hm, hr, hlong, hzero, hidx⟩ := exists_longGrid_longEnd hg
    have hinf := hg.2.1
    have hshort : ∃ C : ℝ, ∀ᶠ k in atTop,
        (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1)) :=
      ⟨1, (hzero.eventually_le_const one_pos).mono fun k h ↦
        (div_le_iff₀ (g.logEnd_pos (by omega))).1 h⟩
    have hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X := ⟨X + 1, by
      filter_upwards [eventually_lt_of_limsup_lt
        (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one X)))] with ℓ hℓ
      exact (EReal.coe_lt_coe_iff.1 hℓ).le⟩
    have hlen := (ratio_and_length_of_groups hm hratio hlong hshort).2
    have hZ := eventually_logEnd_longGrid_le hg hm hzero hXZ
    obtain ⟨hup, hfit⟩ := exists_planFits_horizon (Y := Y) hinf hr hlen hZ0 hZ
    refine ⟨r, m, hm, eventually_logEnd_sInf_le hm hshort, hidx, hup, fun c hc ↦ ?_,
      fun ν _ hν a ha c hc ↦ ?_⟩
    · have hc0 : 0 < c := (zero_lt_one.trans_le (le_max_left _ _)).trans hc
      exact eventually_horizonPlan_le (fun i j h ↦ mul_le_mul_of_nonneg_left
        (r.logEnd_monotone (Nat.add_le_add_right h 2)) hc0.le) ((r.tendsto_logEnd_atTop.comp
          (tendsto_add_atTop_nat 2)).const_mul_atTop hc0)
        (eventually_horizonTerm_le_mul hr hZ hZ0.le hY0 hc)
    -- `r_{k+1} ≤ ½ (r_{k+1} / 2)^Y` for `k` large
    have hT : ∀ᶠ k in atTop, (r.t (k + 1) : ℝ) ≤ 1 / 2 * ((r.t (k + 1) : ℝ) / 2) ^ Y := by
      have ht : Tendsto (fun k ↦ (r.t (k + 1) : ℝ) / 2) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp r.strictMono.tendsto_atTop).comp
          (tendsto_add_atTop_nat 1)).atTop_div_const two_pos
      filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hY)).comp ht).eventually_ge_atTop 4] with k hk
      have h1 : (0 : ℝ) < (r.t (k + 1) : ℝ) / 2 := by
        have := r.t_pos (ℓ := k + 1) (by omega)
        positivity
      have h2 : ((r.t (k + 1) : ℝ) / 2) ^ Y =
          ((r.t (k + 1) : ℝ) / 2) ^ (Y - 1) * ((r.t (k + 1) : ℝ) / 2) := by
        rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
      simp only [Function.comp_apply] at hk
      rw [h2]
      nlinarith
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hT
    obtain ⟨k₀, ⟨hfit, hcalm⟩, h1, h2, h3⟩ := (hfit.and ((eventually_ge_atTop 1).and
      ((eventually_ge_atTop k₁).and (r.strictMono.tendsto_atTop.eventually_ge_atTop t₀)))).exists
    refine eventually_integral_pullCount_le_of_follows hK e (g.isPlan_horizon hinf hZ0 Y) h1 hfit
      (fun ℓ hℓ ↦ not_lt.2 (hcalm ℓ hℓ)) hν ha
      (hbatched fun n _ _ ↦ horizonNext_congr_longGrid hinf hr e) ?_ hc
    rw [hπ g]
    filter_upwards [(IT.isAlgEnvSeq_trajMeasure _
      (Environment.bandit ν)).action_ae_all_eq_deterministic] with ω hω
    exact horizonInput_follows hinf hr e hY0.le h1 h3 hcalm (fun k hk ↦ hk₁ k (h2.trans hk)) hω
  refine ⟨π, hsees, fun g hg ↦ ?_, fun ν _ hν a ha ↦ iSup₂_le fun g hg ↦ ?_⟩
  · obtain ⟨r, m, hm, ⟨C, hC0, hC⟩, -, hup, -, hN⟩ := hcount g hg
    refine isConsistentAtBatchEnds_of_isBigO g fun ν hν _ a ha ↦ ?_
    have hd := P000.toReal_dInf_pos hν ha
    set d := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
    have hk := tendsto_sInf_end g r
    refine Asymptotics.IsBigO.of_bound (2 * (Z ^ 2 * C) / d) ?_
    filter_upwards [hk.eventually (hN ν hν a ha 2 one_lt_two), hk.eventually hup, hC,
      eventually_ge_atTop 1] with ℓ h1 h2 h3 h4
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ Real.log (g.t ℓ) from g.logEnd_nonneg ℓ), div_mul_eq_mul_div,
      le_div_iff₀' hd]
    have h5 := mul_le_mul_of_nonneg_left (P011.monotone_integral_pullCount IT.measurable_action
      (trajMeasure (π g) (Environment.bandit ν)) a (mem_group hm h4).2.2) hd.le
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Z)
    calc _ ≤ 2 * (Z ^ 2 * (C * g.logEnd ℓ)) := h5.trans (h1.trans (by linarith))
      _ = _ := by rw [Grid.logEnd]; ring
  · obtain ⟨r, m, hm, -, hidx, -, hup, hN⟩ := hcount g hg
    have hk := tendsto_sInf_end g r
    have hM : 0 < max 1 (Z ^ 2 / Y) := zero_lt_one.trans_le (le_max_left _ _)
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    obtain ⟨q, -, hq, hqy⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
    obtain ⟨b, hb1, hb2⟩ := exists_between (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1
    have hb0 := hM.trans hb1
    refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hqy.le
    filter_upwards [hk.eventually (hN ν hν a ha (q / b) ((one_lt_div hb0).2 hb2)),
      hk.eventually (hup b hb1), eventually_ge_atTop 1] with ℓ h1 h2 h3
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hidx ℓ h3]
    refine (div_le_iff₀ (r.logEnd_pos (by omega))).2 ?_
    have h5 := mul_le_mul_of_nonneg_left (P011.monotone_integral_pullCount IT.measurable_action
      (trajMeasure (π g) (Environment.bandit ν)) a (mem_group hm h3).2.2)
        (P000.toReal_dInf_pos hν ha).le
    refine h5.trans (h1.trans ((mul_le_mul_of_nonneg_left h2
      (div_pos (hb0.trans hb2) hb0).le).trans_eq ?_))
    rw [Grid.logEnd]
    field_simp

end Learner

/-- **The price of a horizon is attained up to `ε`** [INC-P014, Theorem `thm:horizon`(ii)]: `TA₀^X`
for `Y = 1`, and otherwise the learner of `exists_horizon_learner` with `Z = √Y` if `Y > X²`, or
with `Z² = X² + ε Y`. -/
theorem horizon_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (∀ ε : ℝ, 0 < ε → ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, SeesUpToPower Y π ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor π ν a X ≤ ENNReal.ofReal (max 1 (X ^ 2 / Y) + ε)) ∧
    (Y = 1 ∨ X ^ 2 < Y → ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, SeesUpToPower Y π ∧
      (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor π ν a X ≤ ENNReal.ofReal (max 1 (X ^ 2 / Y))) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 < Y := by linarith
  have h2 : Y = 1 ∨ X ^ 2 < Y → ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ,
      SeesUpToPower Y π ∧ (∀ g ∈ groupedGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        groupPriceFactor π ν a X ≤ ENNReal.ofReal (max 1 (X ^ 2 / Y)) := by
    rintro (rfl | h)
    · obtain ⟨h1, h2, h3⟩ := units_attained hK (Fintype.equivFin α).symm hX
      refine ⟨_, h1.seesUpToPower_one, h2, fun ν _ hν a ha ↦ (h3 ν hν a ha).trans_le ?_⟩
      rw [div_one]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · have hY1 : 1 < Y := (one_le_pow₀ hX).trans_lt h
      obtain ⟨π, h1, h2, h3⟩ := exists_horizon_learner hK hX hY1 ((Real.lt_sqrt hX0).2 h)
      refine ⟨π, h1, h2, fun ν _ hν a ha ↦ (h3 ν hν a ha).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [Real.sq_sqrt hY0.le, div_self hY0.ne', max_self]
      exact le_max_left _ _
  refine ⟨fun ε hε ↦ ?_, h2⟩
  rcases hY.eq_or_lt with h | h
  · obtain ⟨π, h1, h3, h4⟩ := h2 (Or.inl h.symm)
    exact ⟨π, h1, h3, fun ν _ hν a ha ↦ (h4 ν hν a ha).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))⟩
  · have h0 : 0 < ε * Y := mul_pos hε hY0
    obtain ⟨π, h1, h3, h4⟩ := exists_horizon_learner hK hX h
      ((Real.lt_sqrt hX0).2 (lt_add_of_pos_right (X ^ 2) h0))
    refine ⟨π, h1, h3, fun ν _ hν a ha ↦ (h4 ν hν a ha).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [Real.sq_sqrt (by positivity), add_div, mul_div_assoc, div_self hY0.ne', mul_one]
    exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hε.le))
      (add_le_add_left (le_max_right _ _) _)

end Incognita.P014
