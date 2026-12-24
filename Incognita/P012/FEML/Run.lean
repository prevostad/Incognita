/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.InfoModel
public import Incognita.P012.FEML.Level

/-! # P012: the pathwise lemmas on `FEML` and its information model

* `feml_infoModel_zero`: `FEML(w, ε)` is a deterministic learner of the doubly anytime model `𝓜_0`
  [INC-P012, Theorem `thm:upper`, first claim];
* `feml_count_decomposition`: forced pulls and wrong decisions [INC-P012, Lemma `lem:decomp`];
* `feml_tracking`: the forced pulls keep up with the exploration level [INC-P012, Lemma
  `lem:tracking`].

The two pathwise lemmas are inductions on the number of rounds. For `lem:tracking`, the induction
bounds `Ξ(t) - ∑_c T_c(t + 1) + (1 + ε) W lev(t + 1)`, where `T_c` are the integer targets and `Ξ`
is the total deficit of the paper's proof; this replaces the unrolling of the queue recursion
(Steps 3 and 5 of the paper's proof).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

open scoped NNReal

namespace Incognita.P012

/-! ### The information model -/

/-- Two grids with the same ends `t 0, …, t ℓ` and a round `n` in batch `ℓ + 1` of both have the
same exploration level at the paper's round `n + 1`: one inequality. -/
private lemma explorationLevel_le_of_t_eq {K : ℕ} {g g' : Grid K} {ℓ n : ℕ}
    (hb : g.batchOf n = ℓ + 1) (hb' : g'.batchOf n = ℓ + 1) (ht : ∀ j ≤ ℓ, g.t j = g'.t j) :
    g.explorationLevel (n + 1) ≤ g'.explorationLevel (n + 1) := by
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hb
  obtain ⟨h1', h2'⟩ := g'.batchOf_eq_iff.1 hb'
  refine explorationLevel_le g (explorationLevel_nonneg g' _) fun u hu hun ↦ ?_
  have hℓ : 1 ≤ ℓ := by
    by_contra h0
    obtain rfl : ℓ = 0 := by omega
    simp only [zero_add] at h2
    omega
  obtain ⟨m, hm⟩ : ∃ m, g.batchOf (u - 1) = m + 1 :=
    ⟨g.batchOf (u - 1) - 1, by have := g.one_le_batchOf (u - 1); omega⟩
  obtain ⟨h3, h4⟩ := g.batchOf_eq_iff.1 hm
  have hmℓ : m ≤ ℓ := by
    by_contra h
    have := g.strictMono.monotone (show ℓ + 1 ≤ m by omega)
    omega
  have hm' : g'.batchOf (u - 1) = m + 1 := by
    refine g'.batchOf_eq_iff.2 ⟨by rw [← ht m hmℓ]; exact h3, ?_⟩
    rcases hmℓ.lt_or_eq with h | rfl
    · rw [← ht (m + 1) (by omega)]
      exact h4
    · omega
  have := le_explorationLevel g' (u := u) (by rw [← ht 1 hℓ]; exact hu) hun
  rwa [hm', Nat.add_sub_cancel, ← ht m hmℓ, ← Nat.add_sub_cancel (n := m) (m := 1), ← hm] at this

section Congr

variable {α : Type*} [MeasurableSpace α] {n M : ℕ} {Θ : Set (Kernel α ℝ)} {h h' : Hist Unit α ℝ n}

/-- The maximum-likelihood instance at the cutoff `r` reads only the actions and the rewards before
`r`. -/
lemma mle_congr [Nonempty Θ] (eΘ : Fin M ≃ Θ) {r : ℕ} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < r → (h i).feedback = (h' i).feedback) :
    FEML.mle eΘ h r = FEML.mle eΘ h' r := by
  unfold FEML.mle
  congr 1
  funext θ
  exact Finset.prod_congr rfl fun i hi ↦ by rw [ha i, hy i (Finset.mem_filter.1 hi).2]

/-- The likelihood at the cutoff `r ≤ n` along a trajectory is a product over the rounds `< r`. -/
lemma likelihood_history {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (θ : Kernel α ℝ) {r : ℕ} (hr : r ≤ n) :
    FEML.likelihood Θ θ (history O A Y n ω) r =
      ∏ i ∈ Finset.range r, FEML.armDensity Θ θ (A i ω) (Y i ω) := by
  unfold FEML.likelihood
  rw [Finset.prod_filter]
  refine (Fin.prod_univ_eq_prod_range
    (fun i ↦ if i < r then FEML.armDensity Θ θ (A i ω) (Y i ω) else 1) n).trans ?_
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The maximum-likelihood instance at the cutoff `r` is the same for all the histories of a
trajectory that contain the rounds `< r`. -/
lemma mle_history {Ω : Type*} [Nonempty Θ] (eΘ : Fin M ≃ Θ) (O : ℕ → Ω → Unit) (A : ℕ → Ω → α)
    (Y : ℕ → Ω → ℝ) (ω : Ω) {r : ℕ} (hr : r ≤ n) :
    FEML.mle eΘ (history O A Y n ω) r = FEML.mle eΘ (history O A Y r ω) r := by
  unfold FEML.mle
  congr 1
  funext θ
  rw [likelihood_history O A Y ω θ hr, likelihood_history O A Y ω θ le_rfl]

end Congr

/-- [INC-P012, Theorem `thm:upper`, first claim; Theorem `thm:main`(ii), first claim] For a finite
class `Θ`, a covering allocation `w` and `ε > 0`, `FEML(w, ε)` is a deterministic learner of the
doubly anytime model `𝓜_0`. The hypotheses on `Θ`, `w` and `ε` are not used. -/
theorem feml_infoModel_zero {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (_hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (_hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (_hε : 0 < ε) :
    (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        (Incognita.BatchedBandits.feml eΘ e w ε g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.feml eΘ e w ε g) := by
  refine ⟨fun g ↦ ⟨fun n ↦ ⟨_, (FEML.measurable_next eΘ e w ε g n).comp measurable_fst, rfl⟩⟩,
    fun g n h h' ha hy ↦ ?_, fun g g' ℓ n hb hb' ht ↦ ?_⟩
  · have hU : FEML.IsUnderexplored w ε g n h = FEML.IsUnderexplored w ε g n h' := by
      funext b
      simp only [FEML.IsUnderexplored, HY.pullCount'_congr ha]
    have hnext : FEML.next eΘ e w ε g n h = FEML.next eΘ e w ε g n h' := by
      unfold FEML.next
      rw [mle_congr eΘ ha hy, hU]
    simp only [feml, Algorithm.deterministic_policy, Kernel.deterministic_apply, hnext]
  · have ht' : ∀ j ≤ ℓ, g.t j = g'.t j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · exact ht j hj0 (by simpa using hj)
    have hlev : g.explorationLevel (n + 1) = g'.explorationLevel (n + 1) :=
      le_antisymm (explorationLevel_le_of_t_eq hb hb' ht')
        (explorationLevel_le_of_t_eq hb' hb fun j hj ↦ (ht' j hj).symm)
    have h1 : n < g.t 1 ↔ n < g'.t 1 := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · have := (g.batchOf_eq_iff.1 hb).2
        have := (g'.batchOf_eq_iff.1 hb').2
        simp_all
      · rw [ht' 1 hℓ]
    have hnext : FEML.next eΘ e w ε g n = FEML.next eΘ e w ε g' n := by
      funext h
      have hU : FEML.IsUnderexplored w ε g n h = FEML.IsUnderexplored w ε g' n h := by
        funext b
        simp only [FEML.IsUnderexplored, hlev]
      unfold FEML.next
      rw [hU]
      simp only [h1, hb, hb', Nat.add_sub_cancel, ht' ℓ le_rfl]
    ext x : 1
    simp only [feml, Algorithm.deterministic_policy, Kernel.deterministic_apply, hnext]

/-! ### Forced pulls and wrong decisions -/

section Run

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  {Θ : Set (Kernel α ℝ)} [Nonempty Θ] {M K : ℕ} (eΘ : Fin M ≃ Θ) (e : Fin K ≃ α) {w : α → ℝ≥0}
  {ε : ℝ} (g : Grid K) {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)

/-- `lem:decomp` with the wrong decisions counted round by round. -/
private lemma pullCount_le_add_sum_round (hε : 0 < ε)
    (hrun : ∀ n, A n ω = FEML.next eΘ e w ε g n (history O A Y n ω)) {a b : α} (hb : b ≠ a)
    {t : ℕ} (ht : g.t 1 ≤ t) :
    (pullCount A b t ω : ℝ) ≤ g.t 1 + 1 + (1 + ε) * w b * g.explorationLevel t +
      ∑ n ∈ Finset.Ico (g.t 1) t, if bestArm (FEML.mle eΘ (history O A Y n ω)
        (g.t (g.batchOf n - 1)) : Kernel α ℝ) ≠ a then (1 : ℝ) else 0 := by
  have hwb : 0 ≤ (1 + ε) * (w b : ℝ) := by positivity
  set v : ℕ → ℝ := fun n ↦ if bestArm (FEML.mle eΘ (history O A Y n ω)
    (g.t (g.batchOf n - 1)) : Kernel α ℝ) ≠ a then 1 else 0 with hv
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ by
    simp only [hv]
    split_ifs <;> norm_num
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 : (pullCount A b (g.t 1) ω : ℝ) ≤ g.t 1 := by exact_mod_cast pullCount_le b _ ω
    have := mul_nonneg hwb (explorationLevel_nonneg g (g.t 1))
    simp only [Finset.Ico_self, Finset.sum_empty]
    linarith
  | succ t ht ih =>
    have hmono := mul_le_mul_of_nonneg_left (explorationLevel_mono g (Nat.le_succ t)) hwb
    have hS := Finset.sum_nonneg fun n (_ : n ∈ Finset.Ico (g.t 1) t) ↦ hv0 n
    have ht1 : (0 : ℝ) ≤ g.t 1 := Nat.cast_nonneg _
    have hvt := hv0 t
    rw [Finset.sum_Ico_succ_top ht, pullCount_add_one]
    push_cast
    simp only [Nat.succ_eq_add_one] at hmono
    by_cases hA : A t ω = b
    · rw [ite_eq_left hA]
      by_cases hU : ∃ c, FEML.IsUnderexplored w ε g t (history O A Y t ω) c
      · have h1 := (FEML.next_of_exists eΘ e w ε g ht _ hU).1
        rw [← hrun t, hA, FEML.IsUnderexplored, ← pullCount_eq_pullCount'] at h1
        linarith
      · push Not at hU
        have h1 := FEML.next_of_forall_not eΘ e w ε g ht _ hU
        rw [← hrun t, hA] at h1
        have h2 : v t = 1 := ite_eq_left (by rw [← h1]; exact hb)
        linarith
    · rw [ite_eq_right hA]
      linarith

/-- The wrong decisions counted round by round and batch by batch. -/
private lemma sum_round_eq_sum_batch (a : α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∑ n ∈ Finset.Ico (g.t 1) (g.t ℓ), if bestArm (FEML.mle eΘ (history O A Y n ω)
        (g.t (g.batchOf n - 1)) : Kernel α ℝ) ≠ a then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Icc 1 (ℓ - 1), ((g.t (j + 1) : ℝ) - g.t j) *
        (if bestArm (FEML.mle eΘ (history O A Y (g.t j) ω) (g.t j) : Kernel α ℝ) ≠ a
          then 1 else 0) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => simp
  | succ ℓ hℓ ih =>
    have h1 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
    rw [← Finset.sum_Ico_consecutive _ (g.strictMono.monotone hℓ) h1, ih]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    congr 1
    rw [Finset.sum_congr rfl fun n hn ↦ by
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hn
      rw [g.batchOf_eq_iff.2 ⟨h2, h3⟩, Nat.add_sub_cancel, mle_history eΘ O A Y ω h2]]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]

end Run

/-- [INC-P012, Lemma `lem:decomp`] Pathwise, for every `ℓ ≥ 2` and every arm `b ≠ a⋆(θ)`,
`FEML(w, ε)` has `N_b(t_ℓ) ≤ t_1 + 1 + (1 + ε) w_b lev(t_ℓ) + ∑_{j=1}^{ℓ-1} B_{j+1} 1(a⋆(θ̂_j) ≠
a⋆(θ))`. The hypotheses on `Θ`, `w`, `θ` and `[MeasurableSingletonClass α]` are not used
(frozen type). -/
@[nolint unusedArguments]
theorem feml_count_decomposition {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (_hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (_hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.FEML.next eΘ e w ε g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ProbabilityTheory.Kernel α ℝ} (_hθ : θ ∈ Θ) {b : α}
    (hb : b ≠ Bandits.bestArm θ) :
    (Learning.pullCount A b (g.t ℓ) ω : ℝ) ≤
      g.t 1 + 1 + (1 + ε) * w b * g.explorationLevel (g.t ℓ) +
        ∑ j ∈ Finset.Icc 1 (ℓ - 1), ((g.t (j + 1) : ℝ) - g.t j) *
          (if Bandits.bestArm (Incognita.BatchedBandits.FEML.mle eΘ
              (Learning.history O A Y (g.t j) ω) (g.t j) : ProbabilityTheory.Kernel α ℝ) ≠
            Bandits.bestArm θ then 1 else 0) := by
  rw [← sum_round_eq_sum_batch eΘ g O A Y ω (bestArm θ) (by omega)]
  exact pullCount_le_add_sum_round eΘ e g O A Y ω hε hrun hb (g.strictMono.monotone (by omega))

/-! ### Tracking -/

/-- [INC-P012, Lemma `lem:tracking`] On a grid with `x̄ = sup_j x_j < ∞`, with `W = ∑_c w_c`,
`r_0 = max(t_1 + 1, ⌈4 (1 + ε) W x̄⌉)` and `c_0 = (1 + ε) W lev(r_0) + 2K + 1`, pathwise,
`FEML(w, ε)` satisfies `N_c(t) ≥ (1 + ε) w_c lev(t) - c_0` for every round
`t ≥ max(r_0 - 1, t_1 + 1)` and every arm `c`. The hypotheses on `Θ`, `w` and
`[MeasurableSingletonClass α]` are not used (frozen type). -/
@[nolint unusedArguments]
theorem feml_tracking {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (_hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (_hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.FEML.next eΘ e w ε g n
      (Learning.history O A Y n ω))
    (hbdd : BddAbove (Set.range g.ratio)) {r₀ : ℕ}
    (hr₀ : r₀ = max (g.t 1 + 1) ⌈4 * (1 + ε) * (∑ c, (w c : ℝ)) * ⨆ j, g.ratio j⌉₊) {c₀ : ℝ}
    (hc₀ : c₀ = (1 + ε) * (∑ c, (w c : ℝ)) * g.explorationLevel r₀ + 2 * Fintype.card α + 1)
    {t : ℕ} (ht : max (r₀ - 1) (g.t 1 + 1) ≤ t) (c : α) :
    (1 + ε) * w c * g.explorationLevel t - c₀ ≤ Learning.pullCount A c t ω := by
  set W : ℝ := ∑ c, (w c : ℝ) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun c _ ↦ (w c).coe_nonneg
  have hr1 : g.t 1 + 1 ≤ r₀ := hr₀ ▸ le_max_left _ _
  have hr2 : 4 * (1 + ε) * W * ⨆ j, g.ratio j ≤ r₀ :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr₀ ▸ le_max_right _ _)
  -- the integer targets, at the round `t + 1`
  let T : α → ℕ → ℕ := fun c t ↦ ⌈(1 + ε) * w c * g.explorationLevel (t + 1)⌉₊
  have hTmono : ∀ c t, T c t ≤ T c (t + 1) := fun c t ↦
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (explorationLevel_mono g (by omega)) (by positivity))
  have hTle : ∀ t, (1 + ε) * W * g.explorationLevel (t + 1) ≤ ∑ c, (T c t : ℝ) := fun t ↦ by
    rw [hW, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ ↦ Nat.le_ceil _
  have hTge : ∀ t, ∑ c, (T c t : ℝ) ≤
      (1 + ε) * W * g.explorationLevel (t + 1) + Fintype.card α := fun t ↦ by
    calc ∑ c, (T c t : ℝ) ≤ ∑ c, ((1 + ε) * w c * g.explorationLevel (t + 1) + 1) :=
          Finset.sum_le_sum fun c _ ↦ (Nat.ceil_lt_add_one (mul_nonneg (by positivity)
            (explorationLevel_nonneg g _))).le
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; simp [hW]
  -- the growth of the level
  have hgrow : ∀ t, r₀ - 1 ≤ t → (1 + ε) * W * g.explorationLevel (t + 1 + 1) ≤
      (1 + ε) * W * g.explorationLevel (t + 1) + 1 / 2 := fun t ht ↦ by
    have h1 := explorationLevel_succ_le g (fun j ↦ le_ciSup hbdd j) (u := t + 1) (by omega)
    have h2 : (r₀ : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (show r₀ ≤ t + 1 by omega)
    have h3 : (0 : ℝ) < (t + 1 : ℕ) := by positivity
    calc _ ≤ (1 + ε) * W * (g.explorationLevel (t + 1) + 2 * (⨆ j, g.ratio j) / (t + 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + ε) * W * g.explorationLevel (t + 1) +
          (4 * (1 + ε) * W * ⨆ j, g.ratio j) / (t + 1 : ℕ) / 2 := by ring
      _ ≤ _ := by
          have : (4 * (1 + ε) * W * ⨆ j, g.ratio j) / (t + 1 : ℕ) ≤ 1 :=
            (div_le_one h3).2 (hr2.trans h2)
          linarith
  -- the total deficit
  have key : ∀ t, r₀ - 1 ≤ t → ((∑ c, (T c t - pullCount A c t ω) : ℕ) : ℝ) ≤
      ∑ c, (T c t : ℝ) - (1 + ε) * W * g.explorationLevel (t + 1) +
        ((1 + ε) * W * g.explorationLevel r₀ + 1 / 2) := fun t ht ↦ by
    induction t, ht using Nat.le_induction with
    | base =>
      have h1 : ((∑ c, (T c (r₀ - 1) - pullCount A c (r₀ - 1) ω) : ℕ) : ℝ) ≤
          ∑ c, (T c (r₀ - 1) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum fun c _ ↦ Nat.sub_le _ _
      rw [Nat.sub_add_cancel (by omega)] at *
      linarith
    | succ t ht ih =>
      have hg := hgrow t ht
      have hle := hTle t
      have hlev0 : 0 ≤ (1 + ε) * W * g.explorationLevel r₀ :=
        mul_nonneg (by positivity) (explorationLevel_nonneg g _)
      have hmono : ∀ c, pullCount A c t ω ≤ pullCount A c (t + 1) ω := fun c ↦
        pullCount_mono c (Nat.le_succ t) ω
      have hstep : ((∑ c, (T c (t + 1) - pullCount A c (t + 1) ω) : ℕ) : ℝ) ≤
          ((∑ c, (T c t - pullCount A c (t + 1) ω) : ℕ) : ℝ) +
            (∑ c, (T c (t + 1) : ℝ) - ∑ c, (T c t : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [← Nat.cast_sub (hTmono c t)]
        exact_mod_cast (by have := hTmono c t; omega)
      by_cases hU : ∃ c, FEML.IsUnderexplored w ε g t (history O A Y t ω) c
      · have h1 := (FEML.next_of_exists eΘ e w ε g (by omega) _ hU).1
        rw [← hrun t, FEML.IsUnderexplored, ← pullCount_eq_pullCount'] at h1
        have h2 : pullCount A (A t ω) t ω < T (A t ω) t := Nat.lt_ceil.2 h1
        have h3 : ∑ c, (T c t - pullCount A c (t + 1) ω) < ∑ c, (T c t - pullCount A c t ω) :=
          Finset.sum_lt_sum (fun c _ ↦ Nat.sub_le_sub_left (hmono c) _)
            ⟨A t ω, Finset.mem_univ _, by rw [pullCount_action_eq_pullCount_add_one]; omega⟩
        have h4 : ((∑ c, (T c t - pullCount A c (t + 1) ω) : ℕ) : ℝ) + 1 ≤
            ((∑ c, (T c t - pullCount A c t ω) : ℕ) : ℝ) := by exact_mod_cast h3
        linarith
      · push Not at hU
        have h3 : ∑ c, (T c t - pullCount A c (t + 1) ω) = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ Nat.sub_eq_zero_of_le (le_trans ?_ (hmono c))
          have := hU c
          rw [FEML.IsUnderexplored, ← pullCount_eq_pullCount', not_lt] at this
          exact Nat.ceil_le.2 this
        rw [h3, Nat.cast_zero] at hstep
        linarith
  have h1 := key t (le_of_max_le_left ht)
  have h2 := hTge t
  have h3 : (T c t : ℝ) ≤ ((∑ c, (T c t - pullCount A c t ω) : ℕ) : ℝ) + pullCount A c t ω := by
    have := Finset.single_le_sum (f := fun c ↦ T c t - pullCount A c t ω)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    exact_mod_cast (show T c t ≤ (∑ c, (T c t - pullCount A c t ω)) + pullCount A c t ω by omega)
  have h4 : (1 + ε) * w c * g.explorationLevel t ≤ T c t :=
    (mul_le_mul_of_nonneg_left (explorationLevel_mono g (Nat.le_succ t)) (by positivity)).trans
      (Nat.le_ceil _)
  have h5 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  linarith

end Incognita.P012
