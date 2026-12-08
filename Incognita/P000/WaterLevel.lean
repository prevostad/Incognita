/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Run
public import Incognita.P000.Witnesses
public import Incognita.BatchedBandits.HighBatches

/-! # P000: the water level along a run of HY

Proofs of the frozen statements of [INC-P000] about the water level of every run of HY
(Definition `def:water`), with exactly the frozen types. The proofs are those of the "almost every
run" forms of `Incognita.BatchedBandits.HY.Run` and `Incognita.BatchedBandits.HY.HighBatches`,
with `hrun` in place of `hyAlg_ae_action_eq`:

* `imedIndex_action_le_of_run`: at an IMED round the pulled arm minimises the IMED index (the
  hypothesis (min) of `log_pullCount_le_index`, `log_div_card_le_index`);
* `mul_log_le_imedIndex_of_run`: Lemma `lem:W` in the index form `J = y I` of HY, for a batch with
  a long IMED phase;
* `coe_le_div_add_of_mul_le`: from the index form to the water level `Λ = min_c (N K̃ / y + log N)`;
* `water_level_lift` (Lemma `lem:W`);
* `exists_card_le_sum_toReal_min_lt_le`: Lemma `lem:lowmass` for the real water level
  `min(Λ_i, log t_(i-1))` (finite), from (W2) and `exists_card_le_sum_low_le`;
* `low_batches_mass` (Lemma `lem:lowmass`) and `many_high_batches` (Lemma `lem:levelC`, with the
  rank of `exists_rank_le_card_filter_le` and the rank `ℓ_W` of `exists_water_rank`).
-/

@[expose] public section

open Learning
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- From the index form to the water-level form: if `y r ≤ a + y b` in `EReal` with `y > 0`,
`a ∈ ℝ≥0∞`, then `r ≤ a / y + b` (with `∞ / y = ∞`). -/
lemma coe_le_div_add_of_mul_le {y : ℝ} (hy : 0 < y) {a : ℝ≥0∞} {r b : ℝ}
    (h : ((y * r : ℝ) : EReal) ≤ (a : EReal) + ((y * b : ℝ) : EReal)) :
    ((r : ℝ) : EReal) ≤ ((a / ENNReal.ofReal y : ℝ≥0∞) : EReal) + ((b : ℝ) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top, EReal.top_add_coe]
    exact le_top
  · lift a to NNReal using ha
    have hdiv : ((a : ℝ≥0∞) / ENNReal.ofReal y : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) / y) := by
      rw [ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_coe_nnreal]
    rw [hdiv, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [div_add' _ _ _ hy.ne', le_div_iff₀ hy]
    linarith

/-- A real number below a nonnegative `x ∈ EReal` and below `r` is below `min(x, r)`, read in
`ℝ`. -/
lemma le_toReal_min {x : EReal} (hx : 0 ≤ x) {a r : ℝ} (hr : 0 ≤ r) (hax : (a : EReal) ≤ x)
    (har : a ≤ r) : a ≤ (min x (r : EReal)).toReal := by
  have hm : (((min x (r : EReal)).toReal : ℝ) : EReal) = min x (r : EReal) :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top r) (min_le_right _ _))
      (ne_bot_of_le_ne_bot (EReal.zero_ne_bot) (le_min hx (EReal.coe_nonneg.mpr hr)))
  rw [← EReal.coe_le_coe_iff, hm]
  exact le_min hax (EReal.coe_le_coe_iff.mpr har)

/-- `min(x, r)`, read in `ℝ`, is at most `x`, for `x ≥ 0` in `EReal` and `r ≥ 0`. -/
lemma toReal_min_le {x : EReal} (hx : 0 ≤ x) {r : ℝ} (hr : 0 ≤ r) :
    (((min x (r : EReal)).toReal : ℝ) : EReal) ≤ x := by
  rw [EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top r) (min_le_right _ _))
    (ne_bot_of_le_ne_bot (EReal.zero_ne_bot) (le_min hx (EReal.coe_nonneg.mpr hr)))]
  exact min_le_left _ _

/-- If `k t ≤ t^(1+ϑ) - t - 1` (the third condition defining `ℓ_W` in [INC-P000, Definition
`def:water`], `t = t_ℓ`), then `k t_ℓ ≤ s_ℓ - t_ℓ`, with `s_ℓ = ⌊t_ℓ^(1+ϑ_ℓ)⌋`. -/
lemma mul_t_le_imedEnd_sub_of_le {K : ℕ} (g : Grid K) {θ : ℕ → ℝ} {ℓ : ℕ} (k : ℕ)
    (h : (k : ℝ) * g.t ℓ ≤ (g.t ℓ : ℝ) ^ (1 + θ ℓ) - g.t ℓ - 1) :
    k * g.t ℓ ≤ g.imedEnd θ ℓ - g.t ℓ := by
  have h1 : (g.t ℓ : ℝ) ^ (1 + θ ℓ) - 1 < g.imedEnd θ ℓ := Nat.sub_one_lt_floor _
  have h2 : ((k * g.t ℓ + g.t ℓ : ℕ) : ℝ) < g.imedEnd θ ℓ := by
    push_cast
    linarith
  have h3 : k * g.t ℓ + g.t ℓ < g.imedEnd θ ℓ := by exact_mod_cast h2
  omega

section Run

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- [INC-P000, the hypothesis (min) of Lemma `lem:W`, along a run] Along every run of HY, at
every round `n` of the IMED phase of batch `ℓ + 1` (`ℓ ≥ 1`), the pulled arm minimises the IMED
index `J_ℓ(·, n + 1)` computed with the statistics frozen at `t_ℓ`. -/
lemma imedIndex_action_le_of_run {K : ℕ} (g : Grid K) (w₀ β : ℝ) (ωs θ γ : ℕ → ℝ) {Ω : Type*}
    (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)) {n ℓ : ℕ}
    (hb : g.batchOf n = ℓ + 1) (hℓ : ℓ ≠ 0) (himed : n + 1 ≤ g.imedEnd θ ℓ) (c : α) :
    HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y n ω) (g.t ℓ) (A n ω) ≤
      HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y n ω) (g.t ℓ) c := by
  rw [hrun n, HY.next_of_imedPhase w₀ β ωs θ γ g hb hℓ himed]
  exact HY.imedIndex_imedArm_le c

/-- [INC-P000, Lemma `lem:W`, along a run, in the index form] Along every run of HY on a grid for
`K` arms, let the batch `ℓ + 1` (`ℓ ≥ 1`) have a long IMED phase, `K t_ℓ ≤ s_ℓ - t_ℓ`, and
`s = min(s_ℓ, t_(ℓ+1))`. Then (Step 2, `log_div_card_le_index`)
`y_ℓ log ((s - t_ℓ) / K) ≤ J_ℓ(c', t_(ℓ+1) + 1)` for every arm `c'`; and (W2) every arm `c` pulled
at a round of the batch has `y_ℓ log N_c(t_ℓ) ≤ J_ℓ(c', t_(ℓ+1) + 1)`: at an IMED round by Step 1
(`log_pullCount_le_index`), at a paced round because `N_c(t_ℓ) ≤ t_ℓ ≤ (s_ℓ - t_ℓ) / K`. -/
lemma mul_log_le_imedIndex_of_run (g : Grid (Fintype.card α)) (w₀ β : ℝ) (ωs θ γ : ℕ → ℝ)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hlong : Fintype.card α * g.t ℓ ≤ g.imedEnd θ ℓ - g.t ℓ) :
    (∀ c', ((g.ratio ℓ ^ 2 * Real.log (((min (g.imedEnd θ ℓ) (g.t (ℓ + 1)) - g.t ℓ : ℕ) : ℝ) /
        Fintype.card α) : ℝ) : EReal) ≤
      HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (g.t (ℓ + 1)) ω) (g.t ℓ) c') ∧
    ∀ n, g.batchOf n = ℓ + 1 → ∀ c',
      ((g.ratio ℓ ^ 2 * Real.log (pullCount A (A n ω) (g.t ℓ) ω) : ℝ) : EReal) ≤
        HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (g.t (ℓ + 1)) ω) (g.t ℓ) c' := by
  have hy0 : 0 ≤ g.ratio ℓ ^ 2 := sq_nonneg _
  have hK : 0 < Fintype.card α := Fintype.card_pos
  have htℓ : 2 ≤ g.t ℓ := g.two_le_t (Nat.one_le_iff_ne_zero.mpr hℓ)
  have htt : g.t ℓ < g.t (ℓ + 1) := g.strictMono (Nat.lt_succ_self ℓ)
  have hts : g.t ℓ < g.imedEnd θ ℓ := by
    have : 2 ≤ Fintype.card α * g.t ℓ := htℓ.trans (Nat.le_mul_of_pos_left _ hK)
    omega
  have hrs : g.t ℓ < min (g.imedEnd θ ℓ) (g.t (ℓ + 1)) := lt_min hts htt
  -- the hypotheses (mono), (min) and (log) of the water-level lemmas
  have hmono : ∀ c t t', g.t ℓ < t → t ≤ t' → t' ≤ g.t (ℓ + 1) + 1 →
      HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t - 1) ω) (g.t ℓ) c ≤
        HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t' - 1) ω) (g.t ℓ) c :=
    fun c t t' hrt htt' _ ↦ HY.imedIndex_history_mono (by omega) (by omega) w₀ hy0 c
  have hmin : ∀ t, g.t ℓ < t → t ≤ min (g.imedEnd θ ℓ) (g.t (ℓ + 1)) → ∀ c',
      HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t - 1) ω) (g.t ℓ) (A (t - 1) ω) ≤
        HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t - 1) ω) (g.t ℓ) c' := by
    intro t hrt hts' c'
    have h1 := hts'.trans (min_le_left _ _)
    have h2 := hts'.trans (min_le_right _ _)
    exact imedIndex_action_le_of_run g w₀ β ωs θ γ O A Y ω hrun
      (g.batchOf_eq_iff.mpr ⟨by omega, by omega⟩) hℓ (by omega) c'
  have hlog : ∀ c t, g.t ℓ < t → t ≤ g.t (ℓ + 1) + 1 →
      ((g.ratio ℓ ^ 2 * Real.log (pullCount A c (t - 1) ω) : ℝ) : EReal) ≤
        HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t - 1) ω) (g.t ℓ) c := by
    intro c t hrt _
    rw [HY.imedIndex_history (by omega)]
    exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
  have hN1 := one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (Nat.one_le_iff_ne_zero.mpr hℓ)
  have h2 : ∀ c', ((g.ratio ℓ ^ 2 * Real.log (((min (g.imedEnd θ ℓ) (g.t (ℓ + 1)) - g.t ℓ : ℕ) :
      ℝ) / Fintype.card α) : ℝ) : EReal) ≤
        HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (g.t (ℓ + 1)) ω) (g.t ℓ) c' := by
    intro c'
    have h := log_div_card_le_index (A := A) (ω := ω)
      (I := fun c t ↦ HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t - 1) ω) (g.t ℓ) c)
      hrs (min_le_right _ _) hy0 hmono hmin hlog hN1 c'
    simpa using h
  refine ⟨h2, fun n hb c' ↦ ?_⟩
  have hbn := g.batchOf_eq_iff.mp hb
  by_cases himed : n + 1 ≤ g.imedEnd θ ℓ
  · -- an IMED round: Step 1
    have h := log_pullCount_le_index (A := A) (ω := ω)
      (I := fun c t ↦ HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (t - 1) ω) (g.t ℓ) c)
      (min_le_right _ _) hy0 hmono hmin hlog (t := n + 1) (by omega)
      (le_min himed (by omega)) c'
    simpa using h
  -- a paced round: `log N_c(t_ℓ) ≤ log t_ℓ ≤ log ((s_ℓ - t_ℓ) / K)`
  have hmin' : min (g.imedEnd θ ℓ) (g.t (ℓ + 1)) = g.imedEnd θ ℓ := min_eq_left (by omega)
  have hW := h2 c'
  rw [hmin'] at hW
  refine le_trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left ?_ hy0)) hW
  have hN : Real.log (pullCount A (A n ω) (g.t ℓ) ω) ≤ Real.log (g.t ℓ) :=
    Real.log_natCast_le_log_natCast (pullCount_le _ _ _)
  refine hN.trans (Real.log_le_log (by exact_mod_cast (show 0 < g.t ℓ by omega)) ?_)
  have hKr : (0 : ℝ) < Fintype.card α := by exact_mod_cast hK
  rw [le_div_iff₀ hKr]
  have : ((Fintype.card α * g.t ℓ : ℕ) : ℝ) ≤ ((g.imedEnd θ ℓ - g.t ℓ : ℕ) : ℝ) := by
    exact_mod_cast hlong
  push_cast at this
  linarith

/-- [INC-P000, Definition `def:water`, along a run] If `y_ℓ r ≤ J_ℓ(c, t_(ℓ+1) + 1)` for every arm
`c` (`y_ℓ = x_ℓ² > 0`), then `r` is at most the water level
`Λ_(ℓ+1) = min_c (N_c(t_(ℓ+1)) K̃_ℓ(c) / x_ℓ² + log N_c(t_(ℓ+1)))`. -/
lemma le_iInf_div_add_of_run {K : ℕ} (g : Grid K) (w₀ : ℝ) {Ω : Type*} (O : ℕ → Ω → Unit)
    (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω) (ℓ : ℕ) {r : ℝ}
    (h : ∀ c, ((g.ratio ℓ ^ 2 * r : ℝ) : EReal) ≤
      HY.imedIndex w₀ (g.ratio ℓ ^ 2) (history O A Y (g.t (ℓ + 1)) ω) (g.t ℓ) c) :
    ((r : ℝ) : EReal) ≤ ⨅ c, ((((pullCount A c (g.t (ℓ + 1)) ω : ℝ≥0∞) *
        HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) c / ENNReal.ofReal (g.ratio ℓ ^ 2) :
          ℝ≥0∞) : EReal) + ((Real.log (pullCount A c (g.t (ℓ + 1)) ω) : ℝ) : EReal)) := by
  have hy : 0 < g.ratio ℓ ^ 2 := pow_pos (zero_lt_one.trans_le (g.one_le_ratio ℓ)) 2
  refine le_iInf fun c ↦ coe_le_div_add_of_mul_le hy ?_
  have hc := h c
  rwa [HY.imedIndex_history (g.strictMono.monotone (Nat.le_succ ℓ))] at hc

end Run

/-- [INC-P000, Lemma `lem:W`] With the default activation exponents `ϑ`, for every run of
`HY(w₀, β, ω, ϑ, γ)` on every sequence of rewards in `[0, 1]` and every batch `j ≥ ℓ_W`:
(i) every arm `c` pulled in batch `j` has `log N_c(t_(j-1)) ≤ Λ_j`;
(ii) if batch `j` is activated, then `Λ_j ≥ log ((s_(j-1) - t_(j-1)) / K) ≥ log t_(j-1)`.
From `mul_log_le_imedIndex_of_run` (the third condition defining `ℓ_W` gives the long IMED phase,
`mul_t_le_imedEnd_sub_of_le`) and `le_iInf_div_add_of_run`. Only that condition of `ℓ_W` is used;
the hypotheses `K ≥ 2` and those on `w₀`, `β`, `ω`, `γ` and the rewards are not. -/
theorem water_level_lift {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (_hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (_hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs γ : ℕ → ℝ}
    (_hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (_hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta γ g n
      (Learning.history O A Y n ω))
    {j : ℕ} (hj : 2 ≤ j)
    (hW : ∀ j' : ℕ, j ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1) :
    (∀ n : ℕ, g.batchOf n = j →
      ((Real.log (Learning.pullCount A (A n ω) (g.t (j - 1)) ω) : ℝ) : EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t j) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) c / ENNReal.ofReal (g.ratio (j - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t j) ω) : ℝ) : EReal))) ∧
    (g.imedEnd g.hyTheta (j - 1) < g.t j →
      ((Real.log (((g.imedEnd g.hyTheta (j - 1) : ℝ) - g.t (j - 1)) / Fintype.card α) : ℝ) :
          EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t j) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) c / ENNReal.ofReal (g.ratio (j - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t j) ω) : ℝ) : EReal)) ∧
      Real.log (g.t (j - 1)) ≤
        Real.log (((g.imedEnd g.hyTheta (j - 1) : ℝ) - g.t (j - 1)) / Fintype.card α)) := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, j = ℓ + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hℓ : ℓ ≠ 0 := by omega
  have h3 := (hW (ℓ + 1) le_rfl).2.2
  rw [Nat.add_sub_cancel] at h3
  have hlong := mul_t_le_imedEnd_sub_of_le g (Fintype.card α) h3
  obtain ⟨hii, hi⟩ := mul_log_le_imedIndex_of_run g w₀ β ωs g.hyTheta γ O A Y ω hrun hℓ hlong
  refine ⟨fun n hb ↦ le_iInf_div_add_of_run g w₀ O A Y ω ℓ (hi n hb), fun hact ↦ ?_⟩
  -- (ii): the IMED phase ends at `s_ℓ < t_(ℓ+1)`
  have hσ : g.t ℓ ≤ g.imedEnd g.hyTheta ℓ := g.t_le_imedEnd (g.hyTheta_mem ℓ).1.le
  have hcast : (((min (g.imedEnd g.hyTheta ℓ) (g.t (ℓ + 1)) - g.t ℓ : ℕ) : ℝ) : ℝ) =
      (g.imedEnd g.hyTheta ℓ : ℝ) - g.t ℓ := by
    rw [min_eq_left hact.le, Nat.cast_sub hσ]
  rw [hcast] at hii
  refine ⟨le_iInf_div_add_of_run g w₀ O A Y ω ℓ hii, ?_⟩
  have htℓ : 2 ≤ g.t ℓ := g.two_le_t (Nat.one_le_iff_ne_zero.mpr hℓ)
  have hKr : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine Real.log_le_log (by exact_mod_cast (show 0 < g.t ℓ by omega)) ?_
  rw [le_div_iff₀ hKr]
  have : ((Fintype.card α * g.t ℓ : ℕ) : ℝ) ≤ ((g.imedEnd g.hyTheta ℓ - g.t ℓ : ℕ) : ℝ) := by
    exact_mod_cast hlong
  rw [Nat.cast_sub hσ] at this
  push_cast at this
  linarith [mul_comm (g.t ℓ : ℝ) (Fintype.card α : ℝ)]

/-- [INC-P000, Lemma `lem:lowmass`, for a real water level] Let `Λ_i ≥ 0` in `EReal` satisfy (W2)
in the batches `i ≥ ℓ_W` (`ℓ_W ≥ 1`): an arm pulled at a round `n` of batch `i` has
`log N_c(t_(i-1)) ≤ Λ_i`. The real water levels `Λ'_i = min(Λ_i, log t_(i-1))` (finite, and
`Λ'_i ≤ Λ_i`) satisfy (W2) too, so (`exists_card_le_sum_low_le`) for every `ℓ` and `v` some set
`E` of at most `K` batches has `∑_{i ∈ [ℓ_W, ℓ), Λ'_i < v, i ∉ E} B_i ≤ K e^v`. -/
lemma exists_card_le_sum_toReal_min_lt_le {β Ω : Type*} [DecidableEq β] [Fintype β]
    {A : ℕ → Ω → β} {ω : Ω} {K' : ℕ} (gr : Grid K') {Λ : ℕ → EReal} (h0 : ∀ i, 0 ≤ Λ i)
    {lW : ℕ} (hlW : 1 ≤ lW)
    (hW : ∀ i, lW ≤ i → ∀ n, gr.batchOf n = i →
      ((Real.log (pullCount A (A n ω) (gr.t (i - 1)) ω) : ℝ) : EReal) ≤ Λ i) (ℓ : ℕ) (v : ℝ) :
    ∃ E : Finset ℕ, E.card ≤ Fintype.card β ∧
      ∑ i ∈ (Finset.Ico lW ℓ).filter (fun i ↦
          (min (Λ i) ((Real.log (gr.t (i - 1)) : ℝ) : EReal)).toReal < v ∧ i ∉ E),
        ((gr.t i : ℝ) - gr.t (i - 1)) ≤ Fintype.card β * Real.exp v := by
  refine exists_card_le_sum_low_le (A := A) (ω := ω) gr hlW (fun i hi _ c hpull ↦ ?_)
  obtain ⟨n, hn1, hn2, hAn⟩ := exists_action_eq_of_pullCount_lt hpull
  have hb : gr.batchOf n = i := by
    have := gr.batchOf_eq_iff (n := n) (ℓ := i - 1)
    rw [show i - 1 + 1 = i by omega] at this
    exact this.mpr ⟨hn1, hn2⟩
  have h := hW i hi n hb
  rw [hAn] at h
  exact le_toReal_min (h0 i) (Real.log_natCast_nonneg _) h
    (Real.log_natCast_le_log_natCast (pullCount_le _ _ _))

/-- [INC-P000, Definition `def:water` and Lemma `lem:W`(i), along a run] In the setting of
`water_level_lift` with `γ = γ^dy`, from a rank `ℓ_W ≥ 2` from which the three conditions of
`def:water` hold: every water level `Λ_i` is nonnegative, and (W2) holds in every batch
`i ≥ ℓ_W`. -/
lemma waterLevel_nonneg_and_log_le_of_run {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs g.hyTheta g.hyGamma g n (history O A Y n ω))
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1) :
    (∀ i, 0 ≤ ⨅ c, ((((pullCount A c (g.t i) ω : ℝ≥0∞) *
        HY.imedKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c /
          ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ℝ≥0∞) : EReal) +
        ((Real.log (pullCount A c (g.t i) ω) : ℝ) : EReal))) ∧
    ∀ i, lW ≤ i → ∀ n, g.batchOf n = i →
      ((Real.log (pullCount A (A n ω) (g.t (i - 1)) ω) : ℝ) : EReal) ≤
        ⨅ c, ((((pullCount A c (g.t i) ω : ℝ≥0∞) *
          HY.imedKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c /
            ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ℝ≥0∞) : EReal) +
          ((Real.log (pullCount A c (g.t i) ω) : ℝ) : EReal)) :=
  ⟨fun _ ↦ le_iInf fun _ ↦ add_nonneg (EReal.coe_ennreal_nonneg _)
      (EReal.coe_nonneg.mpr (Real.log_natCast_nonneg _)),
    fun _ hi n hb ↦ (water_level_lift hK g hw₀ hβ hωs hωs_anti (fun ℓ _ ↦ g.hyGamma_mem ℓ) O A Y
      ω hY hrun (hlW.trans hi) fun j' hj' ↦ hW j' (hi.trans hj')).1 n hb⟩

/-- [INC-P000, Lemma `lem:lowmass`] In the setting of the appendix "Upper bound when `x = 1`", for
every run of HY, every `ℓ > ℓ_W` and every `v ≥ 0`, some set `E` of at most `K` batches has
`∑_{ℓ_W ≤ i < ℓ, Λ_i < v, i ∉ E} B_i ≤ K e^v`: Lemma `lem:W`(i) gives (W2)
(`waterLevel_nonneg_and_log_le_of_run`), and `exists_card_le_sum_toReal_min_lt_le` the bound for
the real water levels `min(Λ_i, log t_(i-1)) ≤ Λ_i`, whose low batches contain those of `Λ`. The
hypotheses `x_ℓ → 1`, `ω_ℓ → 0`, `ℓ > ℓ_W` and `v ≥ 0` are not used. -/
theorem low_batches_mass {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1) :
    ∀ ℓ : ℕ, lW < ℓ → ∀ v : ℝ, 0 ≤ v → ∃ E : Finset ℕ, E.card ≤ Fintype.card α ∧
      ∑ i ∈ (Finset.Ico lW ℓ).filter (fun i ↦
          (⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
              Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
                (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
            ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal))) < ((v : ℝ) : EReal) ∧
          i ∉ E),
        ((g.t i : ℝ) - g.t (i - 1)) ≤ Fintype.card α * Real.exp v := by
  intro ℓ _ v _
  obtain ⟨h0, hW2⟩ := waterLevel_nonneg_and_log_le_of_run hK g hw₀ hβ hωs hωs_anti O A Y ω hY
    hrun hlW hW
  obtain ⟨E, hE, hsum⟩ := exists_card_le_sum_toReal_min_lt_le g h0 (by omega) hW2 ℓ v
  refine ⟨E, hE, le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
    fun i _ _ ↦ ?_) hsum⟩
  · obtain ⟨hiI, hiv, hiE⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hiI, ?_, hiE⟩
    exact EReal.coe_lt_coe_iff.mp
      ((toReal_min_le (h0 i) (Real.log_natCast_nonneg _)).trans_lt hiv)
  · exact sub_nonneg.mpr (by exact_mod_cast g.strictMono.monotone (Nat.sub_le i 1))

/-- [INC-P000, Lemma `lem:levelC`] In the setting of the appendix "Upper bound when `x = 1`", for
every `g ∈ (0, 1)` and `m'` there is a rank `L₀`, depending only on `g`, `m'`, `K`, `β` and the
grid, such that for every run of HY and every `L ≥ L₀` at least `m'` batches of `[2, L)` are
`(g, L)`-high. The rank is the one of `exists_rank_le_card_filter_le` (the abstract form, for every
sequence of real water levels with the property of Lemma `lem:lowmass`), for the rank `ℓ_W` of
`exists_water_rank` (which depends only on the grid, `β` and `K`), applied to the real water
levels `min(Λ_j, log t_(j-1)) ≤ Λ_j` (`exists_card_le_sum_toReal_min_lt_le`). The hypothesis
`ω_ℓ → 0` is not used. -/
theorem many_high_batches {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1)) {β : ℝ} (hβ : 2 ≤ β) {Ω : Type*} :
    ∀ gg : ℝ, 0 < gg → gg < 1 → ∀ m' : ℕ, ∃ L₀ : ℕ,
      ∀ (w₀ : ℝ) (ωs : ℕ → ℝ), 0 ≤ w₀ → (∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ) → Filter.Tendsto ωs Filter.atTop (nhds 0) →
      ∀ (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω),
      (∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
        (Learning.history O A Y n ω)) →
      ∀ L : ℕ, L₀ ≤ L →
        m' ≤ ((Finset.Ico 2 L).filter fun j ↦
          (((1 - gg) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A c (g.t j) ω : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
                  (g.t (j - 1)) c / ENNReal.ofReal (g.ratio (j - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A c (g.t j) ω) : ℝ) : EReal))).card := by
  intro gg hgg0 hgg1 m'
  obtain ⟨lW, hlW, hWr⟩ := exists_water_rank g β
  obtain ⟨L₀, hL₀⟩ := exists_rank_le_card_filter_le g hg hgg0 hgg1 m' (Fintype.card α) lW
    (by omega)
  refine ⟨L₀, fun w₀ ωs hw₀ hωs hωs_anti _ O A Y ω hY hrun L hL ↦ ?_⟩
  obtain ⟨h0, hW2⟩ := waterLevel_nonneg_and_log_le_of_run hK g hw₀ hβ hωs hωs_anti O A Y ω hY
    hrun hlW hWr
  have hcard := hL₀ _ (fun L' _ v _ ↦ exists_card_le_sum_toReal_min_lt_le g h0 (by omega) hW2 L' v)
    L hL
  refine hcard.trans (Finset.card_le_card fun j hj ↦ ?_)
  obtain ⟨hjI, hjΛ⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hjI,
    (EReal.coe_le_coe_iff.mpr hjΛ).trans (toReal_min_le (h0 j) (Real.log_natCast_nonneg _))⟩

/-- [INC-P000, Lemma `lem:highC`] In the setting of the appendix "Upper bound when `x = 1`", for
every run of HY, every `i ≥ 2`, `v ≤ Λ_i`, `r' ∈ [m̃⋆_(i-1), 1)`, arm `c`, and `N̄ ≥ N_c(t_i)` with
`Y = v - log N̄ > 0`: `D = 𝒦_inf(ν̃_c(t_(i-1)), r')` satisfies `0 < D ≤ κ(r')` and `N_c(t_i) D ≥ Y`
(`HY.pseudoKinf_pos_and_le_mul_pseudoKinf`, with `N_c(t_(i-1)) ≥ 1` and `N_c(t_i) ≥ 1` from
`one_le_pullCount_of_run`). The hypotheses `K ≥ 2`, `x_ℓ → 1`, `β ≥ 2` and those on `ω` are not
used. -/
theorem high_batch_evidence {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (_hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (_hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω)) :
    ∀ i : ℕ, 2 ≤ i → ∀ v : ℝ,
      ((v : ℝ) : EReal) ≤ ⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
          Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
        ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal)) →
      ∀ r' : ℝ, 0 ≤ r' → r' < 1 →
      Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (i - 1)) ω)
          (g.t (i - 1)) (Incognita.BatchedBandits.HY.leader w₀
            (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ r' →
      ∀ (c : α) (Nb : ℝ), (Learning.pullCount A c (g.t i) ω : ℝ) ≤ Nb → 0 < v - Real.log Nb →
        0 < Incognita.BatchedBandits.HY.pseudoKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1)) c r' ∧
          Incognita.BatchedBandits.HY.pseudoKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1)) c r' ≤ ENNReal.ofReal (Real.log (1 / (1 - r'))) ∧
          ENNReal.ofReal (v - Real.log Nb) ≤ (Learning.pullCount A c (g.t i) ω : ENNReal) *
            Incognita.BatchedBandits.HY.pseudoKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
              (g.t (i - 1)) c r' := by
  intro i hi v hv r' _ hr'1 hlead c Nb hNb hYpos
  have hN1 : 1 ≤ pullCount A c (g.t i) ω :=
    one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun (by omega) c
  have hN1_prev : 1 ≤ pullCount A c (g.t (i - 1)) ω :=
    one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun (by omega) c
  have hpos : 0 < (HY.count (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c : ℝ) + w₀ := by
    rw [HY.count_history le_rfl]
    have : (1 : ℝ) ≤ pullCount A c (g.t (i - 1)) ω := by exact_mod_cast hN1_prev
    linarith
  have hW1 : ENNReal.ofReal (v - Real.log (pullCount A c (g.t i) ω)) ≤
      (pullCount A c (g.t i) ω : ℝ≥0∞) *
        HY.imedKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c /
          ENNReal.ofReal (g.ratio (i - 1) ^ 2) := by
    have hvc := hv.trans (iInf_le _ c)
    generalize ((pullCount A c (g.t i) ω : ℝ≥0∞) *
      HY.imedKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c /
        ENNReal.ofReal (g.ratio (i - 1) ^ 2)) = q at hvc ⊢
    rcases eq_or_ne q ⊤ with rfl | hq
    · exact le_top
    · lift q to NNReal using hq
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at hvc
      exact (ENNReal.ofReal_le_ofReal (show v - Real.log (pullCount A c (g.t i) ω) ≤ (q : ℝ) by
        linarith)).trans_eq ENNReal.ofReal_coe_nnreal
  exact HY.pseudoKinf_pos_and_le_mul_pseudoKinf (h := history O A Y (g.t (i - 1)) ω)
    hw₀ (fun j ↦ hY j) hpos hr'1 hlead hN1 (one_le_pow₀ (g.one_le_ratio _)) hNb hYpos hW1

end Incognita.P000
