/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.VirtualLaw

/-! # P011, `prop:postpone`: counts of the postponed learner

[INC-P011, Proposition `prop:postpone`]. Let `alg` be a deterministic learner batched on a grid `κ`,
and `T k` window ends with `κ.t k < T k ≤ κ.t (k + 1)`. Under the law of the postponed learner, the
count of an arm `c` in the first `t` rounds of the batch `k + 1` (`κ.t k ≤ t ≤ κ.t (k + 1)`) is
`N_c(V) + n'_c(t)(V)`, a function of the virtual history `V = Φ_k(H_(κ.t k))`, almost surely
(`ae_pullCount_postponedAlg`); `V` has the law of the history `H_(κ.t k)` of `alg`
(Lemma `lem:virtual`(ii)), so the expected count is the expectation of the same function of the
history of `alg` (`integral_pullCount_postponedAlg`), whose count is `N_c(H) + n_c(t)(H)`
(`ae_pullCount_batch`). The bounds of Lemma `lem:window` on `n'_c(t)`, which hold for every
history, then pass to expectations (`integral_pullCount_postponedAlg_le`).

## Main statements

* `Incognita.P011.pullCount_eq_pullCount'_add`: `N_c(t) = N_c(H_s) + n_c(t)` on every trajectory.
* `Incognita.P011.integral_comp_virtual`: `E'[f(Φ_k(H_(κ.t k)))] = E[f(H_(κ.t k))]` for every
  measurable real function `f` of the histories.
* `Incognita.P011.postpone_core`: items (a)–(c) for the postponed learner of any deterministic
  learner batched on `κ`, for any window ends `κ.t k < T k ≤ κ.t (k + 1)`.
* `Incognita.P011.postpone`, `Incognita.P011.postpone_full`: the frozen statements
  `Incognita.Statements.P011.postpone` and `Incognita.Statements.P011.postpone_full`.

## Implementation notes

The paper bounds `E'[m_c(V)] = e_c(T_k) - e_c(t̃_k)` by `e_c(t̃_(k+1))`; here the bound is
pointwise, `m_c(v) ≤ N_c(v) + n_c(t̃_(k+1))(v)`, whose expectation under `alg` is
`e_c(t̃_(k+1))`.
-/

@[expose] public section

open MeasureTheory Learning

namespace Incognita.P011

open Incognita.BatchedBandits Incognita.BatchedBandits.Postponed

section Postpone

variable {α : Type*} [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {K : ℕ}

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The count of `c` in the first `t` rounds is its count in the first `s` rounds plus its count
`n_c(t)` in the rounds `s ≤ n < t`. -/
lemma pullCount_eq_pullCount'_add (ω : ℕ → Round Unit α ℝ) {s t : ℕ} (hst : s ≤ t) (c : α) :
    pullCount IT.action c t ω =
      pullCount' _ (IT.hist s ω) c + windowCount (fun n ↦ IT.action n ω) s t c := by
  rw [pullCount'_eq_windowCount (IT.hist s ω) (fun n ↦ IT.action n ω) (fun _ _ ↦ rfl),
    ← windowCount_add _ (Nat.zero_le s) hst]
  simp only [pullCount, windowCount, Finset.range_eq_Ico]

omit [DecidableEq α] [Fintype α] in
/-- A function of the actions `σ_n(v)` that reads finitely many of them is a measurable function of
the history `v`. -/
lemma measurable_comp_batchActions {γ : Type*} [MeasurableSpace γ] [Countable α]
    (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (m : ℕ) {G : (ℕ → α) → γ}
    {S : Set ℕ} (hS : S.Finite) (hG : DependsOn G S) :
    Measurable fun v : Hist Unit α ℝ m ↦ G (batchActions alg hdet v) :=
  (hG.measurable_of_countable hS).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_batchActions alg hdet m i)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The count `n'_c(t)` of the reordered actions reads the actions `σ` only before `max T t`. -/
lemma windowCount_arm_dependsOn (s T t : ℕ) (L : ℝ) (c : α) :
    DependsOn (fun σ : ℕ → α ↦ windowCount (arm σ s T L) s t c) (Set.Iio (max T t)) := by
  intro σ σ' h
  refine windowCount_congr (fun n _ hn ↦ arm_dependsOn L n fun i hi ↦ h i ?_) c
  simp only [Set.mem_Iio] at hi ⊢
  omega

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- [INC-P011, proof of Proposition `prop:postpone`, Step 3] For `s < t ≤ e` and a window
`s < T ≤ e`: `n'_c(t) ≤ n_c(t) + K m_c / L²`, and `m_c ≤ N + n_c(e)` for any `N ≥ 0`
(Lemma `lem:window`(i), (ii), (iv)). -/
lemma windowCount_arm_le_add (σ : ℕ → α) {s T e t : ℕ} {L : ℝ} (hL : 1 ≤ L) (hsT : s < T)
    (hTe : T ≤ e) (hst : s < t) (c : α) (N : ℕ) :
    (windowCount (arm σ s T L) s t c : ℝ) ≤ windowCount σ s t c +
      Fintype.card α / L ^ 2 * ((N : ℝ) + windowCount σ s e c) := by
  obtain ⟨h1, h2, -, h4, -⟩ := window_core (σ := σ) hL hsT (Fintype.card_pos_iff.mpr ⟨c⟩) c
  have hm : (windowCount σ s T c : ℝ) ≤ N + windowCount σ s e c := by
    rw [windowCount_add σ hsT.le hTe c]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (windowCount σ T e c)]
  have hfac : 0 ≤ (Fintype.card α : ℝ) / L ^ 2 := by positivity
  have hrest : 0 ≤ (Fintype.card α : ℝ) / L ^ 2 * ((N : ℝ) + windowCount σ s e c) := by positivity
  rcases le_or_gt t T with htT | htT
  · have h := h2 t hst htT
    have h' : (windowCount (arm σ s T L) s t c : ℝ) ≤ windowCount σ s t c +
        ((if c ∈ frequent σ s T L then rareCount σ s T L else 0 : ℕ) : ℝ) := by exact_mod_cast h
    calc (windowCount (arm σ s T L) s t c : ℝ)
        ≤ windowCount σ s t c + Fintype.card α * (windowCount σ s T c : ℝ) / L ^ 2 := by
          linarith
      _ = windowCount σ s t c + Fintype.card α / L ^ 2 * (windowCount σ s T c : ℝ) := by ring
      _ ≤ _ := by gcongr
  · rw [h1 t htT.le]
    linarith

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- [INC-P011, proof of Proposition `prop:postpone`, Step 4] If `L ≥ 1`, `L⁴ ≥ K + 1` and
`Δ = T - s ≥ L^(2K+4)`, the round `t* = s + ⌊Δ / L^(2K+4)⌋` has `s < t* ≤ T` and
`n'_c(t*) ≤ m_c / L²`: a rare arm is not played before `t*`, and a frequent arm has
`m_c ≥ Δ / L^(2K+2)`. -/
lemma windowCount_arm_floor_le (σ : ℕ → α) {s T : ℕ} {L : ℝ} (hL : 1 ≤ L) (hsT : s < T)
    (hL4 : (Fintype.card α : ℝ) + 1 ≤ L ^ 4)
    (hΔ : L ^ (2 * Fintype.card α + 4) ≤ ((T - s : ℕ) : ℝ)) (c : α) :
    s < s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊ ∧
      s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊ ≤ T ∧
      (windowCount (arm σ s T L) s (s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊) c
        : ℝ) ≤ windowCount σ s T c / L ^ 2 := by
  set K := Fintype.card α
  set Δ : ℝ := ((T - s : ℕ) : ℝ)
  set j := ⌊Δ / L ^ (2 * K + 4)⌋₊
  obtain ⟨-, -, h3, -, h5⟩ := window_core (σ := σ) hL hsT (Fintype.card_pos_iff.mpr ⟨c⟩) c
  have hL0 : 0 < L := by linarith
  have hP : 0 < L ^ (2 * K + 4) := by positivity
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  have hj1 : 1 ≤ j := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hP, one_mul]; exact hΔ)
  have hj2 : (j : ℝ) ≤ Δ / L ^ (2 * K + 4) := Nat.floor_le (by positivity)
  have hP4 : Δ / L ^ (2 * K + 4) ≤ Δ / L ^ 4 :=
    div_le_div_of_nonneg_left hΔ0 (by positivity) (pow_le_pow_right₀ hL (by omega))
  have hsum : ((j + rareCount σ s T L : ℕ) : ℝ) < Δ := by
    push_cast
    have : (K : ℝ) * Δ / L ^ 4 + Δ / L ^ 4 ≤ Δ := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsum' : j + rareCount σ s T L < T - s := Nat.cast_lt.mp hsum
  refine ⟨by omega, by omega, ?_⟩
  by_cases hc : c ∈ frequent σ s T L
  · have hm : Δ / L ^ (2 * scale σ s T L) ≤ windowCount σ s T c := by
      simpa [frequent] using hc
    have hr := (scale_mem σ s T L hL).2.1
    have hle : (windowCount (arm σ s T L) s (s + j) c : ℝ) ≤ j := by
      have : windowCount (arm σ s T L) s (s + j) c ≤ j := by
        unfold windowCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    calc (windowCount (arm σ s T L) s (s + j) c : ℝ) ≤ Δ / L ^ (2 * K + 4) := hle.trans hj2
      _ ≤ Δ / L ^ (2 * scale σ s T L + 2) :=
          div_le_div_of_nonneg_left hΔ0 (by positivity) (pow_le_pow_right₀ hL (by omega))
      _ = Δ / L ^ (2 * scale σ s T L) / L ^ 2 := by rw [div_div, ← pow_add]
      _ ≤ windowCount σ s T c / L ^ 2 := by gcongr
  · rw [h3 hc (s + j) (by omega) (by omega), Nat.cast_zero]
    positivity

variable (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K) {T : ℕ → ℕ}
  (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]

/-- [INC-P011, proof of Proposition `prop:postpone`, Step 1] The virtual history
`V = Φ_k(H_(κ.t k))` has under the postponed learner the law of `H_(κ.t k)` under `alg`
(Lemma `lem:virtual`(ii)), so `E'[f(V)] = E[f(H_(κ.t k))]` for every measurable `f`. -/
lemma integral_comp_virtual (halg : IsBatched alg κ)
    (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1)) {k : ℕ} (hk : 1 ≤ k)
    {f : Hist Unit α ℝ (κ.t k) → ℝ} (hf : Measurable f) :
    ∫ ω, f (Postponed.virtual alg hdet κ T k (IT.hist (κ.t k) ω))
        ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)) =
      ∫ ω, f (IT.hist (κ.t k) ω) ∂(trajMeasure alg (Environment.bandit ν)) := by
  have hV : Measurable fun ω : ℕ → Round Unit α ℝ ↦
      Postponed.virtual alg hdet κ T k (IT.hist (κ.t k) ω) :=
    (measurable_virtual alg hdet κ T k).comp (IT.measurable_hist _)
  calc _ = ∫ v, f v ∂((trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map
          fun ω ↦ Postponed.virtual alg hdet κ T k (IT.hist (κ.t k) ω)) :=
        (integral_map hV.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ v, f v ∂((trajMeasure alg (Environment.bandit ν)).map (IT.hist (κ.t k))) := by
        rw [map_virtual_eq alg hdet κ halg hT ν k hk]
    _ = _ := integral_map (IT.measurable_hist _).aemeasurable hf.aestronglyMeasurable

/-- [INC-P011, proof of Proposition `prop:postpone`, Step 1] Under the postponed learner, almost
surely, the count of `c` in the first `t` rounds, `κ.t k ≤ t ≤ κ.t (k + 1)`, is
`N_c(V) + n'_c(t)(V)` for the virtual history `V = Φ_k(H_(κ.t k))`. -/
lemma ae_pullCount_postponedAlg (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1)) {k : ℕ}
    (hk : 1 ≤ k) (c : α) :
    ∀ᵐ ω ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)), ∀ t, κ.t k ≤ t →
      t ≤ κ.t (k + 1) → pullCount IT.action c t ω =
        pullCount' _ (Postponed.virtual alg hdet κ T k (IT.hist (κ.t k) ω)) c +
          windowCount (arm (batchActions alg hdet
            (Postponed.virtual alg hdet κ T k (IT.hist (κ.t k) ω)))
            (κ.t k) (T k) (1 + Real.log (κ.t k))) (κ.t k) t c := by
  filter_upwards [ae_pullCount'_virtual alg hdet κ hT ν, action_ae_eq_arm alg hdet κ T ν hk]
    with ω h1 h2 t ht1 ht2
  rw [pullCount_eq_pullCount'_add ω ht1, h1 k c]
  congr 1
  exact windowCount_congr (fun n hn1 hn2 ↦ h2 n hn1 (by omega)) c

omit [Fintype α] in
/-- [INC-P011, proof of Proposition `prop:postpone`, Step 1] Under a deterministic learner batched
on `κ`, almost surely, the count of `c` in the first `t` rounds, `κ.t k ≤ t ≤ κ.t (k + 1)`, is
`N_c(H) + n_c(t)(H)` for the history `H = H_(κ.t k)` (Lemma `lem:batchfn`(i)). -/
lemma ae_pullCount_batch [Countable α] {κ : Grid K} (halg : IsBatched alg κ) (k : ℕ) (c : α) :
    ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ t, κ.t k ≤ t → t ≤ κ.t (k + 1) →
      pullCount IT.action c t ω = pullCount' _ (IT.hist (κ.t k) ω) c +
        windowCount (batchActions alg hdet (IT.hist (κ.t k) ω)) (κ.t k) t c := by
  filter_upwards [action_ae_eq_batchActions hdet halg k ν] with ω h t ht1 ht2
  rw [pullCount_eq_pullCount'_add ω ht1]
  congr 1
  exact windowCount_congr (fun n hn1 hn2 ↦ h n hn1 (by omega)) c

/-- [INC-P011, proof of Proposition `prop:postpone`, Step 1] The expected count of the postponed
learner in the first `t` rounds, `κ.t k ≤ t ≤ κ.t (k + 1)`, is the expectation under `alg` of
`N_c(H) + n'_c(t)(H)`, `H = H_(κ.t k)`. -/
lemma integral_pullCount_postponedAlg (halg : IsBatched alg κ)
    (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1)) {k : ℕ} (hk : 1 ≤ k) (c : α) {t : ℕ}
    (ht1 : κ.t k ≤ t) (ht2 : t ≤ κ.t (k + 1)) :
    ∫ ω, (pullCount IT.action c t ω : ℝ)
        ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)) =
      ∫ ω, ((pullCount' _ (IT.hist (κ.t k) ω) c : ℝ) +
        windowCount (arm (batchActions alg hdet (IT.hist (κ.t k) ω)) (κ.t k) (T k)
          (1 + Real.log (κ.t k))) (κ.t k) t c) ∂(trajMeasure alg (Environment.bandit ν)) := by
  have hf : Measurable fun v : Hist Unit α ℝ (κ.t k) ↦ ((pullCount' _ v c : ℝ) +
      windowCount (arm (batchActions alg hdet v) (κ.t k) (T k) (1 + Real.log (κ.t k)))
        (κ.t k) t c) :=
    (measurable_from_nat.comp (measurable_pullCount' _ c)).add
      (measurable_from_nat.comp (measurable_comp_batchActions alg hdet _ (Set.finite_Iio _)
        (windowCount_arm_dependsOn (κ.t k) (T k) t (1 + Real.log (κ.t k)) c)))
  rw [← integral_comp_virtual alg hdet κ ν halg hT hk hf]
  refine integral_congr_ae ?_
  filter_upwards [ae_pullCount_postponedAlg alg hdet κ ν hT hk c] with ω h
  rw [h t ht1 ht2]
  push_cast
  rfl

/-- [INC-P011, proof of Proposition `prop:postpone`, Steps 3–4] A bound on `n'_c(t)` that holds for
every history `v` of `κ.t k` rounds, by `n_c(u)(v)` plus `β` times the count
`N_c(v) + n_c(κ.t (k + 1))(v)` at the end of the batch, passes to expectations:
`E'[N_c(t)] ≤ e_c(u) + β e_c(κ.t (k + 1))`. -/
lemma integral_pullCount_postponedAlg_le (halg : IsBatched alg κ)
    (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1)) {k : ℕ} (hk : 1 ≤ k) (c : α) {t u : ℕ}
    (ht1 : κ.t k ≤ t) (ht2 : t ≤ κ.t (k + 1)) (hu1 : κ.t k ≤ u) (hu2 : u ≤ κ.t (k + 1)) {β : ℝ}
    (hb : ∀ v : Hist Unit α ℝ (κ.t k),
      (windowCount (arm (batchActions alg hdet v) (κ.t k) (T k) (1 + Real.log (κ.t k)))
        (κ.t k) t c : ℝ) ≤ windowCount (batchActions alg hdet v) (κ.t k) u c +
          β * ((pullCount' _ v c : ℝ) +
            windowCount (batchActions alg hdet v) (κ.t k) (κ.t (k + 1)) c)) :
    ∫ ω, (pullCount IT.action c t ω : ℝ)
        ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)) ≤
      ∫ ω, (pullCount IT.action c u ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) +
        β * ∫ ω, (pullCount IT.action c (κ.t (k + 1)) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) := by
  rw [integral_pullCount_postponedAlg alg hdet κ ν halg hT hk c ht1 ht2,
    ← integral_const_mul, ← integral_add (integrable_pullCount IT.measurable_action c u)
      ((integrable_pullCount IT.measurable_action c _).const_mul β)]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
    ((integrable_pullCount IT.measurable_action c u).add
      ((integrable_pullCount IT.measurable_action c _).const_mul β)) ?_
  filter_upwards [ae_pullCount_batch alg hdet ν halg k c] with ω h
  rw [h u hu1 hu2, h _ (κ.strictMono.monotone (Nat.le_succ k)) le_rfl]
  push_cast
  linarith [hb (IT.hist (κ.t k) ω)]

/-- [INC-P011, Proposition `prop:postpone`(a)–(c)] For the postponed learner of a deterministic
learner `alg` batched on `κ`, with window ends `κ.t j < T j ≤ κ.t (j + 1)`, and `k ≥ 1`:
(a) `E'[N_c(s)] = e_c(s)`; (b) `E'[N_c(t)] ≤ e_c(t) + K e_c(κ.t (k + 1)) / L²` for
`s < t ≤ κ.t (k + 1)`; (c) if `L⁴ ≥ K + 1` and `Δ ≥ L^(2K+4)`, then `t* = s + ⌊Δ / L^(2K+4)⌋`
has `s < t* ≤ T k` and `E'[N_c(t*)] ≤ e_c(s) + e_c(κ.t (k + 1)) / L²`; here `s = κ.t k`,
`L = 1 + log s`, `Δ = T k - s`. -/
lemma postpone_core (halg : IsBatched alg κ)
    (hT : ∀ j, 1 ≤ j → κ.t j < T j ∧ T j ≤ κ.t (j + 1)) (c : α) {k : ℕ} (hk : 1 ≤ k) :
    let e : ℕ → ℝ := fun t ↦ ∫ ω, (pullCount IT.action c t ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))
    let e' : ℕ → ℝ := fun t ↦ ∫ ω, (pullCount IT.action c t ω : ℝ)
      ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν))
    let s := κ.t k
    let L := 1 + Real.log (κ.t k)
    e' s = e s ∧
      (∀ t : ℕ, s < t → t ≤ κ.t (k + 1) →
        e' t ≤ e t + Fintype.card α * e (κ.t (k + 1)) / L ^ 2) ∧
      ((Fintype.card α : ℝ) + 1 ≤ L ^ 4 → L ^ (2 * Fintype.card α + 4) ≤ ((T k - s : ℕ) : ℝ) →
        let tstar := s + ⌊((T k - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊
        s < tstar ∧ tstar ≤ T k ∧ e' tstar ≤ e s + e (κ.t (k + 1)) / L ^ 2) := by
  intro e e' s L
  have hT' : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1) :=
    fun j hj ↦ ⟨(hT j hj).1.le, (hT j hj).2⟩
  obtain ⟨hsT, hTe⟩ := hT k hk
  have hse : s ≤ κ.t (k + 1) := hsT.le.trans hTe
  have hL : 1 ≤ L := by
    have h2 := κ.two_le_t_one
    have h1 := κ.strictMono.monotone hk
    have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    simp only [L]
    linarith [Real.log_nonneg this]
  have h0 : ∀ f : ℕ → α, windowCount f s s c = 0 := fun f ↦ by simp [windowCount]
  refine ⟨?_, fun t hst hte ↦ ?_, fun hL4 hΔ ↦ ?_⟩
  · simp only [e', e]
    rw [integral_pullCount_postponedAlg alg hdet κ ν halg hT' hk c le_rfl hse]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [pullCount_eq_pullCount'_add ω (le_refl s) c, h0, h0]
    simp [s]
  · have h := integral_pullCount_postponedAlg_le alg hdet κ ν halg hT' hk c hst.le hte hst.le hte
      (β := Fintype.card α / L ^ 2)
      (fun v ↦ windowCount_arm_le_add _ hL hsT hTe hst c (pullCount' _ v c))
    calc e' t ≤ e t + Fintype.card α / L ^ 2 * e (κ.t (k + 1)) := h
      _ = _ := by ring
  · obtain ⟨h1, h2, -⟩ := windowCount_arm_floor_le (fun _ ↦ c) hL hsT hL4 hΔ c
    refine ⟨h1, h2, ?_⟩
    have h := integral_pullCount_postponedAlg_le alg hdet κ ν halg hT' hk c h1.le (h2.trans hTe)
      le_rfl hse (β := 1 / L ^ 2) (fun v ↦ ?_)
    · calc e' _ ≤ e s + 1 / L ^ 2 * e (κ.t (k + 1)) := h
        _ = _ := by ring
    · obtain ⟨-, -, h3⟩ := windowCount_arm_floor_le (batchActions alg hdet v) hL hsT hL4 hΔ c
      rw [h0, Nat.cast_zero, zero_add]
      refine h3.trans ?_
      rw [div_eq_mul_inv, mul_comm, one_div]
      gcongr
      rw [windowCount_add _ hsT.le hTe c]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (pullCount' _ v c),
        Nat.cast_nonneg (α := ℝ) (windowCount (batchActions alg hdet v) (T k) (κ.t (k + 1)) c)]

end Postpone

/-- [INC-P011, Proposition `prop:postpone`(a)–(c), the postponement `Π^y`] Counts of the
postponement: the frozen statement `Incognita.Statements.P011.postpone`. The postponed learner of
`π g̃` on the thinned grid, whose windows `t̃_k < ⌈t̃_k ^ y⌉₊ ≤ t̃_(k+1)` lie in their batches
(Lemma `lem:thinned`(i)); `postpone_core`. The hypothesis `K ≥ 2` is not used. -/
theorem postpone {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α) :
    let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (π (g.thin hy)) (Learning.Environment.bandit ν))
    let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
        (Learning.Environment.bandit ν))
    ∀ k : ℕ, 1 ≤ k →
      let s := (g.thin hy).t k
      let T := ⌈((g.thin hy).t k : ℝ) ^ y⌉₊
      let L := 1 + Real.log ((g.thin hy).t k)
      e' s = e s ∧
      (∀ t : ℕ, s < t → t ≤ (g.thin hy).t (k + 1) →
        e' t ≤ e t + Fintype.card α * e ((g.thin hy).t (k + 1)) / L ^ 2) ∧
      ((Fintype.card α : ℝ) + 1 ≤ L ^ 4 → L ^ (2 * Fintype.card α + 4) ≤ ((T - s : ℕ) : ℝ) →
        let tstar := s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊
        s < tstar ∧ tstar ≤ T ∧ e' tstar ≤ e s + e ((g.thin hy).t (k + 1)) / L ^ 2) := by
  intro e e' k hk
  exact postpone_core (π (g.thin hy)) (hdet _) (g.thin hy) ν (hπ.isBatched _)
    (fun j hj ↦ (thinned_grid hy g).2 j hj) c hk

/-- [INC-P011, Proposition `prop:postpone`(a)–(c), the full postponement `Π^(∞)`] Counts of the
full postponement: the frozen statement `Incognita.Statements.P011.postpone_full`. The postponed
learner of `π g` on `g`, whose window is the whole batch (`T_k = t_(k+1)`); `postpone_core`. The
hypothesis `K ≥ 2` is not used. -/
theorem postpone_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (c : α) :
    let e : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))
    let e' : ℕ → ℝ := fun t ↦ ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
      ∂(Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
        (Learning.Environment.bandit ν))
    ∀ k : ℕ, 1 ≤ k →
      let s := g.t k
      let T := g.t (k + 1)
      let L := 1 + Real.log (g.t k)
      e' s = e s ∧
      (∀ t : ℕ, s < t → t ≤ g.t (k + 1) →
        e' t ≤ e t + Fintype.card α * e (g.t (k + 1)) / L ^ 2) ∧
      ((Fintype.card α : ℝ) + 1 ≤ L ^ 4 → L ^ (2 * Fintype.card α + 4) ≤ ((T - s : ℕ) : ℝ) →
        let tstar := s + ⌊((T - s : ℕ) : ℝ) / L ^ (2 * Fintype.card α + 4)⌋₊
        s < tstar ∧ tstar ≤ T ∧ e' tstar ≤ e s + e (g.t (k + 1)) / L ^ 2) := by
  intro e e' k hk
  exact postpone_core (T := fun j ↦ g.t (j + 1)) (π g) (hdet g) g ν (hπ.isBatched g)
    (fun j _ ↦ ⟨g.strictMono (Nat.lt_succ_self j), le_rfl⟩) c hk

end Incognita.P011
