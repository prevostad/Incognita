/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.GoodBatch

/-! # P000: the decomposition of the counts when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.decomposition_xsup`
([INC-P000, Lemma `lem:decompA`]), with exactly the frozen type, for every outcome `X` of the
reward stacks and every run of HY on it.

* `pullCount_le_max_two_mul_netSize_of_run`: Case 2 of (a) along every run (the every-run form of
  `hyAlg_ae_net_le`): an arm other than the leader `ĉ_ℓ` with `K̃_ℓ(a) ≥ ε'² / 8` receives at most
  a net `2 U_(ℓ+1)` in batch `ℓ + 1`, from `imed_round` and `paced_service`.
* `decomposition_xsup`: (a) by the three cases of the paper's proof (Case 1 is `good_batch_xsup`,
  Case 2 uses `leader_xsup` at the accuracy `ε'` on `ℱ_ℓ(ε')ᶜ`, Case 3 is
  `pullCount_le_add_sub`); (b) by `le_max_add_sum_of_step`, then (a) in the last batch.
-/

@[expose] public section

open Learning
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, proof of Lemma `lem:decompA`(a), Case 2] Along every run of HY on rewards in
`[0, 1]`, for a batch `ℓ + 1` (`ℓ ≥ 1`) whose IMED phase ends before `t_(ℓ+1)`, an arm `a` other
than the leader `ĉ_ℓ` with `K̃_ℓ(a) ≥ ε'² / 8` receives at most a net: if `x_ℓ ≤ x₊` and (T4)
`K + 1 + 8 x₊² L_(ℓ+1) / ε'² ≤ U_(ℓ+1)` hold, then `N_a(t) ≤ max(N_a(t_ℓ), 2 U_(ℓ+1))` for every
round `t ∈ [t_ℓ, t_(ℓ+1)]`. In the IMED rounds, `imed_round` gives
`N_a(t) ≤ max(N_a(t_ℓ), 1 + 8 x_ℓ² log t / ε'²) ≤ max(N_a(t_ℓ), U_(ℓ+1))`; in the paced rounds,
(S1) of `paced_service` and the target `≤ K - 1 + U_(ℓ+1)` (`HY.target_le`). This is the
every-run form of `hyAlg_ae_net_le`. -/
lemma pullCount_le_max_two_mul_netSize_of_run {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hact : g.imedEnd θ ℓ < g.t (ℓ + 1)) {ε' xp : ℝ} {a : α}
    (hε' : 0 < ε') (haL : a ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ))
    (hKt : ENNReal.ofReal (ε' ^ 2 / 8) ≤ HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) a)
    (hx : g.ratio ℓ ≤ xp)
    (hT4 : Fintype.card α + 1 + 8 * xp ^ 2 * g.logEnd (ℓ + 1) / ε' ^ 2 ≤ g.netSize β (ℓ + 1)) :
    ∀ t, g.t ℓ ≤ t → t ≤ g.t (ℓ + 1) →
      pullCount A a t ω ≤ max (pullCount A a (g.t ℓ) ω) (2 * g.netSize β (ℓ + 1)) := by
  intro t ht1 ht2
  set U := g.netSize β (ℓ + 1) with hU
  have hD : 0 < ε' ^ 2 / 8 := by positivity
  have hσ : g.t ℓ ≤ g.imedEnd θ ℓ := g.t_le_imedEnd (hθ ℓ hℓ).1.le
  have htℓ : 2 ≤ g.t ℓ := g.two_le_t hℓ
  have hratio : 1 ≤ g.ratio ℓ := g.one_le_ratio ℓ
  have hImed := (imed_round hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun hℓ).2 a _ hD hKt
  -- the IMED rounds: `N_a(u) ≤ max(N_a(t_ℓ), U)` for `u ≤ s_ℓ`
  have himed : ∀ u, g.t ℓ ≤ u → u ≤ g.imedEnd θ ℓ → u ≤ g.t (ℓ + 1) →
      pullCount A a u ω ≤ max (pullCount A a (g.t ℓ) ω) U := by
    intro u hu1 hu2 hu3
    rcases hu1.lt_or_eq with hu1 | rfl
    swap
    · exact le_max_left _ _
    have h := hImed u hu1 hu3 hu2
    have hlog : Real.log u ≤ g.logEnd (ℓ + 1) :=
      Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast hu3)
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast (show 1 ≤ u by omega))
    have hb : 1 + g.ratio ℓ ^ 2 * Real.log u / (ε' ^ 2 / 8) ≤ U := by
      have h1 : g.ratio ℓ ^ 2 * Real.log u ≤ xp ^ 2 * g.logEnd (ℓ + 1) := by
        have : g.ratio ℓ ^ 2 ≤ xp ^ 2 := pow_le_pow_left₀ (by linarith) hx 2
        exact mul_le_mul this hlog hlog0 (by nlinarith)
      have h2 : g.ratio ℓ ^ 2 * Real.log u / (ε' ^ 2 / 8) =
          8 * (g.ratio ℓ ^ 2 * Real.log u) / ε' ^ 2 := by field_simp
      rw [h2]
      have h3 : 8 * (g.ratio ℓ ^ 2 * Real.log u) / ε' ^ 2 ≤
          8 * xp ^ 2 * g.logEnd (ℓ + 1) / ε' ^ 2 := by
        rw [mul_assoc]
        gcongr
      have hK0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
      linarith
    have h' := h.trans (max_le_max le_rfl hb)
    exact_mod_cast h'
  by_cases htσ : t ≤ g.imedEnd θ ℓ
  · exact (himed t ht1 htσ ht2).trans (max_le_max le_rfl (by omega))
  -- the paced rounds: `N_a(t) ≤ max(N_a(s_ℓ), K - 1 + U)`
  obtain ⟨hS1, -, -⟩ := paced_service hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun hℓ hact _ rfl
    _ rfl _ (fun _ _ ↦ rfl)
  have h1 := (hS1 a haL).1 t (by omega) ht2
  have h2 := himed (g.imedEnd θ ℓ) hσ le_rfl hact.le
  have h3 := HY.target_le (w₀ := w₀) (thr := (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
    (if ℓ = 1 then g.logEnd 1 else HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
      (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
      (g.netSize β (ℓ - 1)))) (ω' := ωs ℓ) (y := g.ratio ℓ ^ 2) (logt := Real.log t)
    (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) U a
  have hKU : Fintype.card α - 1 ≤ U := by
    have : (Fintype.card α : ℝ) ≤ U := by
      have : 0 ≤ 8 * xp ^ 2 * g.logEnd (ℓ + 1) / ε' ^ 2 := by
        have := (g.logEnd_pos (show 1 ≤ ℓ + 1 by omega)).le
        positivity
      linarith
    have : Fintype.card α ≤ U := by exact_mod_cast this
    omega
  rcases le_max_iff.mp h1 with h | h
  · exact h.trans (h2.trans (max_le_max le_rfl (by omega)))
  · exact h.trans (h3.trans (le_max_of_le_right (by omega)))

/-- [INC-P000, Lemma `lem:decompA`] In the setting of the appendix "Upper bound when `x > 1`", for
every outcome `X` of the reward stacks, every run of HY on it and `ε' ∈ (0, ε̄]`:
(a) for `(ε, ℓ)` with the assumptions of `good_batch_xsup` and every `t ∈ (t_ℓ, t_(ℓ+1)]`,
`N_a(t) ≤ max(N_a(t_ℓ), m_ℓ(ε, t), 2 U_(ℓ+1) 1(𝒢_ℓ(ε)ᶜ)) + (t - t_ℓ) 1(ℱ_ℓ(ε'))`;
(b) for `i₀ ≤ j`, accuracies `ε_i` with the assumptions of (a), `M̄` above the plans and `Y_j`
above the nets, `N_a(t) ≤ t_(i₀) + max(M̄, m_j(ε_j, t)) + Y_j + ∑_(i₀ ≤ i ≤ j) B_(i+1) 1(ℱ_i(ε'))`
for `t ∈ (t_j, t_(j+1)]`.

Proof. (a) Case 3, `X ∈ ℱ_ℓ(ε')`: `a` is pulled at most once per round
(`pullCount_le_add_sub`). Case 1, `X ∈ 𝒢_ℓ(ε)`: `good_batch_xsup`. Case 2, otherwise: on
`ℱ_ℓ(ε')ᶜ = 𝒜_(ℓ-1) ∩ 𝒜_ℓ ∩ 𝒱_ℓᶜ ∩ Π_ℓᶜ` at the accuracy `ε'`, `leader_xsup` gives
`K̃_ℓ(a) ≥ K̂_ℓ(a) ≥ ε'² / 8` and an optimal leader, so `a` receives at most a net `2 U_(ℓ+1)`
(`pullCount_le_max_two_mul_netSize_of_run`, with (T4)). (b) (a) at `t = t_(i+1)` gives
`N_a(t_(i+1)) ≤ max(N_a(t_i), M̄, Y_j) + B_(i+1) 1(ℱ_i(ε'))` for `i₀ ≤ i < j`;
`le_max_add_sum_of_step` iterates it, and (a) in the batch `j + 1`, with `N_a(t_(i₀)) ≤ t_(i₀)`
and the signs `M̄ ≤ max(M̄, m_j)`, `m_j ≥ 0`, `Y_j ≥ 0`, ends the proof. -/
@[nolint unusedArguments]
theorem decomposition_xsup {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    (Dε : ℝ → ℝ) (hDε : ∀ e, Dε e = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
      (ν a) (ms - 2 * e)).toReal - e)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε' : ℝ} (hε' : 0 < ε') (hε'b_le : ε' ≤ εb) :
    -- (a) one batch
    (∀ ε ∈ Set.Ioc (0 : ℝ) εb, 0 < Dε ε → ∀ ℓ : ℕ,
      (∃ l1 : ℕ, lA + 3 ≤ l1 ∧ l1 ≤ ℓ ∧ ∀ ℓ' : ℕ, l1 ≤ ℓ' →
        -- (T1)
        1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
        -- (T2)
        2 * (2 * x) ^ 3 ≤ Dε ε * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
        -- (T3)
        2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
        w₀ * Real.log (1 / (1 - (ms + εb))) ≤
          ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
        -- (T4)
        (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
          g.netSize β (ℓ' + 1)) →
      (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε)).toReal +
          2 * ε ≤ (1 + ωs (ℓ - 1)) * Dε ε →
      ∀ t : ℕ, g.t ℓ < t → t ≤ g.t (ℓ + 1) →
        (Learning.pullCount A a t ω : ℝ) ≤
          max (max (Learning.pullCount A a (g.t ℓ) ω : ℝ)
              (Fintype.card α + (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log t / Dε ε))
            ((Incognita.BatchedBandits.EvA.good ν as a ms (ms - Δ) ε (Dε ε)
              (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))
              (fun k ↦ (g.netSize β k : ℝ)) z ℓ)ᶜ.indicator
                (fun _ ↦ (2 * g.netSize β (ℓ + 1) : ℝ)) X) +
          (Incognita.BatchedBandits.EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ))
            z ℓ).indicator (fun _ ↦ (t : ℝ) - g.t ℓ) X) ∧
    -- (b) iteration
    (∀ (i₀ j : ℕ) (εs : ℕ → ℝ), i₀ ≤ j →
      (∀ i ∈ Finset.Icc i₀ j, εs i ∈ Set.Ioc (0 : ℝ) εb ∧ 0 < Dε (εs i) ∧
        (∃ l1 : ℕ, lA + 3 ≤ l1 ∧ l1 ≤ i ∧ ∀ ℓ' : ℕ, l1 ≤ ℓ' →
          -- (T1)
          1 ≤ Real.log (1 / (1 - (ms + εs i))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
          -- (T2)
          2 * (2 * x) ^ 3 ≤ Dε (εs i) * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
          -- (T3)
          2 * w₀ ≤ min (εs i) ε' * g.netSize β (ℓ' - 2) ∧
          w₀ * Real.log (1 / (1 - (ms + εb))) ≤
            εs i * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
          -- (T4)
          (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
            g.netSize β (ℓ' + 1)) ∧
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + εs i)).toReal +
          2 * εs i ≤ (1 + ωs (i - 1)) * Dε (εs i)) →
      ∀ Mb : ℝ, (∀ i ∈ Finset.Ico i₀ j,
        Fintype.card α + (1 + ωs i) * g.ratio i ^ 2 * Real.log (g.t (i + 1)) / Dε (εs i) ≤ Mb) →
      ∀ Yb : ℝ, (∀ i ∈ Finset.Icc i₀ j,
        (Incognita.BatchedBandits.EvA.good ν as a ms (ms - Δ) (εs i) (Dε (εs i))
          (Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + εs i))))
          (fun k ↦ (g.netSize β k : ℝ)) z i)ᶜ.indicator
            (fun _ ↦ (2 * g.netSize β (i + 1) : ℝ)) X ≤ Yb) →
      ∀ t : ℕ, g.t j < t → t ≤ g.t (j + 1) →
        (Learning.pullCount A a t ω : ℝ) ≤ g.t i₀ +
          max Mb (Fintype.card α + (1 + ωs j) * g.ratio j ^ 2 * Real.log t / Dε (εs j)) + Yb +
          ∑ i ∈ Finset.Icc i₀ j,
            (Incognita.BatchedBandits.EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ))
              z i).indicator (fun _ ↦ ((g.t (i + 1) : ℝ) - g.t i)) X) := by
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have key : ∀ P Q : Prop, P → (P → Q) → P ∧ Q := fun _ _ hp hq ↦ ⟨hp, hq hp⟩
  refine key _ _ ?_ ?_
  · -- (a): the three cases of the paper's proof
    intro ε hε hDpos ℓ ⟨l1, hl1A, hl1ℓ, hl1⟩ hmargin t ht1 ht2
    by_cases hF : X ∈ EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ)) z ℓ
    · -- Case 3: `a` is pulled at most once per round
      rw [Set.indicator_of_mem hF]
      have h := pullCount_le_add_sub (A := A) (ω := ω) a ht1.le
      have h' : (pullCount A a t ω : ℝ) ≤ pullCount A a (g.t ℓ) ω + ((t : ℝ) - g.t ℓ) := by
        rw [← Nat.cast_sub ht1.le]
        exact_mod_cast h
      refine h'.trans (add_le_add_left ?_ _)
      exact (le_max_left _ _).trans (le_max_left _ _)
    rw [Set.indicator_of_notMem hF, add_zero]
    by_cases hG : X ∈ EvA.good ν as a ms (ms - Δ) ε (Dε ε)
        (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε)))) (fun k ↦ (g.netSize β k : ℝ))
        z ℓ
    · -- Case 1: a good batch (Lemma `lem:goodA`)
      have h := (good_batch_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν has ha hms hΔ
        hθc hcθ hεθ hεb hηg hlA5 hlA z hz X hX O A Y ω hXY hrun hε.1 hε.2 hε' hε'b_le (hDε ε)
        hDpos hl1A hl1 hl1ℓ hmargin _ rfl hG).2.2.2 t ht1 ht2
      exact h.trans (le_max_left _ _)
    -- Case 2: outside `ℱ_ℓ(ε')`, `a` receives at most a net
    rw [Set.indicator_of_mem (Set.mem_compl hG)]
    have hA1 : X ∈ EvA.accurate ν ε' (g.netSize β (ℓ - 1)) := by
      by_contra h; exact hF (Or.inl (Or.inl (Or.inl h)))
    have hA2 : X ∈ EvA.accurate ν ε' (g.netSize β ℓ) := by
      by_contra h; exact hF (Or.inl (Or.inl (Or.inr h)))
    have hV : X ∈ (EvA.rejectedOpt as (ms - Δ + ε') (z ℓ) (g.netSize β ℓ))ᶜ :=
      fun h ↦ hF (Or.inl (Or.inr h))
    have hP : X ∈ (EvA.climbs ν ms ε' (z ℓ) (g.netSize β ℓ))ᶜ := fun h ↦ hF (Or.inr h)
    have hw : 2 * w₀ ≤ ε' * g.netSize β ℓ := by
      have h := (hl1 (ℓ + 2) (by omega)).2.2.1
      simp only [Nat.add_sub_cancel] at h
      exact h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    obtain ⟨hL, -⟩ := leader_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν has
      hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA z hz X hX O A Y ω hXY hrun hε' hε'b_le (ℓ := ℓ)
      (by omega) hw
    obtain ⟨-, h2, hlead⟩ := hL ⟨⟨⟨hA1, hA2⟩, hV⟩, hP⟩
    obtain ⟨-, hKa, hKt⟩ := h2 a ha
    have haL : a ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) := by
      intro he
      rw [← he] at hlead
      exact ha.ne' hlead
    have hact : g.imedEnd θ ℓ < g.t (ℓ + 1) := by
      have h := (hlA (ℓ + 1) (by omega)).2.1
      simp only [Nat.add_sub_cancel] at h
      exact h.1
    have h := pullCount_le_max_two_mul_netSize_of_run hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY
      hrun (by omega) hact hε' haL (hKa.trans hKt) (hlA ℓ (by omega)).1.2.2
      (hl1 ℓ hl1ℓ).2.2.2.2 t ht1.le ht2
    have h' : (pullCount A a t ω : ℝ) ≤
        max (pullCount A a (g.t ℓ) ω : ℝ) (2 * g.netSize β (ℓ + 1) : ℝ) := by
      exact_mod_cast h
    exact h'.trans (max_le_max (le_max_left _ _) le_rfl)
  · -- (b): the iteration
    intro hA i₀ j εs hij hεs Mb hMb Yb hYb t ht1 ht2
    set S : ℕ → ℝ := fun i ↦ (EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ))
      z i).indicator (fun _ ↦ ((g.t (i + 1) : ℝ) - g.t i)) X with hSdef
    have hS0 : ∀ i, 0 ≤ S i := fun i ↦ Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr
      (by exact_mod_cast g.strictMono.monotone (Nat.le_succ i))) X
    -- (a) at `t = t_(i+1)`, for `i₀ ≤ i < j`
    have hstep : ∀ k, i₀ ≤ k → k < j → (pullCount A a (g.t (k + 1)) ω : ℝ) ≤
        max (max (pullCount A a (g.t k) ω : ℝ) Mb) Yb + S k := by
      intro k hk1 hk2
      obtain ⟨hεk, hDk, hl1k, hmk⟩ := hεs k (Finset.mem_Icc.mpr ⟨hk1, hk2.le⟩)
      refine (hA (εs k) hεk hDk k hl1k hmk (g.t (k + 1)) (g.strictMono (Nat.lt_succ_self k))
        le_rfl).trans (add_le_add ?_ le_rfl)
      exact max_le_max (max_le_max le_rfl (hMb k (Finset.mem_Ico.mpr ⟨hk1, hk2⟩)))
        (hYb k (Finset.mem_Icc.mpr ⟨hk1, hk2.le⟩))
    have hNj := le_max_add_sum_of_step (N := fun k ↦ (pullCount A a (g.t k) ω : ℝ)) hS0 hstep j
      hij le_rfl
    -- (a) in the batch `j + 1`
    obtain ⟨hεj, hDj, ⟨l1, hl1A, hl1j, hl1⟩, hmj⟩ := hεs j (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)
    have hlast := hA (εs j) hεj hDj j ⟨l1, hl1A, hl1j, hl1⟩ hmj t ht1 ht2
    have hIj : (EvA.fail ν as ms (ms - Δ) ε' (fun k ↦ (g.netSize β k : ℝ)) z j).indicator
        (fun _ ↦ (t : ℝ) - g.t j) X ≤ S j :=
      Set.indicator_le_indicator (sub_le_sub_right (by exact_mod_cast ht2) _)
    -- the signs
    have hGj := hYb j (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)
    have hYb0 : 0 ≤ Yb := (Set.indicator_nonneg (fun _ _ ↦ by positivity) X).trans hGj
    have hplan0 : 0 ≤ (Fintype.card α : ℝ) +
        (1 + ωs j) * g.ratio j ^ 2 * Real.log t / Dε (εs j) := by
      have hω : 0 < ωs j := (hωs j (by omega)).1
      have hlog : 0 ≤ Real.log t := Real.log_natCast_nonneg _
      positivity
    have hT0 : (pullCount A a (g.t i₀) ω : ℝ) ≤ g.t i₀ := by
      exact_mod_cast pullCount_le a (g.t i₀) ω
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Ico i₀ j, S i := Finset.sum_nonneg fun i _ ↦ hS0 i
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hij]
    set P := max Mb ((Fintype.card α : ℝ) +
      (1 + ωs j) * g.ratio j ^ 2 * Real.log t / Dε (εs j)) with hP
    have hP0 : (Fintype.card α : ℝ) + (1 + ωs j) * g.ratio j ^ 2 * Real.log t / Dε (εs j) ≤ P :=
      le_max_right _ _
    have hMbP : Mb ≤ P := le_max_left _ _
    have hT0' : (0 : ℝ) ≤ g.t i₀ := Nat.cast_nonneg _
    have hM0 : max (max (pullCount A a (g.t i₀) ω : ℝ) Mb) Yb ≤ g.t i₀ + P + Yb :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    have hm : max (max (pullCount A a (g.t j) ω : ℝ)
        ((Fintype.card α : ℝ) + (1 + ωs j) * g.ratio j ^ 2 * Real.log t / Dε (εs j)))
        ((EvA.good ν as a ms (ms - Δ) (εs j) (Dε (εs j))
          (Real.log (g.t (j - 2)) / Real.log (1 / (1 - (ms + εs j))))
          (fun k ↦ (g.netSize β k : ℝ)) z j)ᶜ.indicator
            (fun _ ↦ (2 * g.netSize β (j + 1) : ℝ)) X) ≤
        g.t i₀ + P + Yb + ∑ i ∈ Finset.Ico i₀ j, S i :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith

end Incognita.P000
