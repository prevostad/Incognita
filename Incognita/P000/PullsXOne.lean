/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.GoodBatch
public import Incognita.P000.GoodBatch
public import Incognita.P000.OptWellSampled

/-! # P000: the pulls of a sub-optimal arm in one batch when `x = 1`

Proof of the frozen statement `Incognita.Statements.P000.pulls_xone`
([INC-P000, Lemma `lem:pullsC`]), with exactly the frozen type, for every outcome `X` of the
reward stacks and every run of HY on it. The proofs are those of the "almost every run" forms
`HY.pseudoMean_lt_and_ne_leader_and_pseudoKinf_le_testKinf`, `hyAlg_ae_pullCount_le_card_add_div`
and `hyAlg_ae_pullCount_le_max_of_le_imedKinf` (`HY/HighBatches.lean`), with the every-run
statements `imed_round` (Lemma `lem:imedround`) and `paced_service` (Lemma `lem:service`) in place
of their "almost every run" forms:

* `pullCount_le_card_add_div_of_run`: (ii), in a batch that is not activated or where `a` is
  rejected, `N_a(t_(ℓ+1)) ≤ K + (1 + ω_ℓ) x_ℓ² log t_(ℓ+1) / D` once `a` is pulled in it;
* `pullCount_sub_le_of_run`: (iii), in an activated batch,
  `N_a(t_(ℓ+1)) - N_a(t_ℓ) ≤ U_(ℓ+1) + K + x_ℓ² (2 log t_ℓ) / D` (`log s_ℓ ≤ 2 log t_ℓ`);
* `pulls_xone`: (i) from `opt_well_sampled_xone` (Lemma `lem:optW`) and the bridges between HY's
  dual `𝒦_inf` and the primal `𝒦_inf` of the stacks, then (ii) and (iii) with
  `D = 𝒦_inf(ν̂_a, m⋆ - 2ε)` and `D = ε²/8`.
-/

@[expose] public section

open Learning MeasureTheory
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

section Run

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- [INC-P000, proof of Lemma `lem:pullsC`(ii), along a run] Along every run of HY (`w₀ ≥ 0`,
rewards in `[0, 1]`, the default `ϑ`, `γ`, margins `ω_ℓ ∈ (0, 1]`), let `ℓ ≥ 1`, an arm `a ≠ ĉ_ℓ`
with `K̂_ℓ(a) ≥ D > 0`, such that the batch `ℓ + 1` is not activated (`t_(ℓ+1) ≤ s_ℓ`) or `a` is
rejected at `t_ℓ` against the threshold `h_ℓ`. If `a` is pulled in the batch, then
`N_a(t_(ℓ+1)) ≤ K + (1 + ω_ℓ) x_ℓ² log t_(ℓ+1) / D`: in the IMED phase by Lemma `lem:imedround`
(`imed_round`, with `K̃_ℓ(a) ≥ K̂_ℓ(a)`), in the paced phase by Lemma `lem:service`(a)
(`paced_service`) and the target of a rejected arm (`HY.target_le_of_rejected`), glued by
`le_max_of_imed_of_paced`; the count `N_a(t_ℓ)` is excluded since `a` is pulled. The port of
`hyAlg_ae_pullCount_le_card_add_div` to every run. -/
lemma pullCount_le_card_add_div_of_run (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs g.hyTheta g.hyGamma g n (history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : α} (ha : a ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ))
    {D : ℝ} (hD : 0 < D)
    (hDt : ENNReal.ofReal D ≤
      HY.testKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a)
    (thr : ℝ) (hthr : thr = (1 - g.hyGamma ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2) (history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.t (ℓ - 1)) (g.netSize β ℓ) (g.netSize β (ℓ - 1))))
    (hcase : ¬ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∨
      (0 < HY.testKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a ∧
        ENNReal.ofReal thr ≤ (pullCount A a (g.t ℓ) ω : ℝ≥0∞) *
          HY.testKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a))
    (hpull : pullCount A a (g.t ℓ) ω < pullCount A a (g.t (ℓ + 1)) ω) :
    (pullCount A a (g.t (ℓ + 1)) ω : ℝ) ≤
      Fintype.card α + (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) / D := by
  set h₀ := history O A Y (g.t ℓ) ω with hh₀
  have hfb₀ : ∀ i, (h₀ i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hc₀ : HY.count h₀ (g.t ℓ) a = pullCount A a (g.t ℓ) ω := HY.count_history le_rfl a
  have hpos : 0 < (HY.count h₀ (g.t ℓ) a : ℝ) + w₀ := by
    rw [hc₀]
    have : (1 : ℝ) ≤ pullCount A a (g.t ℓ) ω := by
      exact_mod_cast one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun hℓ a
    linarith
  have hKt : ENNReal.ofReal D ≤ HY.imedKinf w₀ h₀ (g.t ℓ) a :=
    hDt.trans (HY.testKinf_le_imedKinf hw₀ hfb₀ hpos)
  have hθ : ∀ ℓ, 1 ≤ ℓ → g.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1 := fun ℓ _ ↦ g.hyTheta_mem ℓ
  have hγ : ∀ ℓ, 1 ≤ ℓ → g.hyGamma ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2) := fun ℓ _ ↦ g.hyGamma_mem ℓ
  have himed := (imed_round hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun hℓ).2 a D hD hKt
  have hK1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hω0 : 0 ≤ ωs ℓ := (hωs ℓ hℓ).1.le
  have hy0 : 0 ≤ g.ratio ℓ ^ 2 := sq_nonneg _
  have hT : g.t ℓ < g.t (ℓ + 1) := g.strictMono (Nat.lt_succ_self ℓ)
  have hpull' : (pullCount A a (g.t ℓ) ω : ℝ) < pullCount A a (g.t (ℓ + 1)) ω := by
    exact_mod_cast hpull
  set σ := g.imedEnd g.hyTheta ℓ with hσ
  have hσℓ : g.t ℓ ≤ σ := g.t_le_imedEnd (g.hyTheta_mem ℓ).1.le
  have hgoal : (pullCount A a (g.t (ℓ + 1)) ω : ℝ) ≤ max (pullCount A a (g.t ℓ) ω : ℝ)
      (Fintype.card α + (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) / D) := by
    by_cases hact : σ < g.t (ℓ + 1)
    · -- activated, so `a` is rejected: the IMED phase, then the paced phase
      have hrej := hcase.resolve_left (not_not.mpr hact)
      rw [← hc₀] at hrej
      have hpace := ((paced_service hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun hℓ hact _ rfl
        thr hthr _ (fun _ _ ↦ rfl)).1 a ha).1
      refine le_max_of_imed_of_paced (N := fun t ↦ pullCount A a t ω)
        (n := fun t ↦ HY.target w₀ thr (ωs ℓ) (g.ratio ℓ ^ 2) (Real.log t) h₀
          (g.t ℓ) (g.netSize β ℓ) (g.netSize β (ℓ + 1)) a) hK1 hω0 hy0 hD
        (g.two_le_t hℓ) hσℓ hact.le (fun t' h1 h2 h3 ↦ ?_) (fun t' h1 h2 ↦ ?_)
        (fun t' h1 _ ↦ ?_) _ hT.le le_rfl
      · rcases h1.lt_or_eq with h1 | rfl
        · exact himed t' h1 h3 h2
        · exact le_max_left _ _
      · rcases h1.lt_or_eq with h1 | rfl
        · exact hpace t' h1 h2
        · exact le_max_left _ _
      · exact HY.target_le_of_rejected
          (mul_nonneg (by positivity) (Real.log_nonneg (by
            have := g.two_le_t hℓ
            exact_mod_cast (show 1 ≤ t' by omega)))) hD hrej hDt
    · -- not activated: every round of the batch is an IMED round
      refine (himed _ hT le_rfl (not_lt.mp hact)).trans (max_le_max le_rfl ?_)
      have hlogt : 0 ≤ Real.log (g.t (ℓ + 1)) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ g.t (ℓ + 1) by omega))
      have h : g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) ≤
          (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) := by
        nlinarith [mul_nonneg hy0 hlogt]
      have := div_le_div_of_nonneg_right h hD.le
      linarith
  rcases le_max_iff.mp hgoal with h | h
  · linarith
  · exact h

/-- [INC-P000, proof of Lemma `lem:pullsC`(iii), along a run] Along every run of HY (`w₀ ≥ 0`,
rewards in `[0, 1]`, the default `ϑ`, `γ`, margins `ω_ℓ ∈ (0, 1]`), let `ℓ ≥ 1` with the batch
`ℓ + 1` activated (`s_ℓ < t_(ℓ+1)`), and an arm `a ≠ ĉ_ℓ` with `K̃_ℓ(a) ≥ D > 0`. Then
`N_a(t_(ℓ+1)) - N_a(t_ℓ) ≤ U_(ℓ+1) + K + x_ℓ² (2 log t_ℓ) / D`: in the IMED phase
`N_a(s_ℓ) ≤ max(N_a(t_ℓ), 1 + x_ℓ² log s_ℓ / D)` (Lemma `lem:imedround`, `imed_round`), in the
paced phase `a` is pulled at most `U_(ℓ+1) + K - 1` times (Lemma `lem:service`(a),
`paced_service`), and `log s_ℓ ≤ 2 log t_ℓ`. The port of `hyAlg_ae_pullCount_le_max_of_le_imedKinf`
to every run (for the activated batches, the only ones where `lem:pullsC`(iii) is used). -/
lemma pullCount_sub_le_of_run (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs g.hyTheta g.hyGamma g n (history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hact : g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1))
    {a : α} (ha : a ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ))
    {D : ℝ} (hD : 0 < D)
    (hKt : ENNReal.ofReal D ≤ HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) a) :
    (pullCount A a (g.t (ℓ + 1)) ω : ℝ) - pullCount A a (g.t ℓ) ω ≤
      g.netSize β (ℓ + 1) + Fintype.card α + g.ratio ℓ ^ 2 * (2 * Real.log (g.t ℓ)) / D := by
  have hθ : ∀ ℓ, 1 ≤ ℓ → g.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1 := fun ℓ _ ↦ g.hyTheta_mem ℓ
  have hγ : ∀ ℓ, 1 ≤ ℓ → g.hyGamma ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2) := fun ℓ _ ↦ g.hyGamma_mem ℓ
  have hy0 : 0 ≤ g.ratio ℓ ^ 2 := sq_nonneg _
  -- the paced phase: at most `U_(ℓ+1) + K - 1` pulls of `a`
  have hpace := ((paced_service hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun hℓ hact _ rfl
    _ rfl _ (fun _ _ ↦ rfl)).1 a ha).2
  set σ := g.imedEnd g.hyTheta ℓ with hσ
  have hσℓ : g.t ℓ ≤ σ := g.t_le_imedEnd (g.hyTheta_mem ℓ).1.le
  have hσ2 : 2 ≤ σ := (g.two_le_t hℓ).trans hσℓ
  have hmono : pullCount A a σ ω ≤ pullCount A a (g.t (ℓ + 1)) ω := pullCount_mono _ hact.le _
  have hnat : pullCount A a (g.t (ℓ + 1)) ω + 1 ≤
      g.netSize β (ℓ + 1) + Fintype.card α + pullCount A a σ ω := by
    have := Fintype.card_pos (α := α)
    omega
  have hcast : (pullCount A a (g.t (ℓ + 1)) ω : ℝ) + 1 ≤
      g.netSize β (ℓ + 1) + Fintype.card α + pullCount A a σ ω := by exact_mod_cast hnat
  -- the IMED phase: `N_a(s_ℓ) ≤ N_a(t_ℓ) + 1 + x_ℓ² log s_ℓ / D`
  have hlogσ0 : 0 ≤ Real.log σ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ σ by omega))
  have hfrac0 : 0 ≤ g.ratio ℓ ^ 2 * Real.log σ / D := div_nonneg (mul_nonneg hy0 hlogσ0) hD.le
  have hσbound : (pullCount A a σ ω : ℝ) ≤
      pullCount A a (g.t ℓ) ω + (1 + g.ratio ℓ ^ 2 * Real.log σ / D) := by
    rcases hσℓ.lt_or_eq with hlt | heq
    · have h := (imed_round hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun hℓ).2 a D hD hKt σ hlt
        hact.le le_rfl
      refine h.trans (max_le (by linarith) ?_)
      have : (0 : ℝ) ≤ pullCount A a (g.t ℓ) ω := Nat.cast_nonneg _
      linarith
    · have : pullCount A a σ ω = pullCount A a (g.t ℓ) ω := by rw [heq]
      rw [this]
      linarith
  -- `log s_ℓ ≤ 2 log t_ℓ`
  have hlog : g.ratio ℓ ^ 2 * Real.log σ / D ≤ g.ratio ℓ ^ 2 * (2 * Real.log (g.t ℓ)) / D := by
    gcongr
    exact g.log_imedEnd_hyTheta_le hℓ
  linarith

end Run

/-- [INC-P000, Lemma `lem:pullsC`] In the setting of the appendix "Upper bound when `x = 1`", for
every outcome `X` of the reward stacks and every run of HY on it, a sub-optimal arm `a`,
`ε ∈ (0, ε₀]` and `j` with the assumptions of Lemma `lem:optW`: on `(𝒢_j ∪ 𝒪_j) ∩ 𝒟_jᶜ ∩ (𝒱⋆_j)ᶜ`,
with `D = 𝒦_inf(ν̂_a(t_(j-1)), m⋆ - 2ε)`, (i) `a` is neither the leader nor the reference and
`K̃_(j-1)(a) ≥ K̂_(j-1)(a) ≥ D ≥ ε²/8`; (ii) if batch `j` is not activated or `a` is rejected,
and `a` is pulled in batch `j`, then `N_a(t_j) ≤ K + (1 + ω_(j-1)) x_(j-1)² log t_j / D`; (iii) if
batch `j` is activated and `a` is ambiguous, `N_a(t_j) - N_a(t_(j-1)) ≤ c_(j-1)`.

Proof: (i) Lemma `lem:optW` (`opt_well_sampled_xone`) makes the reference optimal (so it is not
`a`) and the test level at least `m⋆ - 2ε`; HY's dual divergence of `a` at `t_(j-1)` is the primal
`D` of the stack (`pseudoKinf_zero_history_le_dInf_stack`, `dInf_stack_le_pseudoKinf_zero_history`),
at least `ε²/8` (on `𝒢_j`, `D > D'_ε ≥ ε²/8` by Lemma `lem:constC`(b); on `𝒪_j`, Lemma `lem:kinf`
with `m̂_a < m⋆ - 3ε`), and `HY.pseudoMean_lt_and_ne_leader_and_pseudoKinf_le_testKinf` gives the
rest. (ii) is `pullCount_le_card_add_div_of_run` at `ℓ = j - 1` with `D` (finite, below
`κ(m⋆ - 2ε)`). (iii) is `pullCount_sub_le_of_run` with `D = ε²/8` and `x_(j-1)² ≤ ȳ`; the
ambiguity of `a` is not used (the bound holds in every activated batch). -/
theorem pulls_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ yb : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀))) (hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Dp : ℝ} (hDp : Dp = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j)
    -- the assumptions of `lem:optW` on `U_(j-1)`
    (hU₁ : (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ))
    (hU₂ : (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2)
    (hU₃ : 2 * w₀ ≤ ε * g.netSize β (j - 1))
    (hU₄ : (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1))
    -- the threshold `h_(j-1)`
    (thr : ℝ) (hthr : thr = (1 - g.hyGamma (j - 1)) * g.ratio (j - 2) ^ 2 *
      (if j - 1 = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd (j - 1)) (g.ratio (j - 2) ^ 2)
          (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.t (j - 2))
          (g.netSize β (j - 1)) (g.netSize β (j - 2)))) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      X ∉ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) →
      -- the outcome is in `𝒢_j ∪ 𝒪_j`
      ms - 2 * ε ≤ Incognita.BatchedBandits.HY.pseudoMean w₀
        (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
        (Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1))) →
      (ENNReal.ofReal Dp < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
            ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
              MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ∨
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ≤ ENNReal.ofReal Dp ∧
          (∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω), X a k) /
            Learning.pullCount A a (g.t (j - 1)) ω < ms - 3 * ε)) →
      -- (i)
      (a ≠ Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) ∧
        a ≠ Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) (g.netSize β (j - 1)) ∧
        Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (g.netSize β (j - 1)) a ≤
          Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) a ∧
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ≤
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
        ENNReal.ofReal (ε ^ 2 / 8) ≤ LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) ∧
        (ENNReal.ofReal Dp < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε) →
          ENNReal.ofReal Dp < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
              ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε))) ∧
      -- (ii)
      ((¬ g.imedEnd g.hyTheta (j - 1) < g.t j ∨
          (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
            ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t (j - 1)) ω : ENNReal) *
              Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
                (g.t (j - 1)) (g.netSize β (j - 1)) a)) →
        Learning.pullCount A a (g.t (j - 1)) ω < Learning.pullCount A a (g.t j) ω →
        (Learning.pullCount A a (g.t j) ω : ℝ) ≤ Fintype.card α +
          (1 + ωs (j - 1)) * g.ratio (j - 1) ^ 2 * Real.log (g.t j) /
            (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
              (((Learning.pullCount A a (g.t (j - 1)) ω : ENNReal))⁻¹ •
                ∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω),
                  MeasureTheory.Measure.dirac (X a k)) (ms - 2 * ε)).toReal) ∧
      -- (iii)
      (g.imedEnd g.hyTheta (j - 1) < g.t j →
        ¬ (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
              (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
            ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t (j - 1)) ω : ENNReal) *
              Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
                (g.t (j - 1)) (g.netSize β (j - 1)) a) →
        (Learning.pullCount A a (g.t j) ω : ℝ) - Learning.pullCount A a (g.t (j - 1)) ω ≤
          g.netSize β j + Fintype.card α + 16 * yb * Real.log (g.t (j - 1)) / ε ^ 2) := by
  intro hacc hV hlead hclass
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfbH : ∀ r k, (history O A Y r ω k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ k ↦ hY k
  have hj2 : 2 ≤ j := hlW.trans hjW
  -- Lemma `lem:optW`: the reference is optimal and the test level is accurate
  obtain ⟨⟨-, hrefopt⟩, ⟨hμlo, hμhi⟩, -⟩ := opt_well_sampled_xone hK g hg hw₀ hβ hωs hωs_anti
    hωs_lim ν hν has ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun
    hj₀ hjy hlW hW hjW hl10 hjl10 hU₁ hU₂ hU₃ hU₄ hacc hV
  -- the constants (Lemma `lem:constC`(b), (c))
  obtain ⟨-, ⟨hb1, hb2, hb3, -⟩, ⟨-, h2ε, -, -, -, hms1, -⟩, -⟩ := constants_xone hK g hg hw₀ ν hν
    ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ rfl hε hεε₀
  set h := history O A Y (g.t (j - 1)) ω with hh
  set N := pullCount A a (g.t (j - 1)) ω with hN
  set Dpr := LMLExplore.Bandits.dInf unitLaws ((N : ℝ≥0∞)⁻¹ •
    ∑ k ∈ Finset.range N, Measure.dirac (X a k)) (ms - 2 * ε) with hDpr
  have hN1 : 1 ≤ N :=
    one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun (by omega) a
  have hcnt : HY.count h (g.t (j - 1)) a = N := HY.count_history le_rfl a
  have hpos : 0 < (HY.count h (g.t (j - 1)) a : ℝ) + 0 := by
    rw [hcnt, add_zero]
    exact_mod_cast hN1
  have hμ0 : 0 ≤ ms - 2 * ε := by linarith
  have hμ1 : ms - 2 * ε < 1 := by linarith
  -- HY's dual divergence of `a` is the primal `D` of the stack (`lem:stacks`(ii), `lem:primal`)
  have hdual : HY.pseudoKinf 0 h (g.t (j - 1)) a (ms - 2 * ε) = Dpr :=
    le_antisymm (pseudoKinf_zero_history_le_dInf_stack hX hXY hμ1 hN1)
      (dInf_stack_le_pseudoKinf_zero_history hX hXY hμ0 hμ1 hN1)
  -- `D ≥ ε²/8`: on `𝒢_j` from `D > D'_ε ≥ ε²/8`, on `𝒪_j` from `m̂_a < m⋆ - 3ε` (Lemma `lem:kinf`)
  have hD8 : ENNReal.ofReal (ε ^ 2 / 8) ≤ Dpr := by
    rcases hclass with hG | ⟨-, hO⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hG.le
      rw [hDp]
      linarith
    · rw [← hdual]
      have hc : HY.pseudoMean 0 h (g.t (j - 1)) a ≤ ms - 3 * ε := by
        rw [hh, pseudoMean_zero_history_eq_stack X hXY]
        exact hO.le
      have h8 := HY.ofReal_sq_div_eight_le_pseudoKinf le_rfl hμ1 hμ0 (hfbH _) hpos hc
        (by linarith)
      rwa [show ms - 2 * ε - (ms - 3 * ε) = ε by ring] at h8
  have hDpos : 0 < Dpr := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hD8
  -- (i): Lemma `lem:pullsC`(i) for the history at `t_(j-1)`
  obtain ⟨-, hnl, hDt, htI⟩ := HY.pseudoMean_lt_and_ne_leader_and_pseudoKinf_le_testKinf hw₀
    (hfbH _) (U := g.netSize β (j - 1)) (by rw [hcnt]; exact hN1) hμ0 hμlo (by linarith)
    (by rw [hdual]; exact hDpos)
  rw [hdual] at hDt
  have hnr : a ≠ HY.reference w₀ h (g.t (j - 1)) (g.netSize β (j - 1)) := fun he ↦ by
    rw [← he] at hrefopt
    exact ha.ne' hrefopt
  refine ⟨⟨hnl, hnr, htI, hDt, hD8, id⟩, fun hcase hpull ↦ ?_, fun hact _ ↦ ?_⟩
  · -- (ii), with `D` as a real number
    have hfin : Dpr ≠ ⊤ := by
      rw [← hdual]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (HY.pseudoKinf_le_ofReal_log le_rfl hμ1 hμ0 (hfbH _) hpos)
    have hDr : 0 < Dpr.toReal := ENNReal.toReal_pos hDpos.ne' hfin
    have e1 : j - 1 + 1 = j := by omega
    have e2 : j - 1 - 1 = j - 2 := by omega
    have h := pullCount_le_card_add_div_of_run hK g hw₀ hβ hωs hωs_anti O A Y ω hY hrun
      (ℓ := j - 1) (by omega) hnl hDr (by rw [ENNReal.ofReal_toReal hfin]; exact hDt) thr
      (by rw [e2]; exact hthr) (by rw [e1]; exact hcase) (by rw [e1]; exact hpull)
    rw [e1] at h
    exact h
  · -- (iii), with `D = ε²/8` and `x_(j-1)² ≤ ȳ`
    have e1 : j - 1 + 1 = j := by omega
    have hKt : ENNReal.ofReal (ε ^ 2 / 8) ≤ HY.imedKinf w₀ h (g.t (j - 1)) a :=
      hD8.trans (hDt.trans htI)
    have h := pullCount_sub_le_of_run hK g hw₀ hβ hωs hωs_anti O A Y ω hY hrun (ℓ := j - 1)
      (by omega) (by rw [e1]; exact hact) hnl (by positivity) hKt
    rw [e1] at h
    have hy : g.ratio (j - 1) ^ 2 ≤ yb := hyb ▸ le_ciSup ((hg.pow 2).bddAbove_range) (j - 1)
    have hlog0 : 0 ≤ Real.log (g.t (j - 1)) :=
      Real.log_nonneg (by have := g.two_le_t (show 1 ≤ j - 1 by omega); exact_mod_cast
        (show 1 ≤ g.t (j - 1) by omega))
    have hfrac : g.ratio (j - 1) ^ 2 * (2 * Real.log (g.t (j - 1))) / (ε ^ 2 / 8) ≤
        16 * yb * Real.log (g.t (j - 1)) / ε ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hy hlog0
      nlinarith [sq_nonneg ε]
    linarith

end Incognita.P000
