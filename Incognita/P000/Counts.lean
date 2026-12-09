/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Leader

/-! # P000: the counts of a sub-optimal arm when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.counts_xsup`
([INC-P000, Lemma `lem:countsA`]), with exactly the frozen type, for every outcome `X` of the
reward stacks and every run of HY on it.

* `div_le_of_le_or_le`: the arithmetic of the paper's proof: (S4) at `t_(k+2)`, `N ≥ U_(k+2)` or
  `N κ(μ̂_(k+1)) ≥ x_(k+1)² L_(k+2)`, with `U_(k+2) ≥ L_(k+1)^β`, `κ(μ̂_(k+1)) ≤ κ_ε` and (T1)
  `κ_ε L_(k+1)^(β-1) ≥ 1`, gives `N ≥ L_(k+1) / κ_ε`.
* `counts_xsup`: Step 1 of the paper's proof at the batch ends `t_ℓ` and `t_(ℓ-1)`: the leader
  `ĉ_(k)` is well sampled at `t_(k+1)` ((S2) of `batch_structure_xsup`), so on `𝒜_(k+1)` the test
  level is `μ̂_(k+1) ≤ m⋆ + ε`; then (S4) at `k + 1` and `div_le_of_le_or_le`. This follows
  `hyAlg_ae_logEnd_div_log_le_pullCount` (the "almost every run" form).
-/

@[expose] public section

open Learning MeasureTheory
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, proof of Lemma `lem:countsA`, Step 1, the arithmetic] Let `L > 0`, `κ > 0`,
`L ≤ L'`, `y ≥ 1`, `L^β ≤ U` and `κ L^(β-1) ≥ 1`. If `N ≥ 0` satisfies `U ≤ N` or
`y L' ≤ N κ'` for some `κ' ≤ κ`, then `L / κ ≤ N`. -/
lemma div_le_of_le_or_le {L L' κ κ' y U N β : ℝ} (hL : 0 < L) (hLL : L ≤ L') (hy : 1 ≤ y)
    (hκ : 0 < κ) (hU : L ^ β ≤ U) (hT1 : 1 ≤ κ * L ^ (β - 1)) (hκ' : κ' ≤ κ) (hN : 0 ≤ N)
    (h : U ≤ N ∨ y * L' ≤ N * κ') : L / κ ≤ N := by
  rw [div_le_iff₀ hκ]
  rcases h with h | h
  · -- `L ≤ L^β κ ≤ U κ ≤ N κ`
    have h2 : L ^ β = L * L ^ (β - 1) := by
      rw [Real.rpow_sub_one hL.ne', mul_div_cancel₀ _ hL.ne']
    have h3 : L ≤ L ^ β * κ := by
      rw [h2, mul_assoc]
      exact le_mul_of_one_le_right hL.le (by linarith [mul_comm κ (L ^ (β - 1))])
    nlinarith
  · -- `L ≤ y L' ≤ N κ' ≤ N κ`
    nlinarith

/-- [INC-P000, Lemma `lem:countsA`] In the setting of the appendix "Upper bound when `x > 1`", for
every outcome `X` of the reward stacks and every run of HY on it, a sub-optimal arm `a`,
`ε ∈ (0, ε̄]` and `ℓ ≥ ℓ₁(ε, ε')`: on `𝒜_(ℓ-1)`, `N_a(t_ℓ) ≥ u_ℓ(ε)`, and on `𝒜_(ℓ-2)`,
`N_a(t_(ℓ-1)) ≥ u_ℓ(ε)`, with `u_ℓ(ε) = log t_(ℓ-2) / κ(m⋆ + ε)`.

Proof (Step 1 of the paper's proof, at each batch end `t_(k+2)` with `k ≥ ℓ_A - 4`): (S2) at `k`
(`batch_structure_xsup`) makes the leader `ĉ_k` well sampled at `t_(k+1)`, so on `𝒜_(k+1)` the
reference is accurate and `μ̂_(k+1) ≤ m⋆ + ε` (`netSize_le_two_mul_pullCount_reference_and_le`);
(S4) at `k + 1` and (T1) give `N_c(t_(k+2)) ≥ L_(k+1) / κ(m⋆ + ε)` for every arm
(`div_le_of_le_or_le`), and `L_(k+1) ≥ L_k`. The hypotheses on the limit `x`, on the limits of
`θ`, `γ`, on the margins beyond `ω_ℓ ≥ 0`, on the gaps beyond `ε ≤ ε̄ ≤ (1 - m⋆)/2`, `D_ε > 0`,
`ε'` and (T2)–(T4) are not used, nor the sub-optimality of `a` (the claim holds for every arm). -/
@[nolint unusedArguments]
theorem counts_xsup {α : Type*} [Fintype α] [DecidableEq α]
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
    {a : α} (_ha : 0 < Bandits.gap ν a)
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
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε ε' : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb) (_hε' : 0 < ε') (_hε'b_le : ε' ≤ εb)
    (_hD : 0 < (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    {l1 : ℕ} (hl1A : lA + 3 ≤ l1)
    (hl1 : ∀ ℓ' : ℕ, l1 ≤ ℓ' →
      -- (T1)
      1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
      -- (T2)
      2 * (2 * x) ^ 3 ≤ ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
        (ms - 2 * ε)).toReal - ε) * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
      -- (T3)
      2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
      w₀ * Real.log (1 / (1 - (ms + εb))) ≤
        ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
      -- (T4)
      (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
        g.netSize β (ℓ' + 1))
    {ℓ : ℕ} (hℓ : l1 ≤ ℓ) :
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 1)) →
      Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))) ≤
        Learning.pullCount A a (g.t ℓ) ω) ∧
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 2)) →
      Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))) ≤
        Learning.pullCount A a (g.t (ℓ - 1)) ω) := by
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfb : ∀ r i, (history O A Y r ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ i ↦ hY i
  have hle_ms : ∀ c, (∫ y, id y ∂(ν c)) ≤ ms := fun c ↦
    hms ▸ le_ciSup (f := fun b ↦ ∫ y, id y ∂(ν b)) (Set.finite_range _).bddAbove c
  have hms1 : ms < 1 := hms ▸ hν.2
  have hms0 : 0 ≤ ms := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1.trans (hle_ms a)
  have hε1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hmε : ms + ε < 1 := by linarith
  set κ := Real.log (1 / (1 - (ms + ε))) with hκ
  have hκpos : 0 < κ := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  -- Step 1 at the batch end `t_(k+2)`: every arm has `N_c(t_(k+2)) ≥ L_(k+1) / κ_ε` on `𝒜_(k+1)`
  have key : ∀ k, lA - 4 ≤ k → X ∈ EvA.accurate ν ε (g.netSize β (k + 1)) →
      1 ≤ κ * g.logEnd (k + 1) ^ (β - 1) → ∀ c,
        g.logEnd (k + 1) / κ ≤ pullCount A c (g.t (k + 2)) ω := by
    intro k hk hA hT1 c
    obtain ⟨-, ⟨-, hW₀⟩, -, -, -⟩ := batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ
      hθ₀ hγ₀ ν hν hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k) hk _ rfl _ rfl _
      (fun _ _ ↦ rfl)
    obtain ⟨-, -, -, -, hS4⟩ := batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ
      hθ₀ hγ₀ ν hν hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k + 1) (by omega)
      _ rfl _ rfl _ (fun _ _ ↦ rfl)
    -- the test level at `t_(k+1)`
    set μ₁ := HY.pseudoMean w₀ (history O A Y (g.t (k + 1)) ω) (g.t (k + 1))
      (HY.reference w₀ (history O A Y (g.t (k + 1)) ω) (g.t (k + 1)) (g.netSize β (k + 1)))
    have hμ₁ : μ₁ ≤ ms + ε := by
      refine (netSize_le_two_mul_pullCount_reference_and_le hw₀ (fun c ↦ ∫ y, id y ∂(ν c))
        (hfb _) hW₀ (abs_pseudoMean_zero_sub_le_of_mem_accurate hXY hA
          (fun c ↦ one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (by omega) c))).2.trans ?_
      linarith [hle_ms (HY.reference w₀ (history O A Y (g.t (k + 1)) ω) (g.t (k + 1))
        (g.netSize β (k + 1)))]
    have hκ' : Real.log (1 / (1 - μ₁)) ≤ κ :=
      Real.log_le_log (one_div_pos.mpr (by linarith))
        (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hL : 0 < g.logEnd (k + 1) := g.logEnd_pos (by omega)
    have hLL : g.logEnd (k + 1) ≤ Real.log (g.t (k + 2)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < g.t (k + 1) by
        have := g.two_le_t (show 1 ≤ k + 1 by omega); omega))
        (by exact_mod_cast g.strictMono.monotone (by omega : k + 1 ≤ k + 2))
    have hU : g.logEnd (k + 1) ^ β ≤ (g.netSize β (k + 2) : ℝ) := by
      rw [g.netSize_succ β (by omega : 1 ≤ k + 1)]
      exact Nat.le_ceil _
    exact div_le_of_le_or_le hL hLL (one_le_pow₀ (g.one_le_ratio _)) hκpos hU hT1 hκ'
      (Nat.cast_nonneg _) (hS4 (by linarith) c)
  have hlog : ∀ k, Real.log (g.t k) ≤ g.logEnd (k + 1) := fun k ↦ by
    rw [Grid.logEnd]
    rcases Nat.eq_zero_or_pos (g.t k) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0)
        (by exact_mod_cast g.strictMono.monotone (Nat.le_succ k))
  -- write `ℓ = j + 3`
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 3 := ⟨ℓ - 3, by omega⟩
  simp only [show j + 3 - 1 = j + 2 from rfl, show j + 3 - 2 = j + 1 from rfl]
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · -- on `𝒜_(j+2)`: `N_a(t_(j+3)) ≥ L_(j+2) / κ_ε ≥ log t_(j+1) / κ_ε`
    have hT1 := (hl1 (j + 4) (by omega)).1
    have h := key (j + 1) (by omega) hA (by simpa [Grid.logEnd] using hT1) a
    exact (div_le_div_of_nonneg_right (hlog (j + 1)) hκpos.le).trans h
  · -- on `𝒜_(j+1)`: `N_a(t_(j+2)) ≥ L_(j+1) / κ_ε`
    have hT1 := (hl1 (j + 3) (by omega)).1
    exact key j (by omega) hA (by simpa [Grid.logEnd] using hT1) a

end Incognita.P000
