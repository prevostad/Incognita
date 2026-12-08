/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Structure
public import Incognita.P000.Run

/-! # P000: batch structure and threshold when `x > 1`

Proofs of the deterministic frozen statements of [INC-P000] for the appendix "Upper bound when
`x > 1`" (`batch_structure_xsup` for Lemma `lem:structA`, `threshold_xsup` for Lemma `lem:thrA`),
along every run of HY on rewards in `[0, 1]`, with exactly the frozen types.

* `batch_structure_xsup`: (S1) and (S2) from `paced_service` under (R2) at `ℓ + 1`; (S3) from
  `HY.target_sub_le_imp` and `one_le_pullCount_of_run`, and `r_ℓ ∈ W_(ℓ+1)` from
  `HY.testKinf_reference`; (S4) from `HY.le_target_sub` and `HY.pseudoKinf_le_ofReal_log`.
* `threshold_xsup`: from (S3) of `batch_structure_xsup` at `ℓ - 1` and `HY.threshold_eq_of_forall`.
-/

@[expose] public section

open Learning
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, Lemma `lem:structA`] Along every run of HY on rewards in `[0, 1]`, for every
`ℓ ≥ ℓ_A - 4` (so (R2) holds at `ℓ + 1`): (S1) service in the paced phase and
`N_c(t_(ℓ+1)) ≥ n_{ℓ,c}(t_(ℓ+1)) - (K - 1)` for `c ≠ ĉ_ℓ`; (S2) the leader is pulled at least
`U_(ℓ+1)` times in the paced phase; (S3) every poorly sampled arm at `t_(ℓ+1)` was rejected at
`t_ℓ` with `N_c(t_(ℓ+1)) K̂_ℓ(c) ≥ (1 + ω_ℓ) x_ℓ² log t_(ℓ+1)`, and in particular
`r_ℓ ∈ W_(ℓ+1)`; (S4) if `μ̂_ℓ < 1`, every arm satisfies
`N_c(t_(ℓ+1)) ≥ U_(ℓ+1)` or `N_c(t_(ℓ+1)) κ(μ̂_ℓ) ≥ x_ℓ² log t_(ℓ+1)`. The hypotheses on the limit
`x`, the instance `ν`, the constants and the limits of `θ`, `γ` are not used (they enter only
through (R2) of `hlA`). -/
@[nolint unusedArguments]
theorem batch_structure_xsup {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (_hx : 1 < x) (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (_hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (_hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (_hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {ms Δ : ℝ} (_hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (_hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (_hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (_hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (_hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (_hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (_hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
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
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : lA - 4 ≤ ℓ)
    (L : α) (hL : L = Incognita.BatchedBandits.HY.leader w₀
      (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ))
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1))))
    (tgt : α → ℕ → ℕ) (htgt : ∀ c t, tgt c t = Incognita.BatchedBandits.HY.target w₀ thr (ωs ℓ)
      (g.ratio ℓ ^ 2) (Real.log t) (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)
      (g.netSize β (ℓ + 1)) c) :
    -- (S1)
    (∀ c, c ≠ L →
      (∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
        Learning.pullCount A c t ω ≤ max (Learning.pullCount A c (g.imedEnd θ ℓ) ω) (tgt c t)) ∧
      tgt c (g.t (ℓ + 1)) - (Fintype.card α - 1) ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω) ∧
    -- (S2)
    (g.netSize β (ℓ + 1) ≤
        Learning.pullCount A L (g.t (ℓ + 1)) ω - Learning.pullCount A L (g.imedEnd θ ℓ) ω ∧
      g.netSize β (ℓ + 1) ≤ 2 * Learning.pullCount A L (g.t (ℓ + 1)) ω) ∧
    -- (S3)
    (∀ c, ¬ g.netSize β (ℓ + 1) ≤ 2 * Learning.pullCount A c (g.t (ℓ + 1)) ω →
      c ≠ L ∧
      (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) c ∧
        ENNReal.ofReal thr ≤ (Learning.pullCount A c (g.t ℓ) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) c) ∧
      ENNReal.ofReal ((1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1))) ≤
        (Learning.pullCount A c (g.t (ℓ + 1)) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) c) ∧
    g.netSize β (ℓ + 1) ≤ 2 * Learning.pullCount A
      (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
        (g.netSize β ℓ)) (g.t (ℓ + 1)) ω ∧
    -- (S4)
    (Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
        (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ)) < 1 →
      ∀ c, (g.netSize β (ℓ + 1) : ℝ) ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω ∨
        g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω *
          Real.log (1 / (1 - Incognita.BatchedBandits.HY.pseudoMean w₀
            (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
              (g.netSize β ℓ))))) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨-, ⟨hact, hlong_r, hσU, -⟩, -⟩ := hlA (ℓ + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hact hlong_r hσU
  have hlong : Fintype.card α * (g.netSize β (ℓ + 1) + Fintype.card α) ≤
      g.t (ℓ + 1) - g.imedEnd θ ℓ := by
    have : ((Fintype.card α * (g.netSize β (ℓ + 1) + Fintype.card α) : ℕ) : ℝ) ≤
        ((g.t (ℓ + 1) - g.imedEnd θ ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hact.le]; push_cast; exact hlong_r
    exact_mod_cast this
  have hlong_B : (Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) +
      g.netSize β (ℓ + 1) ≤ g.t (ℓ + 1) - g.imedEnd θ ℓ := by
    refine le_trans ?_ hlong
    set U := g.netSize β (ℓ + 1)
    set K := Fintype.card α
    have hK1 : 1 ≤ K := by omega
    have h1 : U + K - 1 ≤ U + K := Nat.sub_le _ _
    calc (K - 1) * (U + K - 1) + U
        ≤ (K - 1) * (U + K) + (U + K) :=
          add_le_add (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
      _ = K * (U + K) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hK1]
  obtain ⟨hS1_raw, hS2_raw, hS3_raw⟩ := paced_service hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY
    hrun hℓ1 hact L hL thr hthr tgt htgt
  have hS1_end : ∀ c, c ≠ L →
      tgt c (g.t (ℓ + 1)) - (Fintype.card α - 1) ≤ pullCount A c (g.t (ℓ + 1)) ω :=
    (hS2_raw hσU (g.t (ℓ + 1)) hact le_rfl).2 (by omega)
  have hS2_sub : g.netSize β (ℓ + 1) ≤
      pullCount A L (g.t (ℓ + 1)) ω - pullCount A L (g.imedEnd θ ℓ) ω := by
    have := hS3_raw (g.t (ℓ + 1)) hact le_rfl
    omega
  have hS2_ws : g.netSize β (ℓ + 1) ≤ 2 * pullCount A L (g.t (ℓ + 1)) ω := by
    have := Nat.sub_le (pullCount A L (g.t (ℓ + 1)) ω) (pullCount A L (g.imedEnd θ ℓ) ω)
    omega
  have hN1_next : ∀ c, 1 ≤ pullCount A c (g.t (ℓ + 1)) ω :=
    one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (by omega)
  have hN1_curr : ∀ c, 1 ≤ pullCount A c (g.t ℓ) ω :=
    one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun hℓ1
  have hS3 : ∀ c, ¬ g.netSize β (ℓ + 1) ≤ 2 * pullCount A c (g.t (ℓ + 1)) ω →
      c ≠ L ∧
      (0 < HY.testKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) c ∧
        ENNReal.ofReal thr ≤ (pullCount A c (g.t ℓ) ω : ℝ≥0∞) *
          HY.testKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) c) ∧
      ENNReal.ofReal ((1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1))) ≤
        (pullCount A c (g.t (ℓ + 1)) ω : ℝ≥0∞) *
          HY.testKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) c := by
    intro c hc
    have hcL : c ≠ L := by rintro rfl; exact hc hS2_ws
    have hT := hS1_end c hcL
    rw [htgt] at hT
    have himp := HY.target_sub_le_imp _ _ _ _ c hT (by omega) (hN1_next c)
    rw [HY.count_history le_rfl] at himp
    exact ⟨hcL, himp⟩
  have href : g.netSize β (ℓ + 1) ≤ 2 * pullCount A
      (HY.reference w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)) (g.t (ℓ + 1)) ω := by
    by_contra hnot
    obtain ⟨-, ⟨hpos, -⟩, -⟩ := hS3 _ hnot
    have hw : 0 < (HY.count (history O A Y (g.t ℓ) ω) (g.t ℓ)
        (HY.reference w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)) : ℝ) + w₀ := by
      rw [HY.count_history le_rfl]
      have : (1 : ℝ) ≤ pullCount A
          (HY.reference w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)) (g.t ℓ) ω := by
        exact_mod_cast hN1_curr _
      linarith
    rw [HY.testKinf_reference (h := history O A Y (g.t ℓ) ω) hw₀ (fun i ↦ hY i) hw] at hpos
    exact lt_irrefl _ hpos
  refine ⟨fun c hc ↦ ⟨(hS1_raw c hc).1, hS1_end c hc⟩, ⟨hS2_sub, hS2_ws⟩, hS3, href,
    fun hμ c ↦ ?_⟩
  by_cases hcL : c = L
  · left
    rw [hcL]
    have := Nat.sub_le (pullCount A L (g.t (ℓ + 1)) ω) (pullCount A L (g.imedEnd θ ℓ) ω)
    exact_mod_cast (show g.netSize β (ℓ + 1) ≤ pullCount A L (g.t (ℓ + 1)) ω by omega)
  · set h := history O A Y (g.t ℓ) ω
    set μ := HY.pseudoMean w₀ h (g.t ℓ) (HY.reference w₀ h (g.t ℓ) (g.netSize β ℓ))
    have hfb : ∀ i, (h i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
    have hμ0 : 0 ≤ μ := HY.pseudoMean_nonneg hw₀ hfb _
    have hκ0 : 0 ≤ Real.log (1 / (1 - μ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hpos : 0 < (HY.count h (g.t ℓ) c : ℝ) + w₀ := by
      rw [HY.count_history le_rfl]
      have : (1 : ℝ) ≤ pullCount A c (g.t ℓ) ω := by exact_mod_cast hN1_curr c
      linarith
    have hκ : HY.testKinf w₀ h (g.t ℓ) (g.netSize β ℓ) c ≤
        ENNReal.ofReal (Real.log (1 / (1 - μ))) :=
      HY.pseudoKinf_le_ofReal_log hw₀ hμ hμ0 hfb hpos
    have hT := hS1_end c hcL
    rw [htgt] at hT
    rcases HY.le_target_sub (w₀ := w₀) (thr := thr) (ω' := ωs ℓ) (y := g.ratio ℓ ^ 2)
        (logt := Real.log (g.t (ℓ + 1))) h (g.t ℓ) (g.netSize β ℓ) (g.netSize β (ℓ + 1)) c hκ0 hκ
      with h1 | h2
    · left; exact_mod_cast h1.trans hT
    · right
      have hL0 : 0 ≤ Real.log (g.t (ℓ + 1)) := Real.log_natCast_nonneg _
      have hy0 : 0 ≤ g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) := mul_nonneg (sq_nonneg _) hL0
      have hω0 : 0 ≤ ωs ℓ := (hωs ℓ hℓ1).1.le
      calc g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1))
          ≤ (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log (g.t (ℓ + 1)) := by nlinarith
        _ ≤ ((HY.target w₀ thr (ωs ℓ) (g.ratio ℓ ^ 2) (Real.log (g.t (ℓ + 1))) h (g.t ℓ)
              (g.netSize β ℓ) (g.netSize β (ℓ + 1)) c - (Fintype.card α - 1) : ℕ) : ℝ) *
            Real.log (1 / (1 - μ)) := h2
        _ ≤ pullCount A c (g.t (ℓ + 1)) ω * Real.log (1 / (1 - μ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hκ0

/-- [INC-P000, Lemma `lem:thrA`] Along every run of HY on rewards in `[0, 1]`, for every
`ℓ ≥ ℓ_A - 3`: `Λ̂_ℓ = log t_ℓ` and `h_ℓ = (1 - γ_ℓ) x_(ℓ-1)² log t_ℓ`. From (S3) of
`batch_structure_xsup` at `ℓ - 1` and `HY.threshold_eq_of_forall`. The hypotheses on the limit
`x`, the instance `ν`, the constants and the limits of `θ`, `γ` are not used (they enter only
through (R2) of `hlA`). -/
@[nolint unusedArguments]
theorem threshold_xsup {α : Type*} [Fintype α] [DecidableEq α]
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
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : lA - 3 ≤ ℓ)
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1)))) :
    Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
        (g.netSize β (ℓ - 1)) = g.logEnd ℓ ∧
      thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 * g.logEnd ℓ := by
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hthr ⊢
  have hS3 := (batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν hms hΔ hθc
    hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (by omega : lA - 4 ≤ j) _ rfl _ rfl _
    (fun _ _ ↦ rfl)).2.2.1
  have hy : 0 < g.ratio j ^ 2 := pow_pos (zero_lt_one.trans_le (g.one_le_ratio j)) 2
  have hL : 0 ≤ g.logEnd (j + 1) := (g.logEnd_pos (by omega)).le
  have hΛ : HY.threshold w₀ (g.logEnd (j + 1)) (g.ratio j ^ 2)
      (history O A Y (g.t (j + 1)) ω) (g.t (j + 1)) (g.t j) (g.netSize β (j + 1))
      (g.netSize β j) = g.logEnd (j + 1) := by
    refine HY.threshold_eq_of_forall hL hy _ _ _ _ _ fun c hc _ ↦ ?_
    rw [HY.isWellSampled_history_iff_le_pullCount le_rfl] at hc
    obtain ⟨-, -, h⟩ := hS3 c hc
    rw [HY.count_history le_rfl, HY.testKinf_history (g.strictMono.monotone (Nat.le_succ j))]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have hω0 : 0 ≤ ωs j := (hωs j (by omega)).1.le
    have : g.ratio j ^ 2 * g.logEnd (j + 1) ≤ (1 + ωs j) * (g.ratio j ^ 2 * g.logEnd (j + 1)) :=
      le_mul_of_one_le_left (mul_nonneg hy.le hL) (by linarith)
    unfold Grid.logEnd at this ⊢
    linarith
  refine ⟨hΛ, ?_⟩
  rw [hthr, ite_eq_right (by omega : j + 1 ≠ 1), hΛ]

end Incognita.P000
