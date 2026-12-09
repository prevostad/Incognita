/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Constants
public import Incognita.P000.WaterLevel
public import Incognita.BatchedBandits.HY.Ranks.XOne
public import Incognita.BatchedBandits.StackEventsXOne

/-! # Joint satisfiability of the run lemmas of P000 on the reward stacks when `x = 1`

The continuation of `Incognita.P000.Witnesses` for the frozen statements of the appendix "Upper
bound when `x = 1`" that read the reward stacks along a run of HY: `lem:goodhigh`, `lem:fewC`,
`lem:logcountC`, `lem:optW`. The instance is the Dirac instance `(δ_(7/10), δ_(1/2))` of
`Incognita.P000.stacks_xsup_satisfiable`, with its constant stacks `X c k = m_c`, on the grid
`𝖲_2` (ratios `→ 1`) with the setting of `hy_x_one_setting_satisfiable`.

## Main statements

* `stacks_xone_satisfiable`: the hypotheses of `Incognita.Statements.P000.good_high_batches_xone`,
  `few_observations_xone`, `log_count_xone` and `opt_well_sampled_xone` hold together.
* `const_not_mem_optExplored`, `const_not_mem_exploredClimbs`: exclusions for the events
  `EvC.optExplored` and `EvC.exploredClimbs` (the constant stacks are in neither).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits

namespace Incognita.P000

open Incognita.BatchedBandits Incognita.P006

/-- The hypotheses of `Incognita.Statements.P000.good_high_batches_xone`, `few_observations_xone`,
`log_count_xone` and `opt_well_sampled_xone` hold together: the grid `𝖲_2` (ratios `→ 1`),
`w₀ = 1`, `β = 2`, the default margins `ω^dy`, `ϑ`, `γ`; the Dirac instance
`(δ_(7/10), δ_(1/2))` (`a⋆ = true`, `a = false`, `Δ = 1/5`), a tilt of Lemma `lem:theta` for
`ν_false` (`exists_tilt_of_gap_pos`), the constants of Definition `def:constC` given by their
formulas (`ε₀ > 0`, and `η₀ > 0`, `0 < δ < 1/12` by the proved `constants_xone`(d)), the accuracy
`ε = ε₀` and `M_ε` by its formula; the ranks: `lW` from `exists_water_rank`, `l10` from the proved
`many_high_batches` (for `g = δ`, `m' = M_ε + K + 2`, on the sample space of the run), and a batch
`j` beyond them where the condition of Lemma `lem:constC`(a) holds (`log t_j → ∞`), where
`(1 + ω_(j'-1)) x_(j'-1)² ≤ 1 + ε` for every `j' ≥ j` (`ω → 0`, `x → 1`), and where the four
conditions of Lemma `lem:optW` on `U_(j-1)` hold (`Grid.eventually_netSize_bounds`); the constant
stacks `X c k = m_c` (values in `[0, 1]`), and a run of HY whose rewards are read on them. The sets
`S_hi,j`, `S_go,j` of `good_high_batches_xone` are given by their defining equations. -/
lemma stacks_xone_satisfiable :
    2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
      Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
      diracBandit ∈ unitBandits Bool ∧ gap diracBandit true = 0 ∧ 0 < gap diracBandit false ∧
      ((∃ c, 0 < gap diracBandit c ∧ gap diracBandit c = 1 / 5) ∧
        ∀ c, 0 < gap diracBandit c → 1 / 5 ≤ gap diracBandit c) ∧
      (∀ c (k : ℕ), (fun c (_ : ℕ) ↦ diracMean c) c k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ (ms da θ cθ εθ cs ε₀ η₀ δ ε : ℝ) (Me lW l10 j : ℕ),
        ms = ⨆ b, ∫ y, id y ∂(diracBandit b) ∧
        da = (dInf unitLaws (diracBandit false) ms).toReal ∧
        (0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(diracBandit false) < 1 ∧
          ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(diracBandit false) < 1 - ms) ∧
        cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(diracBandit false)))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(diracBandit false))) ∧
        εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))) ∧
        cs = (2 - ms) / (1 - ms) ∧ ε₀ = min (min (1 / 5 / 5) εθ) (da / (4 * cs)) ∧
        η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
          ((ms - (ms - 1 / 5) - ε₀) / (2 * (ms - 1 / 5 + ε₀))) ∧
        δ = η₀ / (6 * (1 + 2 * η₀)) ∧ 0 < ε ∧ ε ≤ ε₀ ∧
        (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
          (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉ ∧
        -- `j ≥ ℓ₀'(ε)`
        max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
          (max (1 * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * 1)) ≤ Real.log (seqTwo.t j) ∧
        -- `j ≥ ℓ_y(ε)`
        (∀ j' : ℕ, j ≤ j' →
          (1 + seqTwo.hyOmega (j' - 1)) * seqTwo.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
        -- `j ≥ ℓ_W`
        2 ≤ lW ∧
        (∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (seqTwo.t (j' - 1) : ℝ) ∧
          (seqTwo.netSize 2 j' : ℝ) + Fintype.card Bool ≤ seqTwo.t (j' - 1) ∧
          (Fintype.card Bool : ℝ) * seqTwo.t (j' - 1) ≤
            (seqTwo.t (j' - 1) : ℝ) ^ (1 + seqTwo.hyTheta (j' - 1)) - seqTwo.t (j' - 1) - 1) ∧
        lW ≤ j ∧
        -- `j ≥ ℓ_(1,0)(ε)`
        (∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
          (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
          ∀ (O' : ℕ → (ℕ → Unit × Bool × ℝ) → Unit) (A' : ℕ → (ℕ → Unit × Bool × ℝ) → Bool)
            (Y' : ℕ → (ℕ → Unit × Bool × ℝ) → ℝ) (ω' : ℕ → Unit × Bool × ℝ),
          (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
          (∀ n, A' n ω' = HY.next w₀' 2 ωs' seqTwo.hyTheta seqTwo.hyGamma seqTwo n
            (history O' A' Y' n ω')) →
          ∀ L : ℕ, l10 ≤ L →
            Me + Fintype.card Bool + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
              (((1 - δ) * Real.log (seqTwo.t L) : ℝ) : EReal) ≤
                ⨅ c, ((((pullCount A' c (seqTwo.t i) ω' : ENNReal) *
                    HY.imedKinf w₀' (history O' A' Y' (seqTwo.t (i - 1)) ω') (seqTwo.t (i - 1)) c /
                    ENNReal.ofReal (seqTwo.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
                  ((Real.log (pullCount A' c (seqTwo.t i) ω') : ℝ) : EReal))).card) ∧
        l10 ≤ j ∧
        -- the conditions of `lem:optW` on `U_(j-1)`
        (seqTwo.netSize 2 (j - 1) : ℝ) / 2 ≤ (seqTwo.t j : ℝ) ^ (1 - δ) ∧
        (1 + η₀) * Real.log (seqTwo.t j) / (2 * ε ^ 2) ≤ (seqTwo.netSize 2 (j - 1) : ℝ) / 2 ∧
        2 * 1 ≤ ε * seqTwo.netSize 2 (j - 1) ∧
        (Fintype.card Bool : ℝ) * seqTwo.netSize 2 (j - 1) ≤ seqTwo.t (j - 1) ∧
        -- a run of HY on the stacks
        ∃ ω : ℕ → Unit × Bool × ℝ,
          (∀ n, IT.feedback n ω = (fun c (_ : ℕ) ↦ diracMean c) (IT.action n ω)
            (pullCount IT.action (IT.action n ω) n ω)) ∧
          ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
            (history IT.obs IT.action IT.feedback n ω) := by
  have hν := diracBandit_mem
  have hgapf : gap diracBandit false = 1 / 5 := by rw [gap_diracBandit]; norm_num [diracMean]
  have hgapt : gap diracBandit true = 0 := by rw [gap_diracBandit]; norm_num [diracMean]
  have hgf : 0 < gap diracBandit false := by rw [hgapf]; norm_num
  set ms := ⨆ b, ∫ y, id y ∂(diracBandit b) with hms
  have hm1 : ms < 1 := iSup_lt_one hν
  obtain ⟨θ, hθ, -, hεθ0⟩ := exists_tilt_of_gap_pos hν rfl hgf
  set cθ := 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(diracBandit false)))
    (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(diracBandit false))) with hcθ
  set εθ := min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))) with hεθ
  set da := (dInf unitLaws (diracBandit false) ms).toReal with hda
  have hda0 : 0 < da := toReal_dInf_pos hν hgf
  set cs := (2 - ms) / (1 - ms) with hcs
  set ε₀ := min (min ((1 : ℝ) / 5 / 5) εθ) (da / (4 * cs)) with hε₀
  have hε₀0 : 0 < ε₀ :=
    lt_min (lt_min (by norm_num) hεθ0)
      (div_pos hda0 (mul_pos (by norm_num) (div_pos (by linarith) (by linarith))))
  set η₀ := min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
    ((ms - (ms - 1 / 5) - ε₀) / (2 * (ms - 1 / 5 + ε₀))) with hη₀
  set δ := η₀ / (6 * (1 + 2 * η₀)) with hδ
  obtain ⟨-, -, -, hd⟩ := constants_xone (ν := diracBandit) (a := false) two_le_card_bool seqTwo
    tendsto_ratio_seqTwo zero_le_one hν hgf rfl dirac_min_gap rfl hθ rfl rfl rfl rfl rfl rfl rfl
    hε₀0 le_rfl
  obtain ⟨-, -, -, hη₀0', hδ0', hδ12', -⟩ := hd
  have hδ0 : 0 < δ := hδ0'
  have hδ12 : δ < 1 / 12 := hδ12'
  set ε := ε₀ with hε
  set M : ℤ := max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
    (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉ with hM
  have hMe : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg (zero_le_one.trans (le_max_left _ _))
  -- the ranks
  obtain ⟨lW, hlW, hW⟩ := exists_water_rank seqTwo 2
  obtain ⟨l10, hl10⟩ := many_high_batches (Ω := ℕ → Unit × Bool × ℝ) two_le_card_bool seqTwo
    tendsto_ratio_seqTwo le_rfl δ hδ0 (by linarith) (M.toNat + Fintype.card Bool + 2)
  have e1 : ∀ᶠ j in Filter.atTop, max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
      (max (1 * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * 1)) ≤ Real.log (seqTwo.t j) :=
    seqTwo.tendsto_logEnd_atTop.eventually_ge_atTop _
  have hlim : Filter.Tendsto (fun n ↦ (1 + seqTwo.hyOmega n) * seqTwo.ratio n ^ 2)
      Filter.atTop (nhds ((1 + 0) * 1 ^ 2)) :=
    (tendsto_const_nhds.add seqTwo.tendsto_hyOmega).mul (tendsto_ratio_seqTwo.pow 2)
  have e2 : ∀ᶠ n in Filter.atTop, (1 + seqTwo.hyOmega n) * seqTwo.ratio n ^ 2 ≤ 1 + ε :=
    hlim.eventually (Iic_mem_nhds (by linarith))
  have e3 := seqTwo.eventually_netSize_bounds tendsto_ratio_seqTwo one_lt_two
    (by linarith : δ < 1) ((1 + η₀) / ε ^ 2) (2 / ε) 2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp e1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp e2
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp e3
  set j := N₁ + N₂ + N₃ + lW + l10 + 2 with hj
  obtain ⟨hU₁, hU₂, hU₃, hU₄⟩ := hN₃ j (by omega)
  have ht0 : (0 : ℝ) < seqTwo.t j := by exact_mod_cast seqTwo.t_pos (by omega : 1 ≤ j)
  -- a run of HY on the constant stacks
  obtain ⟨ω, hω1, hω2⟩ : ∃ ω : ℕ → Unit × Bool × ℝ,
      (∀ n, IT.feedback n ω = diracMean (IT.action n ω)) ∧
      ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
        (history IT.obs IT.action IT.feedback n ω) :=
    ((IT.isAlgEnvSeq_trajMeasure
      (hyAlg 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo)
      (Environment.ofSeq (fun _ ↦ ()) (fun _ ↦ diracMean) fun _ ↦ measurable_of_countable _)
      ).feedback_ofSeq_ae_all_eq.and (hyAlg_ae_action_eq _ _ _ _ _ _ _)).exists
  refine ⟨two_le_card_bool, tendsto_ratio_seqTwo, zero_le_one, le_rfl,
    fun ℓ _ ↦ seqTwo.hyOmega_mem ℓ, fun _ _ hℓ hℓℓ' ↦ seqTwo.hyOmega_anti hℓ hℓℓ',
    seqTwo.tendsto_hyOmega, hν, hgapt, hgf, hgapf ▸ dirac_min_gap,
    fun c _ ↦ by cases c <;> norm_num [diracMean], ms, da, θ, cθ, εθ, cs, ε₀, η₀, δ, ε,
    M.toNat, lW, l10, j, rfl, rfl, hθ, rfl, rfl, rfl, rfl, rfl, rfl, hε₀0, le_rfl, hMe,
    hN₁ j (by omega), fun j' hj' ↦ hN₂ (j' - 1) (by omega), hlW, hW, by omega,
    fun w₀' ωs' hw₀' hωs' hanti hlim' O' A' Y' ω' hY' hrun' L hL ↦
      hl10 w₀' ωs' hw₀' hωs' hanti hlim' O' A' Y' ω' hY' hrun' L hL, by omega, ?_, ?_, ?_, ?_,
    ω, hω1, hω2⟩
  · rw [Real.rpow_def_of_pos ht0, mul_comm]
    exact (div_le_iff₀ two_pos).mpr (by rw [mul_comm]; exact hU₁)
  · have hε2 : 0 < ε ^ 2 := by positivity
    rw [show (1 + η₀) * Real.log (seqTwo.t j) / (2 * ε ^ 2) =
      (1 + η₀) / ε ^ 2 * seqTwo.logEnd j / 2 by rw [Grid.logEnd]; field_simp]
    exact div_le_div_of_nonneg_right hU₂ two_pos.le
  · rw [div_le_iff₀' hε₀0] at hU₃
    linarith
  · simpa using hU₄

/-- **Exclusion** for `EvC.optExplored`: the constant stacks `X c k = m_c` of the Dirac instance
are not in `𝒱⋆` at a positive level `z`, for the optimal arm `true` and a level `r < 7/10`: the
empirical law of its stack is `δ_(7/10)`, whose divergence below its own mean is `0`. -/
lemma const_not_mem_optExplored {r z u : ℝ} (hr : r < 7 / 10) (hz : 0 < z) :
    (fun c (_ : ℕ) ↦ diracMean c) ∉ EvC.optExplored true r z u := by
  rintro ⟨n, hn, -, hle⟩
  rw [inv_smul_sum_dirac_const hn] at hle
  have h0 : dInf unitLaws (Measure.dirac (diracMean true)) r = 0 :=
    le_antisymm ((dInf_le (dirac_mem_unitLaws (by norm_num [diracMean]))
      (by rw [integral_dirac]; norm_num [diracMean]; linarith)).trans
        (InformationTheory.klDiv_self _).le) zero_le
  rw [h0, mul_zero] at hle
  exact (ENNReal.ofReal_pos.2 hz).ne' (le_antisymm hle zero_le)

/-- **Exclusion** for `EvC.exploredClimbs`: the constant stacks of the Dirac instance are not in
`𝒱^a` for the sub-optimal arm `false` when `3ε < 1/5`: the means of its stack are `1/2`, below
`7/10 - 3ε`. -/
lemma const_not_mem_exploredClimbs {ε z u : ℝ} (hε : 3 * ε < 1 / 5) :
    (fun c (_ : ℕ) ↦ diracMean c) ∉ EvC.exploredClimbs false (7 / 10) ε z u := by
  rintro ⟨n, n', hn, hnn', -, -, hm⟩
  rw [sum_const_div (hn.trans hnn')] at hm
  norm_num [diracMean] at hm
  linarith

/-- `Incognita.Statements.P000.good_high_batches_xone`: `stacks_xone_satisfiable`. -/
alias good_high_batches_xone_satisfiable := stacks_xone_satisfiable

/-- `Incognita.Statements.P000.few_observations_xone`: `stacks_xone_satisfiable`. -/
alias few_observations_xone_satisfiable := stacks_xone_satisfiable

/-- `Incognita.Statements.P000.log_count_xone`: `stacks_xone_satisfiable`. -/
alias log_count_xone_satisfiable := stacks_xone_satisfiable

/-- `Incognita.Statements.P000.opt_well_sampled_xone`: `stacks_xone_satisfiable`, with its four
conditions on `U_(j-1)`. -/
alias opt_well_sampled_xone_satisfiable := stacks_xone_satisfiable

end Incognita.P000
