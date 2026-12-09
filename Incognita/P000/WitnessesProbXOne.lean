/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.WitnessesXOne
public import Incognita.P000.WitnessesStacks
public import Incognita.BatchedBandits.HY.Amb.Series

/-! # Joint satisfiability of the lemmas of P000 on the reward stacks when `x = 1`, continued

The continuation of `Incognita.P000.WitnessesXOne` for `lem:pullsC` (a run lemma, with the
hypotheses of `lem:optW`) and for the lemmas of the appendix "Upper bound when `x = 1`" that bound
probabilities of events on the reward stacks, `lem:controlC` and `lem:KCtail`. The instance is the
Dirac instance `(δ_(7/10), δ_(1/2))` of `Incognita.P000.stacks_xsup_satisfiable` on the grid `𝖲_2`
(ratios `→ 1`) with the setting of `hy_x_one_setting_satisfiable`; the random stacks are those of
`iid_stacks`.

## Main statements

* `stacks_prob_xone_satisfiable`: the hypotheses of `Incognita.Statements.P000.control_xone` and
  `Incognita.Statements.P000.divergence_tail_xone` hold together, with a rank `l4` having the
  property of `ℓ₄(ε)` (Definition `def:amb`, conditions (a)–(f), each from the lemmas of
  `Incognita.BatchedBandits.HY.Ranks.XOne`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits

namespace Incognita.P000

open Incognita.BatchedBandits Incognita.P006

/-- The hypotheses of `Incognita.Statements.P000.divergence_tail_xone` hold together, and with them
those of `Incognita.Statements.P000.control_xone` at the batch `j = l4 - 1` (`hl4₀` gives its
conditions `j ≥ ℓ₀(ε)`): the grid `𝖲_2` (ratios `→ 1`), `w₀ = 1`, `β = 2`, the default margins
`ω^dy`, `ϑ`, `γ`; the Dirac instance `(δ_(7/10), δ_(1/2))` (`a⋆ = true`, `a = false`, `Δ = 1/5`),
a tilt of Lemma `lem:theta` for `ν_false`, the constants of Definition `def:constC` and of Lemma
`lem:KCtail` given by their formulas, the accuracy `ε = ε₀ > 0`, `M_ε` and `n_ℓ` by their formulas;
the stacks of `iid_stacks` under `infinitePi (fun p ↦ ν p.1)`; the ranks `lW` (`exists_water_rank`),
`l10` (the proved `many_high_batches`, for the runs on LML's space of trajectories), and a rank `l4`
beyond them from which the conditions (a)–(f) of Definition `def:amb` hold (each holds for every
large batch: `Grid.eventually_netSize_bounds`, `Grid.eventually_mul_logEnd_le_netSize`,
`Grid.eventually_log_le_hyGamma_mul`, `Grid.eventually_le_hyGamma_mul_logEnd`,
`Grid.eventually_le_hyGamma_mul_netSize`, `γ_ℓ → 0`, `Grid.eventually_logEnd_le_four_mul` and
`mul_exp_neg_le_mul_exp_neg_of_le`). The other quantities of `control_xone` (`D'_ε`, `C_ε`, `R_ε`,
`r_ε`) are given by their defining equations, so any instance defines them. -/
lemma stacks_prob_xone_satisfiable :
    2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
      Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
      diracBandit ∈ unitBandits Bool ∧ gap diracBandit true = 0 ∧ 0 < gap diracBandit false ∧
      ((∃ c, 0 < gap diracBandit c ∧ gap diracBandit c = 1 / 5) ∧
        ∀ c, 0 < gap diracBandit c → 1 / 5 ≤ gap diracBandit c) ∧
      iIndepFun (fun (p : Bool × ℕ) (ω : Bool × ℕ → ℝ) ↦ ω p)
        (Measure.infinitePi fun p : Bool × ℕ ↦ diracBandit p.1) ∧
      (∀ c k, HasLaw (fun ω : Bool × ℕ → ℝ ↦ ω (c, k)) (diracBandit c)
        (Measure.infinitePi fun p : Bool × ℕ ↦ diracBandit p.1)) ∧
      ∃ (ms da θ cθ εθ cs ε₀ η₀ δ C0 yb ε adv Adv cdv Cdv cu : ℝ) (Me lW l10 l4 : ℕ)
        (n : ℕ → ℕ),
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
        δ = η₀ / (6 * (1 + 2 * η₀)) ∧
        C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)) ∧
        yb = ⨆ ℓ, seqTwo.ratio ℓ ^ 2 ∧ 0 < ε ∧ ε ≤ ε₀ ∧
        (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
          (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉ ∧
        (∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (seqTwo.t ℓ) /
          (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊) ∧
        adv = min (da / 128) 1 ∧
        Adv = 1 / 4 + (Real.log (1 / (1 - ms)) + Real.log (2 / adv)) / Real.log 16 ∧
        cdv = da ^ 2 / (2048 * Adv ^ 2) ∧ Cdv = 3 + 512 / (da * adv * (1 - ms)) ∧
        cu = (1 - δ) / (Real.log (1 / (1 - (ms + ε))) + 1) ∧
        -- the rank `ℓ_W`
        2 ≤ lW ∧
        (∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (seqTwo.t (j' - 1) : ℝ) ∧
          (seqTwo.netSize 2 j' : ℝ) + Fintype.card Bool ≤ seqTwo.t (j' - 1) ∧
          (Fintype.card Bool : ℝ) * seqTwo.t (j' - 1) ≤
            (seqTwo.t (j' - 1) : ℝ) ^ (1 + seqTwo.hyTheta (j' - 1)) - seqTwo.t (j' - 1) - 1) ∧
        -- the rank `ℓ_(1,0)(ε)`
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
        -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
        (max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
            (max (1 * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * 1)) ≤
              Real.log (seqTwo.t (l4 - 1)) ∧
          (∀ j' : ℕ, l4 - 1 ≤ j' →
            (1 + seqTwo.hyOmega (j' - 1)) * seqTwo.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
          lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1) ∧
        -- and (a)–(f) at every `ℓ' ≥ l4`
        ∀ ℓ' : ℕ, l4 ≤ ℓ' →
          (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
            (seqTwo.netSize 2 (j - 1) : ℝ) / 2 ≤ (seqTwo.t j : ℝ) ^ (1 - δ) ∧
            (1 + η₀) * Real.log (seqTwo.t j) / (2 * ε ^ 2) ≤ (seqTwo.netSize 2 (j - 1) : ℝ) / 2 ∧
            2 * 1 ≤ ε * seqTwo.netSize 2 (j - 1) ∧
            (Fintype.card Bool : ℝ) * seqTwo.netSize 2 (j - 1) ≤ seqTwo.t (j - 1)) ∧
          yb * Real.log (seqTwo.t ℓ') ≤ (seqTwo.netSize 2 ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
          Real.exp 1 ≤ (n ℓ' : ℝ) ∧
          16 * yb / (seqTwo.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
          1 * Real.log (1 / (1 - (ms + ε))) ≤ seqTwo.hyGamma ℓ' * da / 32 * n ℓ' ∧
          2 * 1 / seqTwo.netSize 2 ℓ' ≤ seqTwo.hyGamma ℓ' * da * (1 - ms) / 64 ∧
          2 * (seqTwo.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
          16 ≤ Real.log (seqTwo.t ℓ') ∧
          Real.log (seqTwo.t ℓ') / 4 ≤ Real.log (seqTwo.t (ℓ' - 2)) ∧
          AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card Bool / (1 - Real.exp (-(2 * ε ^ 2))) +
              2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
            (Set.Ici (Real.log (seqTwo.t ℓ'))) := by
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
  obtain ⟨-, -, hc, hd⟩ := constants_xone (ν := diracBandit) (a := false) two_le_card_bool seqTwo
    tendsto_ratio_seqTwo zero_le_one hν hgf rfl dirac_min_gap rfl hθ rfl rfl rfl rfl rfl rfl rfl
    hε₀0 le_rfl
  obtain ⟨-, -, -, hη₀0', hδ0', hδ12', -⟩ := hd
  obtain ⟨-, h2ε', -, -, -, hmsε', -⟩ := hc
  have h2ε : 2 * ε₀ < ms := h2ε'
  have hmsε : ms + ε₀ < 1 := hmsε'
  have hη₀0 : 0 < η₀ := hη₀0'
  have hδ0 : 0 < δ := hδ0'
  have hδ12 : δ < 1 / 12 := hδ12'
  set ε := ε₀ with hε
  have hms0 : 0 < ms := by linarith
  -- `κ(m⋆ + ε) ≥ 0`, `C₀ ≥ 0`, `ȳ ≥ 0`
  set κ := Real.log (1 / (1 - (ms + ε))) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (one_le_one_div (by linarith) (by linarith))
  set C0 := (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)) with hC0
  have hC00 : 0 ≤ C0 := mul_nonneg (by linarith) (Real.exp_pos _).le
  set yb := ⨆ ℓ, seqTwo.ratio ℓ ^ 2 with hyb
  have hyb0 : 0 ≤ yb := Real.iSup_nonneg fun _ ↦ sq_nonneg _
  set c₀ := (1 - δ) / (κ + 1) with hc₀
  have hc₀0 : 0 < c₀ := div_pos (by linarith) (by linarith)
  set n : ℕ → ℕ := fun ℓ ↦ ⌈(1 - δ) * Real.log (seqTwo.t ℓ) / (κ + 1)⌉₊ with hn
  have hcL : ∀ ℓ, c₀ * seqTwo.logEnd ℓ = (1 - δ) * Real.log (seqTwo.t ℓ) / (κ + 1) := fun ℓ ↦ by
    rw [hc₀, div_mul_eq_mul_div]
    rfl
  have hnc : ∀ ℓ, c₀ * seqTwo.logEnd ℓ ≤ n ℓ := fun ℓ ↦ by
    rw [hcL]
    exact Nat.le_ceil _
  have hnc' : ∀ ℓ, 1 ≤ c₀ * seqTwo.logEnd ℓ → (n ℓ : ℝ) ≤ 2 * (c₀ * seqTwo.logEnd ℓ) := fun ℓ h ↦ by
    rw [hcL] at h ⊢
    have := Nat.ceil_lt_add_one (show 0 ≤ (1 - δ) * Real.log (seqTwo.t ℓ) / (κ + 1) by linarith)
    change ((⌈(1 - δ) * Real.log (seqTwo.t ℓ) / (κ + 1)⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  set M : ℤ := max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
    (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉ with hM
  have hMe : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg (zero_le_one.trans (le_max_left _ _))
  -- the ranks `ℓ_W`, `ℓ_(1,0)`
  obtain ⟨lW, hlW, hW⟩ := exists_water_rank seqTwo 2
  obtain ⟨l10, hl10⟩ := many_high_batches (Ω := ℕ → Unit × Bool × ℝ) two_le_card_bool seqTwo
    tendsto_ratio_seqTwo le_rfl δ hδ0 (by linarith) (M.toNat + Fintype.card Bool + 2)
  -- the conditions of `ℓ₀(ε)`
  have e1 : ∀ᶠ j in Filter.atTop, max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
      (max (1 * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * 1)) ≤ Real.log (seqTwo.t j) :=
    seqTwo.tendsto_logEnd_atTop.eventually_ge_atTop _
  have hlim : Filter.Tendsto (fun n ↦ (1 + seqTwo.hyOmega n) * seqTwo.ratio n ^ 2)
      Filter.atTop (nhds ((1 + 0) * 1 ^ 2)) :=
    (tendsto_const_nhds.add seqTwo.tendsto_hyOmega).mul (tendsto_ratio_seqTwo.pow 2)
  have e2 : ∀ᶠ n in Filter.atTop, (1 + seqTwo.hyOmega n) * seqTwo.ratio n ^ 2 ≤ 1 + ε :=
    hlim.eventually (Iic_mem_nhds (by linarith))
  -- the conditions (a)–(f) of `ℓ₄(ε)`
  have hlimγ : Filter.Tendsto (fun ℓ ↦ 2 * (seqTwo.hyGamma ℓ * da * (1 - ms) / 64))
      Filter.atTop (nhds (2 * (0 * da * (1 - ms) / 64))) :=
    (((seqTwo.tendsto_hyGamma.mul_const da).mul_const (1 - ms)).div_const 64).const_mul 2
  have hmin : 0 < min ε (min ms (1 - ms)) := lt_min hε₀0 (lt_min hms0 (by linarith))
  have e3 := (seqTwo.eventually_netSize_bounds tendsto_ratio_seqTwo one_lt_two
      (by linarith : δ < 1) ((1 + η₀) / ε ^ 2) (2 / ε) 2).and
    ((seqTwo.eventually_mul_logEnd_le_netSize tendsto_ratio_seqTwo one_lt_two
      (C := 16 * yb / ε ^ 2) (by positivity)).and
    ((seqTwo.eventually_log_le_hyGamma_mul hc₀0 one_pos 0).and
    ((seqTwo.eventually_log_le_hyGamma_mul (c := 2 * c₀) (c' := ε ^ 2 / 2) (by positivity)
      (by positivity) (16 * yb)).and
    ((seqTwo.eventually_le_hyGamma_mul_logEnd (c := da / 32 * c₀) (by positivity) (1 * κ)).and
    ((seqTwo.eventually_le_hyGamma_mul_netSize tendsto_ratio_seqTwo one_lt_two
      (c := da * (1 - ms) / 64) (div_pos (mul_pos hda0 (by linarith)) (by norm_num)) (2 * 1)).and
    ((hlimγ.eventually
      (Iic_mem_nhds (by rw [zero_mul, zero_mul, zero_div, mul_zero]; exact hmin))).and
    ((seqTwo.tendsto_logEnd_atTop.eventually_ge_atTop (max 16 (4 / (1 + η₀)))).and
    (seqTwo.eventually_logEnd_le_four_mul tendsto_ratio_seqTwo))))))))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp e1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp e2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp e3
  set l4 := N₁ + N₂ + N + lW + l10 + 3 with hl4
  -- the constants of the condition (f)
  have hP₀ : 0 ≤ 2 * (Fintype.card Bool : ℝ) / (1 - Real.exp (-(2 * ε ^ 2))) :=
    div_nonneg (by positivity)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ε])))
  refine ⟨two_le_card_bool, tendsto_ratio_seqTwo, zero_le_one, le_rfl,
    fun ℓ _ ↦ seqTwo.hyOmega_mem ℓ, fun _ _ hℓ hℓℓ' ↦ seqTwo.hyOmega_anti hℓ hℓℓ',
    seqTwo.tendsto_hyOmega, hν, hgapt, hgf, hgapf ▸ dirac_min_gap,
    (iid_stacks diracBandit).1, (iid_stacks diracBandit).2, ms, da, θ, cθ, εθ, cs, ε₀, η₀, δ, C0,
    yb, ε, min (da / 128) 1, 1 / 4 + (Real.log (1 / (1 - ms)) +
      Real.log (2 / min (da / 128) 1)) / Real.log 16, _, _, _, M.toNat, lW, l10, l4, n,
    rfl, rfl, hθ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hε₀0, le_rfl, hMe, fun _ ↦ rfl, rfl,
    rfl, rfl, rfl, rfl, hlW, hW,
    fun w₀' ωs' hw₀' hωs' hanti hlim' O' A' Y' ω' hY' hrun' L hL ↦
      hl10 w₀' ωs' hw₀' hωs' hanti hlim' O' A' Y' ω' hY' hrun' L hL,
    ⟨hN₁ (l4 - 1) (by omega), fun j' hj' ↦ hN₂ (j' - 1) (by omega), by omega, by omega⟩,
    fun ℓ' hℓ' ↦ ?_⟩
  obtain ⟨-, hb, ⟨-, hc1⟩, ⟨hc2, -⟩, hd1, hd2, hd3, he1, he2⟩ := hN ℓ' (by omega)
  have hL16 : 16 ≤ seqTwo.logEnd ℓ' := (le_max_left _ _).trans he1
  have hγ0 : 0 < seqTwo.hyGamma ℓ' := (seqTwo.hyGamma_mem ℓ').1
  have hcL1 : 1 ≤ c₀ * seqTwo.logEnd ℓ' :=
    le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hc1
  have hn1 : Real.exp 1 ≤ (n ℓ' : ℝ) := hc1.trans (hnc ℓ')
  have hlogn : 0 < Real.log (n ℓ') :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hn1)
  refine ⟨fun j hj1 hj2 ↦ ?_, ?_, hn1, ?_, ?_, ?_, hd3, hL16, ?_, ?_⟩
  · -- (a)
    obtain ⟨hU₁, hU₂, hU₃, hU₄⟩ := (hN j (by omega)).1
    have ht0 : (0 : ℝ) < seqTwo.t j := by exact_mod_cast seqTwo.t_pos (by omega : 1 ≤ j)
    refine ⟨?_, ?_, ?_, by simpa using hU₄⟩
    · rw [Real.rpow_def_of_pos ht0, mul_comm]
      exact (div_le_iff₀ two_pos).mpr (by rw [mul_comm]; exact hU₁)
    · have hε2 : 0 < ε ^ 2 := by positivity
      rw [show (1 + η₀) * Real.log (seqTwo.t j) / (2 * ε ^ 2) =
        (1 + η₀) / ε ^ 2 * seqTwo.logEnd j / 2 by rw [Grid.logEnd]; field_simp]
      exact div_le_div_of_nonneg_right hU₂ two_pos.le
    · rw [div_le_iff₀' hε₀0] at hU₃
      linarith
  · -- (b)
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ ε ^ 2 / 16)
    have hε2 : ε ^ 2 ≠ 0 := by positivity
    calc yb * Real.log (seqTwo.t ℓ') = 16 * yb / ε ^ 2 * seqTwo.logEnd ℓ' * (ε ^ 2 / 16) := by
          rw [Grid.logEnd]; field_simp
      _ ≤ seqTwo.netSize 2 ℓ' * (ε ^ 2 / 16) := h
      _ = (seqTwo.netSize 2 ℓ' : ℝ) / 2 * (ε ^ 2 / 8) := by ring
  · -- (c)
    have hlogle : Real.log (n ℓ') ≤ Real.log (2 * c₀ * seqTwo.logEnd ℓ') :=
      Real.log_le_log ((Real.exp_pos 1).trans_le hn1) (by rw [mul_assoc]; exact hnc' ℓ' hcL1)
    have hkey : 16 * yb * Real.log (n ℓ') ≤ (n ℓ' : ℝ) * (seqTwo.hyGamma ℓ' * ε ^ 2) := by
      calc 16 * yb * Real.log (n ℓ') ≤ 16 * yb * Real.log (2 * c₀ * seqTwo.logEnd ℓ') :=
            mul_le_mul_of_nonneg_left hlogle (by positivity)
        _ ≤ seqTwo.hyGamma ℓ' * (ε ^ 2 / 2) * (2 * c₀ * seqTwo.logEnd ℓ') := hc2
        _ = c₀ * seqTwo.logEnd ℓ' * (seqTwo.hyGamma ℓ' * ε ^ 2) := by ring
        _ ≤ (n ℓ' : ℝ) * (seqTwo.hyGamma ℓ' * ε ^ 2) :=
            mul_le_mul_of_nonneg_right (hnc ℓ') (by positivity)
    rw [div_le_div_iff₀ (by positivity) hlogn]
    exact hkey
  · -- (d), first part
    calc 1 * Real.log (1 / (1 - (ms + ε))) ≤
          seqTwo.hyGamma ℓ' * (da / 32 * c₀ * seqTwo.logEnd ℓ') := hd1
      _ = seqTwo.hyGamma ℓ' * da / 32 * (c₀ * seqTwo.logEnd ℓ') := by ring
      _ ≤ seqTwo.hyGamma ℓ' * da / 32 * n ℓ' :=
          mul_le_mul_of_nonneg_left (hnc ℓ') (by positivity)
  · -- (d), second part
    have hU0 : (0 : ℝ) < seqTwo.netSize 2 ℓ' := by
      by_contra h
      have h0 : (seqTwo.netSize 2 ℓ' : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
      rw [h0, mul_zero, mul_zero] at hd2
      norm_num at hd2
    rw [div_le_iff₀ hU0]
    calc (2 * 1 : ℝ) ≤ seqTwo.hyGamma ℓ' * (da * (1 - ms) / 64 * seqTwo.netSize 2 ℓ') := hd2
      _ = seqTwo.hyGamma ℓ' * da * (1 - ms) / 64 * seqTwo.netSize 2 ℓ' := by ring
  · -- (e), second part
    have : seqTwo.logEnd ℓ' ≤ 4 * seqTwo.logEnd (ℓ' - 2) := he2
    rw [Grid.logEnd, Grid.logEnd] at this
    linarith
  · -- (f)
    intro y hy y' _ hyy
    exact mul_exp_neg_le_mul_exp_neg_of_le hP₀ (by positivity) (by linarith)
      (((le_max_right _ _).trans he1).trans hy) hyy

/-- `Incognita.Statements.P000.pulls_xone`: `stacks_xone_satisfiable` (its hypotheses are those of
`opt_well_sampled_xone`; the threshold `h_(j-1)`, `ȳ` and `D'_ε` are given by their defining
equations, so any instance defines them). -/
alias pulls_xone_satisfiable := stacks_xone_satisfiable

/-- `Incognita.Statements.P000.control_xone`: `stacks_prob_xone_satisfiable`, at the batch
`j = l4 - 1`. -/
alias control_xone_satisfiable := stacks_prob_xone_satisfiable

/-- `Incognita.Statements.P000.divergence_tail_xone`: `stacks_prob_xone_satisfiable`. -/
alias divergence_tail_xone_satisfiable := stacks_prob_xone_satisfiable

end Incognita.P000
