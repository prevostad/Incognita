/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf.Dual
public import Incognita.BatchedBandits.KInf.Shift

/-! # P000: the divergence `𝒦_inf`

Proofs of the frozen statements of [INC-P000] on `𝒦_inf(G, μ) = dInf unitLaws G μ` for a law `G`
on `[0, 1]`, with exactly the frozen types:

* `kinf_eq_iInf_klDiv` (Lemma `lem:primal`), from the equality of the primal and dual formulas
  `dInf_unitLaws_eq_iSup_dual` (competitors of mean `> μ`), and the shift of the level
  `dInf_unitLaws_le_add`, which lets the competitors of mean `= μ` in;
* `kinf_properties` (Lemma `lem:kinf`), from the bounds of `Incognita.BatchedBandits.KInf` and
  `KInf.Shift`, Pinsker's inequality for the Bernoulli laws (LMLExplore's
  `ofReal_two_mul_sq_le_klBer`) and the scaling inequality `log_le_log_one_sub_mul`.
-/

@[expose] public section

open MeasureTheory InformationTheory LMLExplore LMLExplore.Bandits Incognita.BatchedBandits
open scoped ENNReal NNReal

namespace Incognita.P000

/-- The range `[0, 1/(1-μ))` of the dual variable, written `0 ≤ λ ∧ λ (1 - μ) < 1`. -/
lemma Ico_one_div_eq {μ : ℝ} (hμ1 : μ < 1) :
    Set.Ico (0 : ℝ) (1 / (1 - μ)) = {lam : ℝ | 0 ≤ lam ∧ lam * (1 - μ) < 1} := by
  ext lam
  rw [Set.mem_Ico, lt_div_iff₀ (by linarith)]
  rfl

/-- `𝒦_inf(G, μ)` is at most `KL(G, H)` for every law `H` on `[0, 1]` of mean `≥ μ` (not only
`> μ`, the competitors of `dInf`): `H` is a competitor at every level `μ - δ`, and
`𝒦_inf(G, μ) ≤ 𝒦_inf(G, μ - δ) + δ / (1 - μ)` (`dInf_unitLaws_le_add`). -/
lemma dInf_unitLaws_le_klDiv_of_le {G H : Measure ℝ} (hG : G ∈ unitLaws) (hH : H ∈ unitLaws)
    {μ : ℝ} (hμ1 : μ < 1) (hm : μ ≤ ∫ x, x ∂H) : dInf unitLaws G μ ≤ klDiv G H := by
  have h1μ : 0 < 1 - μ := by linarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := hε
  calc dInf unitLaws G μ ≤ dInf unitLaws G (μ - ε * (1 - μ)) +
        ENNReal.ofReal (ε * (1 - μ) / (1 - μ)) := dInf_unitLaws_le_add hG hμ1
    _ ≤ klDiv G H + ε := by
        rw [mul_div_cancel_right₀ _ h1μ.ne', ENNReal.ofReal_coe_nnreal]
        gcongr
        exact dInf_le hH (show μ - ε * (1 - μ) < ∫ x, id x ∂H by
          simp only [id]; nlinarith)

/-- [INC-P000, Lemma `lem:primal`] For every law `G` on `[0, 1]` and `μ ∈ [0, 1)`, the dual formula
`sup_{λ ∈ [0, 1/(1-μ))} E_G[log (1 - λ (X - μ))]` equals
`inf {KL(G, H) : H law on [0, 1], E_H[X] ≥ μ}`. Both equal `𝒦_inf(G, μ) = dInf unitLaws G μ`:
the dual formula by `dInf_unitLaws_eq_iSup_dual` ([HT10, Theorem 8]), the infimum over the
competitors of mean `≥ μ` by `dInf_unitLaws_le_klDiv_of_le`. -/
theorem kinf_eq_iInf_klDiv {G : MeasureTheory.Measure ℝ}
    (hG : G ∈ Incognita.BatchedBandits.unitLaws) {μ : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ⨆ lam ∈ Set.Ico (0 : ℝ) (1 / (1 - μ)),
        ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂G) =
      ⨅ H ∈ {H : MeasureTheory.Measure ℝ |
          H ∈ Incognita.BatchedBandits.unitLaws ∧ μ ≤ ∫ x, x ∂H},
        InformationTheory.klDiv G H := by
  rw [Ico_one_div_eq hμ1, ← dInf_unitLaws_eq_iSup_dual hG hμ1]
  refine le_antisymm (le_iInf₂ fun H hH ↦ dInf_unitLaws_le_klDiv_of_le hG hH.1 hμ1 hH.2)
    (le_dInf_iff.mpr fun Q hQ hm ↦ ?_)
  exact biInf_le (fun H ↦ klDiv G H) ⟨hQ, hm.le⟩

/-- [INC-P000, Lemma `lem:kinf`(i)–(vi)] For a law `G` on `[0, 1]` of mean `p` and levels
`μ ∈ [0, 1)`, `κ(μ) = log (1/(1-μ))`:
(i) `𝒦_inf(G, μ) ≤ κ(μ)` (`dInf_unitLaws_le_ofReal_log` for `p ≤ μ`, `0` above), `κ` is monotone;
(ii) `𝒦_inf(G, μ) = 0` for `μ ≤ p`; (iii) `𝒦_inf(G, ·)` is monotone (`dInf_mono`);
(iv) `𝒦_inf(G, μ) ≥ kl(p, μ) ≥ 2 (μ - p)² ≥ (μ - q)² / 8` for `p ≤ q < μ` (`klBer_le_dInf_unitLaws`
and Pinsker's inequality); (v) the shift of the level (`dInf_unitLaws_le_add`); (vi) the scaling
inequality (`log_le_log_one_sub_mul`). -/
theorem kinf_properties {G : MeasureTheory.Measure ℝ}
    (hG : G ∈ Incognita.BatchedBandits.unitLaws) :
    (∀ μ ∈ Set.Ico (0 : ℝ) 1,
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ ≤
          ENNReal.ofReal (Real.log (1 / (1 - μ)))) ∧
      MonotoneOn (fun μ : ℝ ↦ Real.log (1 / (1 - μ))) (Set.Ico 0 1) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, μ ≤ ∫ x, x ∂G →
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ = 0) ∧
      MonotoneOn (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G) (Set.Ico 0 1) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, ∀ q : ℝ, ∫ x, x ∂G ≤ q → q < μ →
        ENNReal.ofReal ((μ - q) ^ 2 / 8) ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ μ →
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G (μ - ε) +
            ENNReal.ofReal (ε / (1 - μ))) ∧
      (∀ μ ∈ Set.Ico (0 : ℝ) 1, ∀ lam ∈ Set.Ico (0 : ℝ) (1 / (1 - μ)),
        ∀ ϖ ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          Real.log ϖ + Real.log (1 - lam * (y - μ)) ≤ Real.log (1 - ϖ * lam * (y - μ))) := by
  have := hG.1
  have hp := integral_id_mem_Icc_of_mem_unitLaws hG
  -- `∫ x, x ∂G` is `G[id]`
  change ∫ x, id x ∂G ∈ Set.Icc (0 : ℝ) 1 at hp
  set p := ∫ x, id x ∂G with hpdef
  have hpx : ∫ x, x ∂G = p := rfl
  rw [hpx]
  -- `𝒦_inf(G, μ) ≤ log ((1 - p)/(1 - μ))` for `p ≤ μ < 1`
  have hup : ∀ μ, p ≤ μ → μ < 1 →
      dInf unitLaws G μ ≤ ENNReal.ofReal (Real.log ((1 - p) / (1 - μ))) :=
    fun μ hpμ hμ1 ↦ dInf_unitLaws_le_ofReal_log hG hpμ hμ1
  refine ⟨fun μ hμ ↦ ?_, fun a ha b hb hab ↦ ?_, fun μ hμ hpμ ↦ ?_,
    (dInf_mono _ _).monotoneOn _, fun μ hμ q hpq hqμ ↦ ?_,
    fun μ hμ ε _ _ ↦ dInf_unitLaws_le_add hG hμ.2,
    fun μ hμ lam hlam ϖ hϖ y hy ↦ ?_⟩
  · -- (i)
    have h1μ : 0 < 1 - μ := by linarith [hμ.2]
    rcases le_or_gt p μ with hpμ | hpμ
    · refine (hup μ hpμ hμ.2).trans (ENNReal.ofReal_le_ofReal (Real.log_le_log ?_ ?_))
      · exact div_pos (by linarith) h1μ
      · exact div_le_div_of_nonneg_right (by linarith [hp.1]) h1μ.le
    · rw [dInf_unitLaws_eq_zero_of_lt_integral hG hpμ]
      exact zero_le
  · -- `κ` is monotone
    have h1b : 0 < 1 - b := by linarith [hb.2]
    have h1a : 0 < 1 - a := by linarith [ha.2]
    exact Real.log_le_log (one_div_pos.mpr h1a) (one_div_le_one_div_of_le h1b (by linarith))
  · -- (ii)
    rcases hpμ.lt_or_eq with hlt | heq
    · exact dInf_unitLaws_eq_zero_of_lt_integral hG hlt
    · refine nonpos_iff_eq_zero.mp ((hup μ heq.ge hμ.2).trans_eq ?_)
      rw [heq, div_self (by linarith [hμ.2]), Real.log_one, ENNReal.ofReal_zero]
  · -- (iv)
    refine le_trans ?_ (klBer_le_dInf_unitLaws hG (by linarith))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_two_mul_sq_le_klBer hp ⟨by linarith [hp.1], hμ.2.le⟩)
    nlinarith
  · -- (vi)
    rw [Ico_one_div_eq hμ.2] at hlam
    exact log_le_log_one_sub_mul hlam.1 hlam.2 hϖ.1 hϖ.2 hy.2

/-- [INC-P000, Lemma `lem:pseudo`] For a law `G` on `[0, 1]` of mean `p`, `N ≥ 1`, `w₀ ≥ 0` and
`G̃ = (N G + w₀ δ_0) / (N + w₀)`, for every `μ ∈ [0, 1)`: (i) `𝒦_inf(G, μ) ≤ 𝒦_inf(G̃, μ)`;
(ii) `N 𝒦_inf(G̃, μ) ≤ N 𝒦_inf(G, μ) + w₀ κ(μ)`; (iii) `p - w₀/(N + w₀) ≤ N p/(N + w₀) ≤ p`; and
`N p/(N + w₀) ≥ p - 2 w₀/U` when `U/2 ≤ N`. By the dual formula (`dInf_unitLaws_eq_iSup_dual`):
with `g_λ(x) = log (1 - λ (x - μ))`, `E_G̃[g_λ] = (N E_G[g_λ] + w₀ g_λ(0)) / (N + w₀)`, where
`g_λ(0) = log (1 + λ μ)` is the maximum of `g_λ` on `[0, 1]` and is at most `κ(μ)`. -/
theorem pseudo_observation {G : MeasureTheory.Measure ℝ}
    (hG : G ∈ Incognita.BatchedBandits.unitLaws) {N : ℕ} (hN : 1 ≤ N) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    {Gt : MeasureTheory.Measure ℝ}
    (hGt : Gt = ENNReal.ofReal (N / (N + w₀)) • G +
      ENNReal.ofReal (w₀ / (N + w₀)) • MeasureTheory.Measure.dirac 0) :
    (∀ μ ∈ Set.Ico (0 : ℝ) 1,
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws Gt μ ∧
        (N : ENNReal) * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws Gt μ ≤
          N * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G μ +
            ENNReal.ofReal (w₀ * Real.log (1 / (1 - μ)))) ∧
      (∫ x, x ∂G) - w₀ / (N + w₀) ≤ N * (∫ x, x ∂G) / (N + w₀) ∧
      N * (∫ x, x ∂G) / (N + w₀) ≤ ∫ x, x ∂G ∧
      ∀ U : ℝ, 0 < U → U / 2 ≤ N → (∫ x, x ∂G) - 2 * w₀ / U ≤ N * (∫ x, x ∂G) / (N + w₀) := by
  have := hG.1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNw : 0 < (N : ℝ) + w₀ := by linarith
  set a := (N : ℝ) / (N + w₀) with ha
  set b := w₀ / (N + w₀) with hb
  have hb0 : 0 ≤ b := div_nonneg hw₀ hNw.le
  have hab : a = 1 - b := by
    rw [ha, hb, eq_sub_iff_add_eq, ← add_div, div_self hNw.ne']
  have hb1 : b ≤ 1 := by
    have : 0 ≤ a := div_nonneg (by linarith) hNw.le
    linarith
  -- `G̃` is a law on `[0, 1]`
  have hGt' : Gt ∈ unitLaws := by
    rw [hGt, hab]
    exact (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hb0 hb1).1
  -- the dual function of `G̃`
  have hint : ∀ f : ℝ → ℝ, Integrable f G → ∫ x, f x ∂Gt = a * ∫ x, f x ∂G + b * f 0 := by
    intro f hf
    rw [hGt, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hb0, smul_eq_mul,
      smul_eq_mul]
  have hp := integral_id_mem_Icc_of_mem_unitLaws hG
  change ∫ x, id x ∂G ∈ Set.Icc (0 : ℝ) 1 at hp
  simp only [id] at hp
  refine ⟨fun μ hμ ↦ ?_, ?_, ?_, fun U hU hUN ↦ ?_⟩
  rotate_left
  · rw [sub_le_iff_le_add, hb, ← add_div, le_div_iff₀ hNw]
    nlinarith [hp.2]
  · rw [div_le_iff₀ hNw]
    nlinarith [hp.1]
  · have h1 : (∫ x, x ∂G) - w₀ / (N + w₀) ≤ N * (∫ x, x ∂G) / (N + w₀) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNw]
      nlinarith [hp.2]
    refine le_trans (sub_le_sub_left ?_ _) h1
    rw [div_le_div_iff₀ hNw hU]
    nlinarith
  have h1μ : 0 < 1 - μ := by linarith [hμ.2]
  have hdual : ∀ {lam : ℝ}, 0 ≤ lam → lam * (1 - μ) < 1 →
      ∫ x, Real.log (1 - lam * (x - μ)) ∂Gt =
        a * ∫ x, Real.log (1 - lam * (x - μ)) ∂G + b * Real.log (1 + lam * μ) := by
    intro lam hl0 hl1
    rw [hint _ (integrable_log_one_sub_mul_sub hG hl0 hl1)]
    congr 3
    ring
  constructor
  · -- (i): `E_G[g_λ] ≤ g_λ(0)`, so `E_G[g_λ] ≤ E_G̃[g_λ]`
    rw [dInf_unitLaws_eq_iSup_dual hG hμ.2]
    refine iSup₂_le fun lam hlam ↦ le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_dual_le_dInf hGt' hlam.1 hlam.2)
    rw [hdual hlam.1 hlam.2]
    have hle : ∫ x, Real.log (1 - lam * (x - μ)) ∂G ≤ Real.log (1 + lam * μ) := by
      calc ∫ x, Real.log (1 - lam * (x - μ)) ∂G ≤ ∫ _x, Real.log (1 + lam * μ) ∂G :=
            integral_mono_ae (integrable_log_one_sub_mul_sub hG hlam.1 hlam.2)
              (integrable_const _) (hG.2.mono fun x hx ↦
                Real.log_le_log (one_sub_mul_sub_pos hlam.1 hlam.2 hx.2)
                  (one_sub_mul_sub_bounds hlam.1 hx).2)
        _ = Real.log (1 + lam * μ) := by simp
    rw [hab]
    nlinarith
  · -- (ii): `(N + w₀) E_G̃[g_λ] = N E_G[g_λ] + w₀ g_λ(0)` and `g_λ(0) ≤ κ(μ)`
    rw [dInf_unitLaws_eq_iSup_dual hGt' hμ.2, ENNReal.mul_iSup]
    refine iSup_le fun lam ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hlam ↦ ?_
    set F := ∫ x, Real.log (1 - lam * (x - μ)) ∂Gt with hF
    set F₀ := ∫ x, Real.log (1 - lam * (x - μ)) ∂G with hF₀
    have hκ : Real.log (1 + lam * μ) ≤ Real.log (1 / (1 - μ)) := by
      refine Real.log_le_log (by nlinarith [hlam.1, hμ.1]) ?_
      rw [le_div_iff₀ h1μ]
      nlinarith [hlam.1, hlam.2, hμ.1]
    have hsplit : ((N : ℝ) + w₀) * F = N * F₀ + w₀ * Real.log (1 + lam * μ) := by
      rw [hF, hdual hlam.1 hlam.2, ha, hb, ← hF₀]
      field_simp
    have hκ0 : 0 ≤ Real.log (1 / (1 - μ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ h1μ]; linarith [hμ.1])
    have hreal : (N : ℝ) * F ≤ N * max F₀ 0 + w₀ * Real.log (1 / (1 - μ)) := by
      rcases le_total F 0 with hF0 | hF0
      · have : (N : ℝ) * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hF0
        have : 0 ≤ (N : ℝ) * max F₀ 0 := mul_nonneg (by linarith) (le_max_right _ _)
        nlinarith
      · have := le_max_left F₀ 0
        nlinarith [mul_le_mul_of_nonneg_left hκ hw₀]
    have hF₀le : ENNReal.ofReal F₀ ≤ dInf unitLaws G μ := ofReal_dual_le_dInf hG hlam.1 hlam.2
    calc (N : ℝ≥0∞) * ENNReal.ofReal F = ENNReal.ofReal ((N : ℝ) * F) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((N : ℝ) * max F₀ 0 + w₀ * Real.log (1 / (1 - μ))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal ((N : ℝ) * max F₀ 0) +
          ENNReal.ofReal (w₀ * Real.log (1 / (1 - μ))) := ENNReal.ofReal_add_le
      _ = (N : ℝ≥0∞) * ENNReal.ofReal F₀ + ENNReal.ofReal (w₀ * Real.log (1 / (1 - μ))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      _ ≤ _ := by gcongr

end Incognita.P000
