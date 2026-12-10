/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.P000.Deviations
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.SemiBounded
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # P004: `𝒦_inf` on the semi-bounded laws is positive and finite below the level

Draft (not reviewed, namespace `Incognita.Exploration.P004`): these lemmas wait for the proof pull
request of `main_constants` (with the direction "primal ≤ dual" of Lemma `cite:HT15-thm2` on `𝒮`),
which moves them to `Incognita/P004/`.

For a law `P ∈ 𝒮` and a level `μ` with `m(P) < μ < 1`, `0 < 𝒦_inf(P, μ) < ∞`, where
`𝒦_inf(P, μ) = 𝒦_inf(P, μ; 𝒮)` is LMLExplore's `dInf semiBoundedLaws P μ`: the claim
`0 < 𝒦_i < ∞` of [INC-P004, Theorem `thm:main`].

The paper derives it from the dual formula ([INC-P004, Lemma `cite:HT15-thm2`] and Lemma
`lem:optimizer`(a)). Here only the elementary halves are used:

* **weak duality** (`ofReal_dual_le_dInf_semiBoundedLaws`, the direction "dual ≤ primal" of
  Lemma `cite:HT15-thm2`): `E_P log (1 - λ (X - μ)) ≤ 𝒦_inf(P, μ)` for `0 ≤ λ < 1/(1 - μ)`, by the
  variational lower bound of the relative entropy (Tau Ceti), with the function
  `log (1 - λ (x - μ))` on `(-∞, 1]`;
* **a positive dual value** (`exists_pos_dual`, Step 3 of the proof of Lemma `lem:optimizer`):
  `log t ≥ 1 - 1/t` gives `E_P log (1 - λ (X - μ)) ≥ λ E_P[(μ - X)/(1 - λ (X - μ))]`, and the last
  expectation tends to `μ - m(P) > 0` as `λ ↓ 0` (dominated convergence, bound `2 |X - μ|`);
* **finiteness** (`dInf_semiBoundedLaws_lt_top`, as in the proof of Lemma `lem:dualfacts`(b)): the
  mixture `(1 - u) P + u δ_1 ∈ 𝒮` has a mean above `μ` for `u < 1` close to `1`, and
  `KL(P, (1 - u) P + u δ_1) ≤ log (1/(1 - u))`.

The same mixture gives two more elementary properties of [INC-P004, Appendix `sec:dual`], proved
in their primal form:

* `dInf_semiBoundedLaws_eq_zero_of_le`, `dInf_semiBoundedLaws_eq_top_of_one_le` (Lemma
  `lem:dualfacts`(b); part (a), the monotonicity in the level, is `BatchedBandits.dInf_mono`, and
  part (d) is `StochasticBandits.dInf_semiBoundedLaws_dirac_zero`);
* `dInf_semiBoundedLaws_shift` (Lemma `lem:shift`).

Weak duality for an empirical law (`sum_log_le_mul_toReal_dInf_empirical`, one direction of
Lemma `lem:dualfacts`(c)) gives `le_mul_dInf_add_log_of_jump` (Lemma `lem:jump`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits Filter Topology

open scoped ENNReal NNReal

namespace Incognita.Exploration.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ}

/-- The mixture `(1 - u) P + u δ_1` of a semi-bounded law with the Dirac mass at `1`, `u ∈ [0, 1]`,
is semi-bounded, with mean `(1 - u) m(P) + u`. -/
lemma smul_add_smul_dirac_one_mem_semiBoundedLaws (hP : P ∈ semiBoundedLaws) {u : ℝ≥0}
    (hu : u ≤ 1) :
    (1 - u) • P + u • Measure.dirac (1 : ℝ) ∈ semiBoundedLaws ∧
      ((1 - u) • P + u • Measure.dirac (1 : ℝ))[id] = (1 - (u : ℝ)) * P[id] + u := by
  obtain ⟨hprob, hle, hint⟩ := hP
  have hd : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  refine ⟨⟨?_, ?_, hint.smul_measure_nnreal.add_measure hd.smul_measure_nnreal⟩, ?_⟩
  · rw [ENNReal.smul_def, ENNReal.smul_def]
    exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.coe_add, tsub_add_cancel_of_le hu, ENNReal.coe_one]) P _
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hle _,
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Iic).2 le_rfl) _⟩
  · rw [integral_add_measure hint.smul_measure_nnreal hd.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
    simp [NNReal.smul_def, NNReal.coe_sub hu]

/-- The integrand `log (1 - λ (x - μ))` of the dual formula is integrable under a semi-bounded law
for `0 ≤ λ` and `λ (1 - μ) < 1`: on `(-∞, 1]`, `1 - λ (x - μ) ≥ c₀ = 1 - λ (1 - μ) > 0`, so
`|log (1 - λ (x - μ))| ≤ |log c₀| + 1 + λ |x| + λ |μ|`. -/
lemma integrable_log_one_sub_mul_sub_of_mem {Q : Measure ℝ} (hQ : Q ∈ semiBoundedLaws)
    {μ lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam * (1 - μ) < 1) :
    Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) Q := by
  have := hQ.1
  have hid : Integrable (fun x : ℝ ↦ |x|) Q := hQ.2.2.abs
  have hg : Integrable (fun x : ℝ ↦ |Real.log (1 - lam * (1 - μ))| + (1 + lam * |μ|) +
      lam * |x|) Q := (integrable_const _).add (hid.const_mul lam)
  refine hg.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [hQ.2.1] with x hx
  have hc₀ : 0 < 1 - lam * (1 - μ) := by linarith
  have hle : 1 - lam * (1 - μ) ≤ 1 - lam * (x - μ) := by nlinarith
  have ht : 0 < 1 - lam * (x - μ) := hc₀.trans_le hle
  have hup : 1 - lam * (x - μ) ≤ 1 + lam * |μ| + lam * |x| := by
    have h1 : -(lam * x) ≤ lam * |x| := by nlinarith [neg_abs_le x]
    have h2 : lam * μ ≤ lam * |μ| := by nlinarith [le_abs_self μ]
    linarith
  rw [Real.norm_eq_abs]
  rcases le_or_gt 1 (1 - lam * (x - μ)) with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_sub_one_of_pos ht
    have := abs_nonneg (Real.log (1 - lam * (1 - μ)))
    linarith
  · rw [abs_of_neg (Real.log_neg ht h1)]
    have hlog := Real.log_le_log hc₀ hle
    have := neg_abs_le (Real.log (1 - lam * (1 - μ)))
    have : 0 ≤ lam * |x| := mul_nonneg hl0 (abs_nonneg x)
    have : 0 ≤ lam * |μ| := mul_nonneg hl0 (abs_nonneg μ)
    linarith

/-- **Weak duality** on the semi-bounded laws (the direction "dual ≤ primal" of
[INC-P004, Lemma `cite:HT15-thm2`]): for `P ∈ 𝒮`, `0 ≤ λ` and `λ (1 - μ) < 1`,
`E_P log (1 - λ (X - μ)) ≤ 𝒦_inf(P, μ)`. For a competitor `Q ∈ 𝒮` of mean above `μ`, the
variational lower bound of `KL(P, Q)` with `f = log (1 - λ (x - μ))` on `(-∞, 1]` has the correction
`E_Q[e^f - 1] = -λ (m(Q) - μ) ≤ 0`. -/
lemma ofReal_dual_le_dInf_semiBoundedLaws (hP : P ∈ semiBoundedLaws) {μ lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam * (1 - μ) < 1) :
    ENNReal.ofReal (∫ x, Real.log (1 - lam * (x - μ)) ∂P) ≤ dInf semiBoundedLaws P μ := by
  have := hP.1
  refine le_dInf_iff.mpr fun Q hQ hQm ↦ ?_
  have := hQ.1
  have hpos : ∀ x ≤ (1 : ℝ), 0 < 1 - lam * (x - μ) := fun x hx ↦ by nlinarith
  set s := Set.Iic (1 : ℝ)
  have hind : ∀ᵐ x ∂Q, s.indicator (fun x ↦ Real.exp (Real.log (1 - lam * (x - μ)))) x =
      1 - lam * (x - μ) := by
    filter_upwards [hQ.2.1] with x hx
    rw [Set.indicator_of_mem (show x ∈ s from hx), Real.exp_log (hpos x hx)]
  have hid : Integrable (fun x : ℝ ↦ x) Q := hQ.2.2
  have hlin : Integrable (fun x ↦ 1 - lam * (x - μ)) Q :=
    (integrable_const 1).sub ((hid.sub (integrable_const μ)).const_mul lam)
  have hDV := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    (μ := P) (ν := Q) (s := s) hP.2.1 (integrable_log_one_sub_mul_sub_of_mem hP hl0 hl1)
    (hlin.congr (hind.mono fun x hx ↦ hx.symm))
  have hcorr : ∫ x, (s.indicator (fun x ↦ Real.exp (Real.log (1 - lam * (x - μ)))) x - 1) ∂Q =
      -(lam * (Q[id] - μ)) := by
    rw [integral_congr_ae (hind.mono fun x hx ↦ by rw [hx])]
    have : (fun x : ℝ ↦ 1 - lam * (x - μ) - 1) = fun x ↦ -(lam * x) + lam * μ := by
      funext x
      ring
    have h1 : Integrable (fun x : ℝ ↦ -(lam * x)) Q := (hid.const_mul lam).neg
    rw [this, integral_add h1 (integrable_const _), integral_neg,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    simp only [id]
    ring
  rw [hcorr] at hDV
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  have : 0 ≤ lam * (Q[id] - μ) := mul_nonneg hl0 (by linarith)
  linarith

/-- **A positive dual value** (Step 3 of the proof of [INC-P004, Lemma `lem:optimizer`]): for
`P ∈ 𝒮` and `m(P) < μ < 1`, some `λ ≥ 0` with `λ (1 - μ) < 1` has
`E_P log (1 - λ (X - μ)) > 0`. By `log t ≥ 1 - 1/t`, the dual value is at least
`λ E_P[(μ - X)/(1 - λ (X - μ))]`, and by dominated convergence (bound `2 |X - μ|` for
`λ (1 - μ) ≤ 1/2`) the expectation tends to `μ - m(P) > 0` as `λ ↓ 0`. -/
lemma exists_pos_dual (hP : P ∈ semiBoundedLaws) {μ : ℝ} (hm : P[id] < μ) (hμ : μ < 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * (1 - μ) < 1 ∧ 0 < ∫ x, Real.log (1 - lam * (x - μ)) ∂P := by
  have := hP.1
  have h1μ : 0 < 1 - μ := by linarith
  have hid : Integrable (fun x : ℝ ↦ x) P := hP.2.2
  set g : ℝ → ℝ → ℝ := fun lam x ↦ (μ - x) / (1 - lam * (x - μ)) with hg
  set b : ℝ := 1 / (2 * (1 - μ)) with hb
  have hb0 : 0 < b := by positivity
  -- on `λ ∈ (0, b)` and `x ≤ 1`, the denominator is at least `1/2`
  have hden : ∀ lam ∈ Set.Ioo 0 b, ∀ x ≤ (1 : ℝ), 1 / 2 ≤ 1 - lam * (x - μ) := by
    intro lam hlam x hx
    have hlb : lam * (1 - μ) < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - μ))).1 hlam.2
      linarith
    nlinarith [hlam.1]
  have hbound : ∀ lam ∈ Set.Ioo 0 b, ∀ᵐ x ∂P, ‖g lam x‖ ≤ 2 * |x - μ| := by
    intro lam hlam
    filter_upwards [hP.2.1] with x hx
    have hd := hden lam hlam x hx
    have hd0 : 0 < 1 - lam * (x - μ) := by linarith
    rw [Real.norm_eq_abs, hg, abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_sub_comm]
    nlinarith [abs_nonneg (x - μ)]
  have hbint : Integrable (fun x : ℝ ↦ 2 * |x - μ|) P :=
    ((hid.sub (integrable_const μ)).abs).const_mul 2
  have hgint : ∀ lam ∈ Set.Ioo 0 b, Integrable (g lam) P := fun lam hlam ↦
    hbint.mono' (by fun_prop : Measurable (g lam)).aestronglyMeasurable (hbound lam hlam)
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb0
  -- dominated convergence as `λ ↓ 0`
  have hlim : Tendsto (fun lam ↦ ∫ x, g lam x ∂P) (𝓝[>] 0) (𝓝 (∫ x, (μ - x) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * |x - μ|)
      (Eventually.of_forall fun lam ↦ (by fun_prop : Measurable (g lam)).aestronglyMeasurable)
      (hev.mono fun lam hlam ↦ hbound lam hlam) hbint
      (Eventually.of_forall fun x ↦ ?_)
    have hc : Tendsto (fun lam : ℝ ↦ 1 - lam * (x - μ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun lam : ℝ ↦ 1 - lam * (x - μ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := μ - x)).div hc one_ne_zero
    rw [div_one] at h
    exact h
  have hval : ∫ x, (μ - x) ∂P = μ - P[id] := by
    rw [integral_sub (integrable_const μ) hid, integral_const, probReal_univ, one_smul]
    rfl
  rw [hval] at hlim
  obtain ⟨lam, hgpos, hlam⟩ :=
    ((hlim.eventually (lt_mem_nhds (sub_pos.2 hm))).and hev).exists
  have hlb : lam * (1 - μ) < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - μ))).1 hlam.2
    linarith
  refine ⟨lam, hlam.1.le, hlb, ?_⟩
  -- `log t ≥ 1 - 1/t`, with `1 - 1/(1 - λ (x - μ)) = λ g(λ, x)`
  have hmono : ∫ x, lam * g lam x ∂P ≤ ∫ x, Real.log (1 - lam * (x - μ)) ∂P := by
    refine integral_mono_ae ((hgint lam hlam).const_mul lam)
      (integrable_log_one_sub_mul_sub_of_mem hP hlam.1.le hlb) ?_
    filter_upwards [hP.2.1] with x hx
    have hd := hden lam hlam x hx
    have ht : 0 < 1 - lam * (x - μ) := by linarith
    have := Real.one_sub_inv_le_log_of_pos ht
    have heq : lam * g lam x = 1 - (1 - lam * (x - μ))⁻¹ := by
      rw [hg]
      field_simp
      ring
    rw [heq]
    exact this
  rw [integral_const_mul] at hmono
  exact (mul_pos hlam.1 hgpos).trans_le hmono

/-- For `P ∈ 𝒮` and `m(P) < μ < 1`, `𝒦_inf(P, μ) > 0`: weak duality at a `λ` of positive dual
value (`exists_pos_dual`). -/
lemma dInf_semiBoundedLaws_pos (hP : P ∈ semiBoundedLaws) {μ : ℝ} (hm : P[id] < μ)
    (hμ : μ < 1) : 0 < dInf semiBoundedLaws P μ := by
  obtain ⟨lam, h0, h1, hpos⟩ := exists_pos_dual hP hm hμ
  exact (ENNReal.ofReal_pos.2 hpos).trans_le (ofReal_dual_le_dInf_semiBoundedLaws hP h0 h1)

/-- For `P ∈ 𝒮` and `μ < 1`, `𝒦_inf(P, μ) < ∞` (as in the proof of [INC-P004, Lemma
`lem:dualfacts`(b)]): below the mean `P` itself is a competitor; otherwise the mixture
`(1 - u) P + u δ_1`, with `u = ((μ - m) + (1 - m))/(2 (1 - m)) < 1`, has a mean above `μ` and is at
relative entropy at most `log (1/(1 - u))` from `P`. -/
lemma dInf_semiBoundedLaws_lt_top (hP : P ∈ semiBoundedLaws) {μ : ℝ} (hμ : μ < 1) :
    dInf semiBoundedLaws P μ < ⊤ := by
  have := hP.1
  rcases lt_or_ge μ P[id] with h | h
  · exact (dInf_le hP h).trans_lt (by simp [klDiv_self])
  set m := P[id] with hmdef
  have h1m : 0 < 1 - m := by linarith
  set u : ℝ≥0 := ⟨((μ - m) + (1 - m)) / (2 * (1 - m)), by
    have : 0 ≤ μ - m := by linarith
    positivity⟩ with hu
  have hur : (u : ℝ) = ((μ - m) + (1 - m)) / (2 * (1 - m)) := rfl
  have hu1 : u < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hur, div_lt_one (by positivity)]
    linarith
  obtain ⟨hmem, hmean⟩ := smul_add_smul_dirac_one_mem_semiBoundedLaws hP hu1.le
  have hgt : μ < ((1 - u) • P + u • Measure.dirac (1 : ℝ))[id] := by
    rw [hmean, hur]
    have key : ((μ - m) + (1 - m)) / (2 * (1 - m)) * (1 - m) = ((μ - m) + (1 - m)) / 2 := by
      field_simp
    nlinarith
  calc dInf semiBoundedLaws P μ ≤ klDiv P ((1 - u) • P + u • Measure.dirac (1 : ℝ)) :=
        dInf_le hmem hgt
    _ ≤ klDiv P P + ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ)) :=
        Incognita.klDiv_smul_add_smul_le_add _ hu1
    _ < ⊤ := by simp [klDiv_self]

/-- [INC-P004, Lemma `lem:dualfacts`(b), zero at or above the mean] For `P ∈ 𝒮` and
`μ ≤ m(P)` with `μ < 1` (this covers `m(P) > μ`, since `m(P) ≤ 1`, and `m(P) = μ < 1`):
`𝒦_inf(P, μ) = 0`. For `u = 1 - e^(-ε)`, the mixture `(1 - u) P + u δ_1 ∈ 𝒮` has a mean above `μ`
and is at relative entropy at most `ε` from `P`. -/
lemma dInf_semiBoundedLaws_eq_zero_of_le (hP : P ∈ semiBoundedLaws) {μ : ℝ} (hm : μ ≤ P[id])
    (hμ : μ < 1) : dInf semiBoundedLaws P μ = 0 := by
  have := hP.1
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  have hε' : (0 : ℝ) < ε := hε
  have he1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hε')
  set u : ℝ≥0 := ⟨1 - Real.exp (-ε), by linarith⟩ with hu
  have hur : (u : ℝ) = 1 - Real.exp (-ε) := rfl
  have hu1 : u < 1 := by
    rw [← NNReal.coe_lt_coe, hur, NNReal.coe_one]
    linarith [Real.exp_pos (-(ε : ℝ))]
  have hu0 : 0 < (u : ℝ) := by rw [hur]; linarith
  have hu1' : (u : ℝ) < 1 := by exact_mod_cast hu1
  obtain ⟨hmem, hmean⟩ := smul_add_smul_dirac_one_mem_semiBoundedLaws hP hu1.le
  have hgt : μ < ((1 - u) • P + u • Measure.dirac (1 : ℝ))[id] := by
    rw [hmean]
    nlinarith [mul_nonneg (sub_nonneg.2 hu1'.le) (sub_nonneg.2 hm), mul_pos hu0 (sub_pos.2 hμ)]
  calc dInf semiBoundedLaws P μ ≤ klDiv P ((1 - u) • P + u • Measure.dirac (1 : ℝ)) :=
        dInf_le hmem hgt
    _ ≤ klDiv P P + ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ)) :=
        Incognita.klDiv_smul_add_smul_le_add _ hu1
    _ = 0 + ε := by
        rw [klDiv_self, NNReal.coe_sub hu1.le, NNReal.coe_one, hur, sub_sub_cancel, Real.log_exp,
          neg_neg, ENNReal.ofReal_coe_nnreal]

/-- [INC-P004, Lemma `lem:dualfacts`(b), at or above `1`] `𝒦_inf(P, μ) = ∞` for `μ ≥ 1`: no law of
`𝒮` has a mean above `1`. No hypothesis on `P`. -/
lemma dInf_semiBoundedLaws_eq_top_of_one_le (P : Measure ℝ) {μ : ℝ} (hμ : 1 ≤ μ) :
    dInf semiBoundedLaws P μ = ⊤ := by
  refine top_le_iff.1 <| le_dInf_iff.2 fun Q hQ hm ↦ absurd hm (not_lt.2 ?_)
  have := hQ.1
  calc Q[id] ≤ ∫ _x, (1 : ℝ) ∂Q := integral_mono_ae hQ.2.2 (integrable_const 1) hQ.2.1
    _ = 1 := by simp
    _ ≤ μ := hμ

/-- **Shifting the level** [INC-P004, Lemma `lem:shift`]: for `P ∈ 𝒮` and `μ' < μ < 1`,
`𝒦_inf(P, μ) ≤ 𝒦_inf(P, μ') + log ((1 - μ')/(1 - μ)) ≤ 𝒦_inf(P, μ') + (μ - μ')/(1 - μ)`.
The paper compares the duals at the two levels; this proof is primal: a competitor `R ∈ 𝒮` of mean
above `μ'` gives the competitor `(1 - v) R + v δ_1`, `v = (μ - μ')/(1 - μ')`, of mean above `μ`, at
relative entropy at most `KL(P, R) + log (1/(1 - v))` from `P`. -/
lemma dInf_semiBoundedLaws_shift (hP : P ∈ semiBoundedLaws) {μ' μ : ℝ} (hμ' : μ' < μ)
    (hμ : μ < 1) :
    dInf semiBoundedLaws P μ ≤
        dInf semiBoundedLaws P μ' + ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) ∧
      dInf semiBoundedLaws P μ' + ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) ≤
        dInf semiBoundedLaws P μ' + ENNReal.ofReal ((μ - μ') / (1 - μ)) := by
  have := hP.1
  have h1μ : 0 < 1 - μ := by linarith
  have h1μ' : 0 < 1 - μ' := by linarith
  refine ⟨?_, add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _⟩
  · rw [← tsub_le_iff_right]
    refine le_dInf_iff.mpr fun R hR hRm ↦ ?_
    have := hR.1
    rw [tsub_le_iff_right]
    set v : ℝ≥0 := ⟨(μ - μ') / (1 - μ'), div_nonneg (by linarith) h1μ'.le⟩ with hv
    have hvr : (v : ℝ) = (μ - μ') / (1 - μ') := rfl
    have hv1 : v < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one, hvr, div_lt_one h1μ']
      linarith
    obtain ⟨hmem, hmean⟩ := smul_add_smul_dirac_one_mem_semiBoundedLaws hR hv1.le
    have h1v : 1 - (v : ℝ) = (1 - μ) / (1 - μ') := by
      rw [hvr]
      field_simp
      ring
    have hgt : μ < ((1 - v) • R + v • Measure.dirac (1 : ℝ))[id] := by
      rw [hmean]
      have hpos : 0 < 1 - (v : ℝ) := by rw [h1v]; positivity
      have hmu : (1 - (v : ℝ)) * μ' + v = μ := by
        rw [h1v, hvr]
        field_simp
        ring
      nlinarith
    have hlog : -Real.log ((1 - v : ℝ≥0) : ℝ) = Real.log ((1 - μ') / (1 - μ)) := by
      rw [NNReal.coe_sub hv1.le, NNReal.coe_one, h1v, ← Real.log_inv, inv_div]
    calc dInf semiBoundedLaws P μ ≤ klDiv P ((1 - v) • R + v • Measure.dirac (1 : ℝ)) :=
          dInf_le hmem hgt
      _ ≤ klDiv P R + ENNReal.ofReal (-Real.log ((1 - v : ℝ≥0) : ℝ)) :=
          Incognita.klDiv_smul_add_smul_le_add _ hv1
      _ = klDiv P R + ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) := by rw [hlog]
  · have := Real.log_le_sub_one_of_pos (show 0 < (1 - μ') / (1 - μ) by positivity)
    have heq : (1 - μ') / (1 - μ) - 1 = (μ - μ') / (1 - μ) := by
      field_simp
      ring
    linarith

/-! ### Empirical laws -/

/-- The empirical law `n⁻¹ ∑_{l < n} δ_(x_l)` of `n ≥ 1` points of `(-∞, 1]` is semi-bounded. -/
lemma empirical_mem_semiBoundedLaws {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : ∀ l < n, x l ≤ 1) :
    (n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (x l) ∈ semiBoundedLaws := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨⟨?_⟩, ?_, (integrable_finsetSum_measure.2 fun l _ ↦
    integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.2 hn0)⟩
  · rw [smul_apply, _root_.sum_apply, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_finsetSum_measure_iff]
    exact fun l hl ↦ (ae_dirac_iff measurableSet_Iic).2 (hx l (Finset.mem_range.1 hl))

/-- Weak duality for an empirical law, in the product form of [INC-P004, Lemma `lem:dualfacts`(c)]:
for `n ≥ 1` points of `(-∞, 1]`, `μ < 1` and `0 ≤ λ` with `λ (1 - μ) < 1`,
`∑_{l < n} log (1 - λ (x_l - μ)) ≤ n 𝒦_inf(P̂_n, μ)` (with `𝒦_inf` finite,
`dInf_semiBoundedLaws_lt_top`). -/
lemma sum_log_le_mul_toReal_dInf_empirical {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ l < n, x l ≤ 1) {μ lam : ℝ} (hμ : μ < 1) (hl0 : 0 ≤ lam) (hl1 : lam * (1 - μ) < 1) :
    ∑ l ∈ Finset.range n, Real.log (1 - lam * (x l - μ)) ≤
      n * (dInf semiBoundedLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (x l))
        μ).toReal := by
  have hmem := empirical_mem_semiBoundedLaws hn hx
  have hdual := ofReal_dual_le_dInf_semiBoundedLaws hmem hl0 hl1
  rw [ENNReal.ofReal_le_iff_le_toReal (dInf_semiBoundedLaws_lt_top hmem hμ).ne,
    Incognita.P000.integral_empirical] at hdual
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [inv_mul_le_iff₀ hnR] at hdual
  exact hdual

/-- **The index after a negative jump** [INC-P004, Lemma `lem:jump`]: for `s ≥ 1` points
`x_0, …, x_{s-1} ≤ 1` whose last one is `x_{s-1} = -y`, `y ≥ 0`, the empirical law `Q̂` has
`s 𝒦_inf(Q̂, 0) + log s ≥ log y - 1` (`𝒦_inf(Q̂, 0)` is finite, `dInf_semiBoundedLaws_lt_top`; for
`y = 0` the claim holds with Lean's `log 0 = 0`). The paper takes the dual variable `λ = 1/s` and
the bound `log (1 - z) ≥ -z - z²`; here, for `s ≥ 2`, each of the first `s - 1` factors is at least
`1 - 1/s`, and `(s - 1) log (1 - 1/s) ≥ -1` (from `log (1 + u) ≤ u`, `u = 1/(s - 1)`); for `s = 1`,
`λ = 1/2` (the dual variable must be below `1` in `ofReal_dual_le_dInf_semiBoundedLaws`) gives
`log (1 + y/2) ≥ log y - log 2`. -/
lemma le_mul_dInf_add_log_of_jump {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ} (hx : ∀ l < s, x l ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) (hxy : x (s - 1) = -y) :
    Real.log y - 1 ≤ s * (dInf semiBoundedLaws
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)) 0).toReal + Real.log s := by
  have hnn : 0 ≤ (s : ℝ) * (dInf semiBoundedLaws
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)) 0).toReal := by positivity
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs)
  rcases hy.eq_or_lt with rfl | hy0
  · rw [Real.log_zero]
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  simp only [add_tsub_cancel_right] at hxy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `s = 1`: `λ = 1/2`
    have h := sum_log_le_mul_toReal_dInf_empirical (μ := 0) (lam := 1 / 2) hs hx (by norm_num)
      (by norm_num) (by norm_num)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, hxy, sub_zero, Nat.cast_one,
      Real.log_one, add_zero] at h ⊢
    have h2 : Real.log y - Real.log 2 ≤ Real.log (1 - 1 / 2 * -y) := by
      rw [← Real.log_div hy0.ne' two_ne_zero]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  · -- `s = n + 1 ≥ 2`: `λ = 1/s`
    have hs0 : (0 : ℝ) < n + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl1 : 1 / ((n : ℝ) + 1) * (1 - 0) < 1 := by
      rw [sub_zero, mul_one, div_lt_one hs0]
      linarith
    have h := sum_log_le_mul_toReal_dInf_empirical (μ := 0) (lam := 1 / ((n : ℝ) + 1)) hs hx
      (by norm_num) (by positivity) hl1
    rw [Finset.sum_range_succ, hxy] at h
    push_cast at h ⊢
    -- each of the first `n` factors is at least `1 - 1/(n + 1) = n/(n + 1)`
    have hterm : ∀ l ∈ Finset.range n,
        Real.log (n / (n + 1)) ≤ Real.log (1 - 1 / ((n : ℝ) + 1) * (x l - 0)) := by
      intro l hl
      have hxl := hx l (by have := Finset.mem_range.1 hl; omega)
      refine Real.log_le_log (by positivity) ?_
      rw [sub_zero, show (n : ℝ) / (n + 1) = 1 - 1 / (n + 1) * 1 by field_simp; ring]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hxl (by positivity)) _
    have hsum := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [Finset.card_range, nsmul_eq_mul] at hsum
    -- `n log (n/(n + 1)) ≥ -1`
    have hlog : -1 ≤ (n : ℝ) * Real.log (n / (n + 1)) := by
      have hpos : (0 : ℝ) < n := by linarith
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
      rw [show (n : ℝ) / (n + 1) = (((n : ℝ) + 1) / n)⁻¹ by rw [inv_div], Real.log_inv]
      have heq : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      rw [heq] at this
      have := mul_le_mul_of_nonneg_left this hpos.le
      rw [mul_one_div_cancel hpos.ne'] at this
      linarith
    -- `log (1 + y/(n + 1)) + log (n + 1) = log (n + 1 + y) ≥ log y`
    have hjump : Real.log y ≤ Real.log (1 - 1 / ((n : ℝ) + 1) * (-y - 0)) + Real.log (n + 1) := by
      rw [← Real.log_mul (by nlinarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]) hs0.ne']
      refine Real.log_le_log hy0 ?_
      have : (1 - 1 / ((n : ℝ) + 1) * (-y - 0)) * (n + 1) = n + 1 + y := by field_simp; ring
      rw [this]
      linarith
    linarith

/-- [INC-P004, Theorem `thm:main`, `0 < 𝒦_i < ∞`] For an instance `ν ∈ 𝒮^α` with `m⋆ < 1` and a
suboptimal arm `i`, `0 < 𝒦_inf(ν_i, m⋆) < ∞`, since `m(ν_i) < m⋆ < 1`. The optimal arm of the
theorem, and the finiteness of the arms, are not used. -/
lemma dInf_pos_and_lt_top_of_gap_pos {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ}
    (hν : ν ∈ productClass fun _ : α ↦ semiBoundedLaws) (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {i : α} (hi : 0 < Bandits.gap ν i) :
    0 < dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a)) ∧
      dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a)) < ⊤ := by
  rw [Bandits.gap, sub_pos] at hi
  exact ⟨dInf_semiBoundedLaws_pos (hν i) hi hm, dInf_semiBoundedLaws_lt_top (hν i) hm⟩

end Incognita.Exploration.P004
