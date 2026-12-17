/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Incognita.ForMathlib.MeasureTheory.Integral.LintegralSq

/-! # P001, `lem:g-time`, Steps 2–4: the Laplace transform of the clock increments

Steps 2–4 of the proof of [INC-P001, Lemma `lem:g-time`] (arms read at their own clocks are
independent Brownian motions), a step of the proof of `lem:g-step` (the frozen statement
`Incognita.Statements.P001.discrete_dense`, still open).

The setting is a grid of cells `l = 0, 1, …` with a filtration `𝒢 l` (the paper's `𝓗_{u_l}`), the
increments `Z l : Ω → ι → ℝ` of the processes and `C l : Ω → ι → ℝ` of the clocks over the cell
`l`, both `𝒢 (l + 1)`-measurable, and the exponential martingale identity on each cell, in the
form of `Incognita.P001.lintegral_exp_increment_eq_measure`: for every `h : ι → ℝ` and every
`A ∈ 𝒢 l`, `∫⁻_A exp(∑_k h_k Z_{lk} - ½ ∑_k h_k² C_{lk}) dP = P(A)`. Then, for weights `w l`
that are `𝒢 l`-measurable with finitely many values, and every `𝒢 0`-measurable `G ≥ 0`,
`∫⁻ G ∏_{l < N} exp(∑_k w_{lk} Z_{lk} - ½ ∑_k w_{lk}² C_{lk}) dP = ∫⁻ G dP` (the paper's
`(eq:g-exact)`, `E[G e^{M_N - A_N}] = E[G]`). The paper writes the hypothesis as the martingale
property of `𝓔_h` and divides by `𝓔_h(u_l)`; the form above is the one the library proves for
limit policies.

Step 3 bounds the second moment of `e^{M_N - A_N}`, Step 4 computes the pathwise limit of
`M_N - A_N` on the grid `u_l = s + l L/N` (the sums over a band of the clock telescope), and
Vitali's theorem (`MeasureTheory.tendsto_lintegral_of_lintegral_sq_le`) gives `(eq:g-laplace)`.
Step 1 of the paper's proof (from `(eq:g-laplace)` to the law of `Ŷ^s` and its independence from
`𝓗_s`) is not proved here.

## Main statements

* `Incognita.P001.lintegral_mul_exp_weight_eq`: one cell, `𝒢 l`-measurable weights with finitely
  many values.
* `Incognita.P001.lintegral_mul_prod_exp_weight_eq`: the product over the cells `l < N`
  (`(eq:g-exact)`).
* `Incognita.P001.lintegral_sq_prod_exp_weight_le`: Step 3, the second moment bound.
* `Incognita.P001.tendsto_grid_exponent`: Step 4, the pathwise limit of the exponent.
* `Incognita.P001.lintegral_mul_exp_clock_increments`: `(eq:g-laplace)`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.P001

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- The factor `exp(∑_k h_k z_k - ½ ∑_k h_k² c_k)` of a cell is measurable in `(h, z, c)` read
from measurable maps. -/
lemma measurable_exp_weight {w Z C : Ω → ι → ℝ} (hw : Measurable w) (hZ : Measurable Z)
    (hC : Measurable C) :
    Measurable fun ω ↦ ENNReal.ofReal (Real.exp
      (∑ k, w ω k * Z ω k - (1 / 2) * ∑ k, w ω k ^ 2 * C ω k)) := by
  have hw' : ∀ k, Measurable fun ω ↦ w ω k := fun k ↦ (measurable_pi_apply k).comp hw
  have hZ' : ∀ k, Measurable fun ω ↦ Z ω k := fun k ↦ (measurable_pi_apply k).comp hZ
  have hC' : ∀ k, Measurable fun ω ↦ C ω k := fun k ↦ (measurable_pi_apply k).comp hC
  refine (Real.measurable_exp.comp ?_).ennreal_ofReal
  refine (Finset.measurable_sum _ fun k _ ↦ (hw' k).mul (hZ' k)).sub
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ((hw' k).pow_const 2).mul (hC' k)))

/-- One cell, a constant weight `h`: if `∫⁻_A exp(∑_k h_k Z_k - ½ ∑_k h_k² C_k) dP = P(A)` for
every `A ∈ m`, then `∫⁻ F exp(…) dP = ∫⁻ F dP` for every `m`-measurable `F ≥ 0`. -/
lemma lintegral_mul_exp_const_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z C : Ω → ι → ℝ}
    (hZ : Measurable[mΩ] Z) (hC : Measurable[mΩ] C) (h : ι → ℝ)
    (hmart : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (∑ k, h k * Z ω k - (1 / 2) * ∑ k, h k ^ 2 * C ω k)) ∂P = P A)
    {F : Ω → ℝ≥0∞} (hF : Measurable[m] F) :
    ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp
      (∑ k, h k * Z ω k - (1 / 2) * ∑ k, h k ^ 2 * C ω k)) ∂P = ∫⁻ ω, F ω ∂P := by
  set E : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp
    (∑ k, h k * Z ω k - (1 / 2) * ∑ k, h k ^ 2 * C ω k)) with hE_def
  have hE : Measurable[mΩ] E :=
    measurable_exp_weight (mΩ := mΩ) (w := fun _ ↦ h) measurable_const hZ hC
  have htrim : (P.withDensity E).trim hm = P.trim hm := by
    refine Measure.ext fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm A hA)]
    exact hmart A hA
  calc ∫⁻ ω, F ω * E ω ∂P = ∫⁻ ω, (E * F) ω ∂P := by
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, F ω ∂P.withDensity E :=
        (lintegral_withDensity_eq_lintegral_mul P hE (hF.mono hm le_rfl)).symm
    _ = ∫⁻ ω, F ω ∂(P.withDensity E).trim hm := (lintegral_trim hm hF).symm
    _ = ∫⁻ ω, F ω ∂P := by rw [htrim, lintegral_trim hm hF]

/-- One cell, `m`-measurable weights `w` with finitely many values: if, for every constant weight
`h`, `∫⁻_A exp(∑_k h_k Z_k - ½ ∑_k h_k² C_k) dP = P(A)` for every `A ∈ m`, then
`∫⁻ F exp(∑_k w_k Z_k - ½ ∑_k w_k² C_k) dP = ∫⁻ F dP` for every `m`-measurable `F ≥ 0` (Step 2 of
the proof of [INC-P001, Lemma `lem:g-time`]: on each of the finitely many events `{w = h} ∈ m`,
the factor is that of the constant weight `h`). -/
lemma lintegral_mul_exp_weight_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z C : Ω → ι → ℝ}
    (hZ : Measurable[mΩ] Z) (hC : Measurable[mΩ] C)
    (hmart : ∀ h : ι → ℝ, ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (∑ k, h k * Z ω k - (1 / 2) * ∑ k, h k ^ 2 * C ω k)) ∂P = P A)
    {w : Ω → ι → ℝ} (hw : Measurable[m] w) (hwf : (Set.range w).Finite)
    {F : Ω → ℝ≥0∞} (hF : Measurable[m] F) :
    ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp
      (∑ k, w ω k * Z ω k - (1 / 2) * ∑ k, w ω k ^ 2 * C ω k)) ∂P = ∫⁻ ω, F ω ∂P := by
  classical
  set E : (ι → ℝ) → Ω → ℝ≥0∞ := fun h ω ↦ ENNReal.ofReal (Real.exp
    (∑ k, h k * Z ω k - (1 / 2) * ∑ k, h k ^ 2 * C ω k)) with hE_def
  set Fh : (ι → ℝ) → Ω → ℝ≥0∞ := fun h ω ↦ if w ω = h then F ω else 0 with hFh_def
  have hmem : ∀ ω, w ω ∈ hwf.toFinset := fun ω ↦ hwf.mem_toFinset.2 ⟨ω, rfl⟩
  have hsplit : ∀ (g : Ω → ℝ≥0∞), ∀ ω, F ω * g ω = ∑ h ∈ hwf.toFinset, Fh h ω * g ω := by
    intro g ω
    rw [Finset.sum_eq_single (w ω)]
    · simp [hFh_def]
    · intro b _ hb
      simp [hFh_def, Ne.symm hb]
    · exact fun h ↦ absurd (hmem ω) h
  have hFh : ∀ h, Measurable[m] (Fh h) := fun h ↦
    Measurable.ite (hw (measurableSet_singleton h)) hF measurable_const
  have hE : ∀ h, Measurable[mΩ] (E h) := fun h ↦
    measurable_exp_weight (mΩ := mΩ) (w := fun _ ↦ h) measurable_const hZ hC
  calc ∫⁻ ω, F ω * E (w ω) ω ∂P = ∫⁻ ω, ∑ h ∈ hwf.toFinset, Fh h ω * E h ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [hsplit (E (w ω)) ω]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hh : w ω = h
        · rw [hh]
        · simp [hFh_def, hh]
    _ = ∑ h ∈ hwf.toFinset, ∫⁻ ω, Fh h ω * E h ω ∂P :=
        lintegral_finsetSum _ fun h _ ↦ ((hFh h).mono hm le_rfl).mul (hE h)
    _ = ∑ h ∈ hwf.toFinset, ∫⁻ ω, Fh h ω * 1 ∂P := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp only [mul_one]
        exact lintegral_mul_exp_const_eq (mΩ := mΩ) hm hZ hC h (hmart h) (hFh h)
    _ = ∫⁻ ω, ∑ h ∈ hwf.toFinset, Fh h ω * 1 ∂P :=
        (lintegral_finsetSum _ fun h _ ↦ ((hFh h).mono hm le_rfl).mul measurable_const).symm
    _ = ∫⁻ ω, F ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← hsplit (fun _ ↦ 1) ω, mul_one]

/-- [INC-P001, Lemma `lem:g-time`, `(eq:g-exact)`] On a grid of cells `l` with a filtration `𝒢`,
increments `Z l` (of the processes) and `C l` (of the clocks) that are `𝒢 (l + 1)`-measurable, and
the exponential martingale identity on each cell
(`∫⁻_A exp(∑_k h_k Z_{lk} - ½ ∑_k h_k² C_{lk}) dP = P(A)` for every `h` and `A ∈ 𝒢 l`): for
`𝒢 l`-measurable weights `w l` with finitely many values and a `𝒢 0`-measurable `G ≥ 0`,
`∫⁻ G ∏_{l < N} exp(∑_k w_{lk} Z_{lk} - ½ ∑_k w_{lk}² C_{lk}) dP = ∫⁻ G dP`, that is
`E[G e^{M_N - A_N}] = E[G]`. By induction on `N`, peeling the last cell with
`lintegral_mul_exp_weight_eq`. -/
lemma lintegral_mul_prod_exp_weight_eq (𝒢 : Filtration ℕ mΩ) {Z C w : ℕ → Ω → ι → ℝ}
    (hZ : ∀ l, Measurable[𝒢 (l + 1)] (Z l)) (hC : ∀ l, Measurable[𝒢 (l + 1)] (C l))
    (hw : ∀ l, Measurable[𝒢 l] (w l)) (hwf : ∀ l, (Set.range (w l)).Finite)
    (hmart : ∀ l, ∀ h : ι → ℝ, ∀ A, MeasurableSet[𝒢 l] A → ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (∑ k, h k * Z l ω k - (1 / 2) * ∑ k, h k ^ 2 * C l ω k)) ∂P = P A)
    {G : Ω → ℝ≥0∞} (hG : Measurable[𝒢 0] G) (N : ℕ) :
    ∫⁻ ω, G ω * ∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp
      (∑ k, w l ω k * Z l ω k - (1 / 2) * ∑ k, w l ω k ^ 2 * C l ω k)) ∂P = ∫⁻ ω, G ω ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hF : Measurable[𝒢 N] fun ω ↦ G ω * ∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp
        (∑ k, w l ω k * Z l ω k - (1 / 2) * ∑ k, w l ω k ^ 2 * C l ω k)) := by
      refine (hG.mono (𝒢.mono (Nat.zero_le N)) le_rfl).mul ?_
      refine Finset.measurable_prod _ fun l hl ↦ ?_
      have hlN : l + 1 ≤ N := Finset.mem_range.1 hl
      exact measurable_exp_weight (mΩ := 𝒢 N) ((hw l).mono (𝒢.mono (by omega)) le_rfl)
        ((hZ l).mono (𝒢.mono hlN) le_rfl) ((hC l).mono (𝒢.mono hlN) le_rfl)
    simp_rw [Finset.prod_range_succ, ← mul_assoc]
    rw [lintegral_mul_exp_weight_eq (𝒢.le N) ((hZ N).mono (𝒢.le _) le_rfl)
      ((hC N).mono (𝒢.le _) le_rfl) (hmart N) (hw N) (hwf N) hF, ih]

/-- The product of the factors of the cells `l < N` is the exponential of the sum of their
exponents. -/
lemma prod_ofReal_exp (N : ℕ) (a : ℕ → ℝ) :
    ∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp (a l)) =
      ENNReal.ofReal (Real.exp (∑ l ∈ Finset.range N, a l)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun l _ ↦ (Real.exp_pos _).le]

/-- [INC-P001, Lemma `lem:g-time`, Step 3] In the setting of `lintegral_mul_prod_exp_weight_eq`,
if `∑_{l < N} ∑_k w_{lk}² C_{lk} ≤ B` everywhere (`2 A_N ≤ B`), then the second moment of
`e^{M_N - A_N}` is at most `e^B`: `e^{2(M_N - A_N)} = e^{2M_N - 4A_N} e^{2A_N}`, and
`E[e^{2M_N - 4A_N}] = 1` by `(eq:g-exact)` for the weights `2w` and `G = 1`. -/
lemma lintegral_sq_prod_exp_weight_le [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ)
    {Z C w : ℕ → Ω → ι → ℝ}
    (hZ : ∀ l, Measurable[𝒢 (l + 1)] (Z l)) (hC : ∀ l, Measurable[𝒢 (l + 1)] (C l))
    (hw : ∀ l, Measurable[𝒢 l] (w l)) (hwf : ∀ l, (Set.range (w l)).Finite)
    (hmart : ∀ l, ∀ h : ι → ℝ, ∀ A, MeasurableSet[𝒢 l] A → ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (∑ k, h k * Z l ω k - (1 / 2) * ∑ k, h k ^ 2 * C l ω k)) ∂P = P A)
    (N : ℕ) {B : ℝ} (hB : ∀ ω, ∑ l ∈ Finset.range N, ∑ k, w l ω k ^ 2 * C l ω k ≤ B) :
    ∫⁻ ω, (∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp
      (∑ k, w l ω k * Z l ω k - (1 / 2) * ∑ k, w l ω k ^ 2 * C l ω k))) ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp B) := by
  set w2 : ℕ → Ω → ι → ℝ := fun l ω k ↦ 2 * w l ω k with hw2_def
  have hw2 : ∀ l, Measurable[𝒢 l] (w2 l) := fun l ↦ by
    let _ : MeasurableSpace Ω := 𝒢 l
    exact Measurable.of_eval fun k ↦ measurable_const.mul ((measurable_pi_apply k).comp (hw l))
  have hw2f : ∀ l, (Set.range (w2 l)).Finite := fun l ↦ by
    have : Set.range (w2 l) = (fun v : ι → ℝ ↦ fun k ↦ 2 * v k) '' Set.range (w l) := by
      rw [← Set.range_comp]; rfl
    rw [this]
    exact (hwf l).image _
  have hexact := lintegral_mul_prod_exp_weight_eq (P := P) 𝒢 hZ hC hw2 hw2f hmart
    (G := fun _ ↦ 1) measurable_const N
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hexact
  calc ∫⁻ ω, (∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp
        (∑ k, w l ω k * Z l ω k - (1 / 2) * ∑ k, w l ω k ^ 2 * C l ω k))) ^ 2 ∂P
      ≤ ∫⁻ ω, (∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp
        (∑ k, w2 l ω k * Z l ω k - (1 / 2) * ∑ k, w2 l ω k ^ 2 * C l ω k))) *
          ENNReal.ofReal (Real.exp B) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        simp only [prod_ofReal_exp]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_natCast_mul, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hsum : ((2 : ℕ) : ℝ) * ∑ l ∈ Finset.range N,
            (∑ k, w l ω k * Z l ω k - (1 / 2) * ∑ k, w l ω k ^ 2 * C l ω k) =
            ∑ l ∈ Finset.range N,
              (∑ k, w2 l ω k * Z l ω k - (1 / 2) * ∑ k, w2 l ω k ^ 2 * C l ω k) +
            ∑ l ∈ Finset.range N, ∑ k, w l ω k ^ 2 * C l ω k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [hw2_def, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast
          ring
        rw [hsum]
        linarith [hB ω]
    _ = ENNReal.ofReal (Real.exp B) := by
        rw [lintegral_mul_const _ (Finset.measurable_prod _ fun l _ ↦
          measurable_exp_weight (mΩ := mΩ) ((hw2 l).mono (𝒢.le l) le_rfl)
            ((hZ l).mono (𝒢.le _) le_rfl) ((hC l).mono (𝒢.le _) le_rfl)), hexact, one_mul]

/-! ### Step 4: the limit of the grid sums -/

section GridLimit

open Filter Topology

/-- On the grid `u_l = s + l L / N`, `l < N`, of `[s, s + L]`, the sum of the increments of `z`
over the cells whose left end lies in `[a, b)` (`a ≤ b ≤ s + L`) telescopes: it is
`z(u_{⌈(b - s)N/L⌉}) -
z(u_{⌈(a - s)N/L⌉})`, the values of `z` at the first grid points after `b` and `a`. -/
lemma sum_ite_grid_eq (z : ℝ → ℝ) {s L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ s + L) :
    ∑ l ∈ Finset.range N, (if a ≤ s + l * L / N ∧ s + l * L / N < b then
      z (s + (l + 1) * L / N) - z (s + l * L / N) else 0) =
      z (s + ⌈(b - s) * N / L⌉₊ * L / N) - z (s + ⌈(a - s) * N / L⌉₊ * L / N) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set ia := ⌈(a - s) * N / L⌉₊ with hia
  set ib := ⌈(b - s) * N / L⌉₊ with hib
  have hiab : ia ≤ ib := Nat.ceil_mono (by gcongr)
  have hibN : ib ≤ N := Nat.ceil_le.2 (by rw [div_le_iff₀ hL]; nlinarith)
  have hmem : ∀ l : ℕ, (a ≤ s + l * L / N ∧ s + l * L / N < b) ↔ l ∈ Finset.Ico ia ib := by
    intro l
    rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ hL, ← sub_le_iff_le_add',
      le_div_iff₀ hN', lt_div_iff₀ hL, ← lt_sub_iff_add_lt', div_lt_iff₀ hN']
  have hfilter : (Finset.range N).filter (fun l : ℕ ↦ a ≤ s + l * L / N ∧ s + l * L / N < b) =
      Finset.Ico ia ib := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, hmem]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_Ico.1 h).2.trans_le hibN, h⟩⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilter]
  have := Finset.sum_Ico_sub (f := fun l : ℕ ↦ z (s + l * L / N)) hiab
  simpa [Nat.cast_add, Nat.cast_one] using this

/-- The first grid point `s + ⌈(x - s)N/L⌉ L/N` after `x ≥ s` tends to `x` as `N → ∞`. -/
lemma tendsto_grid_ceil {s L x : ℝ} (hL : 0 < L) (hx : s ≤ x) :
    Tendsto (fun N : ℕ ↦ s + ⌈(x - s) * N / L⌉₊ * L / N) atTop (𝓝 x) := by
  have hup : Tendsto (fun N : ℕ ↦ x + L / N) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (x - s) * N / L ≤ ⌈(x - s) * N / L⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hL] at h1
    rw [← sub_le_iff_le_add', le_div_iff₀ hN']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (⌈(x - s) * N / L⌉₊ : ℝ) < (x - s) * N / L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (⌈(x - s) * N / L⌉₊ : ℝ) * L < (x - s) * N + L := by
      have := mul_lt_mul_of_pos_right h1 hL
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at this
    have h3 : (⌈(x - s) * N / L⌉₊ : ℝ) * L / N ≤ x - s + L / N := by
      rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
      linarith
    linarith

/-- [INC-P001, Lemma `lem:g-time`, Step 4, one coordinate] For a continuous `z` and
`s ≤ a ≤ b ≤ s + L`, the sum of the increments of `z` over the cells of the grid
`u_l = s + l L/N` whose left end lies in `[a, b)` tends to `z(b) - z(a)`. -/
lemma tendsto_sum_ite_grid {z : ℝ → ℝ} (hz : Continuous z) {s L : ℝ} (hL : 0 < L) {a b : ℝ}
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ s + L) :
    Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, (if a ≤ s + l * L / N ∧ s + l * L / N < b then
      z (s + (l + 1) * L / N) - z (s + l * L / N) else 0)) atTop (𝓝 (z b - z a)) := by
  have hlim : Tendsto (fun N : ℕ ↦ z (s + ⌈(b - s) * N / L⌉₊ * L / N) -
      z (s + ⌈(a - s) * N / L⌉₊ * L / N)) atTop (𝓝 (z b - z a)) :=
    ((hz.tendsto b).comp (tendsto_grid_ceil hL (ha.trans hab))).sub
      ((hz.tendsto a).comp (tendsto_grid_ceil hL ha))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (sum_ite_grid_eq z hL hN hab hb).symm

/-- The weight of the band `[r_j, r_{j+1})` of the clock: for a nondecreasing `r`, the bands
`[r_j, r_{j+1})`, `j < J`, are disjoint, so the square of
`∑_{j < J} λ_j 1{r_j ≤ x < r_{j+1}}` is `∑_{j < J} λ_j² 1{r_j ≤ x < r_{j+1}}`. -/
lemma sq_sum_band {r : ℕ → ℝ} (hr : Monotone r) (J : ℕ) (lam : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.range J, lam j * if r j ≤ x ∧ x < r (j + 1) then 1 else 0) ^ 2 =
      ∑ j ∈ Finset.range J, lam j ^ 2 * if r j ≤ x ∧ x < r (j + 1) then 1 else 0 := by
  classical
  by_cases hx : ∃ j ∈ Finset.range J, r j ≤ x ∧ x < r (j + 1)
  · obtain ⟨j, hj, hjx⟩ := hx
    have hother : ∀ i ∈ Finset.range J, i ≠ j → ¬ (r i ≤ x ∧ x < r (i + 1)) := by
      intro i _ hij hix
      rcases lt_or_gt_of_ne hij with h | h
      · exact absurd (hix.2.trans_le (hr h)) (not_lt.2 hjx.1)
      · exact absurd (hjx.2.trans_le (hr h)) (not_lt.2 hix.1)
    rw [Finset.sum_eq_single j (fun i hi hij ↦ by simp [hother i hi hij]) (fun h ↦ absurd hj h),
      Finset.sum_eq_single j (fun i hi hij ↦ by simp [hother i hi hij]) (fun h ↦ absurd hj h)]
    simp [hjx]
  · push Not at hx
    have h0 : ∀ i ∈ Finset.range J, ¬ (r i ≤ x ∧ x < r (i + 1)) := fun i hi h ↦
      absurd h.2 (not_lt.2 (hx i hi h.1))
    rw [Finset.sum_eq_zero (fun i hi ↦ by simp [h0 i hi]),
      Finset.sum_eq_zero (fun i hi ↦ by simp [h0 i hi])]
    simp

/-- [INC-P001, Lemma `lem:g-time`, Step 4] On the grid `u_l = s + l L/N` of `[s, s + L]`, let the
weight of the cell `l` be `w_l = ∑_{j < J} λ_j 1{r_j ≤ c(u_l) - c(s) < r_{j+1}}`, for a clock `c`
strictly increasing on `[s, ∞)` and times `s ≤ v_0 ≤ v_1 ≤ ⋯ ≤ v_J ≤ s + L` at which it has
advanced by `r_j`
(`c(v_j) = c(s) + r_j`). For a continuous `z`, `∑_{l < N} w_l (z(u_{l+1}) - z(u_l))` tends to
`∑_{j < J} λ_j (z(v_{j+1}) - z(v_j))`: the band of the clock is the band `[v_j, v_{j+1})` of
time, and the sum over it telescopes (`tendsto_sum_ite_grid`). -/
lemma tendsto_sum_weight_grid {z c : ℝ → ℝ} (hz : Continuous z) {s L : ℝ}
    (hc : StrictMonoOn c (Set.Ici s))
    (hL : 0 < L) {J : ℕ} {r v : ℕ → ℝ} (hv : ∀ j ≤ J, c (v j) = c s + r j) (hvm : Monotone v)
    (hv0 : s ≤ v 0) (hvJ : v J ≤ s + L) (lam : ℕ → ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
      (∑ j ∈ Finset.range J, lam j *
        if r j ≤ c (s + l * L / N) - c s ∧ c (s + l * L / N) - c s < r (j + 1) then 1 else 0) *
        (z (s + (l + 1) * L / N) - z (s + l * L / N))) atTop
      (𝓝 (∑ j ∈ Finset.range J, lam j * (z (v (j + 1)) - z (v j)))) := by
  classical
  have hvs : ∀ j, v j ∈ Set.Ici s := fun j ↦ hv0.trans (hvm (Nat.zero_le j))
  have hband : ∀ j ∈ Finset.range J, ∀ u : ℝ, s ≤ u →
      ((r j ≤ c u - c s ∧ c u - c s < r (j + 1)) ↔ (v j ≤ u ∧ u < v (j + 1))) := by
    intro j hj u hu
    have hj' : j + 1 ≤ J := Finset.mem_range.1 hj
    have e1 := hv j (by omega)
    have e2 := hv (j + 1) hj'
    rw [← hc.le_iff_le (hvs j) hu, ← hc.lt_iff_lt hu (hvs (j + 1))]
    constructor <;> rintro ⟨a1, a2⟩ <;> constructor <;> linarith
  have hterm : ∀ N : ℕ, ∑ l ∈ Finset.range N,
      (∑ j ∈ Finset.range J, lam j *
        if r j ≤ c (s + l * L / N) - c s ∧ c (s + l * L / N) - c s < r (j + 1) then 1 else 0) *
        (z (s + (l + 1) * L / N) - z (s + l * L / N)) =
      ∑ j ∈ Finset.range J, lam j * ∑ l ∈ Finset.range N,
        (if v j ≤ s + l * L / N ∧ s + l * L / N < v (j + 1) then
          z (s + (l + 1) * L / N) - z (s + l * L / N) else 0) := by
    intro N
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hN : 0 ≤ (l : ℝ) * L / N := by positivity
    rw [if_congr (hband j hj _ (by linarith)) rfl rfl]
    split_ifs <;> ring
  simp_rw [hterm]
  refine tendsto_finsetSum _ fun j hj ↦ (tendsto_sum_ite_grid hz hL ?_ ?_ ?_).const_mul _
  · exact hv0.trans (hvm (Nat.zero_le j))
  · exact hvm (Nat.le_succ j)
  · exact (hvm (Finset.mem_range.1 hj)).trans hvJ

/-- The weight `∑_{j < J} λ_j 1{…}` is at most `∑_{j < J} |λ_j|` in absolute value. -/
lemma abs_sum_band_le (J : ℕ) (lam : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] :
    |∑ j ∈ Finset.range J, lam j * if p j then 1 else 0| ≤ ∑ j ∈ Finset.range J, |lam j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs <;> simp

/-- [INC-P001, Lemma `lem:g-time`, Step 4, all coordinates] Pathwise limit of the exponent
`M_N - A_N`: for continuous `z_k`, clocks `c_k` strictly increasing on `[s, ∞)` and the times
`s ≤ v_{k0} ≤ ⋯ ≤ v_{kJ} ≤ s + L` at which `c_k` has advanced by `r_j`, the exponent of the
grid tends to
`∑_{k, j} λ_{kj} (z_k(v_{k,j+1}) - z_k(v_{kj})) - ½ ∑_{k, j} λ_{kj}² (r_{j+1} - r_j)`. -/
lemma tendsto_grid_exponent {z c : ι → ℝ → ℝ} (hz : ∀ k, Continuous (z k))
    (hcc : ∀ k, Continuous (c k)) {s L : ℝ} (hL : 0 < L)
    (hc : ∀ k, StrictMonoOn (c k) (Set.Ici s)) {J : ℕ} {r : ℕ → ℝ}
    (hr : Monotone r) {v : ι → ℕ → ℝ} (hv : ∀ k, ∀ j ≤ J, c k (v k j) = c k s + r j)
    (hvm : ∀ k, Monotone (v k)) (hv0 : ∀ k, s ≤ v k 0) (hvJ : ∀ k, v k J ≤ s + L)
    (lam : ι → ℕ → ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
      (∑ k, (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) * (z k (s + (l + 1) * L / N) - z k (s + l * L / N)) -
        (1 / 2) * ∑ k, (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) ^ 2 * (c k (s + (l + 1) * L / N) - c k (s + l * L / N)))) atTop
      (𝓝 (∑ k, ∑ j ∈ Finset.range J, lam k j * (z k (v k (j + 1)) - z k (v k j)) -
        (1 / 2) * ∑ k, ∑ j ∈ Finset.range J, lam k j ^ 2 * (r (j + 1) - r j))) := by
  classical
  have hM : ∀ k, Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
      (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) * (z k (s + (l + 1) * L / N) - z k (s + l * L / N))) atTop
      (𝓝 (∑ j ∈ Finset.range J, lam k j * (z k (v k (j + 1)) - z k (v k j)))) := fun k ↦
    tendsto_sum_weight_grid (hz k) (hc k) hL (hv k) (hvm k) (hv0 k) (hvJ k) (lam k)
  have hA : ∀ k, Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
      (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) ^ 2 * (c k (s + (l + 1) * L / N) - c k (s + l * L / N))) atTop
      (𝓝 (∑ j ∈ Finset.range J, lam k j ^ 2 * (r (j + 1) - r j))) := fun k ↦ by
    have h := tendsto_sum_weight_grid (hcc k) (hc k) hL (hv k) (hvm k) (hv0 k) (hvJ k)
      (fun j ↦ lam k j ^ 2)
    have hlim : ∑ j ∈ Finset.range J, lam k j ^ 2 * (c k (v k (j + 1)) - c k (v k j)) =
        ∑ j ∈ Finset.range J, lam k j ^ 2 * (r (j + 1) - r j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [hv k (j + 1) hj', hv k j hj'.le]
      ring
    rw [hlim] at h
    simp_rw [sq_sum_band hr]
    exact h
  have hsplit : ∀ N : ℕ, ∑ l ∈ Finset.range N,
      (∑ k, (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) * (z k (s + (l + 1) * L / N) - z k (s + l * L / N)) -
        (1 / 2) * ∑ k, (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) ^ 2 * (c k (s + (l + 1) * L / N) - c k (s + l * L / N))) =
      ∑ k, ∑ l ∈ Finset.range N, (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) * (z k (s + (l + 1) * L / N) - z k (s + l * L / N)) -
        (1 / 2) * ∑ k, ∑ l ∈ Finset.range N, (∑ j ∈ Finset.range J, lam k j *
          if r j ≤ c k (s + l * L / N) - c k s ∧ c k (s + l * L / N) - c k s < r (j + 1)
          then 1 else 0) ^ 2 * (c k (s + (l + 1) * L / N) - c k (s + l * L / N)) := fun N ↦ by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    exact Finset.sum_comm
  simp_rw [hsplit]
  exact (tendsto_finsetSum _ fun k _ ↦ hM k).sub
    ((tendsto_finsetSum _ fun k _ ↦ hA k).const_mul _)

end GridLimit

/-! ### `(eq:g-laplace)`: the conclusion of Steps 1–4 -/

section Laplace

open Filter Topology

omit [Fintype ι] in
/-- The weight `w_k = ∑_{j < J} λ_{kj} 1{r_j ≤ c₁_k - c₀_k < r_{j+1}}` of a cell is measurable when
the clocks `c₁, c₀` are. -/
lemma measurable_band_weight {c1 c0 : Ω → ι → ℝ} (h1 : Measurable c1) (h0 : Measurable c0)
    (J : ℕ) (r : ℕ → ℝ) (lam : ι → ℕ → ℝ) :
    Measurable fun ω k ↦ ∑ j ∈ Finset.range J, lam k j *
      if r j ≤ c1 ω k - c0 ω k ∧ c1 ω k - c0 ω k < r (j + 1) then (1 : ℝ) else 0 := by
  refine Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
  have hd : Measurable fun ω ↦ c1 ω k - c0 ω k :=
    ((measurable_pi_apply k).comp h1).sub ((measurable_pi_apply k).comp h0)
  exact Measurable.ite ((measurableSet_le measurable_const hd).inter
    (measurableSet_lt hd measurable_const)) measurable_const measurable_const

omit mΩ [Fintype ι] in
/-- The weight of a cell takes finitely many values. -/
lemma finite_range_band_weight [Finite ι] (c1 c0 : Ω → ι → ℝ) (J : ℕ) (r : ℕ → ℝ)
    (lam : ι → ℕ → ℝ) :
    (Set.range fun ω k ↦ ∑ j ∈ Finset.range J, lam k j *
      if r j ≤ c1 ω k - c0 ω k ∧ c1 ω k - c0 ω k < r (j + 1) then (1 : ℝ) else 0).Finite := by
  classical
  refine (Set.finite_range fun b : ι → Fin J → Bool ↦ fun k ↦
    ∑ j : Fin J, lam k j * if b k j then (1 : ℝ) else 0).subset ?_
  rintro _ ⟨ω, rfl⟩
  refine ⟨fun k j ↦ decide (r j ≤ c1 ω k - c0 ω k ∧ c1 ω k - c0 ω k < r (j + 1)), ?_⟩
  funext k
  simp only
  rw [Finset.sum_range (fun j ↦ lam k j *
    if r j ≤ c1 ω k - c0 ω k ∧ c1 ω k - c0 ω k < r (j + 1) then (1 : ℝ) else 0)]
  simp

/-- [INC-P001, Lemma `lem:g-time`, Step 3, the bound on `A_N`] For clocks with slopes at most
`c₊` on `[s, ∞)` and weights `|w_{lk}| ≤ Λ`, `∑_{l < N} ∑_k w_{lk}² (c_k(u_{l+1}) - c_k(u_l))` on
the grid `u_l = s + l L/N` is at most `K Λ² |c₊| L`. -/
lemma sum_sq_weight_mul_le {c : ι → ℝ → ℝ} {s cp L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ k u t, s ≤ u → u ≤ t → 0 ≤ c k t - c k u ∧ c k t - c k u ≤ cp * (t - u))
    {w : ℕ → ι → ℝ} {Λ : ℝ} (hw : ∀ l k, |w l k| ≤ Λ) (N : ℕ) :
    ∑ l ∈ Finset.range N, ∑ k, w l k ^ 2 * (c k (s + (l + 1) * L / N) - c k (s + l * L / N)) ≤
      Fintype.card ι * Λ ^ 2 * (|cp| * L) := by
  have hu : ∀ x : ℝ, 0 ≤ x → s ≤ s + x * L / N := fun x hx ↦
    le_add_of_nonneg_right (by positivity)
  have hstep : ∀ l : ℕ, s + (l : ℝ) * L / N ≤ s + ((l : ℝ) + 1) * L / N := fun l ↦ by
    gcongr; linarith
  have hNL : (N : ℝ) * L / N ≤ L := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0, hL]
    · rw [mul_div_cancel_left₀ _ (by positivity)]
  calc _ ≤ ∑ l ∈ Finset.range N, ∑ k,
          Λ ^ 2 * (c k (s + (l + 1) * L / N) - c k (s + l * L / N)) := by
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (hc k _ _ (hu l l.cast_nonneg) (hstep l)).1
        exact sq_le_sq' (abs_le.1 (hw l k)).1 (abs_le.1 (hw l k)).2
    _ = ∑ k, Λ ^ 2 * (c k (s + N * L / N) - c k s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub (fun l : ℕ ↦ c k (s + l * L / N)) N
        simpa [Nat.cast_add, Nat.cast_one] using this
    _ ≤ ∑ _k : ι, Λ ^ 2 * (|cp| * L) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc _ ≤ cp * (s + N * L / N - s) := (hc k s _ le_rfl (hu N N.cast_nonneg)).2
          _ ≤ |cp| * (N * L / N) := by
              rw [add_sub_cancel_left]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |cp| * L := by gcongr
    _ = Fintype.card ι * Λ ^ 2 * (|cp| * L) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The last step of the proof of [INC-P001, Lemma `lem:g-time`, Step 4]: if
`E[G e^{S_N}] = E[G]` for every `N`, the second moments of `G e^{S_N}` are bounded and
`S_N → X - D` pointwise, then `E[G e^X] = E[G] e^D` (Vitali's theorem,
`MeasureTheory.tendsto_lintegral_of_lintegral_sq_le`). -/
lemma lintegral_mul_exp_eq_of_tendsto [IsProbabilityMeasure P] {G : Ω → ℝ≥0∞}
    (hG1 : ∀ ω, G ω ≤ 1) {Sx : ℕ → Ω → ℝ}
    (hmeas : ∀ N, Measurable fun ω ↦ G ω * ENNReal.ofReal (Real.exp (Sx N ω)))
    (h2 : ∀ N, ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (Sx N ω)) ∂P = ∫⁻ ω, G ω ∂P) {B : ℝ}
    (hsq : ∀ N, ∫⁻ ω, (G ω * ENNReal.ofReal (Real.exp (Sx N ω))) ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp B)) {X : Ω → ℝ} {D : ℝ}
    (hlim : ∀ ω, Tendsto (fun N ↦ Sx N ω) atTop (𝓝 (X ω - D))) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (X ω)) ∂P =
      (∫⁻ ω, G ω ∂P) * ENNReal.ofReal (Real.exp D) := by
  have htend := tendsto_lintegral_of_lintegral_sq_le (μ := P) hmeas
    (fun ω ↦ ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp (hlim ω)))
      (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hG1 ω)))) ENNReal.ofReal_ne_top hsq
  simp_rw [h2] at htend
  have heq := tendsto_nhds_unique tendsto_const_nhds htend
  calc ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (X ω)) ∂P
      = ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (X ω - D)) * ENNReal.ofReal (Real.exp D) ∂P :=
        lintegral_congr fun ω ↦ by
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            sub_add_cancel]
    _ = (∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (X ω - D)) ∂P) * ENNReal.ofReal (Real.exp D) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = _ := by rw [← heq]

/-- [INC-P001, Lemma `lem:g-time`, `(eq:g-laplace)`] Let `𝓗` be a filtration on times `t ∈ ℝ`,
`Z, C` adapted processes with continuous paths, the clocks `C_k` with slopes in `[c₋, c₊]`,
`c₋ > 0`, on `[s, ∞)`, and the exponential martingale identity
`∫⁻_A exp(∑_k h_k (Z_k(t) - Z_k(u)) - ½ ∑_k h_k² (C_k(t) - C_k(u))) dP = P(A)` for `s ≤ u ≤ t`
and `A ∈ 𝓗_u`. Let `0 = r_0 ≤ r_1 ≤ ⋯ ≤ r_J` be levels and `v_{kj} ≥ s`, nondecreasing in `j`,
the times at which the clock `C_k` has advanced by `r_j` since `s`. Then for every
`𝓗_s`-measurable `G` with `0 ≤ G ≤ 1`,
`E[G exp(∑_{k, j} λ_{kj} (Z_k(v_{k,j+1}) - Z_k(v_{kj})))] =
E[G] exp(½ ∑_{k, j} λ_{kj}² (r_{j+1} - r_j))`.
The increments of `Ŷ_k = Z_k ∘ C_k⁻¹` are `Z_k(v_{k,j+1}) - Z_k(v_{kj})`; the paper's
`(eq:g-laplace)` is this identity with `r_0 = 0 < r_1 < ⋯`. Proof: Steps 2–4 on the grid
`u_l = s + l L/N`, `L = r_J/c₋ + 1`, and Vitali's theorem
(`MeasureTheory.tendsto_lintegral_of_lintegral_sq_le`). -/
theorem lintegral_mul_exp_clock_increments [IsProbabilityMeasure P] (ℋ : ℝ → MeasurableSpace Ω)
    (hℋm : Monotone ℋ) (hℋle : ∀ t, ℋ t ≤ mΩ) {Z C : ℝ → Ω → ι → ℝ}
    (hZm : ∀ t, Measurable[ℋ t] (Z t)) (hCm : ∀ t, Measurable[ℋ t] (C t))
    (hZc : ∀ ω k, Continuous fun t ↦ Z t ω k) (hCc : ∀ ω k, Continuous fun t ↦ C t ω k)
    {s cm cp : ℝ} (hcm : 0 < cm)
    (hslope : ∀ ω k u t, s ≤ u → u ≤ t →
      cm * (t - u) ≤ C t ω k - C u ω k ∧ C t ω k - C u ω k ≤ cp * (t - u))
    (hmart : ∀ u t, s ≤ u → u ≤ t → ∀ h : ι → ℝ, ∀ A, MeasurableSet[ℋ u] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ k, h k * (Z t ω k - Z u ω k) -
        (1 / 2) * ∑ k, h k ^ 2 * (C t ω k - C u ω k))) ∂P = P A)
    {J : ℕ} {r : ℕ → ℝ} (hr : Monotone r) (hr0 : r 0 = 0) (lam : ι → ℕ → ℝ)
    {v : ι → ℕ → Ω → ℝ} (hv : ∀ k j ω, j ≤ J → C (v k j ω) ω k = C s ω k + r j)
    (hvm : ∀ k ω, Monotone fun j ↦ v k j ω) (hv0 : ∀ k ω, s ≤ v k 0 ω)
    {G : Ω → ℝ≥0∞} (hG : Measurable[ℋ s] G) (hG1 : ∀ ω, G ω ≤ 1) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (∑ k, ∑ j ∈ Finset.range J,
        lam k j * (Z (v k (j + 1) ω) ω k - Z (v k j ω) ω k))) ∂P =
      (∫⁻ ω, G ω ∂P) * ENNReal.ofReal (Real.exp ((1 / 2) * ∑ k, ∑ j ∈ Finset.range J,
        lam k j ^ 2 * (r (j + 1) - r j))) := by
  classical
  have hrJ : 0 ≤ r J := hr0 ▸ hr (Nat.zero_le J)
  set L : ℝ := r J / cm + 1 with hL_def
  have hL : 0 < L := by positivity
  set D : ℝ := (1 / 2) * ∑ k, ∑ j ∈ Finset.range J, lam k j ^ 2 * (r (j + 1) - r j) with hD
  have hu : ∀ (N : ℕ) (x : ℝ), 0 ≤ x → s ≤ s + x * L / N := fun N x hx ↦
    le_add_of_nonneg_right (by positivity)
  have hstep : ∀ (N l : ℕ), s + (l : ℝ) * L / N ≤ s + ((l : ℝ) + 1) * L / N := fun N l ↦ by
    gcongr; linarith
  have hcast : ∀ (N l : ℕ), s + ((l + 1 : ℕ) : ℝ) * L / N = s + ((l : ℝ) + 1) * L / N :=
    fun N l ↦ by push_cast; ring
  -- the filtration of the grid `N`
  let 𝒢 : ℕ → MeasureTheory.Filtration ℕ mΩ := fun N ↦
    ⟨fun l ↦ ℋ (s + l * L / N), fun i j hij ↦ hℋm (by gcongr), fun l ↦ hℋle _⟩
  -- the increments and the weights of the grid `N`
  obtain ⟨Zi, hZi⟩ : ∃ Zi : ℕ → ℕ → Ω → ι → ℝ, Zi = fun (N l : ℕ) ω k ↦
      Z (s + ((l : ℝ) + 1) * L / N) ω k - Z (s + l * L / N) ω k := ⟨_, rfl⟩
  obtain ⟨Ci, hCi⟩ : ∃ Ci : ℕ → ℕ → Ω → ι → ℝ, Ci = fun (N l : ℕ) ω k ↦
      C (s + ((l : ℝ) + 1) * L / N) ω k - C (s + l * L / N) ω k := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → Ω → ι → ℝ, W = fun (N l : ℕ) ω k ↦ ∑ j ∈ Finset.range J, lam k j *
      if r j ≤ C (s + l * L / N) ω k - C s ω k ∧ C (s + l * L / N) ω k - C s ω k < r (j + 1)
      then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hZ' : ∀ N l, Measurable[𝒢 N (l + 1)] (Zi N l) := fun N l ↦ by
    change Measurable[ℋ (s + ((l + 1 : ℕ) : ℝ) * L / N)] _
    rw [hcast, hZi]
    let _ : MeasurableSpace Ω := ℋ (s + ((l : ℝ) + 1) * L / N)
    exact Measurable.of_eval fun k ↦ ((measurable_pi_apply k).comp (hZm _)).sub
      ((measurable_pi_apply k).comp ((hZm _).mono (hℋm (hstep N l)) le_rfl))
  have hC' : ∀ N l, Measurable[𝒢 N (l + 1)] (Ci N l) := fun N l ↦ by
    change Measurable[ℋ (s + ((l + 1 : ℕ) : ℝ) * L / N)] _
    rw [hcast, hCi]
    let _ : MeasurableSpace Ω := ℋ (s + ((l : ℝ) + 1) * L / N)
    exact Measurable.of_eval fun k ↦ ((measurable_pi_apply k).comp (hCm _)).sub
      ((measurable_pi_apply k).comp ((hCm _).mono (hℋm (hstep N l)) le_rfl))
  have hw' : ∀ N l, Measurable[𝒢 N l] (W N l) := fun N l ↦ by
    rw [hW]
    exact measurable_band_weight (mΩ := ℋ (s + l * L / N)) (hCm _)
      ((hCm s).mono (hℋm (hu N l l.cast_nonneg)) le_rfl) J r lam
  have hwf' : ∀ N l, (Set.range (W N l)).Finite := fun N l ↦ by
    rw [hW]; exact finite_range_band_weight _ _ J r lam
  have hmart' : ∀ N l, ∀ h : ι → ℝ, ∀ A, MeasurableSet[𝒢 N l] A → ∫⁻ ω in A, ENNReal.ofReal
      (Real.exp (∑ k, h k * Zi N l ω k - (1 / 2) * ∑ k, h k ^ 2 * Ci N l ω k)) ∂P = P A :=
    fun N l h A hA ↦ by
      rw [hZi, hCi]
      exact hmart _ _ (hu N l l.cast_nonneg) (hstep N l) h A hA
  have hG' : ∀ N, Measurable[𝒢 N 0] G := fun N ↦ hG.mono (hℋm (by simp)) le_rfl
  -- Step 3: the bound on `A_N`
  set Λ : ℝ := ∑ k, ∑ j ∈ Finset.range J, |lam k j| with hΛ
  set B : ℝ := Fintype.card ι * Λ ^ 2 * (|cp| * L) with hB_def
  have hB : ∀ N ω, ∑ l ∈ Finset.range N, ∑ k, W N l ω k ^ 2 * Ci N l ω k ≤ B := fun N ω ↦ by
    rw [hW, hCi]
    refine sum_sq_weight_mul_le (c := fun k t ↦ C t ω k) hL.le (fun k u t hu hut ↦ ?_)
      (fun l k ↦ ?_) N
    · have := hslope ω k u t hu hut
      exact ⟨by nlinarith, this.2⟩
    · exact (abs_sum_band_le J (lam k) _).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ j ∈ Finset.range J, |lam k j|)
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ k))
  -- the exponent `M_N - A_N` and Steps 2 and 3 for it
  obtain ⟨Sx, hSx⟩ : ∃ Sx : ℕ → Ω → ℝ, Sx = fun N ω ↦ ∑ l ∈ Finset.range N,
      (∑ k, W N l ω k * Zi N l ω k - (1 / 2) * ∑ k, W N l ω k ^ 2 * Ci N l ω k) := ⟨_, rfl⟩
  have hES : ∀ N ω, ∏ l ∈ Finset.range N, ENNReal.ofReal (Real.exp
      (∑ k, W N l ω k * Zi N l ω k - (1 / 2) * ∑ k, W N l ω k ^ 2 * Ci N l ω k)) =
      ENNReal.ofReal (Real.exp (Sx N ω)) := fun N ω ↦ by
    rw [hSx]; exact prod_ofReal_exp N _
  have h2 : ∀ N, ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (Sx N ω)) ∂P = ∫⁻ ω, G ω ∂P := fun N ↦ by
    simp_rw [← hES]
    exact lintegral_mul_prod_exp_weight_eq (𝒢 N) (hZ' N) (hC' N) (hw' N) (hwf' N) (hmart' N)
      (hG' N) N
  have hsq : ∀ N, ∫⁻ ω, (G ω * ENNReal.ofReal (Real.exp (Sx N ω))) ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp B) := fun N ↦ by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (Sx N ω))) ^ 2 ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left' (pow_le_one₀ bot_le (hG1 ω))
      _ ≤ _ := by
          simp_rw [← hES]
          exact lintegral_sq_prod_exp_weight_le (𝒢 N) (hZ' N) (hC' N) (hw' N) (hwf' N)
            (hmart' N) N (hB N)
  have hmeas : ∀ N, Measurable fun ω ↦ G ω * ENNReal.ofReal (Real.exp (Sx N ω)) := fun N ↦ by
    have h := Finset.measurable_prod (Finset.range N) fun l _ ↦ measurable_exp_weight (mΩ := mΩ)
      ((hw' N l).mono ((𝒢 N).le l) le_rfl) ((hZ' N l).mono ((𝒢 N).le _) le_rfl)
      ((hC' N l).mono ((𝒢 N).le _) le_rfl)
    simp_rw [hES] at h
    exact (hG.mono (hℋle s) le_rfl).mul h
  -- Step 4: the pathwise limit
  set X : Ω → ℝ := fun ω ↦ ∑ k, ∑ j ∈ Finset.range J,
    lam k j * (Z (v k (j + 1) ω) ω k - Z (v k j ω) ω k) with hX
  have hlim : ∀ ω, Tendsto (fun N ↦ Sx N ω) atTop (𝓝 (X ω - D)) := fun ω ↦ by
    have hcmono : ∀ k, StrictMonoOn (fun t ↦ C t ω k) (Set.Ici s) := fun k u hu t _ hut ↦ by
      have h1 := (hslope ω k u t hu hut.le).1
      have h2 : 0 < cm * (t - u) := mul_pos hcm (sub_pos.2 hut)
      simp only
      linarith
    have hvJ : ∀ k, v k J ω ≤ s + L := fun k ↦ by
      have h1 := (hslope ω k s (v k J ω) le_rfl ((hv0 k ω).trans (hvm k ω (Nat.zero_le J)))).1
      rw [hv k J ω le_rfl] at h1
      have h2 : v k J ω - s ≤ r J / cm := by rw [le_div_iff₀ hcm]; linarith
      linarith
    rw [hSx, hW, hZi, hCi]
    exact tendsto_grid_exponent (z := fun k t ↦ Z t ω k) (c := fun k t ↦ C t ω k)
      (fun k ↦ hZc ω k) (fun k ↦ hCc ω k) hL hcmono hr (v := fun k j ↦ v k j ω)
      (fun k j hj ↦ hv k j ω hj) (fun k ↦ hvm k ω) (fun k ↦ hv0 k ω) hvJ lam
  exact lintegral_mul_exp_eq_of_tendsto hG1 hmeas h2 hsq hlim

end Laplace

end Incognita.P001
