/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Tail
public import Incognita.P005.NormalisedCompact
public import Incognita.P005.ValueAtInfinity
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # P005, `lem:escape`: compactness modulo the affine group

Proof of the frozen statement `Incognita.Statements.P005.escape` ([INC-P005, Lemma `lem:escape`]).
Write `R_n = τ_{c_n, s_n} P_n`, the law of `(X_n - c_n) / s_n = a_n X_n + b_n` with `a_n = 1 / s_n`
and `b_n = -c_n / s_n`. Along a subsequence, `a_n`, `b_n` and `c_n` converge in `[-∞, ∞]`
(compactness of `EReal`), and:

* `a_n → a ∈ (0, ∞)`, `b_n → b ∈ ℝ`: `R_n → τ_{c, s} P` weakly with `s = 1/a`, `c = -b/a`
  (`tendsto_map_affine`, the affine case of Slutsky's lemma), and `lem:lsc` gives (a);
* `a_n → 0`, `b_n → b ∈ ℝ`: `R_n → δ_b`, and `𝒦_𝒢(δ_b) ≥ 𝒦_∞(κ)` (`lem:lsc` and `lem:atom`)
  gives (b);
* `a_n → a < ∞`, `|b_n| → ∞`, or `a_n → ∞` (`s_n → 0`) and `c_n → ∞`: the mass that `P_n` puts on a
  fixed interval, at least `1/2` eventually (portmanteau), goes to infinity
  (`eventually_le_normalisedKinf_of_abs_gt`), which `lem:tail` makes infinitely expensive (b);
* `s_n → 0` and `c_n → c ∈ ℝ`: the paper's Case 2, `R_n([-M, M]) ≤ P_n([c - η, c + η])`, at most
  `t < 1` eventually since `P` is not a Dirac mass (`eventually_le_normalisedKinf_of_collapse`) (b).

The paper extracts the limits of `c_n`, `s_n` and `c_n / s_n` instead; the four cases are the same,
and the parametrisation by `(a_n, b_n)` makes the exhaustiveness automatic.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- The affine case of Slutsky's lemma: if `P_n → P` weakly, `a_n → a` and `b_n → b`, then the law
of `a_n X_n + b_n` (`X_n ∼ P_n`) converges weakly to the law of `a X + b` (`X ∼ P`). Through the
product `P_n ⊗ δ_{(a_n, b_n)}` (Mathlib's `ProbabilityMeasure.continuous_prod` and
`continuous_diracProba`) and the continuous map `(x, (u, v)) ↦ u x + v`. -/
lemma tendsto_map_affine {Pseq : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    (hP : Tendsto Pseq atTop (𝓝 P)) {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n ↦ (Pseq n).map fun x ↦ a n * x + b n) atTop
      (𝓝 (P.map fun x ↦ a₀ * x + b₀)) := by
  have hF : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2.1 * z.1 + z.2.2 := by fun_prop
  have hprod : Tendsto (fun n ↦ (Pseq n).prod (diracProba (a n, b n))) atTop
      (𝓝 (P.prod (diracProba (a₀, b₀)))) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hP.prodMk_nhds ((continuous_diracProba.tendsto _).comp (ha.prodMk_nhds hb)))
  have key : ∀ (Q : ProbabilityMeasure ℝ) (u v : ℝ),
      (Q.prod (diracProba (u, v))).map (fun z : ℝ × (ℝ × ℝ) ↦ z.2.1 * z.1 + z.2.2) =
        Q.map fun x ↦ u * x + v := by
    intro Q u v
    apply Subtype.ext
    change ((Q : Measure ℝ).prod (Measure.dirac (u, v))).map _ = (Q : Measure ℝ).map _
    rw [Measure.prod_dirac, Measure.map_map hF.measurable (by fun_prop)]
    rfl
  simpa only [key] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hF

/-- `lem:lsc` along a sequence: if `R_n → R` weakly, then `𝒦_𝒢(R) ≤ liminf_n 𝒦_𝒢(R_n)`. -/
lemma normalisedKinf_le_liminf {κ : ℝ} (hκ : 1 < κ) {R : ProbabilityMeasure ℝ}
    {Rseq : ℕ → ProbabilityMeasure ℝ} (h : Tendsto Rseq atTop (𝓝 R)) :
    normalisedKinf κ (R : Measure ℝ) ≤
      liminf (fun n ↦ normalisedKinf κ (Rseq n : Measure ℝ)) atTop :=
  le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (lowerSemicontinuous_normalisedKinf hκ R a ha)).mono fun _ hn ↦ hn.le)

/-- `𝒦_𝒢(δ_y) ≥ 𝒦_∞(κ)`: `𝒢 ⊆ 𝓗_κ` (`lem:G`(a)) and the largest atom (`lem:atom`), as in the proof
of `prop:kinfty`(iii). -/
lemma ofReal_kurtKinfInfty_le_normalisedKinf_dirac {κ : ℝ} (hκ : 1 < κ) (y : ℝ) :
    ENNReal.ofReal (kurtKinfInfty κ) ≤ normalisedKinf κ (Measure.dirac y) :=
  le_iInf₂ fun _ hQ ↦ ofReal_kurtKinfInfty_le_klDiv_dirac hκ ((normalised_moments hκ).1 hQ) y

/-- `lem:tail` in real numbers: if `R([-M, M]ᶜ) ≥ ρ > 0` and
`B + log 2 ≤ ρ log (M⁴ / (4 κ²))` with `4 κ² / M⁴ ≤ 1`, then `𝒦_𝒢(R) ≥ B`. -/
lemma ofReal_le_normalisedKinf_of_tail {κ : ℝ} (hκ : 1 < κ) {R : Measure ℝ}
    [IsProbabilityMeasure R] {ρ M B : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hRM : ENNReal.ofReal ρ ≤ R (Set.Icc (-M) M)ᶜ) (hq1 : 4 * κ ^ 2 / M ^ 4 ≤ 1)
    (hB : B + Real.log 2 ≤ ρ * -Real.log (4 * κ ^ 2 / M ^ 4)) :
    ENNReal.ofReal B ≤ normalisedKinf κ R := by
  have h := (normalisedKinf_tail hκ).1 R inferInstance _
    (measurableSet_Icc (a := -M) (b := M)).compl
  have hS := (normalisedKinf_tail hκ).2 M hM
  set q := 4 * κ ^ 2 / M ^ 4 with hq
  have hq0 : 0 < q := by positivity
  have hlog : ((-Real.log q : ℝ) : EReal) ≤
      -ENNReal.log (⨆ Q ∈ normalisedKurtosisLaws κ, Q (Set.Icc (-M) M)ᶜ) := by
    rw [EReal.coe_neg, EReal.neg_le_neg_iff, ← ENNReal.log_ofReal_of_pos hq0]
    exact ENNReal.log_monotone hS
  have hnn : (0 : EReal) ≤ ((-Real.log q : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (neg_nonneg.2 (Real.log_nonpos hq0.le hq1))
  have hR : ((ρ : ℝ) : EReal) ≤ ((R (Set.Icc (-M) M)ᶜ : ℝ≥0∞) : EReal) := by
    calc ((ρ : ℝ) : EReal) = ((ENNReal.ofReal ρ : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hρ.le]
      _ ≤ _ := EReal.coe_ennreal_le_coe_ennreal_iff.2 hRM
  have hmain : ((B : ℝ) : EReal) ≤ ((normalisedKinf κ R : ℝ≥0∞) : EReal) := by
    calc ((B : ℝ) : EReal) ≤ ((ρ * -Real.log q - Real.log 2 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 (by linarith)
      _ = ((ρ : ℝ) : EReal) * ((-Real.log q : ℝ) : EReal) - ((Real.log 2 : ℝ) : EReal) := by
          rw [EReal.coe_sub, EReal.coe_mul]
      _ ≤ _ := EReal.sub_le_sub (mul_le_mul hR hlog hnn (EReal.coe_ennreal_nonneg _)) le_rfl
      _ ≤ _ := h
  rcases le_total B 0 with hB0 | hB0
  · rw [ENNReal.ofReal_of_nonpos hB0]
    exact bot_le
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hB0]
    exact hmain

/-- If the laws `R_n` keep a mass `ρ > 0` outside every interval `[-M, M]`, then `𝒦_𝒢(R_n) → ∞`:
for every `B`, eventually `𝒦_𝒢(R_n) ≥ B` (`lem:tail` with `M` large). -/
lemma eventually_ofReal_le_normalisedKinf {κ : ℝ} (hκ : 1 < κ) {R : ℕ → Measure ℝ}
    (hR1 : ∀ n, IsProbabilityMeasure (R n)) {ρ : ℝ} (hρ : 0 < ρ)
    (hR : ∀ M > 0, ∀ᶠ n in atTop, ENNReal.ofReal ρ ≤ R n (Set.Icc (-M) M)ᶜ) (B : ℝ) :
    ∀ᶠ n in atTop, ENNReal.ofReal B ≤ normalisedKinf κ (R n) := by
  set q := Real.exp (-((|B| + 1) / ρ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hκ0 : 0 < 4 * κ ^ 2 := by positivity
  set M := 4 * κ ^ 2 / q + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 4 * κ ^ 2 / q := by positivity
    linarith
  have hM0 : 0 < M := by linarith
  have hqM : 4 * κ ^ 2 / M ^ 4 ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : M ≤ M ^ 4 := le_self_pow₀ hM1 (by norm_num)
    have h2 : 4 * κ ^ 2 ≤ q * M := by
      rw [hM, mul_add, mul_div_cancel₀ _ hq0.ne']
      linarith
    nlinarith
  have hq'0 : 0 < 4 * κ ^ 2 / M ^ 4 := by positivity
  filter_upwards [hR M hM0] with n hn
  have := hR1 n
  refine ofReal_le_normalisedKinf_of_tail hκ hρ hM0 hn (hqM.trans hq1) ?_
  have hlog : -Real.log q ≤ -Real.log (4 * κ ^ 2 / M ^ 4) :=
    neg_le_neg (Real.log_le_log hq'0 hqM)
  have hlogq : -Real.log q = (|B| + 1) / ρ := by rw [hq, Real.log_exp, neg_neg]
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  calc B + Real.log 2 ≤ |B| + 1 := by linarith [le_abs_self B]
    _ = ρ * -Real.log q := by rw [hlogq, mul_div_cancel₀ _ hρ.ne']
    _ ≤ ρ * -Real.log (4 * κ ^ 2 / M ^ 4) := mul_le_mul_of_nonneg_left hlog hρ.le

/-- The escapes of Cases 3 and 4 of the paper: if `P_n → P` weakly and, for every bounded interval
`(-M', M')` and every `M`, eventually `|f_n| > M` on `(-M', M')`, then `𝒦_𝒢(P_n ∘ f_n⁻¹) → ∞`.
A fixed interval carries a mass at least `1/2` under `P_n` eventually (portmanteau). -/
lemma eventually_le_normalisedKinf_of_abs_gt {κ : ℝ} (hκ : 1 < κ) {P : ProbabilityMeasure ℝ}
    {Pseq : ℕ → ProbabilityMeasure ℝ} (hPseq : Tendsto Pseq atTop (𝓝 P)) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, Measurable (f n))
    (h : ∀ M' M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Set.Ioo (-M') M', M < |f n x|) (B : ℝ) :
    ∀ᶠ n in atTop, ENNReal.ofReal B ≤ normalisedKinf κ ((Pseq n : Measure ℝ).map (f n)) := by
  have hU : Tendsto (fun k : ℕ ↦ (P : Measure ℝ) (Set.Ioo (-(k : ℝ)) k)) atTop (𝓝 1) := by
    have hmono : Monotone fun k : ℕ ↦ Set.Ioo (-(k : ℝ)) k := fun i j hij ↦
      Set.Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij)
    have hun : (⋃ k : ℕ, Set.Ioo (-(k : ℝ)) k) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      exact ⟨k, neg_lt.1 ((neg_le_abs x).trans_lt hk), (le_abs_self x).trans_lt hk⟩
    have := tendsto_measure_iUnion_atTop (μ := (P : Measure ℝ)) hmono
    rwa [hun, measure_univ] at this
  obtain ⟨k, hk⟩ := (hU.eventually (lt_mem_nhds (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))).exists
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hPseq
    (isOpen_Ioo (a := -(k : ℝ)) (b := k))
  have hev : ∀ᶠ n in atTop, 2⁻¹ < (Pseq n : Measure ℝ) (Set.Ioo (-(k : ℝ)) k) :=
    eventually_lt_of_lt_liminf (hk.trans_le hlim)
  refine eventually_ofReal_le_normalisedKinf hκ (R := fun n ↦ (Pseq n : Measure ℝ).map (f n))
    (fun _ ↦ inferInstance) (ρ := 1 / 2) (by norm_num)
    (fun M _ ↦ ?_) B
  filter_upwards [hev, h k M] with n hn hfn
  rw [Measure.map_apply (hf n) measurableSet_Icc.compl, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  refine hn.le.trans (measure_mono fun x hx ↦ ?_)
  have := hfn x hx
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
  rcases le_or_gt 0 (f n x) with h0 | h0
  · rw [abs_of_nonneg h0] at this
    exact Or.inr this
  · rw [abs_of_neg h0] at this
    exact Or.inl (by linarith)

/-- `P = δ_x` as soon as `P({x}) = 1`. -/
lemma eq_dirac_of_measure_singleton {P : Measure ℝ} [IsProbabilityMeasure P] {x : ℝ}
    (h : P {x} = 1) : P = Measure.dirac x := by
  ext A hA
  rw [Measure.dirac_apply' x hA]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact le_antisymm prob_le_one
      (h.symm.le.trans (measure_mono (Set.singleton_subset_iff.2 hx)))
  · rw [Set.indicator_of_notMem hx]
    have hc : P {x}ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton x), h, tsub_self]
    refine measure_mono_null (fun y hy ↦ ?_) hc
    rintro rfl
    exact hx hy

/-- Case 2 of the paper: if `P_n → P` weakly, `P` is not a Dirac mass, `c_n → c ∈ ℝ` and
`s_n ↓ 0`, then `𝒦_𝒢(τ_{c_n, s_n} P_n) → ∞`. A small interval `[c - η, c + η]` has
`P`-mass `< t < 1`, hence `P_n`-mass `< t` eventually (portmanteau), and it contains the preimage
of `[-M, M]`. -/
lemma eventually_le_normalisedKinf_of_collapse {κ : ℝ} (hκ : 1 < κ) {P : ProbabilityMeasure ℝ}
    (hPdirac : ∀ x : ℝ, (P : Measure ℝ) ≠ Measure.dirac x) {Pseq : ℕ → ProbabilityMeasure ℝ}
    (hPseq : Tendsto Pseq atTop (𝓝 P)) {c s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hs0 : Tendsto s atTop (𝓝 0)) (B : ℝ) :
    ∀ᶠ n in atTop, ENNReal.ofReal B ≤
      normalisedKinf κ ((Pseq n : Measure ℝ).map fun x ↦ (x - c n) / s n) := by
  have hP1 : (P : Measure ℝ) {c₀} < 1 :=
    lt_of_le_of_ne prob_le_one fun h ↦ hPdirac c₀ (eq_dirac_of_measure_singleton h)
  obtain ⟨t, ht, ht1⟩ := exists_between hP1
  have hball : Tendsto (fun r ↦ (P : Measure ℝ) (Metric.cthickening r {c₀})) (𝓝 0)
      (𝓝 ((P : Measure ℝ) {c₀})) :=
    tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 (hball.eventually (gt_mem_nhds ht))
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  have hPη : (P : Measure ℝ) (Metric.closedBall c₀ η) < t := by
    have := hεt (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith)
    rwa [Metric.cthickening_singleton _ hη0.le] at this
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPseq
    (Metric.isClosed_closedBall (x := c₀) (ε := η))
  have hev : ∀ᶠ n in atTop, (Pseq n : Measure ℝ) (Metric.closedBall c₀ η) < t :=
    eventually_lt_of_limsup_lt (hlim.trans_lt hPη)
  have hρ : 0 < (1 - t).toReal := ENNReal.toReal_pos (tsub_pos_of_lt ht1).ne' (by simp)
  have hmeas : ∀ n, Measurable fun x : ℝ ↦ (x - c n) / s n := fun n ↦ by fun_prop
  refine eventually_ofReal_le_normalisedKinf hκ
    (R := fun n ↦ (Pseq n : Measure ℝ).map fun x ↦ (x - c n) / s n)
    (fun _ ↦ inferInstance) hρ (fun M hM ↦ ?_) B
  have hc' : ∀ᶠ n in atTop, |c n - c₀| < η / 2 := by
    have := (Metric.tendsto_nhds.1 hc) (η / 2) (by positivity)
    simpa [Real.dist_eq] using this
  have hs' : ∀ᶠ n in atTop, s n < η / (2 * M) :=
    hs0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, hc', hs'] with n hn hcn hsn
  rw [ENNReal.ofReal_toReal (by simp), prob_compl_eq_one_sub measurableSet_Icc]
  refine tsub_le_tsub_left (le_trans ?_ hn.le) 1
  rw [Measure.map_apply (hmeas n) measurableSet_Icc]
  refine measure_mono fun x hx ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Icc] at hx
  have hsM : M * s n < η / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hsn
    linarith
  have hxc : |x - c n| ≤ M * s n := by
    rw [abs_le]
    constructor
    · have := (le_div_iff₀ (hs n)).1 hx.1
      linarith
    · have := (div_le_iff₀ (hs n)).1 hx.2
      linarith
  rw [Metric.mem_closedBall, Real.dist_eq]
  calc |x - c₀| = |(x - c n) + (c n - c₀)| := by ring_nf
    _ ≤ |x - c n| + |c n - c₀| := abs_add_le _ _
    _ ≤ η := by linarith

/-- [INC-P005, Lemma `lem:escape`] Let `κ > 1`, let `P` be a law that is not a Dirac mass, let
`P_n → P` weakly, and let `c_n ∈ ℝ` be bounded below and `s_n > 0`. Put
`R_n := τ_{c_n, s_n} P_n`. There is a subsequence along which either (a)
`(c_n, s_n) → (c, s) ∈ ℝ × (0, ∞)` and `liminf_n 𝒦_𝒢(R_n) ≥ 𝒦_𝒢(τ_{c, s} P)`, or (b)
`liminf_n 𝒦_𝒢(R_n) ≥ 𝒦_∞(κ)`.

The subsequence makes `1 / s_n`, `-c_n / s_n` and `c_n` converge in `[-∞, ∞]`; the cases are those
of the module docstring. -/
theorem escape {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.ProbabilityMeasure ℝ}
    (hPdirac : ∀ x : ℝ, (P : MeasureTheory.Measure ℝ) ≠ MeasureTheory.Measure.dirac x)
    {Pseq : ℕ → MeasureTheory.ProbabilityMeasure ℝ}
    (hPseq : Filter.Tendsto Pseq Filter.atTop (nhds P))
    {c s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hc : BddBelow (Set.range c)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ c₀ s₀ : ℝ, 0 < s₀ ∧
          Filter.Tendsto (fun n ↦ (c (φ n), s (φ n))) Filter.atTop (nhds (c₀, s₀)) ∧
          Incognita.StochasticBandits.normalisedKinf κ
              ((P : MeasureTheory.Measure ℝ).map fun x ↦ (x - c₀) / s₀) ≤
            Filter.liminf (fun n ↦ Incognita.StochasticBandits.normalisedKinf κ
              ((Pseq (φ n) : MeasureTheory.Measure ℝ).map fun x ↦ (x - c (φ n)) / s (φ n)))
              Filter.atTop) ∨
        ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) ≤
          Filter.liminf (fun n ↦ Incognita.StochasticBandits.normalisedKinf κ
            ((Pseq (φ n) : MeasureTheory.Measure ℝ).map fun x ↦ (x - c (φ n)) / s (φ n)))
            Filter.atTop) := by
  obtain ⟨cmin, hcmin⟩ := hc
  have hcmin' : ∀ n, cmin ≤ c n := fun n ↦ hcmin ⟨n, rfl⟩
  obtain ⟨⟨La, Lb, Lc⟩, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq
    (fun n ↦ ((((s n)⁻¹ : ℝ) : EReal), ((-c n / s n : ℝ) : EReal), ((c n : ℝ) : EReal)))
  refine ⟨φ, hφ, ?_⟩
  have hA : Tendsto (fun n ↦ (((s (φ n))⁻¹ : ℝ) : EReal)) atTop (𝓝 La) :=
    (continuous_fst.tendsto _).comp hL
  have hB : Tendsto (fun n ↦ ((-c (φ n) / s (φ n) : ℝ) : EReal)) atTop (𝓝 Lb) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hL
  have hC : Tendsto (fun n ↦ ((c (φ n) : ℝ) : EReal)) atTop (𝓝 Lc) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hL
  clear hL
  have hP' : Tendsto (fun n ↦ Pseq (φ n)) atTop (𝓝 P) := hPseq.comp hφ.tendsto_atTop
  have hmap : ∀ n, (fun x : ℝ ↦ (x - c n) / s n) = fun x ↦ (s n)⁻¹ * x + -c n / s n := by
    intro n
    funext x
    ring
  set G := fun n ↦ normalisedKinf κ
    ((Pseq (φ n) : Measure ℝ).map fun x ↦ (x - c (φ n)) / s (φ n)) with hG
  have hb_of : (∀ B : ℝ, ∀ᶠ n in atTop, ENNReal.ofReal B ≤ G n) →
      ENNReal.ofReal (kurtKinfInfty κ) ≤ liminf G atTop :=
    fun h ↦ le_liminf_of_le (by isBoundedDefault) (h _)
  have hesc : (∀ M' M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Set.Ioo (-M') M',
      M < |(x - c (φ n)) / s (φ n)|) → ENNReal.ofReal (kurtKinfInfty κ) ≤ liminf G atTop :=
    fun h ↦ hb_of (eventually_le_normalisedKinf_of_abs_gt hκ hP' (fun n ↦ by fun_prop) h)
  induction La using EReal.rec with
  | bot =>
    exfalso
    obtain ⟨n, hn⟩ := (EReal.tendsto_nhds_bot_iff_real.1 hA 0).exists
    exact (inv_pos.2 (hs (φ n))).not_gt (EReal.coe_lt_coe_iff.1 hn)
  | top =>
    have hsinv : Tendsto (fun n ↦ (s (φ n))⁻¹) atTop atTop :=
      tendsto_atTop.2 fun x ↦ (EReal.tendsto_nhds_top_iff_real.1 hA x).mono
        fun n hn ↦ (EReal.coe_lt_coe_iff.1 hn).le
    have hs0 : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 0) := by
      exact (tendsto_inv_atTop_zero.comp hsinv).congr fun n ↦ inv_inv _
    right
    induction Lc using EReal.rec with
    | bot =>
      exfalso
      obtain ⟨n, hn⟩ := (EReal.tendsto_nhds_bot_iff_real.1 hC cmin).exists
      exact (hcmin' (φ n)).not_gt (EReal.coe_lt_coe_iff.1 hn)
    | coe c₀ =>
      exact hb_of (eventually_le_normalisedKinf_of_collapse hκ hPdirac hP' (fun n ↦ hs (φ n))
        (EReal.tendsto_coe.1 hC) hs0)
    | top =>
      refine hesc fun M' M ↦ ?_
      filter_upwards [EReal.tendsto_nhds_top_iff_real.1 hC (M' + 1),
        hsinv.eventually_gt_atTop M] with n hcn hsn
      intro x hx
      have hcn' := EReal.coe_lt_coe_iff.1 hcn
      have hsp := hs (φ n)
      have hle : (x - c (φ n)) / s (φ n) ≤ -(s (φ n))⁻¹ := by
        rw [div_le_iff₀ hsp, neg_mul, inv_mul_cancel₀ hsp.ne']
        linarith [hx.2]
      rw [abs_of_neg (by linarith [inv_pos.2 hsp])]
      linarith
  | coe a =>
    have ha : Tendsto (fun n ↦ (s (φ n))⁻¹) atTop (𝓝 a) := EReal.tendsto_coe.1 hA
    have ha0 : 0 ≤ a := ge_of_tendsto' ha fun n ↦ (inv_pos.2 (hs (φ n))).le
    have hux : ∀ᶠ n in atTop, ∀ M' : ℝ, ∀ x ∈ Set.Ioo (-M') M',
        |(s (φ n))⁻¹ * x| ≤ (a + 1) * |M'| := by
      filter_upwards [ha.eventually (gt_mem_nhds (lt_add_one a))] with n han M' x hx
      rw [abs_mul, abs_of_pos (inv_pos.2 (hs (φ n)))]
      exact mul_le_mul han.le (abs_lt.2 ⟨by linarith [hx.1, le_abs_self M'],
        by linarith [hx.2, le_abs_self M']⟩).le (abs_nonneg _) (by linarith)
    induction Lb using EReal.rec with
    | bot =>
      right
      refine hesc fun M' M ↦ ?_
      filter_upwards [EReal.tendsto_nhds_bot_iff_real.1 hB (-(M + (a + 1) * |M'|)), hux]
        with n hbn hun
      intro x hx
      have hbn' := EReal.coe_lt_coe_iff.1 hbn
      have h1 := hun M' x hx
      rw [congrFun (hmap (φ n)) x]
      refine lt_abs.2 (Or.inr ?_)
      linarith [le_abs_self ((s (φ n))⁻¹ * x)]
    | top =>
      right
      refine hesc fun M' M ↦ ?_
      filter_upwards [EReal.tendsto_nhds_top_iff_real.1 hB (M + (a + 1) * |M'|), hux]
        with n hbn hun
      intro x hx
      have hbn' := EReal.coe_lt_coe_iff.1 hbn
      have h1 := hun M' x hx
      rw [congrFun (hmap (φ n)) x]
      refine lt_abs.2 (Or.inl ?_)
      linarith [neg_abs_le ((s (φ n))⁻¹ * x)]
    | coe b =>
      have hb : Tendsto (fun n ↦ -c (φ n) / s (φ n)) atTop (𝓝 b) := EReal.tendsto_coe.1 hB
      have hR := tendsto_map_affine hP' ha hb
      have hlsc : normalisedKinf κ ((P.map fun x ↦ a * x + b : ProbabilityMeasure ℝ) : Measure ℝ)
          ≤ liminf G atTop := by
        have hG' : G = fun n ↦ normalisedKinf κ
            (((Pseq (φ n)).map fun x ↦ (s (φ n))⁻¹ * x + -c (φ n) / s (φ n) :
              ProbabilityMeasure ℝ) : Measure ℝ) := by
          funext n
          exact congrArg (fun f ↦ normalisedKinf κ ((Pseq (φ n) : Measure ℝ).map f))
            (hmap (φ n))
        rw [hG']
        exact normalisedKinf_le_liminf hκ hR
      rcases ha0.eq_or_lt with rfl | ha0
      · right
        refine le_trans ?_ hlsc
        have hδ : ((P.map fun x ↦ 0 * x + b : ProbabilityMeasure ℝ) : Measure ℝ) =
            Measure.dirac b := by
          simp [Measure.map_const]
        rw [hδ]
        exact ofReal_kurtKinfInfty_le_normalisedKinf_dirac hκ b
      · left
        refine ⟨-b / a, a⁻¹, inv_pos.2 ha0, ?_, ?_⟩
        · have h1 : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 a⁻¹) := by
            simpa using ha.inv₀ ha0.ne'
          have h2 : Tendsto (fun n ↦ c (φ n)) atTop (𝓝 (-b / a)) := by
            have := (hb.div ha ha0.ne').neg
            rw [← neg_div] at this
            refine this.congr fun n ↦ ?_
            have := (hs (φ n)).ne'
            simp only [Pi.div_apply]
            field_simp
          exact h2.prodMk_nhds h1
        · have hf : (fun x ↦ (x - -b / a) / a⁻¹) = fun x ↦ a * x + b := by
            funext x
            field_simp
            ring
          rw [hf]
          exact hlsc

end Incognita.P005
