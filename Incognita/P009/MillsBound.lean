/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Explosion
public import Incognita.P009.Ghosts
public import Incognita.P009.Mills
public import Incognita.P009.RobbinsMixture
public import Incognita.P009.Undershoot

/-! # P009, `lem:mills`(b), (c): the bound on the Mills factor

* `mills_bound` [INC-P009, Lemma `lem:mills`(b)]: `Q_n ≤ min {1, C_J / (γ √n)}`, from
  `integral_exp_undershoot_le` (which replaces the Berry–Esseen inequality of the paper's proof) at
  the law `P_{λ*}`, whose variance `ψ''(λ*)` is at least `v₋` and whose third absolute central
  moment is at most `ρ̄`, a finite supremum (`bddAbove_third_moment`), and `γ ≤ a₂ - a₁`;
* `mills_gaussian_zone` [INC-P009, Lemma `lem:mills`(c)]: in the Gaussian zone
  `ℓ/n = I(λ*, w) ≤ v₊ (w - λ*)² / 2`.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.P009

section ThirdMoment

open ProbabilityTheory Real

variable {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}

/-- **The third absolute central moments are bounded on a compact of parameters**: for
`[a₁, a₂] ⊆ int Θ`, `t ↦ E_t |X - ψ'(t)|³` is bounded on `[a₁, a₂]`. With `δ > 0` such that
`[a₁ - δ, a₂ + δ] ⊆ int Θ`, `(δ |y|)³ / 6 ≤ e^{δ y} + e^{-δ y}`, and the mean of the right-hand side
at `y = X - ψ'(t)` is a continuous function of `t`. -/
lemma bddAbove_third_moment [NeZero 𝔪]
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) :
    BddAbove ((fun t ↦ ∫ x, |x - deriv (cgf id 𝔪) t| ^ 3 ∂(𝔪.expFamily id t)) ''
      Set.Icc a₁ a₂) := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open isOpen_interior hA
  have hmem : ∀ t ∈ Set.Icc a₁ a₂, ∀ s, |s - t| ≤ δ → s ∈ interior (integrableExpSet id 𝔪) :=
    fun t ht s hs ↦ hsub (Metric.mem_cthickening_of_dist_le s t δ _ ht hs)
  set ψ := cgf id 𝔪 with hψ
  set B : ℝ → ℝ := fun t ↦ 6 / δ ^ 3 * (exp (-(δ * deriv ψ t)) * exp (ψ (t + δ) - ψ t) +
    exp (δ * deriv ψ t) * exp (ψ (t - δ) - ψ t)) with hB
  have hψc : ContinuousOn ψ (interior (integrableExpSet id 𝔪)) := analyticOnNhd_cgf.continuousOn
  have hdc : ContinuousOn (deriv ψ) (Set.Icc a₁ a₂) :=
    (analyticOnNhd_cgf.deriv.continuousOn).mono hA
  have hp : ContinuousOn (fun t ↦ ψ (t + δ)) (Set.Icc a₁ a₂) :=
    hψc.comp (by fun_prop) fun t ht ↦ hmem t ht _ (by simp [abs_of_pos hδ])
  have hq : ContinuousOn (fun t ↦ ψ (t - δ)) (Set.Icc a₁ a₂) :=
    hψc.comp (by fun_prop) fun t ht ↦ hmem t ht _ (by simp [abs_of_pos hδ])
  have hψA := hψc.mono hA
  have hBc : ContinuousOn B (Set.Icc a₁ a₂) :=
    continuousOn_const.mul (((continuousOn_const.mul hdc).neg.rexp.mul (hp.sub hψA).rexp).add
      ((continuousOn_const.mul hdc).rexp.mul (hq.sub hψA).rexp))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hBc
  refine ⟨C, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine le_trans ?_ (hC (Set.mem_image_of_mem B ht))
  have htI := interior_subset (hA ht)
  obtain ⟨i1, e1⟩ := integral_exp_mul_expFamily 𝔪 htI
    (interior_subset (hmem t ht (t + δ) (by simp [abs_of_pos hδ])))
  obtain ⟨i2, e2⟩ := integral_exp_mul_expFamily 𝔪 htI
    (interior_subset (hmem t ht (t - δ) (by simp [abs_of_pos hδ])))
  rw [show t + δ - t = δ by ring] at i1 e1
  rw [show t - δ - t = -δ by ring] at i2 e2
  set m := deriv ψ t with hm
  have hpt : ∀ x, |x - m| ^ 3 ≤ 6 / δ ^ 3 *
      (exp (-(δ * m)) * exp (δ * x) + exp (δ * m) * exp (-δ * x)) := fun x ↦ by
    have h1 := pow_div_factorial_le_exp (x := δ * |x - m|) (by positivity) 3
    have h2 : exp (δ * |x - m|) ≤ exp (δ * (x - m)) + exp (-(δ * (x - m))) := by
      rcases abs_cases (x - m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [exp_pos (-(δ * (x - m)))]
      · rw [mul_neg]; linarith [exp_pos (δ * (x - m))]
    rw [← exp_add, ← exp_add, show -(δ * m) + δ * x = δ * (x - m) by ring,
      show δ * m + -δ * x = -(δ * (x - m)) by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    norm_num [Nat.factorial, mul_pow] at h1
    linarith
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ by positivity)
    (((i1.const_mul _).add (i2.const_mul _)).const_mul _)
    (Filter.Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  refine congrArg (6 / δ ^ 3 * ·) ((integral_add (i1.const_mul _) (i2.const_mul _)).trans ?_)
  rw [integral_const_mul, integral_const_mul, e1, e2]

end ThirdMoment

/-- [INC-P009, Lemma `lem:mills`(b)] In the setting of `lem:mills` (`𝒜 = [a₁, a₂]` compact,
`a₁ < w < θ ≤ a₂`, `ℓ > 0`, `n ≥ 1`, `λ*`, `z` as in `lem:glr-index`(iii), `γ = θ - λ*`,
`Q_n = E_{λ*}[e^{-γ (n z - S_n)} 1{S_n < n z}]`), `Q_n ≤ min {1, C_J / (γ √n)}`, where
`C_J = e/(e - 1) (1/√(2π v₋) + 2 · 0.4748 ρ̄ |𝒜| / v₋^{3/2})`, `v₋ = min_𝒜 ψ''`,
`ρ̄ = max_{t ∈ 𝒜} E_t |X - ψ'(t)|³` and `|𝒜| = a₂ - a₁`.

`Q_n ≤ 1` since the integrand is at most `1`; the second bound is `integral_exp_undershoot_le` at
the law `P_{λ*}` with `v = v₋` and `ρ = ρ̄`, and `γ ≤ a₂ - a₁`. The hypotheses `ℓ > 0` and the
maximality of `λ*` are not used. -/
@[nolint unusedArguments]
theorem mills_bound (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (_hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (_hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (_hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    {Ω' : Type*} [MeasurableSpace Ω'] {ℙ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure ℙ'] {Y : ℕ → Ω' → ℝ}
    (hY : ∀ i, ProbabilityTheory.HasLaw (Y i) (𝔪.expFamily id lam) ℙ')
    (hYind : ProbabilityTheory.iIndepFun Y ℙ') :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let γ := θ - lam
    let Q := ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < n * z then
      Real.exp (-(γ * (n * z - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂ℙ'
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    Q ≤ min 1 (CJ / (γ * √n)) := by
  intro ψ z γ Q vmin ρbar CJ
  have hlamA : lam ∈ Set.Icc a₁ a₂ := ⟨hlam.1, hlam.2.le.trans (hwθ.le.trans hθ)⟩
  have hlamI := hA hlamA
  have hprob := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) (interior_subset hlamI)
  have hγ : 0 < γ := sub_pos.mpr (hlam.2.trans hwθ)
  have hγA : γ ≤ a₂ - a₁ := sub_le_sub hθ hlam.1
  have hv0 : 0 < vmin :=
    (sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA rfl rfl).1
  have hmean : ∫ x, x ∂(𝔪.expFamily id lam) = deriv ψ lam := Measure.integral_expFamily hlamI
  have hvar : ∫ x, (x - deriv ψ lam) ^ 2 ∂(𝔪.expFamily id lam) = iteratedDeriv 2 ψ lam := by
    rw [← Measure.variance_expFamily hlamI, ProbabilityTheory.variance_eq_integral aemeasurable_id]
    simp only [id, hmean]
  have hv : vmin ≤ ∫ x, (x - deriv ψ lam) ^ 2 ∂(𝔪.expFamily id lam) := by
    rw [hvar]; exact (iteratedDeriv_two_cgf_mem_Icc hA rfl rfl hlamA).1
  have hρ : ∫ x, |x - deriv ψ lam| ^ 3 ∂(𝔪.expFamily id lam) ≤ ρbar :=
    le_csSup (bddAbove_third_moment hA) (Set.mem_image_of_mem _ hlamA)
  have h3 := Measure.memLp_expFamily (T := id) hlamI 3
  -- `ρ̄ > 0`: otherwise `|φ(t)|² ≤ 1 - v₋ t² < 0` at `t = 2 / √v₋`
  have hρ0 : 0 < ρbar := by
    by_contra! h
    have h1 := (sq_nonneg _).trans (sq_norm_charFun_le h3 hmean (2 / √vmin))
    have h2 := mul_le_mul_of_nonneg_right hv (sq_nonneg (2 / √vmin))
    rw [div_pow, Real.sq_sqrt hv0.le, mul_div_cancel₀ _ hv0.ne'] at h2
    rw [div_pow, Real.sq_sqrt hv0.le] at h1
    linarith [mul_nonpos_of_nonpos_of_nonneg (hρ.trans h) (pow_nonneg (abs_nonneg (2 / √vmin)) 3)]
  refine le_min ?_ ?_
  · -- the integrand is at most `1`
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ ?_)
      (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (by simp)
    · split_ifs
      exacts [(Real.exp_pos _).le, le_rfl]
    · split_ifs with h
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le (sub_nonneg.mpr h.le)))
      · exact zero_le_one
  · refine (integral_exp_undershoot_le h3 hmean hv0 hv hρ0 hρ hY hYind hn hγ
      (n * z)).trans ?_
    have hn' : (0 : ℝ) < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hs : 0 < √(2 * Real.pi * vmin) := by positivity
    have hsv : 0 < √vmin := by positivity
    have hpow : vmin ^ (3 / 2 : ℝ) = vmin * √vmin := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h1 : 2 * 0.4748 * ρbar / (vmin * √vmin * √n) ≤
        2 * 0.4748 * ρbar * (a₂ - a₁) / (vmin * √vmin) / (γ * √n) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 0 ≤ 2 * 0.4748 * ρbar * (vmin * √vmin * √n) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hγA h2]
    calc _ ≤ Real.exp 1 / (Real.exp 1 - 1) * (1 / (γ * (√(2 * Real.pi * vmin) * √n)) +
          2 * 0.4748 * ρbar * (a₂ - a₁) / (vmin * √vmin) / (γ * √n)) := by gcongr
      _ = CJ / (γ * √n) := by
        simp only [CJ]
        rw [hpow]
        field_simp

/-- [INC-P009, Lemma `lem:mills`(c)] In the setting of `lem:mills` (`𝒜 = [a₁, a₂]` compact,
`a₁ < w < θ ≤ a₂`, `ℓ > 0`, `n ≥ 1`, `λ*`, `z` as in `lem:glr-index`(iii), `γ = θ - λ*`,
`D_n = n I(w, θ) + n (θ - w) (ψ'(w) - z)`, `Q_n = E_{λ*}[e^{-γ (n z - S_n)} 1{S_n < n z}]`, `C_J` as
in (b)), in the Gaussian zone (`I(a₁, w) > ℓ/n`): `Q_n ≤ C_J √(v₊ / (2ℓ))` and
`D_n ≥ n I(w, θ) + (θ - w) v₋ √(2 ℓ n / v₊)`, where `v₋ = min_𝒜 ψ''` and `v₊ = max_𝒜 ψ''`.

In the Gaussian zone `ℓ/n = I(λ*, w) ≤ v₊ (w - λ*)² / 2` and `z = ψ'(λ*)`
(`glr_index_halfLine`), so `γ √n ≥ (w - λ*) √n ≥ √(2ℓ/v₊)` in (b), and
`ψ'(w) - ψ'(λ*) ≥ v₋ (w - λ*)`, the sum of the two divergences between `λ*` and `w`. -/
theorem mills_gaussian_zone (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w,
      (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 t - ℓ / n) / (w - t) ≤
        (ProbabilityTheory.cgf id 𝔪 w - ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam))
    (hzone : ℓ / n < (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal)
    {Ω' : Type*} [MeasurableSpace Ω'] {ℙ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure ℙ'] {Y : ℕ → Ω' → ℝ}
    (hY : ∀ i, ProbabilityTheory.HasLaw (Y i) (𝔪.expFamily id lam) ℙ')
    (hYind : ProbabilityTheory.iIndepFun Y ℙ') :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let z := (ψ w - ψ lam - ℓ / n) / (w - lam)
    let γ := θ - lam
    let D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
      n * (θ - w) * (deriv ψ w - z)
    let Q := ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < n * z then
      Real.exp (-(γ * (n * z - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂ℙ'
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    Q ≤ CJ * √(vmax / (2 * ℓ)) ∧
      n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
        (θ - w) * vmin * √(2 * ℓ * n / vmax) ≤ D := by
  intro ψ z γ D Q vmin vmax ρbar CJ
  have hb := (mills_bound 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hℓ hn hlam hmax hY hYind).trans (min_le_right _ _)
  change Q ≤ CJ / (γ * √n) at hb
  have hwmem : w ∈ Set.Ioc a₁ a₂ := ⟨hw, hwθ.le.trans hθ⟩
  have hwA : w ∈ Set.Icc a₁ a₂ := ⟨hw.le, hwmem.2⟩
  have hlamA : lam ∈ Set.Icc a₁ a₂ := ⟨hlam.1, hlam.2.le.trans hwmem.2⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨-, hzd, hIl⟩ := ((glr_index_halfLine 𝔪 h𝔪 h₁₂ hA hℓ hn hwmem).2 lam hlam hmax).2.2.2.2
    hzone
  change z = deriv ψ lam at hzd
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  have hvle : vmin ≤ vmax := by
    have := iteratedDeriv_two_cgf_mem_Icc hA (vm := vmin) (vp := vmax) rfl rfl hwA
    exact this.1.trans this.2
  have hvp : 0 < vmax := hv0.trans_le hvle
  have hwl : 0 < w - lam := sub_pos.mpr hlam.2
  -- `√(2 ℓ n / v₊) ≤ n (w - λ*)`
  have h1 := (hquad lam hlamA w hwA).2
  have hs : √(2 * ℓ * n / vmax) ≤ n * (w - lam) := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hvp]
    have h2 : ℓ ≤ n * (vmax * (w - lam) ^ 2 / 2) := by
      have : ℓ / n ≤ vmax * (w - lam) ^ 2 / 2 := hIl ▸ h1
      rwa [div_le_iff₀' hn'] at this
    nlinarith
  constructor
  · -- the bound on `Q`
    have hCJ : 0 ≤ CJ := by
      have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hρ : 0 ≤ ρbar := Real.sSup_nonneg (by
        rintro _ ⟨t, -, rfl⟩
        exact integral_nonneg fun x ↦ by positivity)
      have h12 : 0 ≤ a₂ - a₁ := sub_nonneg.mpr h₁₂.le
      positivity
    have h3 : √(2 * ℓ / vmax) ≤ γ * √n := by
      have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
      have h4 : √(2 * ℓ * n / vmax) = √(2 * ℓ / vmax) * √n := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have h5 : √(2 * ℓ / vmax) * √n ≤ (w - lam) * √n * √n := by
        rw [← h4, mul_assoc (w - lam), Real.mul_self_sqrt hn'.le]; linarith
      refine (le_of_mul_le_mul_right h5 hsn).trans ?_
      gcongr
      exact sub_le_sub_right hwθ.le lam
    refine hb.trans ?_
    have h6 : √(vmax / (2 * ℓ)) = 1 / √(2 * ℓ / vmax) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    rw [h6, div_eq_mul_one_div]
    gcongr
  · -- the bound on `D`: `ψ'(w) - ψ'(λ*) ≥ v₋ (w - λ*)`
    have h2 := (hquad lam hlamA w hwA).1
    have h3 := (hquad w hwA lam hlamA).1
    rw [Measure.toReal_klDiv_expFamily (hA hlamA) (interior_subset (hA hwA))] at h2
    rw [Measure.toReal_klDiv_expFamily (hA hwA) (interior_subset (hA hlamA))] at h3
    have h4 : vmin * (w - lam) ≤ deriv ψ w - z := by
      rw [hzd]
      refine le_of_mul_le_mul_right ?_ hwl
      linear_combination h2 + h3
    have hθw : 0 ≤ θ - w := sub_nonneg.mpr hwθ.le
    simp only [D]
    have h5 : (θ - w) * vmin * √(2 * ℓ * n / vmax) ≤ (θ - w) * vmin * (n * (w - lam)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hn'.le hθw)
    linarith

end Incognita.P009
