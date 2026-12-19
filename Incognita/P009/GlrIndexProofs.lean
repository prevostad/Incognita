/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GlrIndex

/-! # P009, `lem:glr-index`: the three frozen statements

The proofs of the frozen statements of [INC-P009, Lemma `lem:glr-index`], from the lemmas of
`Incognita.P009.GlrIndex`:

* `glr_index_event` (part (i)), with the continuity of `λ ↦ R(x; λ)` on `𝒜`
  (`continuousOn_glrSup`): after clamping to `𝒜`, `R(x; λ)` is the supremum over the compact `𝒜`
  of the jointly continuous `(λ, t) ↦ f_x(min t λ; λ)` (Mathlib's `IsCompact.continuous_sSup`);
* `glr_index_compare` (part (ii));
* `glr_index_halfLine` (part (iii)): the maximiser of `s_n` is unique, since `ψ` is strictly convex
  on `Θ` (`𝔪` is not supported on a single point, LMLExplore's `strictMonoOn_deriv_cgf`), so every
  maximiser is the one of `exists_glr_halfLine`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Incognita.P009

variable {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}

/-- The strict tangent-line inequality of `ψ = cgf id 𝔪` on `Θ` when `𝔪` is not supported on a
single point: `ψ(t) + ψ'(t) (s - t) < ψ(s)` for `s ≠ t` in `Θ` (strict convexity, LMLExplore's
`strictMonoOn_deriv_cgf`). -/
lemma cgf_add_deriv_cgf_mul_sub_lt_cgf (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {t s : ℝ}
    (ht : t ∈ interior (integrableExpSet id 𝔪)) (hs : s ∈ interior (integrableExpSet id 𝔪))
    (hts : t ≠ s) :
    cgf id 𝔪 t + deriv (cgf id 𝔪) t * (s - t) < cgf id 𝔪 s := by
  have hconv : StrictConvexOn ℝ (interior (integrableExpSet id 𝔪)) (cgf id 𝔪) :=
    StrictMonoOn.strictConvexOn_of_deriv convex_integrableExpSet.interior
      analyticOnNhd_cgf.continuousOn (by rw [interior_interior]; exact strictMonoOn_deriv_cgf h𝔪)
  have hd : DifferentiableAt ℝ (cgf id 𝔪) t := (analyticOnNhd_cgf t ht).differentiableAt
  rcases hts.lt_or_gt with hlt | hlt
  · have h := hconv.deriv_lt_slope ht hs hlt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at h
    linarith
  · have h := hconv.slope_lt_deriv hs ht hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at h
    linarith

/-- **Continuity in the parameter** [INC-P009, Lemma `lem:glr-index`(i)]: `λ ↦ R(x; λ)` is
continuous on `𝒜 = [a₁, a₂]`. With `p` the projection on `𝒜`, `R(x; λ)` is, for `λ ∈ 𝒜`, the
supremum over the compact `𝒜` of `t ↦ f_x(min (p t) (p λ); p λ)`, a jointly continuous function of
`(λ, t)` (`ψ` is continuous on `𝒜`), and Mathlib's `IsCompact.continuous_sSup` applies. -/
lemma continuousOn_glrSup (h₁₂ : a₁ ≤ a₂) (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (x : ℝ) :
    ContinuousOn (fun l ↦ ⨆ t : Set.Icc a₁ l, ((t - l) * x - cgf id 𝔪 t + cgf id 𝔪 l))
      (Set.Icc a₁ a₂) := by
  set p : ℝ → ℝ := fun y ↦ (Set.projIcc a₁ a₂ h₁₂ y : ℝ) with hp_def
  have hp : Continuous p := continuous_subtypeVal.comp continuous_projIcc
  have hpm : ∀ y, p y ∈ Set.Icc a₁ a₂ := fun y ↦ (Set.projIcc a₁ a₂ h₁₂ y).prop
  have hψ : ContinuousOn (cgf id 𝔪) (Set.Icc a₁ a₂) := analyticOn_cgf.continuousOn.mono hA
  set F : ℝ → ℝ → ℝ := fun l t ↦
    (min (p t) (p l) - p l) * x - cgf id 𝔪 (min (p t) (p l)) + cgf id 𝔪 (p l) with hF_def
  have hmin : Continuous fun q : ℝ × ℝ ↦ min (p q.2) (p q.1) :=
    (hp.comp continuous_snd).min (hp.comp continuous_fst)
  have hF : Continuous ↿F := by
    have h1 : Continuous fun q : ℝ × ℝ ↦ cgf id 𝔪 (min (p q.2) (p q.1)) :=
      hψ.comp_continuous hmin fun q ↦
        ⟨le_min (hpm _).1 (hpm _).1, (min_le_right _ _).trans (hpm _).2⟩
    have h2 : Continuous fun q : ℝ × ℝ ↦ cgf id 𝔪 (p q.1) :=
      hψ.comp_continuous (hp.comp continuous_fst) fun q ↦ hpm _
    exact (((hmin.sub (hp.comp continuous_fst)).mul continuous_const).sub h1).add h2
  refine ((isCompact_Icc (a := a₁) (b := a₂)).continuous_sSup hF).continuousOn.congr fun l hl ↦ ?_
  have hpt : ∀ y ∈ Set.Icc a₁ a₂, p y = y := fun y hy ↦ by
    simp only [hp_def, Set.projIcc_of_mem h₁₂ hy]
  have hpl : p l = l := hpt l hl
  rw [iSup]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    have ht : (t : ℝ) ∈ Set.Icc a₁ a₂ := ⟨t.property.1, t.property.2.trans hl.2⟩
    refine ⟨t, ht, ?_⟩
    show F l t = _
    rw [hF_def]
    dsimp only
    rw [hpt _ ht, hpl, min_eq_left t.property.2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨min t l, le_min ht.1 hl.1, min_le_right _ _⟩, ?_⟩
    show _ = F l t
    rw [hF_def]
    dsimp only
    rw [hpt _ ht, hpl]

/-- [INC-P009, Lemma `lem:glr-index`(i); Lemma `lem:mills`, last sentence] Let `𝒜 = [a₁, a₂]` be
compact and `R(x; λ) = max_{t ∈ [a₁, λ]} [(t - λ) x - ψ(t) + ψ(λ)]`. For every `x ∈ ℝ`,
`R(x; ·)` is continuous (`continuousOn_glrSup`) and non-decreasing (`glrSup_mono`) on `𝒜` and
`R(x; a₁) = 0` (`glrSup_left`). Hence, for `n ≥ 1` and `ℓ > 0`, the index `U` lies in `𝒜`
(`glrIndex_mem_Icc`) and satisfies `n R(x; U) ≤ ℓ` (from `glrIndex_lt_iff` at `w = U` when
`U > a₁`), `ℓ ↦ U` is non-decreasing (`glrIndex_mono_level`), `U < a₁` never holds, and for
`w ∈ (a₁, a₂]`, `U < w ↔ n R(x; w) > ℓ` (`glrIndex_lt_iff`). The hypotheses `h𝔪`, `SigmaFinite 𝔪`
and `NeZero 𝔪` are not used. -/
@[nolint unusedArguments]
theorem glr_index_event (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (x : ℝ) :
    let R : ℝ → ℝ := fun l ↦ ⨆ t : Set.Icc a₁ l,
      ((t - l) * x - ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l)
    ContinuousOn R (Set.Icc a₁ a₂) ∧ MonotoneOn R (Set.Icc a₁ a₂) ∧ R a₁ = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        MonotoneOn (fun ℓ ↦ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x) (Set.Ioi 0) ∧
        ∀ ℓ : ℝ, 0 < ℓ →
          (Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x ∈ Set.Icc a₁ a₂ ∧
            n * R (Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x) ≤ ℓ) ∧
          ¬ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x < a₁ ∧
          ∀ w ∈ Set.Ioc a₁ a₂,
            Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x < w ↔ ℓ < n * R w := by
  intro R
  refine ⟨continuousOn_glrSup h₁₂.le hA x, fun l hl l' hl' hll' ↦ glrSup_mono hA x hl hl' hll',
    glrSup_left x, fun n _ ↦ ⟨fun ℓ hℓ ℓ' _ hℓℓ' ↦ glrIndex_mono_level h₁₂.le (le_of_lt hℓ)
      hℓℓ' n x, fun ℓ hℓ ↦ ?_⟩⟩
  have hmem := glrIndex_mem_Icc (𝔪 := 𝔪) h₁₂.le hℓ.le n x
  refine ⟨⟨hmem, ?_⟩, not_lt.mpr hmem.1, fun w hw ↦ glrIndex_lt_iff hA hℓ.le n x hw⟩
  set U := Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x
  rcases hmem.1.lt_or_eq with hU | hU
  · exact not_lt.mp fun h ↦ lt_irrefl U ((glrIndex_lt_iff hA hℓ.le n x ⟨hU, hmem.2⟩).mpr h)
  · rw [← hU]
    change (n : ℝ) * (⨆ t : Set.Icc a₁ a₁, ((t - a₁) * x - cgf id 𝔪 t + cgf id 𝔪 a₁)) ≤ ℓ
    rw [glrSup_left, mul_zero]
    exact hℓ.le

/-- [INC-P009, Lemma `lem:glr-index`(ii)] Let `𝒜 = [a₁, a₂]` be compact, `λ ∈ 𝒜`,
`f_x(t; λ) = (t - λ) x - ψ(t) + ψ(λ)` and `R(x; λ) = max_{t ∈ [a₁, λ]} f_x(t; λ)`. Then
`R(x; λ) ≥ f_x(t; λ)` for every `t ∈ [a₁, λ]` (`le_glrSup`); `x ↦ R(x; λ)` is non-increasing
(`antitone_glrSup`); `R(ψ'(t); λ) = I(t, λ)` for `t ∈ [a₁, λ]` (`glrSup_deriv_cgf_eq_klDiv`); and
`R(x; λ) = f_x(a₁; λ)` if `x ≤ ψ'(a₁)` (`glrSup_of_le_deriv`). The hypotheses `h𝔪`, `a₁ < a₂`,
`SigmaFinite 𝔪` and `NeZero 𝔪` are not used. -/
@[nolint unusedArguments]
theorem glr_index_compare (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (_h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) :
    let f : ℝ → ℝ → ℝ := fun x t ↦
      (t - l) * x - ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l
    let R : ℝ → ℝ := fun x ↦ ⨆ t : Set.Icc a₁ l, f x t
    (∀ x : ℝ, ∀ t ∈ Set.Icc a₁ l, f x t ≤ R x) ∧ Antitone R ∧
      (∀ t ∈ Set.Icc a₁ l, R (deriv (ProbabilityTheory.cgf id 𝔪) t) =
        (InformationTheory.klDiv (𝔪.expFamily id t) (𝔪.expFamily id l)).toReal) ∧
      ∀ x : ℝ, x ≤ deriv (ProbabilityTheory.cgf id 𝔪) a₁ → R x = f x a₁ := by
  intro f R
  exact ⟨fun x t ht ↦ le_glrSup hA x hl ht, antitone_glrSup hA hl,
    fun t ht ↦ glrSup_deriv_cgf_eq_klDiv hA hl ht, fun x hx ↦ glrSup_of_le_deriv hA hl hx⟩

/-- [INC-P009, Lemma `lem:glr-index`(iii)] Let `𝒜 = [a₁, a₂]` be compact, `ℓ > 0`, `n ≥ 1`,
`w ∈ (a₁, a₂]` and `s_n(t) = (ψ(w) - ψ(t) - ℓ/n) / (w - t)` for `t ∈ [a₁, w)`. The maximum of
`s_n` on `[a₁, w)` is attained, and at every maximiser `λ*`, with `z = s_n(λ*)`:
`{n R(S_n / n; w) > ℓ} = {S_n < n z}`, `ψ(λ*) = ψ(w) - (w - λ*) z - ℓ/n` and `z < ψ'(w)`; if
`I(a₁, w) ≤ ℓ/n` then `λ* = a₁` (restricted zone), otherwise `λ* > a₁`, `z = ψ'(λ*)` and
`I(λ*, w) = ℓ/n` (Gaussian zone).

`exists_glr_halfLine` gives a maximiser `λ₀` with these properties and `z₀ = s_n(λ₀)`, and
`z₀ ≤ ψ'(λ₀)`, with equality unless `λ₀ = a₁`. For `t ∈ [a₁, w)`, `t ≠ λ₀`, the strict tangent
line of `ψ` at `λ₀` (`cgf_add_deriv_cgf_mul_sub_lt_cgf`, `𝔪` not supported on a single point)
gives `s_n(t) < z₀`: every maximiser is `λ₀`. The hypotheses `SigmaFinite 𝔪` and `NeZero 𝔪`
are not used. -/
@[nolint unusedArguments]
theorem glr_index_halfLine (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioc a₁ a₂) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let s : ℝ → ℝ := fun t ↦ (ψ w - ψ t - ℓ / n) / (w - t)
    let I : ℝ → ℝ := fun t ↦
      (InformationTheory.klDiv (𝔪.expFamily id t) (𝔪.expFamily id w)).toReal
    (∃ lam ∈ Set.Ico a₁ w, ∀ t ∈ Set.Ico a₁ w, s t ≤ s lam) ∧
      ∀ lam ∈ Set.Ico a₁ w, (∀ t ∈ Set.Ico a₁ w, s t ≤ s lam) →
        (∀ S : ℝ, ℓ < n * (⨆ t : Set.Icc a₁ w, ((t - w) * (S / n) - ψ t + ψ w)) ↔
          S < n * s lam) ∧
        ψ lam = ψ w - (w - lam) * s lam - ℓ / n ∧ s lam < deriv ψ w ∧
        (I a₁ ≤ ℓ / n → lam = a₁) ∧
        (ℓ / n < I a₁ → a₁ < lam ∧ s lam = deriv ψ lam ∧ I lam = ℓ / n) := by
  intro ψ s I
  have hn0 : 0 < n := hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hw' : w ∈ Set.Icc a₁ a₂ := ⟨hw.1.le, hw.2⟩
  obtain ⟨lam₀, hlam₀, z₀, hmax₀, hz₀, hev, hψ, hd, hres, hgau⟩ := exists_glr_halfLine hA hℓ hn0 hw
  have hs₀ : s lam₀ = z₀ := hz₀.symm
  have hmax₀' : ∀ t ∈ Set.Ico a₁ w, s t ≤ s lam₀ := fun t ht ↦ hs₀ ▸ hmax₀ t ht
  -- `z₀ ≤ ψ'(λ₀)`, with equality unless `λ₀ = a₁`
  have hkl : I a₁ = ψ w - ψ a₁ - deriv ψ a₁ * (w - a₁) :=
    Measure.toReal_klDiv_expFamily (hA ⟨le_rfl, h₁₂.le⟩) (interior_subset (hA hw'))
  have hzd : ∀ t ∈ Set.Ico a₁ w, t ≠ lam₀ → (z₀ - deriv ψ lam₀) * (t - lam₀) ≤ 0 := by
    intro t ht htl
    rcases le_or_gt (I a₁) (ℓ / n) with hz | hz
    · have hl : lam₀ = a₁ := hres hz
      have hpos : 0 < w - a₁ := sub_pos.mpr hw.1
      have hle : z₀ ≤ deriv ψ a₁ := by
        rw [hz₀, hl, div_le_iff₀ hpos]
        linarith
      rw [hl]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht.1)
    · rw [(hgau hz).2.1, sub_self, zero_mul]
  -- uniqueness of the maximiser
  have huniq : ∀ t ∈ Set.Ico a₁ w, t ≠ lam₀ → s t < z₀ := by
    intro t ht htl
    have hpt : 0 < w - t := sub_pos.mpr ht.2
    have hpl : 0 < w - lam₀ := sub_pos.mpr hlam₀.2
    have hzmul : z₀ * (w - lam₀) = ψ w - ψ lam₀ - ℓ / n := by
      rw [hz₀, div_mul_cancel₀ _ hpl.ne']
    have htan := cgf_add_deriv_cgf_mul_sub_lt_cgf h𝔪
      (hA ⟨hlam₀.1, hlam₀.2.le.trans hw.2⟩) (hA ⟨ht.1, ht.2.le.trans hw.2⟩) (Ne.symm htl)
    have := hzd t ht htl
    change (ψ w - ψ t - ℓ / n) / (w - t) < z₀
    rw [div_lt_iff₀ hpt]
    nlinarith
  refine ⟨⟨lam₀, hlam₀, hmax₀'⟩, fun lam hlam hmax ↦ ?_⟩
  have heq : lam = lam₀ := by
    by_contra hne
    exact (huniq lam hlam hne).not_ge (hs₀ ▸ hmax lam₀ hlam₀)
  subst heq
  rw [hs₀]
  refine ⟨fun S ↦ ?_, hψ, hd, hres, fun h ↦ ?_⟩
  · rw [hev, div_lt_iff₀' hn']
  · obtain ⟨h1, h2, h3⟩ := hgau h
    exact ⟨h1, h2, h3⟩

end Incognita.P009
