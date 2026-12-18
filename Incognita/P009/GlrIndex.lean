/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import LMLExplore.Probability.Moments.IntegrableExpMul

/-! # P009, `lem:glr-index`(i): the restricted index and its failure events

The restricted index of `KL-UCB_𝒜` on `𝒜 = [a₁, a₂]` [INC-P009, (`eq:index-glr`)] is
`U_ℓ(n) = max {λ ∈ 𝒜 : n R(x; λ) ≤ ℓ}`, with
`R(x; λ) = sup_{t ∈ [a₁, λ]} [(t - λ) x - ψ(t) + ψ(λ)]` and `ψ = cgf id 𝔪`
(`Incognita.StochasticBandits.glrIndex`). This file proves the part of [INC-P009, Lemma
`lem:glr-index`(i)] that the failure probabilities of the upper bounds use:

* `glrSup_mono`: `λ ↦ R(x; λ)` is non-decreasing on `𝒜` (convexity of `ψ`);
* `glrIndex_mem_Icc`: `U_ℓ(n) ∈ 𝒜`, hence `{U_ℓ(n) < a₁} = ∅`;
* `monotone_glrIndex_level`: `ℓ ↦ U_ℓ(n)` is non-decreasing;
* `glrIndex_lt_iff`: for `w ∈ (a₁, a₂]`, `U_ℓ(n) < w ↔ ℓ < n R(x; w)` (`eq:2a-event`).

The paper's proof of (i) uses the continuity of `R(x; ·)`; the proof of `glrIndex_lt_iff` only
needs its lower semicontinuity at `w`, which follows from the continuity of `ψ` at `w` for a fixed
`t < w`, and its monotonicity. The level `ℓ` is taken non-negative (the paper's `ℓ > 0`), and `n`
is any natural (`n = 0` gives `U_ℓ(0) = a₂`). Parts (ii) and (iii) follow.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Incognita.P009

variable {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}

/-- The supremum `R(x; λ)` of the restricted index is a supremum of a bounded family: the function
of `t` is continuous on the compact `[a₁, λ]`. -/
lemma bddAbove_glrSup (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (m : ℝ) {l : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) :
    BddAbove (Set.range fun t : Set.Icc a₁ l ↦ (t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) := by
  have hc : ContinuousOn (fun t ↦ (t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) (Set.Icc a₁ l) :=
    (((continuousOn_id.sub continuousOn_const).mul continuousOn_const).sub
      (analyticOn_cgf.continuousOn.mono
        ((Set.Icc_subset_Icc le_rfl hl.2).trans hA))).add continuousOn_const
  exact (isCompact_Icc.image_of_continuousOn hc).bddAbove.mono
    (by rintro _ ⟨t, rfl⟩; exact ⟨t, t.prop, rfl⟩)

/-- `R(x; λ) ≥ 0`: the value at `t = λ` is `0`. -/
lemma glrSup_nonneg (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (m : ℝ) {l : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) :
    0 ≤ ⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) :=
  (le_ciSup (bddAbove_glrSup hA m hl) ⟨l, hl.1, le_rfl⟩).trans_eq' (by simp)

/-- `R(x; a₁) = 0` [INC-P009, Lemma `lem:glr-index`(i)]: the supremum is over the single point
`t = a₁`. -/
lemma glrSup_left (m : ℝ) :
    ⨆ t : Set.Icc a₁ a₁, ((t - a₁) * m - cgf id 𝔪 t + cgf id 𝔪 a₁) = 0 := by
  have : Nonempty (Set.Icc a₁ a₁) := ⟨⟨a₁, le_rfl, le_rfl⟩⟩
  have hc : (fun t : Set.Icc a₁ a₁ ↦ (t - a₁) * m - cgf id 𝔪 t + cgf id 𝔪 a₁) = fun _ ↦ 0 := by
    ext t
    rw [le_antisymm t.prop.2 t.prop.1]
    simp
  rw [hc, ciSup_const]

/-- **Monotonicity in the parameter** [INC-P009, Lemma `lem:glr-index`(i)]: `λ ↦ R(x; λ)` is
non-decreasing on `[a₁, a₂]`. For `λ ≤ λ'`, either `ψ(λ') - ψ(λ) ≥ (λ' - λ) x`, and then every term
of `R(x; λ)` is at most the same term of `R(x; λ')`; or the slope of `ψ` on `[λ, λ']` is below `x`,
and then, `ψ` being convex, so is its slope on every `[t, λ]`, which makes every term of `R(x; λ)`
non-positive, while `R(x; λ') ≥ 0`. -/
lemma glrSup_mono (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (m : ℝ) {l l' : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) (hl' : l' ∈ Set.Icc a₁ a₂) (hll' : l ≤ l') :
    (⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l)) ≤
      ⨆ t : Set.Icc a₁ l', ((t - l') * m - cgf id 𝔪 t + cgf id 𝔪 l') := by
  have : Nonempty (Set.Icc a₁ l) := ⟨⟨l, hl.1, le_rfl⟩⟩
  have hbdd' := bddAbove_glrSup hA m hl'
  by_cases hslope : (l' - l) * m ≤ cgf id 𝔪 l' - cgf id 𝔪 l
  · refine ciSup_le fun t ↦ ?_
    refine le_trans ?_ (le_ciSup hbdd' ⟨t, t.prop.1, t.prop.2.trans hll'⟩)
    simp only
    nlinarith
  · rw [not_le] at hslope
    have hlt : l < l' := by
      rcases hll'.lt_or_eq with h | h
      · exact h
      · subst h; simp at hslope
    refine le_trans (ciSup_le fun t ↦ ?_) (glrSup_nonneg hA m hl')
    have hconv := (convexOn_cgf (X := id) (P := 𝔪))
    have hmem : ∀ x ∈ Set.Icc a₁ a₂, x ∈ integrableExpSet id 𝔪 := fun x hx ↦
      interior_subset (hA hx)
    rcases t.prop.2.lt_or_eq with htl | htl
    · have ht : (t : ℝ) ∈ Set.Icc a₁ a₂ := ⟨t.prop.1, t.prop.2.trans hl.2⟩
      have h := hconv.slope_mono_adjacent (hmem _ ht) (hmem _ hl') htl hlt
      have h2 : (cgf id 𝔪 l' - cgf id 𝔪 l) / (l' - l) < m := by
        rw [div_lt_iff₀ (sub_pos.mpr hlt)]
        linarith
      have h3 := h.trans_lt h2
      rw [div_lt_iff₀ (sub_pos.mpr htl)] at h3
      linarith
    · rw [htl]
      simp

/-- **The index lies in `𝒜`** [INC-P009, Lemma `lem:glr-index`(i)]: for `ℓ ≥ 0`, `U_ℓ(n) ∈ [a₁, a₂]`
(the set of the definition contains `a₁`, since `R(x; a₁) = 0`, and lies in `[a₁, a₂]`). In
particular `{U_ℓ(n) < a₁} = ∅`. -/
lemma glrIndex_mem_Icc (h₁₂ : a₁ ≤ a₂) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ℕ) (m : ℝ) :
    Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n m ∈ Set.Icc a₁ a₂ := by
  have hmem : a₁ ∈ {l ∈ Set.Icc a₁ a₂ |
      n * (⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l)) ≤ ℓ} :=
    ⟨⟨le_rfl, h₁₂⟩, by rw [glrSup_left, mul_zero]; exact hℓ⟩
  exact ⟨le_csSup ⟨a₂, fun l hl ↦ hl.1.2⟩ hmem, csSup_le ⟨a₁, hmem⟩ fun l hl ↦ hl.1.2⟩

/-- **Monotonicity in the level** [INC-P009, Lemma `lem:glr-index`(i)]: for `0 ≤ ℓ ≤ ℓ'`,
`U_ℓ(n) ≤ U_ℓ'(n)` (the set of the definition grows with the level). -/
lemma glrIndex_mono_level (h₁₂ : a₁ ≤ a₂) {ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓℓ' : ℓ ≤ ℓ') (n : ℕ)
    (m : ℝ) :
    Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n m ≤
      Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ' n m := by
  have hmem : a₁ ∈ {l ∈ Set.Icc a₁ a₂ |
      n * (⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l)) ≤ ℓ} :=
    ⟨⟨le_rfl, h₁₂⟩, by rw [glrSup_left, mul_zero]; exact hℓ⟩
  exact csSup_le_csSup ⟨a₂, fun l hl ↦ hl.1.2⟩ ⟨a₁, hmem⟩ fun l hl ↦ ⟨hl.1, hl.2.trans hℓℓ'⟩

/-- **The failure event** [INC-P009, Lemma `lem:glr-index`(i), (`eq:2a-event`)]: for `ℓ ≥ 0` and
`w ∈ (a₁, a₂]`, `U_ℓ(n) < w` if and only if `n R(x; w) > ℓ`.

If `n R(x; w) ≤ ℓ`, `w` is in the set of the definition, so `U_ℓ(n) ≥ w`. Conversely, if
`n R(x; w) > ℓ`, some `t₀ ∈ [a₁, w]` has `n [(t₀ - w) x - ψ(t₀) + ψ(w)] > ℓ ≥ 0`, so `t₀ < w`; by
the continuity of `ψ` at `w`, the same term at `λ` stays above `ℓ / n` for `λ ∈ [v, w]` with some
`v ∈ [t₀, w)`, and for `λ ≥ w` the monotonicity `glrSup_mono` gives `n R(x; λ) > ℓ`: the set of the
definition lies in `[a₁, v]`. -/
lemma glrIndex_lt_iff (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (n : ℕ) (m : ℝ) {w : ℝ} (hw : w ∈ Set.Ioc a₁ a₂) :
    Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n m < w ↔
      ℓ < n * ⨆ t : Set.Icc a₁ w, ((t - w) * m - cgf id 𝔪 t + cgf id 𝔪 w) := by
  have hw' : w ∈ Set.Icc a₁ a₂ := ⟨hw.1.le, hw.2⟩
  have h₁₂ : a₁ ≤ a₂ := hw.1.le.trans hw.2
  have hbdd : BddAbove {l ∈ Set.Icc a₁ a₂ |
      n * (⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l)) ≤ ℓ} :=
    ⟨a₂, fun l hl ↦ hl.1.2⟩
  have hmem : a₁ ∈ {l ∈ Set.Icc a₁ a₂ |
      n * (⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l)) ≤ ℓ} :=
    ⟨⟨le_rfl, h₁₂⟩, by rw [glrSup_left, mul_zero]; exact hℓ⟩
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    exact (le_csSup hbdd ⟨hw', hle⟩).not_gt hlt
  · intro hlt
    have hn : (0 : ℝ) < n := by
      rcases (Nat.cast_nonneg (α := ℝ) n).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hlt; linarith
    have hR : ℓ / n < ⨆ t : Set.Icc a₁ w, ((t - w) * m - cgf id 𝔪 t + cgf id 𝔪 w) := by
      rwa [div_lt_iff₀' hn]
    have : Nonempty (Set.Icc a₁ w) := ⟨⟨w, hw.1.le, le_rfl⟩⟩
    obtain ⟨t₀, ht₀⟩ := exists_lt_of_lt_ciSup hR
    have hℓn : 0 ≤ ℓ / n := div_nonneg hℓ hn.le
    have ht₀w : (t₀ : ℝ) < w := by
      rcases t₀.prop.2.lt_or_eq with h | h
      · exact h
      · rw [h] at ht₀; simp at ht₀; linarith
    -- continuity of `λ ↦ (t₀ - λ) x - ψ(t₀) + ψ(λ)` at `w`
    have hcont : ContinuousAt (fun l ↦ ((t₀ : ℝ) - l) * m - cgf id 𝔪 t₀ + cgf id 𝔪 l) w :=
      (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).sub
        continuousAt_const).add
        ((analyticOnNhd_cgf w (hA hw')).continuousAt)
    have hev : ∀ᶠ l in 𝓝 w, ℓ / n < ((t₀ : ℝ) - l) * m - cgf id 𝔪 t₀ + cgf id 𝔪 l :=
      hcont.eventually (lt_mem_nhds ht₀)
    obtain ⟨u, u', ⟨huw, hwu'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
    set v := max (t₀ : ℝ) ((u + w) / 2) with hv
    have hvw : v < w := max_lt ht₀w (by linarith)
    refine lt_of_le_of_lt (csSup_le ⟨a₁, hmem⟩ fun l hl ↦ ?_) hvw
    by_contra hvl
    rw [not_le] at hvl
    rcases le_or_gt l w with hlw | hwl
    · -- `l ∈ (v, w]`: the term at `t₀` is above `ℓ / n`
      have hlu : l ∈ Set.Ioo u u' :=
        ⟨by linarith [le_max_right (t₀ : ℝ) ((u + w) / 2)], by linarith⟩
      have hterm := hsub hlu
      have ht₀l : (t₀ : ℝ) ≤ l := (le_max_left _ _).trans hvl.le
      have hle := le_ciSup (bddAbove_glrSup hA m hl.1) ⟨t₀, t₀.prop.1, ht₀l⟩
      have : ℓ / n < ⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) :=
        hterm.trans_le hle
      rw [div_lt_iff₀' hn] at this
      exact hl.2.not_gt this
    · -- `l > w`: monotonicity
      have hmono := glrSup_mono hA m hw' hl.1 hwl.le
      have : ℓ < n * ⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) :=
        hlt.trans_le (mul_le_mul_of_nonneg_left hmono hn.le)
      exact hl.2.not_gt this

/-! ### Part (ii): comparison with the log-likelihood ratio -/

/-- [INC-P009, Lemma `lem:glr-index`(ii), first claim] `R(x; λ) ≥ f_x(t; λ)` for every
`t ∈ [a₁, λ]`, where `f_x(t; λ) = (t - λ) x - ψ(t) + ψ(λ)`. -/
lemma le_glrSup (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (m : ℝ) {l t : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) (ht : t ∈ Set.Icc a₁ l) :
    (t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l ≤
      ⨆ s : Set.Icc a₁ l, ((s - l) * m - cgf id 𝔪 s + cgf id 𝔪 l) :=
  le_ciSup (f := fun s : Set.Icc a₁ l ↦ ((s : ℝ) - l) * m - cgf id 𝔪 s + cgf id 𝔪 l)
    (bddAbove_glrSup hA m hl) ⟨t, ht⟩

/-- [INC-P009, Lemma `lem:glr-index`(ii), second claim] `x ↦ R(x; λ)` is non-increasing: each
`f_x(t; λ)` is affine in `x` with the slope `t - λ ≤ 0`. -/
lemma antitone_glrSup (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {l : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) :
    Antitone fun m ↦ ⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) := by
  intro m m' hm
  have : Nonempty (Set.Icc a₁ l) := ⟨⟨l, hl.1, le_rfl⟩⟩
  refine ciSup_mono (bddAbove_glrSup hA m hl) fun t ↦ ?_
  have := mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr t.prop.2)
  linarith

/-- [INC-P009, Lemma `lem:glr-index`(ii), third claim, Bregman form] for `t ∈ [a₁, λ]`,
`R(ψ'(t); λ) = ψ(λ) - ψ(t) - ψ'(t) (λ - t)`: for `x = ψ'(t)`, the function `s ↦ ψ(s) - s x` is
minimal at `t` (tangent line of the convex `ψ`, LMLExplore's
`Measure.cgf_add_deriv_cgf_mul_sub_le_cgf`). -/
lemma glrSup_deriv_cgf (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {t l : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) (ht : t ∈ Set.Icc a₁ l) :
    ⨆ s : Set.Icc a₁ l, ((s - l) * deriv (cgf id 𝔪) t - cgf id 𝔪 s + cgf id 𝔪 l) =
      cgf id 𝔪 l - cgf id 𝔪 t - deriv (cgf id 𝔪) t * (l - t) := by
  have : Nonempty (Set.Icc a₁ l) := ⟨⟨l, hl.1, le_rfl⟩⟩
  refine le_antisymm (ciSup_le fun s ↦ ?_) ?_
  · have := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hA ⟨ht.1, ht.2.trans hl.2⟩)
      (interior_subset (hA ⟨s.prop.1, s.prop.2.trans hl.2⟩))
    linarith
  · refine le_trans (le_of_eq ?_) (le_glrSup hA _ hl ht)
    ring

/-- [INC-P009, Lemma `lem:glr-index`(ii), third claim] for `t ∈ [a₁, λ]`,
`R(ψ'(t); λ) = I(t, λ)`, the Kullback–Leibler divergence `KL(P_t, P_λ)` (LMLExplore's
`Measure.toReal_klDiv_expFamily`). -/
lemma glrSup_deriv_cgf_eq_klDiv (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    {t l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) (ht : t ∈ Set.Icc a₁ l) :
    ⨆ s : Set.Icc a₁ l, ((s - l) * deriv (cgf id 𝔪) t - cgf id 𝔪 s + cgf id 𝔪 l) =
      (InformationTheory.klDiv (𝔪.expFamily id t) (𝔪.expFamily id l)).toReal := by
  rw [glrSup_deriv_cgf hA hl ht, Measure.toReal_klDiv_expFamily (hA ⟨ht.1, ht.2.trans hl.2⟩)
    (interior_subset (hA hl))]

/-- [INC-P009, Lemma `lem:glr-index`(ii), fourth claim] if `x ≤ ψ'(a₁)`, then
`R(x; λ) = f_x(a₁; λ)`: `s ↦ ψ(s) - s x` is then non-decreasing on `[a₁, λ]` (tangent line of `ψ`
at `a₁`). -/
lemma glrSup_of_le_deriv (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {m l : ℝ}
    (hl : l ∈ Set.Icc a₁ a₂) (hm : m ≤ deriv (cgf id 𝔪) a₁) :
    ⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l) =
      (a₁ - l) * m - cgf id 𝔪 a₁ + cgf id 𝔪 l := by
  have : Nonempty (Set.Icc a₁ l) := ⟨⟨l, hl.1, le_rfl⟩⟩
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := ⟨le_rfl, hl.1.trans hl.2⟩
  refine le_antisymm (ciSup_le fun s ↦ ?_) (le_glrSup hA m hl ⟨le_rfl, hl.1⟩)
  have h := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hA ha₁)
    (interior_subset (hA ⟨s.prop.1, s.prop.2.trans hl.2⟩))
  have h2 := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr s.prop.1)
  linarith

/-! ### Part (iii): the half-line form -/

/-- [INC-P009, Lemma `lem:glr-index`(iii), the event] Let `ℓ > 0`, `n ≥ 1`, `w ∈ (a₁, a₂]` and
`s_n(t) = (ψ(w) - ψ(t) - ℓ / n) / (w - t)` on `[a₁, w)`. If `λ* ∈ [a₁, w)` is a maximiser of `s_n`
and `z = s_n(λ*)`, then `n R(x; w) > ℓ` if and only if `x < z` (for `x = x̄_n`, the event
`{S_n < n z}`): `n f_x(t; w) > ℓ` reads `x < s_n(t)` for `t < w` and fails at `t = w`. -/
lemma lt_glrSup_iff_of_isMax (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : w ∈ Set.Ioc a₁ a₂) {lam z : ℝ}
    (hlam : lam ∈ Set.Ico a₁ w)
    (hmax : ∀ t ∈ Set.Ico a₁ w, (cgf id 𝔪 w - cgf id 𝔪 t - ℓ / n) / (w - t) ≤ z)
    (hz : z = (cgf id 𝔪 w - cgf id 𝔪 lam - ℓ / n) / (w - lam)) (x : ℝ) :
    ℓ < n * (⨆ t : Set.Icc a₁ w, ((t - w) * x - cgf id 𝔪 t + cgf id 𝔪 w)) ↔ x < z := by
  have hw' : w ∈ Set.Icc a₁ a₂ := ⟨hw.1.le, hw.2⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hℓn : 0 < ℓ / n := div_pos hℓ hn'
  rw [← div_lt_iff₀' hn']
  constructor
  · intro h
    have : Nonempty (Set.Icc a₁ w) := ⟨⟨w, hw.1.le, le_rfl⟩⟩
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup h
    have htw : (t : ℝ) < w := by
      rcases t.prop.2.lt_or_eq with h' | h'
      · exact h'
      · rw [h'] at ht; simp at ht; linarith
    have hs := hmax t ⟨t.prop.1, htw⟩
    rw [div_le_iff₀ (sub_pos.mpr htw)] at hs
    have hpos : 0 < (w : ℝ) - t := sub_pos.mpr htw
    -- `(w - t) x < ψ(w) - ψ(t) - ℓ / n ≤ z (w - t)`
    have h1 : (w - t) * x < (w - t) * z := by linarith
    exact lt_of_mul_lt_mul_left h1 hpos.le
  · intro hxz
    have hpos : 0 < w - lam := sub_pos.mpr hlam.2
    have h1 : (w - lam) * x < cgf id 𝔪 w - cgf id 𝔪 lam - ℓ / n := by
      have := mul_lt_mul_of_pos_left hxz hpos
      rwa [hz, mul_div_cancel₀ _ hpos.ne'] at this
    refine lt_of_lt_of_le ?_ (le_glrSup hA x hw' ⟨hlam.1, hlam.2.le⟩)
    linarith

/-- [INC-P009, Lemma `lem:glr-index`(iii)] Let `ℓ > 0`, `n ≥ 1`, `w ∈ (a₁, a₂]` and
`s_n(t) = (ψ(w) - ψ(t) - ℓ / n) / (w - t)` on `[a₁, w)`. There are `λ* ∈ [a₁, w)` and `z` such that
`s_n` is maximal at `λ*` with the value `z`, `{n R(x; w) > ℓ} = {x < z}` (the event `{S_n < n z}`
for `x = x̄_n`), `ψ(λ*) = ψ(w) - (w - λ*) z - ℓ / n` and `z < ψ'(w)`; if `I(a₁, w) ≤ ℓ / n`, then
`λ* = a₁` (the restricted zone), and otherwise `λ* > a₁`, `z = ψ'(λ*)` and `I(λ*, w) = ℓ / n` (the
Gaussian zone), with `I(t, w) = KL(P_t, P_w)`.

In the restricted zone, `s_n(a₁) ≤ ψ'(a₁)` and the tangent line of `ψ` at `a₁` give `s_n ≤ s_n(a₁)`;
in the Gaussian zone, the intermediate value theorem gives `λ*` with `I(λ*, w) = ℓ / n`, at which
`s_n(λ*) = ψ'(λ*)`, and the tangent line of `ψ` at `λ*` gives `s_n ≤ ψ'(λ*)`. The paper's proof
computes `s_n'` instead; the maximiser of the Gaussian zone is unique, which this lemma does not
state. -/
lemma exists_glr_halfLine (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : w ∈ Set.Ioc a₁ a₂) :
    ∃ lam ∈ Set.Ico a₁ w, ∃ z : ℝ,
      (∀ t ∈ Set.Ico a₁ w, (cgf id 𝔪 w - cgf id 𝔪 t - ℓ / n) / (w - t) ≤ z) ∧
      z = (cgf id 𝔪 w - cgf id 𝔪 lam - ℓ / n) / (w - lam) ∧
      (∀ x : ℝ,
        ℓ < n * (⨆ t : Set.Icc a₁ w, ((t - w) * x - cgf id 𝔪 t + cgf id 𝔪 w)) ↔ x < z) ∧
      cgf id 𝔪 lam = cgf id 𝔪 w - (w - lam) * z - ℓ / n ∧
      z < deriv (cgf id 𝔪) w ∧
      ((InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ≤ ℓ / n →
        lam = a₁) ∧
      (ℓ / n < (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal →
        a₁ < lam ∧ z = deriv (cgf id 𝔪) lam ∧
          (InformationTheory.klDiv (𝔪.expFamily id lam) (𝔪.expFamily id w)).toReal = ℓ / n) := by
  set ψ := cgf id 𝔪 with hψ
  have hw' : w ∈ Set.Icc a₁ a₂ := ⟨hw.1.le, hw.2⟩
  have ha₁ : a₁ ∈ Set.Icc a₁ a₂ := ⟨le_rfl, hw.1.le.trans hw.2⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hℓn : 0 < ℓ / n := div_pos hℓ hn'
  have hin : ∀ t ∈ Set.Icc a₁ w, t ∈ interior (integrableExpSet id 𝔪) := fun t ht ↦
    hA ⟨ht.1, ht.2.trans hw.2⟩
  -- the Bregman form of `I(t, w)`
  have hkl : ∀ t ∈ Set.Icc a₁ w,
      (InformationTheory.klDiv (𝔪.expFamily id t) (𝔪.expFamily id w)).toReal =
        ψ w - ψ t - deriv ψ t * (w - t) := fun t ht ↦
    Measure.toReal_klDiv_expFamily (hin t ht) (interior_subset (hA hw'))
  have htan : ∀ t ∈ Set.Icc a₁ w, ∀ s ∈ Set.Icc a₁ w, ψ t + deriv ψ t * (s - t) ≤ ψ s :=
    fun t ht s hs ↦ Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hin t ht)
      (interior_subset (hin s hs))
  -- the common conclusions, for a maximiser `lam` with the value `z`
  have hfinish : ∀ lam ∈ Set.Ico a₁ w, ∀ z : ℝ,
      (∀ t ∈ Set.Ico a₁ w, (ψ w - ψ t - ℓ / n) / (w - t) ≤ z) →
      z = (ψ w - ψ lam - ℓ / n) / (w - lam) →
      (∀ x : ℝ, ℓ < n * (⨆ t : Set.Icc a₁ w, ((t - w) * x - ψ t + ψ w)) ↔ x < z) ∧
        ψ lam = ψ w - (w - lam) * z - ℓ / n ∧ z < deriv ψ w := by
    intro lam hlam z hmax hz
    have hpos : 0 < w - lam := sub_pos.mpr hlam.2
    have hzmul : z * (w - lam) = ψ w - ψ lam - ℓ / n := by
      rw [hz, div_mul_cancel₀ _ hpos.ne']
    refine ⟨lt_glrSup_iff_of_isMax hA hℓ hn hw hlam hmax hz, by linarith, ?_⟩
    have ht := htan w ⟨hw.1.le, le_rfl⟩ lam ⟨hlam.1, hlam.2.le⟩
    have : z * (w - lam) < deriv ψ w * (w - lam) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  rcases le_or_gt (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal
    (ℓ / n) with hzone | hzone
  · -- the restricted zone: the maximiser is `a₁`
    have hpos : 0 < w - a₁ := sub_pos.mpr hw.1
    set z := (ψ w - ψ a₁ - ℓ / n) / (w - a₁) with hz
    have hzle : z ≤ deriv ψ a₁ := by
      rw [hz, div_le_iff₀ hpos]
      rw [hkl a₁ ⟨le_rfl, hw.1.le⟩] at hzone
      linarith
    have hmax : ∀ t ∈ Set.Ico a₁ w, (ψ w - ψ t - ℓ / n) / (w - t) ≤ z := by
      intro t ht
      have hpt : 0 < w - t := sub_pos.mpr ht.2
      rw [div_le_iff₀ hpt]
      have h1 := htan a₁ ⟨le_rfl, hw.1.le⟩ t ⟨ht.1, ht.2.le⟩
      have h2 := mul_le_mul_of_nonneg_right hzle (sub_nonneg.mpr ht.1)
      have hzmul : z * (w - a₁) = ψ w - ψ a₁ - ℓ / n := by
        rw [hz, div_mul_cancel₀ _ hpos.ne']
      nlinarith
    obtain ⟨h1, h2, h3⟩ := hfinish a₁ ⟨le_rfl, hw.1⟩ z hmax rfl
    exact ⟨a₁, ⟨le_rfl, hw.1⟩, z, hmax, rfl, h1, h2, h3, fun _ ↦ rfl,
      fun h ↦ absurd h (not_lt.mpr hzone)⟩
  · -- the Gaussian zone: `I(lam, w) = ℓ / n` by the intermediate value theorem
    have hcont : ContinuousOn (fun t ↦ ψ w - ψ t - deriv ψ t * (w - t)) (Set.Icc a₁ w) := by
      have hψc : ContinuousOn ψ (Set.Icc a₁ w) := analyticOn_cgf.continuousOn.mono hin
      have hdc : ContinuousOn (deriv ψ) (Set.Icc a₁ w) :=
        (analyticOnNhd_cgf.deriv.continuousOn).mono hin
      exact (continuousOn_const.sub hψc).sub (hdc.mul (continuousOn_const.sub continuousOn_id))
    have hmemI : ℓ / n ∈ Set.Icc ((fun t ↦ ψ w - ψ t - deriv ψ t * (w - t)) w)
        ((fun t ↦ ψ w - ψ t - deriv ψ t * (w - t)) a₁) := by
      refine ⟨by simp only [sub_self, mul_zero]; exact hℓn.le, ?_⟩
      rw [hkl a₁ ⟨le_rfl, hw.1.le⟩] at hzone
      exact hzone.le
    obtain ⟨lam, hlam, hlamI⟩ := intermediate_value_Icc' hw.1.le hcont hmemI
    simp only at hlamI
    have hlam₁ : a₁ < lam := by
      rcases hlam.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hlamI
        rw [hkl a₁ ⟨le_rfl, hw.1.le⟩] at hzone
        linarith
    have hlamw : lam < w := by
      rcases hlam.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hlamI; simp at hlamI; linarith
    have hpos : 0 < w - lam := sub_pos.mpr hlamw
    set z := deriv ψ lam with hzdef
    have hz : z = (ψ w - ψ lam - ℓ / n) / (w - lam) := by
      rw [eq_div_iff hpos.ne']
      linarith
    have hmax : ∀ t ∈ Set.Ico a₁ w, (ψ w - ψ t - ℓ / n) / (w - t) ≤ z := by
      intro t ht
      have hpt : 0 < w - t := sub_pos.mpr ht.2
      rw [div_le_iff₀ hpt]
      have h1 := htan lam hlam t ⟨ht.1, ht.2.le⟩
      nlinarith
    obtain ⟨h1, h2, h3⟩ := hfinish lam ⟨hlam.1, hlamw⟩ z hmax hz
    refine ⟨lam, ⟨hlam.1, hlamw⟩, z, hmax, hz, h1, h2, h3,
      fun h ↦ absurd h (not_le.mpr hzone), fun _ ↦ ⟨hlam₁, rfl, ?_⟩⟩
    rw [hkl lam hlam]
    exact hlamI

end Incognita.P009
