/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftCompact

/-! # P002: the programme `J_a`

Proofs of [INC-P002, lem:J (a), (b)] (`programme_attained`), [INC-P002, lem:J (c)]
(`programme_concave`) and [INC-P002, lem:J-zero] (`programme_tendsto_zero`).

## Main statements

* `programme_ne_top`: `J_a(x, c; μ) < ∞` [INC-P002, lem:J (b)].
* `ofReal_mul_add_ofReal_mul_programme_le`: `x ↦ J_a(x, c; μ)` is concave on `[0, ∞)`, in `ℝ≥0∞`
  (an infimum of affine functions of `x`).

## Implementation notes

Finiteness uses a pair `(q, q)` with a common law, so that `d(q, q) = 0 ≤ L_a`:
`q = (1 - t) (ν_a + ν'_a)/2 + t δ_{x_max}` with `t = μ / x_max`, which charges every point that
`ν_a` or `ν'_a` charges, so both divergences are finite. The paper's pair `(q, (1 - τ) q + τ ν'_a)`
with `τ = min(L_a, 1)` is not needed. Concavity is proved pair by pair in `ℝ≥0∞` and read through
`toReal`, which is finite; continuity on `(0, ∞)` is Mathlib's `ConcaveOn.continuousOn`, as in the
paper. Right-continuity at `0` is `Incognita.TransferBandits.tendsto_programme_nhdsGT_zero`.
-/

@[expose] public section

open Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

variable {S : Finset ℝ}

/-- **Finiteness of the programme** [INC-P002, lem:J (b)]: for `m(r) < μ < x_max` on `S ⊆ [0,1]`,
`J_a(x, c; μ) < ∞` for every real `x` (and `c`). A common law of both members, mixing
`(r + r')/2` with `δ_{x_max}`, is an alternative pair with finite divergences. -/
lemma programme_ne_top (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hSne : S.Nonempty)
    (𝓕 : Set (S → ℝ)) {l : ℝ} (hl : 0 ≤ l) {r r' : S → ℝ} (hr : r ∈ probVecs S)
    (hr' : r' ∈ probVecs S) {μ : ℝ} (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) (x c : ℝ) :
    programme 𝓕 l r r' μ x c ≠ ∞ := by
  set b := S.max' hSne
  set y₁ : S := ⟨b, S.max'_mem hSne⟩
  have hμ0 : 0 < μ := (vecMean_nonneg hS hr).trans_lt hμ
  have hb : 0 < b := hμ0.trans hμmax
  set t : ℝ := μ / b
  have ht0 : 0 ≤ t := (div_pos hμ0 hb).le
  have ht1 : t < 1 := (div_lt_one hb).2 hμmax
  set w : S → ℝ := (1 - 1 / 2 : ℝ) • r + (1 / 2 : ℝ) • r'
  have hw : w ∈ probVecs S := smul_add_smul_mem_probVecs hr hr' (by norm_num) (by norm_num)
  set q : S → ℝ := (1 - t) • w + t • Pi.single y₁ 1
  have hq : q ∈ probVecs S := mix_single_mem_probVecs hw y₁ ht0 ht1.le
  have hqm : μ ≤ vecMean q := by
    rw [vecMean_smul_add_smul, vecMean_single, one_mul]
    have : t * b = μ := div_mul_cancel₀ μ hb.ne'
    nlinarith [vecMean_nonneg hS hw]
  have hpos : ∀ s : S → ℝ, s ∈ probVecs S → (∀ y, s y ≤ 2 * w y) → ∀ y, 0 < s y → 0 < q y := by
    intro s hs hsw y hy
    have h1 : 0 ≤ t * (Pi.single y₁ (1 : ℝ) : S → ℝ) y :=
      mul_nonneg ht0 ((single_mem_probVecs y₁).1 y)
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hsw y]
  have hrw : ∀ y, r y ≤ 2 * w y := fun y ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hr'.1 y]
  have hrw' : ∀ y, r' y ≤ 2 * w y := fun y ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hr.1 y]
  have hpair : (q, q) ∈ altPairs 𝓕 l μ := ⟨hq, hq, hqm, by rw [ipm_self]; exact hl⟩
  refine ne_top_of_le_ne_top ?_ (programme_le x c hpair)
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (vecKL_ne_top (hpos r hr hrw)), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (vecKL_ne_top (hpos r' hr' hrw'))⟩

/-- **Concavity of the programme in `x`**, in `ℝ≥0∞` [INC-P002, lem:J (c), proof]: for
`x, y ≥ 0` and weights `a, b ≥ 0` with `a + b = 1`, `a J(x) + b J(y) ≤ J(a x + b y)`, since each
alternative pair gives an affine function of `x`. -/
lemma ofReal_mul_add_ofReal_mul_programme_le (𝓕 : Set (S → ℝ)) (l : ℝ) (r r' : S → ℝ) (μ c : ℝ)
    {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a * programme 𝓕 l r r' μ x c + ENNReal.ofReal b * programme 𝓕 l r r' μ y c ≤
      programme 𝓕 l r r' μ (a * x + b * y) c := by
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine le_iInf₂ fun p hp ↦ ?_
  calc ENNReal.ofReal a * programme 𝓕 l r r' μ x c + ENNReal.ofReal b * programme 𝓕 l r r' μ y c
      ≤ ENNReal.ofReal a * (ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2) +
          ENNReal.ofReal b *
            (ENNReal.ofReal y * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2) := by
        gcongr <;> exact programme_le _ _ hp
    _ = (ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal y) * vecKL r p.1 +
          (ENNReal.ofReal a + ENNReal.ofReal b) * (ENNReal.ofReal c * vecKL r' p.2) := by ring
    _ = ENNReal.ofReal (a * x + b * y) * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 := by
        rw [hab', one_mul, ENNReal.ofReal_add (mul_nonneg ha hx) (mul_nonneg hb hy),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

/-- [INC-P002, Lemma `lem:J`(a); Lemma `lem:J`(b)] For `m(ν_a) < μ < x_max` and `c ≥ 0`, `Γ_a(μ)`
is compact and nonempty, and for every `x ≥ 0` the infimum `J_a(x, c; μ)` is attained and
finite. `|S| ≥ 2`, `L_a > 0` (only `L_a ≥ 0`), `x ≥ 0` and `c ≥ 0` are not used. -/
theorem programme_attained
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) {μ : ℝ}
    (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) {c : ℝ} (_hc : 0 ≤ c) :
    IsCompact (altPairs 𝓕 l μ) ∧ (altPairs 𝓕 l μ).Nonempty ∧
      (∀ x : ℝ, 0 ≤ x → ∃ p ∈ altPairs 𝓕 l μ,
        ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 =
          programme 𝓕 l r r' μ x c) ∧
      ∀ x : ℝ, 0 ≤ x → programme 𝓕 l r r' μ x c < ∞ := by
  set y₁ : S := ⟨S.max' hSne, S.max'_mem hSne⟩
  have hne : (altPairs 𝓕 l μ).Nonempty :=
    ⟨(Pi.single y₁ 1, Pi.single y₁ 1), single_mem_probVecs y₁, single_mem_probVecs y₁,
      by rw [vecMean_single, one_mul]; exact hμmax.le, by rw [ipm_self]; exact hl.le⟩
  refine ⟨isCompact_altPairs h𝓕 l μ, hne, fun x _ ↦ ?_, fun x _ ↦
    (programme_ne_top hS hSne 𝓕 hl.le hr hr' hμ hμmax x c).lt_top⟩
  obtain ⟨p, hp, hpeq⟩ := exists_programme_eq h𝓕 hne hr hr' x c
  exact ⟨p, hp, hpeq.symm⟩

/-- [INC-P002, Lemma `lem:J`(c)] `x ↦ J_a(x, c; μ)` is nondecreasing on `[0,∞)`, concave and
continuous on `(0,∞)`, and `J_a(x', c; μ) ≥ J_a(x, c; μ) + (x' - x) K_S(ν_a, μ)` for
`x' ≥ x ≥ 0`. `|S| ≥ 2`, `IsTestClass 𝓕`, `L_a > 0` (only `L_a ≥ 0`) and `c ≥ 0` are not used. -/
theorem programme_concave
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (_h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) {μ : ℝ}
    (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) {c : ℝ} (_hc : 0 ≤ c) :
    MonotoneOn (fun x ↦ programme 𝓕 l r r' μ x c) (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ (programme 𝓕 l r r' μ x c).toReal) ∧
      ContinuousOn (fun x ↦ (programme 𝓕 l r r' μ x c).toReal) (Set.Ioi 0) ∧
      ∀ x x' : ℝ, 0 ≤ x → x ≤ x' →
        programme 𝓕 l r r' μ x c + ENNReal.ofReal (x' - x) * vecKs S r μ ≤
          programme 𝓕 l r r' μ x' c := by
  have hfin := programme_ne_top hS hSne 𝓕 hl.le hr hr' hμ hμmax
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ (programme 𝓕 l r r' μ x c).toReal) := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h := ofReal_mul_add_ofReal_mul_programme_le 𝓕 l r r' μ c (le_of_lt hx) (le_of_lt hy)
      ha hb hab
    have hle := ENNReal.toReal_mono (hfin _ c) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x c))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y c)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hle
  refine ⟨fun x hx x' _ hxx' ↦ le_self_add.trans
      (programme_add_mul_vecKs_le 𝓕 l r r' μ hx hxx' c), hconc,
    hconc.continuousOn isOpen_Ioi,
    fun x x' hx hxx' ↦ programme_add_mul_vecKs_le _ _ _ _ _ hx hxx' c⟩

/-- [INC-P002, Lemma `lem:J-zero`] `J_a(x, c; μ) → J_a(0, c; μ)` as `x ↓ 0`, from
`Incognita.TransferBandits.tendsto_programme_nhdsGT_zero` at `b = x_max`. `S ⊆ [0,1]`,
`|S| ≥ 2` and `L_a > 0` (only `L_a ≥ 0`) are not used. -/
theorem programme_tendsto_zero
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) {μ : ℝ}
    (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x ↦ programme 𝓕 l r r' μ x c) (𝓝[>] 0)
      (𝓝 (programme 𝓕 l r r' μ 0 c)) :=
  tendsto_programme_nhdsGT_zero (y₁ := ⟨S.max' hSne, S.max'_mem hSne⟩) rfl h𝓕 hl.le hr hr' hμ
    hμmax hc

end Incognita.P002
