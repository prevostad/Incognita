/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.WeakDuality
public import Incognita.P005.DualSet
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
public import LMLExplore.MeasureTheory.Measure.Weighted
public import Mathlib.Data.EReal.BigOperators

/-! # P005, `lem:finite`: duality for finitely supported laws

Proof of the frozen statement `Incognita.Statements.P005.finite_duality` ([INC-P005, Lemma
`lem:finite`]): for `R = ∑ p_i δ_{y_i}` and `Φ(λ) = ∑ p_i log h_λ(y_i)`, `Φ` attains its maximum on
`Λ`, `𝒦_𝒢(R) = max_Λ Φ`, and for every maximiser `λ⋆` the zeros `A` of `h_{λ⋆}` are at most two and
some optimal law of `𝒢` is carried by `{y_i} ∪ A`. The proof is the paper's first-order argument.

* Step 1, a maximiser (`exists_isMaxOn_phi`): `Φ(λ) = log ∏ (h_λ(y_i)⁺)^{p_i}` is continuous into
  `[-∞, ∞)`, and `Λ` is compact. At a maximiser every `h_{λ⋆}(y_i)` is positive
  (`pos_of_isMaxOn`, since `Φ(λ⋆) ≥ Φ(0) = 0`), and if `λ⋆ + t d ∈ Λ` for small `t ≥ 0` then
  `g · d ≤ 0`, `g = ∑ p_i γ(y_i)/h_{λ⋆}(y_i)` (`sum_le_zero_of_isMaxOn`, Fermat's theorem on
  `[0, ∞)`).
* Step 2, `λ⋆₂ = 0` (`mem_normalisedKurtosisLaws_of_snd_eq_zero`): then `λ⋆ = 0`, the directions
  `(±1, ζ)` and `(0, 1)` are feasible (`exists_smul_mem_kurtDualSet`), so `R ∈ 𝒢`.
* Step 3, `λ⋆₂ > 0`, the zeros: at a zero `u` of `h_{λ⋆} ≥ 0`, `h_{λ⋆}'(u) = 0` too, and eliminating
  `λ⋆₁` gives `λ⋆₂ (3u⁴ - 2κu² - κ) = 1` (`kurtDualIntegrand_zero_eq`); two values of `u²` would be
  the two roots of `3z² - 2κz - κ - 1/λ⋆₂`, of negative product, so all zeros have the same square
  (`exists_zeros_subset`). The paper argues with the even multiplicities of the zeros of a
  nonnegative quartic.
* Step 4, `-g ∈ cone γ(A)`: a direction `d` with `d · γ(u) > 0` on `A` is feasible
  (`exists_add_smul_mem_kurtDualSet`: `h_{λ⋆} ≥ c (1 + y⁴)` on `{d · γ ≤ 0}`), and
  `λ⋆ · γ(u) = -1` on `A`; the paper's separation from the closed cone is replaced, since
  `|A| ≤ 2`, by Farkas' lemma for at most two vectors of the plane, by hand
  (`exists_nonneg_sum_eq_neg`, Cramer's rule).
* Step 5, the optimal law (`exists_optimal_of_snd_pos`): `Q⋆ = ∑ w_i δ_{y_i} + ∑_{u ∈ A} β_u δ_u`,
  `w_i = p_i / h_{λ⋆}(y_i)`, is in `𝒢`, and `R.withDensity (1/h_{λ⋆}) ≤ Q⋆` gives
  `KL(R, Q⋆) ≤ ∑ p_i log h_{λ⋆}(y_i)` (`klDiv_le_ofReal_integral_neg_log_of_withDensity_le`), so
  that the distinctness of the `y_i` is not needed. Weak duality (`weak_duality`, with
  `kurtDualObjective_sum_dirac`) closes the chain in `finite_duality`.
-/

@[expose] public section

open MeasureTheory InformationTheory Set

open scoped ENNReal NNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `h_λ` is affine in `λ`: `h_{λ + t d}(y) = h_λ(y) + t (d₁ y + d₂ φ_κ(y))`. -/
lemma kurtDualIntegrand_add_smul (κ : ℝ) (lam d : ℝ × ℝ) (t y : ℝ) :
    kurtDualIntegrand κ (lam + t • d) y =
      kurtDualIntegrand κ lam y + t * (d.1 * y + d.2 * kurtQuartic κ y) := by
  simp only [kurtDualIntegrand, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- At a zero `u` of `h_λ ≥ 0` with `λ₂ > 0`, `u` is a double zero, and eliminating `λ₁` between
`h_λ(u) = 0` and `h_λ'(u) = 0` gives `λ₂ (3u⁴ - 2κu² - κ) = 1`. -/
lemma kurtDualIntegrand_zero_eq {κ : ℝ} {lam : ℝ × ℝ} (hlam : lam ∈ kurtDualSet κ) {u : ℝ}
    (hu : kurtDualIntegrand κ lam u = 0) :
    lam.2 * (3 * u ^ 4 - 2 * κ * u ^ 2 - κ) = 1 := by
  have hmin : IsLocalMin (kurtDualIntegrand κ lam) u :=
    Filter.Eventually.of_forall fun y ↦ hu ▸ hlam.2 y
  have hd : HasDerivAt (kurtDualIntegrand κ lam)
      (lam.1 + lam.2 * (4 * u ^ 3 - 2 * κ * (2 * u))) u := by
    have h1 := ((hasDerivAt_id u).const_mul lam.1).const_add 1
    have h2 := (((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 2 u).const_mul (2 * κ))).add_const
      κ).const_mul lam.2
    convert h1.add h2 using 1
    · ext y
      simp [kurtDualIntegrand, kurtQuartic]
    · simp
  have h0 := hmin.hasDerivAt_eq_zero hd
  simp only [kurtDualIntegrand, kurtQuartic] at hu
  linear_combination u * h0 - hu

/-- For `λ ∈ Λ` with `λ₂ > 0`, the zeros of `h_λ` all have the same square. -/
lemma sq_eq_of_kurtDualIntegrand_eq_zero {κ : ℝ} (hκ : 0 < κ) {lam : ℝ × ℝ}
    (hlam : lam ∈ kurtDualSet κ) (h2 : 0 < lam.2) {u v : ℝ} (hu : kurtDualIntegrand κ lam u = 0)
    (hv : kurtDualIntegrand κ lam v = 0) : u ^ 2 = v ^ 2 := by
  have eu := kurtDualIntegrand_zero_eq hlam hu
  have ev := kurtDualIntegrand_zero_eq hlam hv
  set a := u ^ 2 with ha
  set b := v ^ 2 with hb
  have ha0 : 0 ≤ a := sq_nonneg u
  have hb0 : 0 ≤ b := sq_nonneg v
  have eu' : lam.2 * (3 * a ^ 2 - 2 * κ * a - κ) = 1 := by rw [ha]; linear_combination eu
  have ev' : lam.2 * (3 * b ^ 2 - 2 * κ * b - κ) = 1 := by rw [hb]; linear_combination ev
  by_contra hab
  -- `a ≠ b` are the two roots of `3z² - 2κz - κ - 1/λ₂`, whose product is negative
  have hsum : 3 * (a + b) = 2 * κ := by
    have : lam.2 * (a - b) * (3 * (a + b) - 2 * κ) = 0 := by linear_combination eu' - ev'
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h2.ne'
      · exact absurd (sub_eq_zero.1 h) hab
    · linarith
  have hprod : lam.2 * (-3 * (a * b) - κ) = 1 := by
    have : 3 * a ^ 2 - 2 * κ * a - κ = -3 * (a * b) - κ := by
      have : 2 * κ * a = 3 * (a + b) * a := by rw [hsum]
      linear_combination -this
    rw [← this]
    exact eu'
  nlinarith [mul_nonneg ha0 hb0, mul_pos h2 hκ]

/-- For `λ ∈ Λ` with `λ₂ > 0`, `h_λ` has at most two zeros, and they lie in `{r, -r}` for some
`r`. -/
lemma exists_zeros_subset {κ : ℝ} (hκ : 0 < κ) {lam : ℝ × ℝ} (hlam : lam ∈ kurtDualSet κ)
    (h2 : 0 < lam.2) : ∃ r : ℝ, {u | kurtDualIntegrand κ lam u = 0} ⊆ {r, -r} := by
  by_cases hne : {u | kurtDualIntegrand κ lam u = 0}.Nonempty
  · obtain ⟨r, hr⟩ := hne
    refine ⟨r, fun u hu ↦ ?_⟩
    have := sq_eq_of_kurtDualIntegrand_eq_zero hκ hlam h2 hu hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact ⟨0, fun u hu ↦ absurd ⟨u, hu⟩ hne⟩

/-- **Farkas' lemma for at most two vectors of the plane**, in the form used by `lem:finite`: if
`λ · v_i = -1` for distinct vectors `v_i`, `i ∈ s`, `|s| ≤ 2`, and `g · d ≤ 0` for every `d` with
`d · v_i ≥ 0` for all `i ∈ s`, then `-g = ∑_{i ∈ s} β_i v_i` with `β_i ≥ 0`. -/
lemma exists_nonneg_sum_eq_neg {ι : Type*} (s : Finset ι) (hs : s.card ≤ 2)
    (v : ι → ℝ × ℝ) (lam : ℝ × ℝ) (hv : ∀ i ∈ s, lam.1 * (v i).1 + lam.2 * (v i).2 = -1)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, v i = v j → i = j) (g : ℝ × ℝ)
    (hg : ∀ d : ℝ × ℝ, (∀ i ∈ s, 0 ≤ d.1 * (v i).1 + d.2 * (v i).2) → g.1 * d.1 + g.2 * d.2 ≤ 0) :
    ∃ β : ι → ℝ, (∀ i, 0 ≤ β i) ∧ ∑ i ∈ s, β i • v i = -g := by
  classical
  interval_cases hc : s.card
  · -- no vector: `g = 0`
    rw [Finset.card_eq_zero] at hc
    subst hc
    have := hg g (by simp)
    refine ⟨0, fun _ ↦ le_rfl, ?_⟩
    have h1 : g.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    have h2 : g.2 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    simp [Prod.ext_iff, h1, h2]
  · -- one vector `w`: `g` is parallel to `w` and `g · w ≤ 0`
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
    set w := v i with hw
    have hlw := hv i (by simp)
    have hperp1 := hg (w.2, -w.1) (by simp; nlinarith)
    have hperp2 := hg (-w.2, w.1) (by simp; nlinarith)
    have hpar := hg w (by simp; nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    have hn : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      by_contra h
      have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      rw [h1, h2] at hlw
      linarith
    refine ⟨fun _ ↦ -(g.1 * w.1 + g.2 * w.2) / (w.1 ^ 2 + w.2 ^ 2), fun _ ↦ ?_, ?_⟩
    · exact div_nonneg (by linarith) hn.le
    · simp only [Finset.sum_singleton, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_neg, Prod.snd_neg]
      have hcross : g.1 * w.2 = g.2 * w.1 := by
        simp only at hperp1 hperp2
        linarith
      constructor
      · field_simp
        linear_combination w.2 * hcross
      · field_simp
        linear_combination (-w.1) * hcross
  · -- two vectors `a`, `c`: Cramer's rule
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
    set a := v i with ha
    set c := v j with hc'
    have hla := hv i (by simp)
    have hlc := hv j (by simp)
    have hac : a ≠ c := fun h ↦ hij (hinj i (by simp) j (by simp) h)
    set D := a.1 * c.2 - a.2 * c.1 with hD
    have hD0 : D ≠ 0 := by
      intro h0
      refine hac (Prod.ext ?_ ?_)
      · linear_combination (-lam.2) * h0 + a.1 * hlc - c.1 * hla
      · linear_combination lam.1 * h0 + a.2 * hlc - c.2 * hla
    have hD2 : 0 < D ^ 2 := by positivity
    have h1 := hg (D * c.2, -(D * c.1)) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [← ha]; nlinarith
      · rw [← hc']; nlinarith)
    have h2 := hg (-(D * a.2), D * a.1) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [← ha]; nlinarith
      · rw [← hc']; nlinarith)
    have hβi : 0 ≤ (-g.1 * c.2 + g.2 * c.1) / D := by
      have : (-g.1 * c.2 + g.2 * c.1) / D = (-g.1 * c.2 + g.2 * c.1) * D / D ^ 2 := by
        field_simp
      rw [this]
      exact div_nonneg (by nlinarith) hD2.le
    have hβj : 0 ≤ (-g.2 * a.1 + g.1 * a.2) / D := by
      have : (-g.2 * a.1 + g.1 * a.2) / D = (-g.2 * a.1 + g.1 * a.2) * D / D ^ 2 := by
        field_simp
      rw [this]
      exact div_nonneg (by nlinarith) hD2.le
    refine ⟨fun k ↦ if k = i then (-g.1 * c.2 + g.2 * c.1) / D else
      if k = j then (-g.2 * a.1 + g.1 * a.2) / D else 0, fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [hβi, hβj, le_rfl]
    · rw [Finset.sum_pair hij]
      simp only [ite_true, hij.symm, ite_false, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg]
      constructor
      · field_simp
        rw [hD]
        ring
      · field_simp
        rw [hD]
        ring

/-- `|y| ≤ 1 + y⁴` and `|φ_κ(y)| ≤ (1 + 3κ)(1 + y⁴)` for `κ ≥ 0`, so that
`d₁ y + d₂ φ_κ(y) ≥ -(|d₁| + |d₂|(1 + 3κ))(1 + y⁴)`. -/
lemma neg_le_mul_add_mul_kurtQuartic {κ : ℝ} (hκ : 0 ≤ κ) (d : ℝ × ℝ) (y : ℝ) :
    -((|d.1| + |d.2| * (1 + 3 * κ)) * (1 + y ^ 4)) ≤ d.1 * y + d.2 * kurtQuartic κ y := by
  have hy : |y| ≤ 1 + y ^ 4 := by
    nlinarith [sq_nonneg (|y| - 1), sq_nonneg (y ^ 2 - 1), sq_abs y, abs_nonneg y]
  have hφ : |kurtQuartic κ y| ≤ (1 + 3 * κ) * (1 + y ^ 4) := by
    rw [abs_le]
    unfold kurtQuartic
    constructor <;> nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg y, pow_nonneg (sq_nonneg y) 2]
  have h1 : -(|d.1| * (1 + y ^ 4)) ≤ d.1 * y := by
    have := neg_abs_le (d.1 * y)
    rw [abs_mul] at this
    nlinarith [abs_nonneg d.1]
  have h2 : -(|d.2| * ((1 + 3 * κ) * (1 + y ^ 4))) ≤ d.2 * kurtQuartic κ y := by
    have := neg_abs_le (d.2 * kurtQuartic κ y)
    rw [abs_mul] at this
    nlinarith [abs_nonneg d.2]
  nlinarith

/-- For `λ₂ > 0`, `h_λ(y) ≥ (λ₂/2)(1 + y⁴)` for `|y| ≥ R₀`. -/
lemma exists_half_snd_mul_le_kurtDualIntegrand {κ : ℝ} (hκ : 1 < κ) {lam : ℝ × ℝ} (h2 : 0 < lam.2) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ y, R₀ ≤ |y| → lam.2 / 2 * (1 + y ^ 4) ≤ kurtDualIntegrand κ lam y := by
  refine ⟨max 1 (max (4 * κ) (4 * |lam.1| / lam.2)), by positivity, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ |y| := (le_max_left _ _).trans hy
  have hyκ : 4 * κ ≤ |y| := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hya : 4 * |lam.1| / lam.2 ≤ |y| := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hya' : 4 * |lam.1| ≤ lam.2 * |y| := by rw [div_le_iff₀ h2] at hya; linarith
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hy4 : y ^ 4 = |y| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ y).symm
  -- `λ₂ y⁴/2 - 2λ₂κy² ≥ λ₂ y⁴/4` and `λ₂ y⁴/4 ≥ |λ₁| |y|`
  have hA : lam.2 * |y| ^ 4 / 4 ≤ lam.2 * |y| ^ 4 / 2 - 2 * lam.2 * κ * |y| ^ 2 := by
    have : 8 * κ ≤ |y| ^ 2 := by nlinarith
    nlinarith [mul_nonneg h2.le (sq_nonneg |y|)]
  have hB : |lam.1| * |y| ≤ lam.2 * |y| ^ 4 / 4 := by
    have h3 : |y| ≤ |y| ^ 3 := by nlinarith [sq_nonneg |y|]
    nlinarith [abs_nonneg lam.1, mul_le_mul_of_nonneg_left h3 h2.le]
  have hC : -(|lam.1| * |y|) ≤ lam.1 * y := by
    have := neg_abs_le (lam.1 * y)
    rwa [abs_mul] at this
  simp only [kurtDualIntegrand, kurtQuartic]
  rw [hy4, hy2]
  nlinarith [mul_pos h2 (by linarith : (0 : ℝ) < κ)]

/-- **Feasible directions** at `λ ∈ Λ` with `λ₂ > 0` (Step 4 of the proof of `lem:finite`): if
`ψ = d₁ y + d₂ φ_κ(y)` is positive at every zero of `h_λ`, then `λ + t d ∈ Λ` for small `t ≥ 0`.
On `{ψ ≤ 0}`, `h_λ ≥ c (1 + y⁴)` with `c > 0` (coercivity outside a compact interval, a positive
minimum on the compact part), and `ψ ≥ -C (1 + y⁴)`. -/
lemma exists_add_smul_mem_kurtDualSet {κ : ℝ} (hκ : 1 < κ) {lam d : ℝ × ℝ}
    (hlam : lam ∈ kurtDualSet κ) (h2 : 0 < lam.2)
    (hd : ∀ u, kurtDualIntegrand κ lam u = 0 → 0 < d.1 * u + d.2 * kurtQuartic κ u) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, lam + t • d ∈ kurtDualSet κ := by
  obtain ⟨R₀, hR₀, hcoer⟩ := exists_half_snd_mul_le_kurtDualIntegrand hκ h2
  set ψ := fun y ↦ d.1 * y + d.2 * kurtQuartic κ y with hψ
  have hψc : Continuous ψ := by simp only [hψ, kurtQuartic]; fun_prop
  have hhc := continuous_kurtDualIntegrand κ lam
  -- a positive lower bound `c (1 + y⁴)` of `h_λ` on `{ψ ≤ 0}`
  set K := Icc (-R₀) R₀ ∩ {y | ψ y ≤ 0} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le hψc continuous_const)
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ K, m ≤ kurtDualIntegrand κ lam y := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, by simp [hKe]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn hKne hhc.continuousOn
    refine ⟨kurtDualIntegrand κ lam y₀, ?_, fun y hy ↦ hmin hy⟩
    refine lt_of_le_of_ne (hlam.2 y₀) fun h0 ↦ ?_
    have := hd y₀ h0.symm
    exact absurd hy₀.2 (not_le.2 this)
  set c := min (lam.2 / 2) (m / (1 + R₀ ^ 4)) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  have hlow : ∀ y, ψ y ≤ 0 → c * (1 + y ^ 4) ≤ kurtDualIntegrand κ lam y := by
    intro y hy
    by_cases hyR : R₀ ≤ |y|
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hcoer y hyR)
    · have hyK : y ∈ K := ⟨abs_le.1 (not_le.1 hyR).le, hy⟩
      have hy4 : y ^ 4 ≤ R₀ ^ 4 := by
        rw [(Even.pow_abs ⟨2, rfl⟩ y).symm]
        exact pow_le_pow_left₀ (abs_nonneg y) (not_le.1 hyR).le 4
      calc c * (1 + y ^ 4) ≤ m / (1 + R₀ ^ 4) * (1 + R₀ ^ 4) := by
            gcongr
            exact min_le_right _ _
        _ = m := div_mul_cancel₀ _ (by positivity)
        _ ≤ _ := hmK y hyK
  set C := |d.1| + |d.2| * (1 + 3 * κ) + 1 with hC
  have hCpos : 0 < C := by positivity
  refine ⟨min (c / C) (lam.2 / (|d.2| + 1)), lt_min (by positivity) (by positivity),
    fun t ht ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · have ht2 : t * (|d.2| + 1) ≤ lam.2 :=
      (le_div_iff₀ (by positivity)).1 (ht.2.trans (min_le_right _ _))
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [neg_abs_le d.2, ht.1]
  · rw [kurtDualIntegrand_add_smul]
    by_cases hy : ψ y ≤ 0
    · have hlow' := hlow y hy
      have hneg := neg_le_mul_add_mul_kurtQuartic (by linarith : (0 : ℝ) ≤ κ) d y
      have htC : t * C ≤ c := (le_div_iff₀ hCpos).1 (ht.2.trans (min_le_left _ _))
      have h4 : 0 ≤ 1 + y ^ 4 := by positivity
      change 0 ≤ kurtDualIntegrand κ lam y + t * ψ y
      nlinarith [mul_le_mul_of_nonneg_right htC h4, mul_nonneg ht.1 h4,
        mul_le_mul_of_nonneg_left hneg ht.1]
    · change 0 ≤ kurtDualIntegrand κ lam y + t * ψ y
      exact add_nonneg (hlam.2 y) (mul_nonneg ht.1 (not_le.1 hy).le)

/-- **Feasible directions at `0`** (Step 2 of the proof of `lem:finite`): for `|e| ≤ 1` and
`ζ > 0`, `t (e, ζ) ∈ Λ` for small `t ≥ 0`, since `e y + ζ φ_κ(y)` is bounded below. -/
lemma exists_smul_mem_kurtDualSet {κ : ℝ} (hκ : 1 < κ) {e ζ : ℝ} (he : |e| ≤ 1) (hζ : 0 < ζ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, t • ((e, ζ) : ℝ × ℝ) ∈ kurtDualSet κ := by
  set M := 1 / (4 * ζ) + ζ * (κ * (κ - 1)) + 1 + κ with hM
  have hMpos : 0 < M := by
    have : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
    positivity
  have hbd : ∀ y, -M ≤ e * y + ζ * kurtQuartic κ y := by
    intro y
    have hy : |e * y| ≤ 1 + y ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg e, abs_nonneg y, sq_abs y, sq_nonneg (|y| - 1)]
    have hz : -(1 / (4 * ζ)) ≤ ζ * (y ^ 2 - κ) ^ 2 - (y ^ 2 - κ) := by
      have : ζ * (y ^ 2 - κ) ^ 2 - (y ^ 2 - κ) + 1 / (4 * ζ) =
          (2 * ζ * (y ^ 2 - κ) - 1) ^ 2 / (4 * ζ) := by field_simp; ring
      have : 0 ≤ (2 * ζ * (y ^ 2 - κ) - 1) ^ 2 / (4 * ζ) := by positivity
      linarith
    rw [kurtQuartic_eq]
    nlinarith [neg_abs_le (e * y)]
  refine ⟨1 / M, by positivity, fun t ht ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · simp only [Prod.smul_snd, smul_eq_mul]
    exact mul_nonneg ht.1 hζ.le
  · have htM : t * M ≤ 1 := (le_div_iff₀ hMpos).1 ht.2
    simp only [kurtDualIntegrand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hbd y) ht.1]

/-! ### The finitely supported objective `Φ` -/

variable {κ : ℝ} {k : ℕ} {y : Fin k → ℝ} {p : Fin k → ℝ} {Φ : ℝ × ℝ → EReal}

/-- Where every `h_λ(y_i)` is positive, `Φ(λ)` is the real `∑ p_i log h_λ(y_i)`. -/
lemma phi_eq_coe (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥))
    {lam : ℝ × ℝ} (hpos : ∀ i, 0 < kurtDualIntegrand κ lam (y i)) :
    Φ lam = ((∑ i, p i * Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) := by
  rw [hΦ, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [hpos i, ↓reduceIte, ← EReal.coe_mul]

/-- `Φ(λ) = -∞` as soon as some `h_λ(y_j) ≤ 0`. -/
lemma phi_eq_bot (hp : ∀ i, 0 < p i)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥))
    {lam : ℝ × ℝ} (j : Fin k) (hj : kurtDualIntegrand κ lam (y j) ≤ 0) : Φ lam = ⊥ := by
  rw [hΦ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [not_lt.2 hj, ↓reduceIte, EReal.coe_mul_bot_of_pos (hp j), EReal.bot_add]

/-- At a maximiser of `Φ` on `Λ`, every `h_{λ⋆}(y_i)` is positive, since `Φ(λ⋆) ≥ Φ(0) = 0`. -/
lemma pos_of_isMaxOn (hp : ∀ i, 0 < p i)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥))
    {lamStar : ℝ × ℝ} (hmax : IsMaxOn Φ (kurtDualSet κ) lamStar) (i : Fin k) :
    0 < kurtDualIntegrand κ lamStar (y i) := by
  by_contra h
  have h0 : Φ 0 ≤ Φ lamStar := hmax (zero_mem_kurtDualSet κ)
  rw [phi_eq_bot hp hΦ i (not_lt.1 h), phi_eq_coe hΦ (fun i ↦ by simp [kurtDualIntegrand])] at h0
  exact absurd (le_bot_iff.1 h0) (EReal.coe_ne_bot _)

/-- `Φ` attains its maximum on the compact `Λ`: `Φ(λ) = log ∏ (h_λ(y_i)⁺)^{p_i}` is continuous
into `[-∞, ∞)` (Step 1 of the proof of `lem:finite`). -/
lemma exists_isMaxOn_phi (hκ : 1 < κ) (hp : ∀ i, 0 < p i)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥)) :
    ∃ lamStar ∈ kurtDualSet κ, IsMaxOn Φ (kurtDualSet κ) lamStar := by
  have hform : Φ = fun lam ↦ ENNReal.log
      ((∏ i, (Real.toNNReal (kurtDualIntegrand κ lam (y i))) ^ (p i) : ℝ≥0) : ℝ≥0∞) := by
    ext lam
    rw [hΦ, show ((∏ i, (Real.toNNReal (kurtDualIntegrand κ lam (y i))) ^ (p i) : ℝ≥0) : ℝ≥0∞) =
        ∏ i, (((Real.toNNReal (kurtDualIntegrand κ lam (y i))) ^ (p i) : ℝ≥0) : ℝ≥0∞) by
      push_cast; rfl, ENNReal.log_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.coe_rpow_of_nonneg _ (hp i).le, ENNReal.log_rpow, ← ENNReal.ofReal,
      ENNReal.log_ofReal]
    by_cases h : 0 < kurtDualIntegrand κ lam (y i)
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hcont : Continuous Φ := by
    rw [hform]
    refine ENNReal.continuous_log.comp (ENNReal.continuous_coe.comp
      (continuous_finsetProd _ fun i _ ↦ (NNReal.continuous_rpow_const (hp i).le).comp
        (continuous_real_toNNReal.comp ?_)))
    unfold kurtDualIntegrand
    fun_prop
  exact (dual_set hκ).1.exists_isMaxOn ⟨0, zero_mem_kurtDualSet κ⟩ hcont.continuousOn

/-- **First-order condition** (Step 1 of the proof of `lem:finite`): at a maximiser `λ⋆` of `Φ`
on `Λ`, if `λ⋆ + t d ∈ Λ` for `t ∈ [0, t₀]`, then `g · d ≤ 0`, where
`g · d = ∑ p_i (d₁ y_i + d₂ φ_κ(y_i)) / h_{λ⋆}(y_i)` is the derivative of
`t ↦ ∑ p_i log h_{λ⋆ + t d}(y_i)` at `0`. -/
lemma sum_le_zero_of_isMaxOn (hp : ∀ i, 0 < p i)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥))
    {lamStar : ℝ × ℝ} (hmax : IsMaxOn Φ (kurtDualSet κ) lamStar) {d : ℝ × ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hseg : ∀ t ∈ Icc 0 t₀, lamStar + t • d ∈ kurtDualSet κ) :
    ∑ i, p i * ((d.1 * y i + d.2 * kurtQuartic κ (y i)) / kurtDualIntegrand κ lamStar (y i))
      ≤ 0 := by
  have hpos := pos_of_isMaxOn hp hΦ hmax
  set H := fun i ↦ kurtDualIntegrand κ lamStar (y i) with hH
  set b := fun i ↦ d.1 * y i + d.2 * kurtQuartic κ (y i) with hb
  set f := fun t : ℝ ↦ ∑ i, p i * Real.log (H i + t * b i) with hf
  have hderiv : HasDerivAt f (∑ i, p i * (b i / H i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_mul _ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ H i + t * b i) (b i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b i)).const_add (H i)
    have := h1.log (by simp only [zero_mul, add_zero]; exact (hpos i).ne')
    simpa using this
  -- near `0`, every `h_{λ⋆ + t d}(y_i)` stays positive
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < H i + t * b i := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have hc : Continuous fun t : ℝ ↦ H i + t * b i := by fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by simpa [H] using hpos i)
  have hmaxOn : IsLocalMaxOn f (Ici 0) 0 := by
    have hlt : ∀ᶠ t in nhds (0 : ℝ), t < t₀ := Iio_mem_nhds ht₀
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin]
      with t ht hlt' ht0
    have hmem := hseg t ⟨ht0, hlt'.le⟩
    have hle : Φ (lamStar + t • d) ≤ Φ lamStar := hmax hmem
    have hval : ∀ i, kurtDualIntegrand κ (lamStar + t • d) (y i) = H i + t * b i :=
      fun i ↦ kurtDualIntegrand_add_smul κ lamStar d t (y i)
    rw [phi_eq_coe hΦ (fun i ↦ (hval i).symm ▸ ht i), phi_eq_coe hΦ hpos,
      EReal.coe_le_coe_iff] at hle
    simpa [hf, hval] using hle
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [zero_add, segment_eq_Icc zero_le_one]
      exact Icc_subset_Ici_self)
  have := hmaxOn.hasFDerivWithinAt_nonpos hderiv.hasDerivWithinAt.hasFDerivWithinAt h1
  simpa [mul_div_assoc] using this

/-- A finite sum of Dirac masses integrates every function. -/
private lemma integrable_sum_dirac {α : Type*} [Fintype α] (c : α → ℝ) (x : α → ℝ) (f : ℝ → ℝ) :
    Integrable f (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)) :=
  integrable_finsetSum_measure.2 fun _ _ ↦ (integrable_dirac (by simp)).smul_measure (by simp)

/-- `ofReal (a⁺) = ofReal a`. -/
private lemma ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- If `x ≤ e` in `EReal`, then `ofReal x ≤ e` in `[0, ∞]`. -/
private lemma ofReal_le_of_coe_le {x : ℝ} {e : ℝ≥0∞} (h : (x : EReal) ≤ (e : EReal)) :
    ENNReal.ofReal x ≤ e := by
  rcases le_total x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx]
    exact zero_le
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hx]
    exact h

/-- For `R = ∑ p_i δ_{y_i}` and `h_λ(y_i) > 0`, `E_R log h_λ(Y) = ∑ p_i log h_λ(y_i)`. -/
lemma kurtDualObjective_sum_dirac (hp : ∀ i, 0 < p i) {lam : ℝ × ℝ}
    (hpos : ∀ i, 0 < kurtDualIntegrand κ lam (y i)) :
    kurtDualObjective κ (∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i)) lam =
      ((∑ i, p i * Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) := by
  set a := fun i ↦ Real.log (kurtDualIntegrand κ lam (y i)) with ha
  have h1 : ∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (a i) =
      ENNReal.ofReal (∑ i, p i * max (a i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hp i).le (le_max_right _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_mul (hp i).le, ofReal_max_zero]
  have h2 : ∑ i, ENNReal.ofReal (p i) * (if kurtDualIntegrand κ lam (y i) ≤ 0 then ∞ else
      ENNReal.ofReal (-a i)) = ENNReal.ofReal (∑ i, p i * max (-a i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hp i).le (le_max_right _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (hp i).le, ofReal_max_zero]
    simp [not_le.2 (hpos i)]
  unfold kurtDualObjective
  rw [LMLExplore.lintegral_sum_smul_dirac, LMLExplore.lintegral_sum_smul_dirac]
  change ((∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (a i) : ℝ≥0∞) : EReal) -
    ((∑ i, ENNReal.ofReal (p i) * (if kurtDualIntegrand κ lam (y i) ≤ 0 then ∞ else
      ENNReal.ofReal (-a i)) : ℝ≥0∞) : EReal) = _
  rw [h1, h2, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i).le (le_max_right _ _)),
    max_eq_left (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i).le (le_max_right _ _)),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (a i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- **The case `λ⋆₂ = 0`** (Step 2 of the proof of `lem:finite`): then `λ⋆ = 0`, the directions
`(±1, ζ)` and `(0, 1)` are feasible, so `∑ p_i y_i = 0` and `∑ p_i φ_κ(y_i) ≤ 0`: `R ∈ 𝒢`. -/
lemma mem_normalisedKurtosisLaws_of_snd_eq_zero (hκ : 1 < κ) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥))
    {lamStar : ℝ × ℝ} (hmem : lamStar ∈ kurtDualSet κ) (hmax : IsMaxOn Φ (kurtDualSet κ) lamStar)
    (h2 : lamStar.2 = 0) :
    lamStar = 0 ∧
      ∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i) ∈ normalisedKurtosisLaws κ := by
  have hl1 : lamStar.1 = 0 := by
    by_contra h
    have := hmem.2 (-2 / lamStar.1)
    simp only [kurtDualIntegrand, h2, zero_mul, add_zero] at this
    rw [mul_div_assoc', mul_comm, ← mul_div_assoc'] at this
    rw [div_self h] at this
    linarith
  have hlam0 : lamStar = 0 := Prod.ext hl1 h2
  refine ⟨hlam0, ?_⟩
  set m1 := ∑ i, p i * y i with hm1
  set m2 := ∑ i, p i * kurtQuartic κ (y i) with hm2
  have key : ∀ e ζ : ℝ, |e| ≤ 1 → 0 < ζ → e * m1 + ζ * m2 ≤ 0 := by
    intro e ζ he hζ
    obtain ⟨t₀, ht₀, hseg⟩ := exists_smul_mem_kurtDualSet hκ he hζ
    have := sum_le_zero_of_isMaxOn hp hΦ hmax ht₀ (d := (e, ζ))
      fun t ht ↦ by rw [hlam0, zero_add]; exact hseg t ht
    simp only [hlam0, kurtDualIntegrand, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
      div_one] at this
    rw [show e * m1 + ζ * m2 = ∑ i, p i * (e * y i + ζ * kurtQuartic κ (y i)) by
      simp only [hm1, hm2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact this
  have hm2le : m2 ≤ 0 := by simpa using key 0 1 (by simp) one_pos
  have hbound : ∀ e : ℝ, |e| ≤ 1 → e * m1 ≤ 0 := by
    intro e he
    by_contra hcon
    push Not at hcon
    have hζ : 0 < e * m1 / (2 * (|m2| + 1)) := by positivity
    have h := key e _ he hζ
    have h' : -(e * m1 / (2 * (|m2| + 1)) * |m2|) ≤ e * m1 / (2 * (|m2| + 1)) * m2 := by
      have := neg_abs_le m2
      nlinarith
    have h'' : e * m1 / (2 * (|m2| + 1)) * |m2| < e * m1 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m2]
    linarith
  have hm1eq : m1 = 0 := by
    have h1 := hbound 1 (by simp)
    have h2 := hbound (-1) (by simp)
    linarith
  have hφc : Continuous (kurtQuartic κ) := by unfold kurtQuartic; fun_prop
  refine ⟨LMLExplore.isProbabilityMeasure_sum_smul_dirac (fun i ↦ (hp i).le) hp1 y,
    integrable_sum_dirac _ _ _, ?_, ?_⟩
  · rw [LMLExplore.integral_sum_smul_dirac (f := fun z : ℝ ↦ z) (fun i ↦ (hp i).le)
      continuous_id.stronglyMeasurable]
    simpa using hm1eq
  · rw [LMLExplore.integral_sum_smul_dirac (fun i ↦ (hp i).le) hφc.stronglyMeasurable]
    simpa using hm2le

/-- **The case `λ⋆₂ > 0`** (Steps 3–5 of the proof of `lem:finite`): with `A` the zeros of
`h_{λ⋆}` (at most two), the first-order condition gives `-g = ∑_{u ∈ A} β_u γ(u)`, `β_u ≥ 0`, for
`g = ∑ w_i γ(y_i)`, `w_i = p_i / h_{λ⋆}(y_i)`; the law `Q⋆ = ∑ w_i δ_{y_i} + ∑ β_u δ_u` is in `𝒢`,
and `R.withDensity (1/h_{λ⋆}) ≤ Q⋆` gives `KL(R, Q⋆) ≤ ∑ p_i log h_{λ⋆}(y_i)`. -/
lemma exists_optimal_of_snd_pos (hκ : 1 < κ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand κ lam (y i) then
        ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥))
    {lamStar : ℝ × ℝ} (hmem : lamStar ∈ kurtDualSet κ) (hmax : IsMaxOn Φ (kurtDualSet κ) lamStar)
    (h2 : 0 < lamStar.2) :
    ∃ Q ∈ normalisedKurtosisLaws κ,
      klDiv (∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i)) Q ≤
        ENNReal.ofReal (∑ i, p i * Real.log (kurtDualIntegrand κ lamStar (y i))) ∧
      Q (Set.range y ∪ {u | kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
  have hpos := pos_of_isMaxOn hp hΦ hmax
  set H := fun i ↦ kurtDualIntegrand κ lamStar (y i) with hH
  set w := fun i ↦ p i / H i with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hp i).le (hpos i).le
  set g : ℝ × ℝ := (∑ i, w i * y i, ∑ i, w i * kurtQuartic κ (y i)) with hg
  -- the zeros of `h_{λ⋆}`
  obtain ⟨r, hr⟩ := exists_zeros_subset (by linarith) hmem h2
  set S := ({r, -r} : Finset ℝ).filter (fun u ↦ kurtDualIntegrand κ lamStar u = 0) with hS
  have hSmem : ∀ u, u ∈ S ↔ kurtDualIntegrand κ lamStar u = 0 := by
    intro u
    simp only [hS, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr h, h⟩⟩
  have hScard : S.card ≤ 2 :=
    (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hzero : ∀ u ∈ S, lamStar.1 * (u, kurtQuartic κ u).1 + lamStar.2 * (u, kurtQuartic κ u).2
      = -1 := fun u hu ↦ by
    have := (hSmem u).1 hu
    simp only [kurtDualIntegrand] at this ⊢
    linarith
  -- the first-order condition: `g · d ≤ 0` whenever `d · γ(u) ≥ 0` on the zeros
  have hfo : ∀ d : ℝ × ℝ, (∀ u ∈ S, 0 ≤ d.1 * (u, kurtQuartic κ u).1 +
      d.2 * (u, kurtQuartic κ u).2) → g.1 * d.1 + g.2 * d.2 ≤ 0 := by
    intro d hd
    have key : ∀ ζ > 0, g.1 * d.1 + g.2 * d.2 ≤ ζ * (g.1 * lamStar.1 + g.2 * lamStar.2) := by
      intro ζ hζ
      obtain ⟨t₀, ht₀, hseg⟩ := exists_add_smul_mem_kurtDualSet hκ hmem h2 (d := d - ζ • lamStar)
        fun u hu ↦ by
          have h1 := hd u ((hSmem u).2 hu)
          have h2' := hzero u ((hSmem u).2 hu)
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h1 h2' ⊢
          nlinarith
      have h := sum_le_zero_of_isMaxOn hp hΦ hmax ht₀ hseg
      have hsum : ∑ i, p i * (((d - ζ • lamStar).1 * y i + (d - ζ • lamStar).2 *
          kurtQuartic κ (y i)) / H i) = g.1 * (d.1 - ζ * lamStar.1) +
            g.2 * (d.2 - ζ * lamStar.2) := by
        simp only [hg, Finset.sum_mul, ← Finset.sum_add_distrib, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hw]
        field_simp
      rw [hsum] at h
      linarith
    by_contra hcon
    push Not at hcon
    set A := g.1 * lamStar.1 + g.2 * lamStar.2
    have hζ : 0 < (g.1 * d.1 + g.2 * d.2) / (2 * (|A| + 1)) := by positivity
    have h := key _ hζ
    have h' : (g.1 * d.1 + g.2 * d.2) / (2 * (|A| + 1)) * A ≤
        (g.1 * d.1 + g.2 * d.2) / (2 * (|A| + 1)) * |A| :=
      mul_le_mul_of_nonneg_left (le_abs_self A) hζ.le
    have h'' : (g.1 * d.1 + g.2 * d.2) / (2 * (|A| + 1)) * |A| < g.1 * d.1 + g.2 * d.2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg A]
    linarith
  -- Farkas: `-g = ∑_{u ∈ S} β_u γ(u)`
  obtain ⟨β, hβ0, hβ⟩ := exists_nonneg_sum_eq_neg S hScard (fun u ↦ (u, kurtQuartic κ u))
    lamStar hzero (fun u _ v _ h ↦ congrArg Prod.fst h) g hfo
  have hβ1 : ∑ u ∈ S, β u * u = -g.1 := by
    have := congrArg Prod.fst hβ
    simpa [Prod.fst_sum] using this
  have hβ2 : ∑ u ∈ S, β u * kurtQuartic κ u = -g.2 := by
    have := congrArg Prod.snd hβ
    simpa [Prod.snd_sum] using this
  -- the total mass
  have hmass : ∑ i, w i + ∑ u ∈ S, β u = 1 := by
    have e1 : ∑ i, w i * H i = 1 := by
      rw [← hp1]
      exact Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hpos i).ne'
    have e2 : ∑ i, w i * H i = ∑ i, w i + lamStar.1 * g.1 + lamStar.2 * g.2 := by
      simp only [hH, kurtDualIntegrand, hg, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e3 : ∑ u ∈ S, β u * (lamStar.1 * u + lamStar.2 * kurtQuartic κ u) =
        -∑ u ∈ S, β u := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have := hzero u hu
        simp only at this
        rw [this]
        ring
    have e4 : ∑ u ∈ S, β u * (lamStar.1 * u + lamStar.2 * kurtQuartic κ u) =
        lamStar.1 * (-g.1) + lamStar.2 * (-g.2) := by
      rw [← hβ1, ← hβ2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    linarith
  -- the optimal law
  set Q := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (y i) +
    ∑ u : S, ENNReal.ofReal (β u) • Measure.dirac (u : ℝ) with hQ
  have hintegral : ∀ f : ℝ → ℝ, Continuous f →
      ∫ z, f z ∂Q = ∑ i, w i * f (y i) + ∑ u ∈ S, β u * f u := by
    intro f hf
    rw [hQ, integral_add_measure (integrable_sum_dirac _ _ f) (integrable_sum_dirac _ _ f),
      LMLExplore.integral_sum_smul_dirac (fun i ↦ hw0 i) hf.stronglyMeasurable,
      LMLExplore.integral_sum_smul_dirac (x := fun u : S ↦ (u : ℝ)) (fun u : S ↦ hβ0 u)
        hf.stronglyMeasurable,
      Finset.sum_coe_sort S (fun u ↦ β u • f u)]
    simp only [smul_eq_mul]
  have hprob : IsProbabilityMeasure Q := by
    constructor
    simp only [hQ, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort S (fun u ↦ ENNReal.ofReal (β u)),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i),
      ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hβ0 u),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hw0 i)
        (Finset.sum_nonneg fun u _ ↦ hβ0 u), hmass, ENNReal.ofReal_one]
  have hφc : Continuous (kurtQuartic κ) := by unfold kurtQuartic; fun_prop
  have hy : ∀ i, y i ∈ Finset.univ.image y := fun i ↦ Finset.mem_image_of_mem y (Finset.mem_univ i)
  refine ⟨Q, ⟨hprob, (integrable_sum_dirac _ _ _).add_measure (integrable_sum_dirac _ _ _),
    ?_, ?_⟩, ?_, ?_⟩
  · rw [hintegral (fun z ↦ z) continuous_id, hβ1]
    simp [hg]
  · rw [hintegral _ hφc, hβ2]
    simp [hg]
  · -- `R.withDensity (1/h_{λ⋆}) ≤ Q⋆`
    set R := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i) with hR
    have : IsProbabilityMeasure R :=
      LMLExplore.isProbabilityMeasure_sum_smul_dirac (fun i ↦ (hp i).le) hp1 y
    set f := fun x ↦ Real.toNNReal (1 / kurtDualIntegrand κ lamStar x) with hf
    have hfm : Measurable f :=
      (measurable_const.div (continuous_kurtDualIntegrand κ lamStar).measurable).real_toNNReal
    have hfy : ∀ i, (f (y i) : ℝ) = 1 / H i := fun i ↦
      Real.coe_toNNReal _ (div_nonneg zero_le_one (hpos i).le)
    have hf0 : ∀ᵐ x ∂R, f x ≠ 0 := by
      rw [ae_iff]
      refine measure_mono_null ?_ (LMLExplore.sum_smul_dirac_compl_eq_zero hy)
      intro x hx hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxy
      simp only [Set.mem_ofPred_eq, not_not] at hx
      have := hfy i
      rw [hx, NNReal.coe_zero] at this
      exact (one_div_pos.2 (hpos i)).ne' this.symm
    have hle : R.withDensity (fun x ↦ (f x : ℝ≥0∞)) ≤ Q := by
      refine Measure.le_iff.2 fun t ht ↦ ?_
      rw [withDensity_apply _ ht, ← lintegral_indicator ht, LMLExplore.lintegral_sum_smul_dirac,
        hQ, add_apply]
      refine le_add_right ?_
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases hi : y i ∈ t
      · simp only [indicator_of_mem hi, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_coe_nnreal, hfy, ← ENNReal.ofReal_mul (hp i).le]
        exact (congrArg ENNReal.ofReal (mul_one_div (p i) (H i))).le
      · simp [indicator_of_notMem hi]
    have hint : Integrable (fun x ↦ -Real.log (f x)) R := integrable_sum_dirac _ _ _
    refine (klDiv_le_ofReal_integral_neg_log_of_withDensity_le hfm hf0 hle hint).trans_eq ?_
    rw [LMLExplore.integral_sum_smul_dirac (f := fun x ↦ -Real.log ((f x : ℝ≥0) : ℝ))
      (fun i ↦ (hp i).le) hfm.coe_nnreal_real.log.neg.stronglyMeasurable]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfy, one_div, Real.log_inv, neg_neg, smul_eq_mul]
  · have h1 : (∑ i, ENNReal.ofReal (w i) • Measure.dirac (y i))
        (Set.range y ∪ {u | kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
      refine measure_mono_null ?_ (LMLExplore.sum_smul_dirac_compl_eq_zero hy)
      intro x hx hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxy
      exact hx (Or.inl ⟨i, rfl⟩)
    have h2 : (∑ u : S, ENNReal.ofReal (β u) • Measure.dirac (u : ℝ))
        (Set.range y ∪ {u | kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
      refine measure_mono_null ?_ (LMLExplore.sum_smul_dirac_compl_eq_zero (s := S)
        (x := fun u : S ↦ (u : ℝ)) fun u ↦ u.property)
      intro x hx hxS
      exact hx (Or.inr ((hSmem x).1 hxS))
    rw [hQ, add_apply, h1, h2, add_zero]

/-- [INC-P005, Lemma `lem:finite`] Let `κ > 1`, `R = ∑_{i=1}^k p_i δ_{y_i}` with distinct `y_i` and
`p_i > 0`, and `Φ(λ) := ∑_i p_i log h_λ(y_i)`. Then `Φ` attains its maximum on `Λ`, and
`𝒦_𝒢(R) = max_{λ ∈ Λ} Φ(λ)`. Moreover the infimum defining `𝒦_𝒢(R)` is attained by a law of the
form `∑_i w_i δ_{y_i} + ∑_{u ∈ A} β_u δ_u`, where `A` is the set of zeros of `h_{λ⋆}` for any
maximiser `λ⋆` of `Φ`, and has at most two points.

A maximiser exists (`exists_isMaxOn_phi`); at every maximiser `λ⋆`, the law of
`mem_normalisedKurtosisLaws_of_snd_eq_zero` (`λ⋆ = 0`, `Q⋆ = R`) or of
`exists_optimal_of_snd_pos` (`λ⋆₂ > 0`) has `KL(R, Q⋆) ≤ Φ(λ⋆)`, and weak duality
(`weak_duality`, through `kurtDualObjective_sum_dirac`) gives `Φ(λ⋆) ≤ 𝒦_𝒢(R)`. The zeros of
`h_{λ⋆}` are at most two because they all have the same square (`exists_zeros_subset`), instead of
the paper's even multiplicities. The injectivity of `y` is not used. -/
@[nolint unusedArguments]
theorem finite_duality {κ : ℝ} (hκ : 1 < κ) {k : ℕ} (y : Fin k → ℝ)
    (_hy : Function.Injective y) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (R : MeasureTheory.Measure ℝ)
    (hR : R = ∑ i, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac (y i))
    (Φ : ℝ × ℝ → EReal)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i) then
        ((Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i)) : ℝ) : EReal)
      else ⊥)) :
    IsGreatest (Φ '' Incognita.StochasticBandits.kurtDualSet κ)
        ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
      ∀ lamStar ∈ Incognita.StochasticBandits.kurtDualSet κ,
        IsMaxOn Φ (Incognita.StochasticBandits.kurtDualSet κ) lamStar →
          {u : ℝ | Incognita.StochasticBandits.kurtDualIntegrand κ lamStar u = 0}.encard ≤ 2 ∧
          ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
            InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R ∧
            Q (Set.range y ∪
              {u : ℝ | Incognita.StochasticBandits.kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
  subst hR
  set R := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i) with hR
  have : IsProbabilityMeasure R :=
    LMLExplore.isProbabilityMeasure_sum_smul_dirac (fun i ↦ (hp i).le) hp1 y
  -- weak duality, where every `h_λ(y_i)` is positive
  have hweak : ∀ lam ∈ kurtDualSet κ, (∀ i, 0 < kurtDualIntegrand κ lam (y i)) →
      ∀ Q ∈ normalisedKurtosisLaws κ,
        ENNReal.ofReal (∑ i, p i * Real.log (kurtDualIntegrand κ lam (y i))) ≤ klDiv R Q := by
    intro lam hlam hpos Q hQ
    by_cases htop : klDiv R Q = ⊤
    · rw [htop]
      exact le_top
    have h := (weak_duality hκ R hQ (lt_top_iff_ne_top.2 htop) hlam).2
    rw [kurtDualObjective_sum_dirac hp hpos] at h
    exact ofReal_le_of_coe_le h
  -- at every maximiser: the value and an optimal law
  have hopt : ∀ lamStar ∈ kurtDualSet κ, IsMaxOn Φ (kurtDualSet κ) lamStar →
      ((normalisedKinf κ R : ℝ≥0∞) : EReal) = Φ lamStar ∧
      {u : ℝ | kurtDualIntegrand κ lamStar u = 0}.encard ≤ 2 ∧
      ∃ Q ∈ normalisedKurtosisLaws κ, klDiv R Q = normalisedKinf κ R ∧
        Q (Set.range y ∪ {u : ℝ | kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
    intro lamStar hmem hmax
    have hpos := pos_of_isMaxOn hp hΦ hmax
    obtain ⟨henc, Q, hQ, hKL, hsupp⟩ : {u : ℝ | kurtDualIntegrand κ lamStar u = 0}.encard ≤ 2 ∧
        ∃ Q ∈ normalisedKurtosisLaws κ,
          klDiv R Q ≤ ENNReal.ofReal (∑ i, p i * Real.log (kurtDualIntegrand κ lamStar (y i))) ∧
          Q (Set.range y ∪ {u : ℝ | kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
      rcases hmem.1.lt_or_eq with h2 | h2
      · obtain ⟨r, hr⟩ := exists_zeros_subset (by linarith) hmem h2
        refine ⟨(encard_le_encard hr).trans ((encard_insert_le _ _).trans ?_),
          exists_optimal_of_snd_pos hκ hp hp1 hΦ hmem hmax h2⟩
        rw [encard_singleton]
        rfl
      · obtain ⟨h0, hRmem⟩ :=
          mem_normalisedKurtosisLaws_of_snd_eq_zero hκ hp hp1 hΦ hmem hmax h2.symm
        have hA : {u : ℝ | kurtDualIntegrand κ lamStar u = 0} = ∅ := by
          ext u
          simp [h0, kurtDualIntegrand]
        refine ⟨by rw [hA, encard_empty]; exact zero_le, R, hRmem, ?_, ?_⟩
        · rw [klDiv_self]
          exact zero_le
        · refine measure_mono_null ?_ (LMLExplore.sum_smul_dirac_compl_eq_zero
            fun i ↦ Finset.mem_image_of_mem y (Finset.mem_univ i))
          intro x hx hxy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxy
          exact hx (Or.inl ⟨i, rfl⟩)
    have hle1 : normalisedKinf κ R ≤ klDiv R Q := biInf_le _ hQ
    have hle2 : ENNReal.ofReal (∑ i, p i * Real.log (kurtDualIntegrand κ lamStar (y i))) ≤
        normalisedKinf κ R := le_iInf₂ fun Q' hQ' ↦ hweak lamStar hmem hpos Q' hQ'
    have hKG := le_antisymm (hle1.trans hKL) hle2
    refine ⟨?_, henc, Q, hQ, le_antisymm (hKL.trans hle2) hle1, hsupp⟩
    have hS0 : 0 ≤ ∑ i, p i * Real.log (kurtDualIntegrand κ lamStar (y i)) := by
      have h0 : Φ 0 ≤ Φ lamStar := hmax (zero_mem_kurtDualSet κ)
      rw [phi_eq_coe hΦ hpos, phi_eq_coe hΦ (fun i ↦ by simp [kurtDualIntegrand]),
        EReal.coe_le_coe_iff] at h0
      simpa [kurtDualIntegrand] using h0
    rw [hKG, EReal.coe_ennreal_ofReal, max_eq_left hS0, phi_eq_coe hΦ hpos]
  obtain ⟨lam₀, hmem₀, hmax₀⟩ := exists_isMaxOn_phi hκ hp hΦ
  have hval := (hopt lam₀ hmem₀ hmax₀).1
  refine ⟨⟨⟨lam₀, hmem₀, hval.symm⟩, ?_⟩, fun lamStar hmem hmax ↦ (hopt lamStar hmem hmax).2⟩
  rintro _ ⟨lam, hlam, rfl⟩
  rw [hval]
  exact hmax₀ hlam

end Incognita.P005
