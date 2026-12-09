/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Measure.WithDensity
public import Incognita.P001.LimitPoliciesClosed
public import LMLExplore.Probability.Martingale.Ville.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # P001, `lem:g-compact`(iii): the limit policies form a convex compact set

The proof of the frozen statement `Incognita.Statements.P001.limitPolicies_convex_compact`
[INC-P001, Lemma `lem:g-compact`(iii)]. Convexity and closedness are in
`Incognita.P001.LimitPoliciesClosed`; this file proves tightness (Step 4 of the paper's proof) and
concludes with Prokhorov's theorem (Mathlib's `isCompact_closure_of_isTightMeasureSet`).

Tightness is not proved by the Kolmogorov–Chentsov criterion from the fourth moments, as in the
paper, but from an exponential maximal inequality: for a limit policy `Q`, an arm `k`, `θ ∈ ℝ`
and times `a = s_0 ≤ s_1 ≤ ⋯ ≤ b`, the process
`Z_i = exp(θ (X_k(s_i) - X_k(a)) - θ² (τ_k(s_i) - τ_k(a)) / 2)` is a nonnegative martingale with
`Z_0 = 1` (from `lintegral_exp_increment_eq_measure`), so Ville's inequality (LMLExplore's
`MeasureTheory.Supermartingale.measure_exists_le_le`) and `τ_k(s_i) - τ_k(a) ≤ b - a` give
`Q(∃ i, c ≤ θ (X_k(s_i) - X_k(a))) ≤ exp(-c + θ² (b - a) / 2)`.

## Main statements

* `Incognita.P001.measure_exists_le_mul_coord_sub_le`: the exponential maximal inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-! ### An exponential maximal inequality -/

section Maximal

/-- On an allocation, `τ_k(t) - τ_k(r) ∈ [0, t - r]` for `r ≤ t`. -/
lemma sub_mem_Icc_of_mem_allocations {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α) {r t : I}
    (hrt : r ≤ t) (k : α) :
    τ t k - τ r k ∈ Set.Icc (0 : ℝ) ((t : ℝ) - r) := by
  obtain ⟨hmono, -, hsum⟩ := hτ
  have hnn : ∀ j, 0 ≤ τ t j - τ r j := fun j ↦ sub_nonneg.2 (hmono j hrt)
  refine ⟨hnn k, ?_⟩
  calc τ t k - τ r k ≤ ∑ j, (τ t j - τ r j) :=
        Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)
    _ = t - r := by rw [Finset.sum_sub_distrib, hsum, hsum]

/-- A coordinate `X_k(r)` or `τ_k(r)` is `𝓕_t`-measurable for `r ≤ t`. -/
lemma measurable_coord_apply_le {r t : I} (hrt : r ≤ t) (k : α) :
    Measurable[filtration α t] (fun ω : Omega α ↦ ω.1 r k) ∧
      Measurable[filtration α t] (fun ω : Omega α ↦ ω.2 r k) :=
  ⟨((stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop) r).measurable).mono
      ((filtration α).mono hrt) le_rfl,
    ((stronglyMeasurable_comp_coord (g := fun p ↦ p.2 k) (by fun_prop) r).measurable).mono
      ((filtration α).mono hrt) le_rfl⟩

variable [DecidableEq α]

/-- The exponential martingale identity of [INC-P001, Lemma `lem:g-like`] for one arm:
`∫⁻_E exp(θ (X_k(t) - X_k(u)) - θ² (τ_k(t) - τ_k(u)) / 2) dQ = Q(E)` for `E ∈ 𝓕_u`. -/
lemma lintegral_exp_coord_increment {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (k : α)
    (θ : ℝ) {u t : I} (hut : u ≤ t) {E : Set (Omega α)} (hE : MeasurableSet[filtration α u] E) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (θ * (ω.1 t k - ω.1 u k) -
      θ ^ 2 * (ω.2 t k - ω.2 u k) / 2)) ∂Q = Q E := by
  have := lintegral_exp_increment_eq_measure hQ (Pi.single k θ) hut hE
  convert this using 5 with ω
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- **Exponential maximal inequality.** For a limit policy `Q`, an arm `k`, `θ, c ∈ ℝ` and
nondecreasing times `s_0 ≤ s_1 ≤ ⋯ ≤ b`,
`Q(∃ i, c ≤ θ (X_k(s_i) - X_k(s_0))) ≤ exp(-c + θ² (b - s_0) / 2)`: Ville's inequality for the
nonnegative martingale `exp(θ (X_k(s_i) - X_k(s_0)) - θ² (τ_k(s_i) - τ_k(s_0)) / 2)`. -/
lemma measure_exists_le_mul_coord_sub_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (k : α) (θ : ℝ) {s : ℕ → I} (hs : Monotone s) {b : I} (hsb : ∀ i, s i ≤ b) (c : ℝ) :
    Q {ω | ∃ i, c ≤ θ * (ω.1 (s i) k - ω.1 (s 0) k)} ≤
      ENNReal.ofReal (Real.exp (-c + θ ^ 2 * ((b : ℝ) - s 0) / 2)) := by
  have := hQ.isProbabilityMeasure
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Omega α)) :=
    ⟨fun i ↦ filtration α (s i), fun i j hij ↦ (filtration α).mono (hs hij),
      fun i ↦ (filtration α).le (s i)⟩
  set Z : ℕ → Omega α → ℝ := fun i ω ↦ Real.exp (θ * (ω.1 (s i) k - ω.1 (s 0) k) -
    θ ^ 2 * (ω.2 (s i) k - ω.2 (s 0) k) / 2) with hZ
  have hZm : ∀ i, Measurable[filtration α (s i)] (Z i) := fun i ↦ by
    have h0 := measurable_coord_apply_le (hs (Nat.zero_le i)) k
    have hi := measurable_coord_apply_le (le_refl (s i)) k
    exact Real.measurable_exp.comp (((hi.1.sub h0.1).const_mul θ).sub
      (((hi.2.sub h0.2).const_mul _).div_const 2))
  have hlint : ∀ i, ∫⁻ ω, ENNReal.ofReal (Z i ω) ∂Q = 1 := fun i ↦ by
    simpa using lintegral_exp_coord_increment hQ k θ (hs (Nat.zero_le i)) MeasurableSet.univ
  have hint : ∀ i, Integrable (Z i) Q := fun i ↦ by
    refine ⟨((hZm i).mono ((filtration α).le _) le_rfl).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.enorm_eq_ofReal (Real.exp_pos _).le, Z]
    simp only [Z] at hlint
    rw [hlint i]
    exact ENNReal.one_lt_top
  have hmart : Martingale Z 𝒢 Q := by
    refine martingale_of_setIntegral_eq_succ (fun i ↦ (hZm i).stronglyMeasurable) hint
      fun i E hE ↦ ?_
    have hE' : MeasurableSet[filtration α (s i)] E := hE
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (hint i).1.restrict,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (hint (i + 1)).1.restrict]
    congr 1
    have hsplit : ∀ ω, Z (i + 1) ω = Z i ω * Real.exp (θ * (ω.1 (s (i + 1)) k - ω.1 (s i) k) -
        θ ^ 2 * (ω.2 (s (i + 1)) k - ω.2 (s i) k) / 2) := fun ω ↦ by
      simp only [Z, ← Real.exp_add]
      ring_nf
    change ∫⁻ ω in E, ENNReal.ofReal (Z i ω) ∂Q = ∫⁻ ω in E, ENNReal.ofReal (Z (i + 1) ω) ∂Q
    have hsplit' : ∀ ω, ENNReal.ofReal (Z (i + 1) ω) = ENNReal.ofReal (Z i ω) *
        ENNReal.ofReal (Real.exp (θ * (ω.1 (s (i + 1)) k - ω.1 (s i) k) -
          θ ^ 2 * (ω.2 (s (i + 1)) k - ω.2 (s i) k) / 2)) := fun ω ↦ by
      rw [hsplit ω, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr hsplit']
    have hc1 := measurable_coord_apply_le (le_refl (s (i + 1))) k
    have hc0 := measurable_coord_apply_le (hs i.le_succ) k
    refine (Incognita.setLIntegral_mul_eq_of_setLIntegral_eq ((filtration α).le (s i)) ?_
      (hZm i).ennreal_ofReal (fun F hF ↦ lintegral_exp_coord_increment hQ k θ (hs i.le_succ) hF)
      hE').symm
    exact (Real.measurable_exp.comp ((((hc1.1.sub hc0.1).const_mul θ).sub
      (((hc1.2.sub hc0.2).const_mul _).div_const 2)).mono ((filtration α).le _)
        le_rfl)).ennreal_ofReal
  have hV := hmart.supermartingale.measure_exists_le_le
    (fun n ↦ ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    (Real.exp_pos (c - θ ^ 2 * ((b : ℝ) - s 0) / 2))
  have hZ0 : ∫ ω, Z 0 ω ∂Q = 1 := by simp [Z]
  rw [hZ0, one_div, ← Real.exp_neg, neg_sub,
    show θ ^ 2 * ((b : ℝ) - s 0) / 2 - c = -c + θ ^ 2 * ((b : ℝ) - s 0) / 2 by ring] at hV
  refine (measure_mono_ae ?_).trans hV
  filter_upwards [hQ.ae_mem] with ω hω
  rintro ⟨i, hi⟩
  refine ⟨i, Real.exp_le_exp.2 ?_⟩
  have hτ := sub_mem_Icc_of_mem_allocations hω.2 (hs (Nat.zero_le i)) k
  have hsb' : ((s i : ℝ) - s 0) ≤ (b : ℝ) - s 0 := by
    have := hsb i
    exact sub_le_sub_right (by exact_mod_cast this) _
  nlinarith [sq_nonneg θ, mul_le_mul_of_nonneg_left (hτ.2.trans hsb') (sq_nonneg θ)]

/-- **Maximal inequality on an interval**, one-sided: for a limit policy `Q`, an arm `k`,
`a < b`, `η > 0` and a sign `e` (`e² = 1`),
`Q(∃ t ∈ [a, b], η < e (X_k(t) - X_k(a))) ≤ exp(-η² / (2 (b - a)))`. The paths are continuous,
so the event is contained in the union over `N` of the events that it happens at a point of
every dyadic grid of `[a, b]` of mesh `(b - a) / 2ⁿ`, `n ≥ N`, each bounded by
`measure_exists_le_mul_coord_sub_le` with `θ = e η / (b - a)`. -/
lemma measure_exists_lt_sign_mul_coord_sub_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (k : α) {a b : I} (hab : a < b) {η : ℝ} (hη : 0 < η) {e : ℝ} (he : e ^ 2 = 1) :
    Q {ω | ∃ t : I, a ≤ t ∧ t ≤ b ∧ η < e * (ω.1 t k - ω.1 a k)} ≤
      ENNReal.ofReal (Real.exp (-(η ^ 2 / (2 * ((b : ℝ) - a))))) := by
  set L : ℝ := (b : ℝ) - a with hL
  have hL0 : 0 < L := sub_pos.2 hab
  have ha0 : (0 : ℝ) ≤ a := a.property.1
  have hb1 : (b : ℝ) ≤ 1 := b.property.2
  -- the dyadic grids `g n i = a + L min(i, 2ⁿ) / 2ⁿ`
  set g : ℕ → ℕ → I := fun n i ↦
    Set.projIcc 0 1 zero_le_one (a + L * (min i (2 ^ n) : ℕ) / 2 ^ n) with hg
  have hgv : ∀ n i, i ≤ 2 ^ n → ((g n i : I) : ℝ) = a + L * i / 2 ^ n := fun n i hi ↦ by
    have h1 : (i : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hi
    have hmem : (a : ℝ) + L * i / 2 ^ n ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · have : L * i / 2 ^ n ≤ L := by
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right hL0.le h1
        linarith
    simp only [g, min_eq_left hi, Set.projIcc_of_mem _ hmem]
  have hg0 : ∀ n, g n 0 = a := fun n ↦ Subtype.ext (by simpa using hgv n 0 (Nat.zero_le _))
  have hgmono : ∀ n, Monotone (g n) := fun n i j hij ↦ Set.monotone_projIcc _ (by
    gcongr)
  have hgb : ∀ n i, g n i ≤ b := fun n i ↦ by
    have := hgv n (min i (2 ^ n)) (min_le_right _ _)
    have hgi : g n i = g n (min i (2 ^ n)) := by simp [g]
    rw [hgi]
    change ((g n (min i (2 ^ n)) : I) : ℝ) ≤ b
    rw [this]
    have : (min i (2 ^ n) : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast min_le_right _ _
    have : L * (min i (2 ^ n) : ℕ) / 2 ^ n ≤ L := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right hL0.le (by exact_mod_cast this)
    linarith
  set θ : ℝ := e * η / L
  set E : ℕ → Set (Omega α) := fun n ↦
    {ω | ∃ i, η ^ 2 / L ≤ θ * (ω.1 (g n i) k - ω.1 (g n 0) k)}
  have hE : ∀ n, Q (E n) ≤ ENNReal.ofReal (Real.exp (-(η ^ 2 / (2 * L)))) := fun n ↦ by
    refine (measure_exists_le_mul_coord_sub_le hQ k θ (hgmono n) (hgb n) _).trans_eq ?_
    rw [hg0]
    congr 2
    simp only [θ, div_pow, mul_pow, he, one_mul]
    field_simp
    ring
  -- every point of the event is eventually in `E n`
  have hsub : {ω : Omega α | ∃ t : I, a ≤ t ∧ t ≤ b ∧ η < e * (ω.1 t k - ω.1 a k)} ⊆
      ⋃ N, ⋂ n ≥ N, E n := by
    rintro ω ⟨t, hat, htb, ht⟩
    have hopen : IsOpen {t' : I | η < e * (ω.1 t' k - ω.1 a k)} :=
      isOpen_lt continuous_const (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t ht
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hL0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ ⟨⌊((t : ℝ) - a) * 2 ^ n / L⌋₊, ?_⟩⟩
    set i := ⌊((t : ℝ) - a) * 2 ^ n / L⌋₊
    have hta : (0 : ℝ) ≤ (t : ℝ) - a := sub_nonneg.2 hat
    have htb' : (t : ℝ) - a ≤ L := sub_le_sub_right (by exact_mod_cast htb) _
    have hx0 : 0 ≤ ((t : ℝ) - a) * 2 ^ n / L := by positivity
    have hi : i ≤ 2 ^ n := Nat.floor_le_of_le (by
      rw [div_le_iff₀ hL0]
      push_cast
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n])
    have hfl := Nat.floor_le hx0
    have hlt := Nat.lt_floor_add_one (((t : ℝ) - a) * 2 ^ n / L)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hpow : L / 2 ^ n < ε := by
      have h2N : (0 : ℝ) < 2 ^ N := by positivity
      have hLN : L < ε * 2 ^ N := by
        rw [one_div_pow, lt_div_iff₀ hL0, div_mul_eq_mul_div, one_mul, div_lt_iff₀ h2N] at hN
        exact hN
      have hNn : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      rw [div_lt_iff₀ h2n]
      nlinarith
    have hdist : dist (g n i) t < ε := by
      rw [Subtype.dist_eq, hgv n i hi, Real.dist_eq, abs_lt]
      constructor
      · have : ((t : ℝ) - a) * 2 ^ n / L < i + 1 := hlt
        rw [div_lt_iff₀ hL0] at this
        have : (t : ℝ) - a < L * i / 2 ^ n + L / 2 ^ n := by
          rw [← add_div, lt_div_iff₀ h2n]
          linarith
        linarith
      · have : (i : ℝ) ≤ ((t : ℝ) - a) * 2 ^ n / L := hfl
        rw [le_div_iff₀ hL0] at this
        have : L * i / 2 ^ n ≤ (t : ℝ) - a := by
          rw [div_le_iff₀ h2n]
          linarith
        linarith
    have hη' := hball hdist
    simp only [Set.mem_ofPred_eq] at hη'
    change η ^ 2 / L ≤ θ * (ω.1 (g n i) k - ω.1 (g n 0) k)
    rw [hg0, show θ * (ω.1 (g n i) k - ω.1 a k) = η * (e * (ω.1 (g n i) k - ω.1 a k)) / L by
      simp only [θ]; ring, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη'.le hη.le) hL0.le
  have hmono : Monotone fun N ↦ ⋂ n ≥ N, E n := fun N M h ω hω ↦
    Set.mem_iInter₂.2 fun n hn ↦ Set.mem_iInter₂.1 hω n (h.trans hn)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset N (le_refl N))).trans (hE N)

/-- **Maximal inequality on an interval**, two-sided:
`Q(∃ t ∈ [a, b], η < |X_k(t) - X_k(a)|) ≤ 2 exp(-η² / (2 (b - a)))`. -/
lemma measure_exists_lt_abs_coord_sub_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (k : α) {a b : I} (hab : a < b) {η : ℝ} (hη : 0 < η) :
    Q {ω | ∃ t : I, a ≤ t ∧ t ≤ b ∧ η < |ω.1 t k - ω.1 a k|} ≤
      2 * ENNReal.ofReal (Real.exp (-(η ^ 2 / (2 * ((b : ℝ) - a))))) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (measure_exists_lt_sign_mul_coord_sub_le hQ k hab hη (e := 1) (by norm_num))
      (measure_exists_lt_sign_mul_coord_sub_le hQ k hab hη (e := -1) (by norm_num))))
  rintro ω ⟨t, h1, h2, h3⟩
  rcases lt_abs.1 h3 with h | h
  · exact Or.inl ⟨t, h1, h2, by simpa using h⟩
  · exact Or.inr ⟨t, h1, h2, by simpa using h⟩

/-- The probability that some coordinate `X_k` moves by more than `R` on `[0, 1]` is at most
`2K exp(-R² / 2)`. -/
lemma measure_exists_lt_norm_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {R : ℝ}
    (hR : 0 < R) :
    Q {ω | ∃ t, R < ‖ω.1 t‖} ≤
      Fintype.card α * (2 * ENNReal.ofReal (Real.exp (-(R ^ 2 / 2)))) := by
  have h01 : (0 : I) < 1 := by
    rw [← Subtype.coe_lt_coe]
    norm_num
  calc Q {ω | ∃ t, R < ‖ω.1 t‖}
      ≤ Q (⋃ k, {ω | ∃ t : I, 0 ≤ t ∧ t ≤ 1 ∧ R < |ω.1 t k - ω.1 0 k|}) := by
        refine measure_mono_ae (hQ.ae_mem.mono fun ω hω ⟨t, ht⟩ ↦ ?_)
        obtain ⟨k, hk⟩ : ∃ k, R < |ω.1 t k| := by
          by_contra! hle
          exact (pi_norm_le_iff_of_nonneg hR.le).2 (fun k ↦ by
            simpa [Real.norm_eq_abs] using hle k) |>.not_gt ht
        exact Set.mem_iUnion.2 ⟨k, t, t.property.1, t.property.2, by simpa [hω.1] using hk⟩
    _ ≤ ∑ k : α, Q {ω | ∃ t : I, 0 ≤ t ∧ t ≤ 1 ∧ R < |ω.1 t k - ω.1 0 k|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : α, 2 * ENNReal.ofReal (Real.exp (-(R ^ 2 / 2))) := by
        gcongr with k
        simpa using measure_exists_lt_abs_coord_sub_le hQ k h01 hR
    _ = _ := by simp

/-- The probability that some coordinate moves by more than `η` from the left end `j / N` of
some window `[j / N, (j + 2) / N]`, `j < N`, is at most `2KN exp(-η² N / 4)`. -/
lemma measure_exists_window_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {N : ℕ}
    (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    Q {ω | ∃ k, ∃ j < N, ∃ t : I, (j : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (j + 2) / N ∧
        η < |ω.1 t k - ω.1 (Set.projIcc 0 1 zero_le_one ((j : ℝ) / N)) k|} ≤
      Fintype.card α * N * (2 * ENNReal.ofReal (Real.exp (-(η ^ 2 * N / 4)))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set p : ℕ → I := fun j ↦ Set.projIcc 0 1 zero_le_one ((j : ℝ) / N)
  have hp : ∀ j < N, ((p j : I) : ℝ) = j / N := fun j hj ↦ by
    have : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hNr]
      exact_mod_cast hj.le
    simp [p, Set.coe_projIcc, this, div_nonneg (Nat.cast_nonneg j) hNr.le]
  have hW : ∀ k, ∀ j < N, Q {ω | ∃ t : I, (j : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (j + 2) / N ∧
      η < |ω.1 t k - ω.1 (p j) k|} ≤ 2 * ENNReal.ofReal (Real.exp (-(η ^ 2 * N / 4))) := by
    intro k j hj
    set b : I := Set.projIcc 0 1 zero_le_one (((j : ℝ) + 2) / N)
    have hb : (b : ℝ) = min (((j : ℝ) + 2) / N) 1 := by
      simp only [b, Set.coe_projIcc]
      rw [max_eq_right (le_min zero_le_one (by positivity)), min_comm]
    have hj1 : (j : ℝ) / N < 1 := by
      rw [div_lt_one hNr]
      exact_mod_cast hj
    have hab : p j < b := by
      rw [← Subtype.coe_lt_coe, hp j hj, hb, lt_min_iff]
      exact ⟨div_lt_div_of_pos_right (by linarith) hNr, hj1⟩
    have hsub : {ω : Omega α | ∃ t : I, (j : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (j + 2) / N ∧
        η < |ω.1 t k - ω.1 (p j) k|} ⊆
        {ω | ∃ t : I, p j ≤ t ∧ t ≤ b ∧ η < |ω.1 t k - ω.1 (p j) k|} := by
      rintro ω ⟨t, h1, h2, h3⟩
      refine ⟨t, ?_, ?_, h3⟩
      · rw [← Subtype.coe_le_coe, hp j hj]
        exact h1
      · rw [← Subtype.coe_le_coe, hb]
        exact le_min h2 t.property.2
    refine (measure_mono hsub).trans ((measure_exists_lt_abs_coord_sub_le hQ k hab hη).trans ?_)
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hL : (b : ℝ) - p j ≤ 2 / N := by
      rw [hp j hj, hb]
      have := min_le_left (((j : ℝ) + 2) / N) 1
      linarith [show ((j : ℝ) + 2) / N - j / N = 2 / N by ring]
    have hL0 : 0 < (b : ℝ) - p j := sub_pos.2 hab
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ η ^ 2 * N)
    rw [show η ^ 2 * N * (2 / N) = 2 * η ^ 2 by field_simp] at this
    nlinarith
  calc _ ≤ Q (⋃ k, ⋃ j ∈ Finset.range N, {ω | ∃ t : I, (j : ℝ) / N ≤ t ∧
        (t : ℝ) ≤ (j + 2) / N ∧ η < |ω.1 t k - ω.1 (p j) k|}) := by
        refine measure_mono fun ω ⟨k, j, hj, t, ht⟩ ↦ ?_
        simp only [Set.mem_iUnion, Finset.mem_range]
        exact ⟨k, j, hj, t, ht⟩
    _ ≤ ∑ k : α, ∑ j ∈ Finset.range N, Q {ω | ∃ t : I, (j : ℝ) / N ≤ t ∧
        (t : ℝ) ≤ (j + 2) / N ∧ η < |ω.1 t k - ω.1 (p j) k|} :=
        (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ ↦
          measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k : α, ∑ _j ∈ Finset.range N, 2 * ENNReal.ofReal (Real.exp (-(η ^ 2 * N / 4))) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦
          hW k j (Finset.mem_range.1 hj)
    _ = _ := by simp [mul_assoc]

end Maximal

/-! ### Compact sets of paths -/

section Compact

omit [Fintype α] in
/-- If `x` moves by at most `η` from the left end of each window `[j/N, (j+2)/N]`, `j < N`, then
`|x(s) - x(t)| ≤ 2η` whenever `|s - t| ≤ 1/N`: both lie in the window of the smaller one. -/
lemma abs_sub_le_of_windows {x : I → ℝ} {N : ℕ} (hN : 0 < N) {η : ℝ}
    (h : ∀ j < N, ∀ t : I, (j : ℝ) / N ≤ t → (t : ℝ) ≤ (j + 2) / N →
      |x t - x (Set.projIcc 0 1 zero_le_one ((j : ℝ) / N))| ≤ η)
    {s t : I} (hst : |(s : ℝ) - t| ≤ 1 / N) : |x s - x t| ≤ 2 * η := by
  wlog hle : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set j := min ⌊(s : ℝ) * N⌋₊ (N - 1) with hj
  have hjN : j < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)
  have hjs : (j : ℝ) / N ≤ s := by
    rw [div_le_iff₀ hNr]
    calc (j : ℝ) ≤ ⌊(s : ℝ) * N⌋₊ := by exact_mod_cast min_le_left _ _
      _ ≤ s * N := Nat.floor_le (by have := s.property.1; positivity)
  have hsj : (s : ℝ) ≤ (j + 1) / N := by
    rw [le_div_iff₀ hNr]
    rcases le_total ⌊(s : ℝ) * N⌋₊ (N - 1) with h' | h'
    · rw [hj, min_eq_left h']
      exact (Nat.lt_floor_add_one _).le
    · rw [hj, min_eq_right h', Nat.cast_sub (by omega : 1 ≤ N)]
      have := s.property.2
      push_cast
      nlinarith
  have hst' : (t : ℝ) ≤ s + 1 / N := by
    have := (abs_le.1 hst).1
    linarith
  have h1 := h j hjN s hjs (by linarith [show (1 : ℝ) / N > 0 by positivity, hsj,
    show ((j : ℝ) + 2) / N = (j + 1) / N + 1 / N by ring])
  have h2 := h j hjN t (hjs.trans (by exact_mod_cast hle)) (by
    linarith [show ((j : ℝ) + 2) / N = (j + 1) / N + 1 / N by ring])
  rw [abs_sub_comm] at h2
  calc |x s - x t| = |(x s - x (Set.projIcc 0 1 zero_le_one ((j : ℝ) / N))) +
        (x (Set.projIcc 0 1 zero_le_one ((j : ℝ) / N)) - x t)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * η := by linarith

/-- **Arzelà–Ascoli** on `C([0, 1], ℝ^α)`: a closed set of paths bounded by `R` with a uniform
modulus of continuity is compact (Mathlib's `BoundedContinuousFunction.arzela_ascoli₂` through
the isometry `C([0, 1], ℝ^α) ≃ [0, 1] →ᵇ ℝ^α`). -/
lemma isCompact_of_modulus {S : Set C(I, α → ℝ)} (hS : IsClosed S) {R : ℝ}
    (hR : ∀ f ∈ S, ∀ t, ‖f t‖ ≤ R)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ S, ∀ s t : I, dist s t < δ → dist (f s) (f t) < ε) :
    IsCompact S := by
  set e := ContinuousMap.isometryEquivBoundedOfCompact I (α → ℝ)
  rw [← e.toHomeomorph.isCompact_image]
  refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 R)
    (isCompact_closedBall 0 R) _ (e.toHomeomorph.isClosedMap _ hS) ?_ ?_
  · rintro _ x ⟨f, hf, rfl⟩
    simpa [e] using hR f hf x
  · refine (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_).equicontinuous
    obtain ⟨δ, hδ, h⟩ := hmod ε hε
    exact ⟨δ, hδ, fun s t hst ⟨_, f, hf, rfl⟩ ↦ h f hf s t hst⟩

omit [Fintype α] in
/-- For `c, d > 0` there is `N ≥ 1` with `A N e^{-cN} ≤ d`. -/
private lemma exists_nat_mul_exp_neg_le (A : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ A * N * Real.exp (-(c * N)) ≤ d := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun N : ℕ ↦ c * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h3 : Tendsto (fun N : ℕ ↦ A / c * ((c * N) * Real.exp (-(c * N)))) atTop (𝓝 0) := by
    simpa using (h1.comp h2).const_mul (A / c)
  obtain ⟨N, hN, hlt⟩ := ((eventually_gt_atTop 0).and ((tendsto_order.1 h3).2 d hd)).exists
  refine ⟨N, hN, le_of_lt ?_⟩
  convert hlt using 1
  field_simp

omit [Fintype α] in
/-- `n (2 x) = 2n x` in `[0, ∞]`, for the bounds of the maximal inequalities. -/
private lemma natCast_mul_two_mul_ofReal (n : ℕ) (x : ℝ) :
    (n : ℝ≥0∞) * (2 * ENNReal.ofReal x) = ENNReal.ofReal (2 * n * x) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  ring

variable [DecidableEq α]

/-- **Tightness** (Step 4 of [INC-P001, Lemma `lem:g-compact`]): for every `ε > 0` there is a
compact `K ⊆ Ω` with `Q(Kᶜ) ≤ ε` for every limit policy `Q`. The set `K` is `K_X × K_τ`, where
`K_τ` is the set of the `1`-Lipschitz paths with values in the unit ball (it contains the
allocations), and `K_X` the set of the paths bounded by `R` that move by at most `1/(m+1)` from
the left end of each window `[j/N_m, (j+2)/N_m]`, for every `m`; both are compact by
Arzelà–Ascoli, and the maximal inequalities bound `Q(Kᶜ)` by `ε/2 + ∑_m ε/2^{m+2}`. -/
lemma exists_isCompact_measure_compl_le {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set (Omega α), IsCompact K ∧
      ∀ Q : Measure (Omega α), IsLimitPolicy α Q → Q Kᶜ ≤ ε := by
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr' : 0 < r := ENNReal.ofReal_pos.1 hr
  obtain ⟨R, hR0, hRb⟩ := exists_nat_mul_exp_neg_le (2 * Fintype.card α) (c := 1 / 2)
    (d := r / 2) (by norm_num) (by positivity)
  have hNex : ∀ m : ℕ, ∃ N : ℕ, 0 < N ∧ 2 * Fintype.card α * N *
      Real.exp (-((1 / ((m : ℝ) + 1)) ^ 2 / 4 * N)) ≤ r / 2 / 2 / 2 ^ m :=
    fun m ↦ exists_nat_mul_exp_neg_le _ (by positivity) (by positivity)
  choose N hN0 hNb using hNex
  set p : ℕ → ℕ → I := fun m j ↦ Set.projIcc 0 1 zero_le_one ((j : ℝ) / N m)
  set KX : Set C(I, α → ℝ) := {x | (∀ t, ‖x t‖ ≤ R) ∧ ∀ m k, ∀ j < N m, ∀ t : I,
    (j : ℝ) / N m ≤ t → (t : ℝ) ≤ (j + 2) / N m → |x t k - x (p m j) k| ≤ 1 / ((m : ℝ) + 1)}
  set Kτ : Set C(I, α → ℝ) := {τ | (∀ t, ‖τ t‖ ≤ 1) ∧ ∀ s t : I, ∀ k, |τ s k - τ t k| ≤ dist s t}
  refine ⟨KX ×ˢ Kτ, ?_, fun Q hQ ↦ ?_⟩
  · refine IsCompact.prod (isCompact_of_modulus ?_ (fun _ hx ↦ hx.1) ?_)
      (isCompact_of_modulus ?_ (fun _ hx ↦ hx.1) ?_)
    · simp only [KX, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun t ↦ isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_iInter fun m ↦ isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
          isClosed_iInter fun _ ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
            isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)
    · intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨1 / N m, by have := hN0 m; positivity, fun x hx s t hst ↦ ?_⟩
      refine (dist_pi_lt_iff hε).2 fun k ↦ ?_
      rw [Real.dist_eq]
      have hst' : |(s : ℝ) - t| ≤ 1 / N m := by
        rw [Subtype.dist_eq, Real.dist_eq] at hst
        exact hst.le
      have := abs_sub_le_of_windows (x := fun t ↦ x t k) (hN0 m)
        (fun j hj t h1 h2 ↦ hx.2 m k j hj t h1 h2) hst'
      linarith
    · simp only [Kτ, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun t ↦ isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
          isClosed_le (by fun_prop) continuous_const)
    · exact fun ε hε ↦ ⟨ε, hε, fun τ hτ s t hst ↦ (dist_pi_lt_iff hε).2 fun k ↦ by
        rw [Real.dist_eq]
        exact (hτ.2 s t k).trans_lt hst⟩
  · set B : ℕ → Set (Omega α) := fun m ↦ {ω | ∃ k, ∃ j < N m, ∃ t : I, (j : ℝ) / N m ≤ t ∧
      (t : ℝ) ≤ (j + 2) / N m ∧ 1 / ((m : ℝ) + 1) < |ω.1 t k - ω.1 (p m j) k|}
    have hsub : (KX ×ˢ Kτ)ᶜ ≤ᵐ[Q] {ω | ∃ t, (R : ℝ) < ‖ω.1 t‖} ∪ ⋃ m, B m := by
      filter_upwards [hQ.ae_mem] with ω hω hK
      have hτ : ω.2 ∈ Kτ := by
        refine ⟨fun t ↦ (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_, fun s t k ↦ ?_⟩
        · have := mem_Icc_of_mem_allocations α hω.2 t k
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [this.1, this.2]
        · rw [Subtype.dist_eq, Real.dist_eq]
          have h1 := neg_abs_le ((s : ℝ) - t)
          have h2 := le_abs_self ((s : ℝ) - t)
          rcases le_total s t with hst | hst
          · have := sub_mem_Icc_of_mem_allocations hω.2 hst k
            exact abs_le.2 ⟨by linarith [this.1, this.2], by linarith [this.1, this.2]⟩
          · have := sub_mem_Icc_of_mem_allocations hω.2 hst k
            exact abs_le.2 ⟨by linarith [this.1, this.2], by linarith [this.1, this.2]⟩
      have hX : ω.1 ∉ KX := fun h ↦ hK ⟨h, hτ⟩
      simp only [KX, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hX
      rcases hX with ⟨t, ht⟩ | ⟨m, k, j, hj, t, h1, h2, h3⟩
      · exact Or.inl ⟨t, ht⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨m, k, j, hj, t, h1, h2, h3⟩)
    have hA : Q {ω | ∃ t, (R : ℝ) < ‖ω.1 t‖} ≤ ENNReal.ofReal (r / 2) := by
      refine (measure_exists_lt_norm_le hQ (by exact_mod_cast hR0)).trans ?_
      rw [natCast_mul_two_mul_ofReal]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hRb)
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
      have : Real.exp (-((R : ℝ) ^ 2 / 2)) ≤ R * Real.exp (-(1 / 2 * R)) :=
        (Real.exp_le_exp.2 (by nlinarith)).trans (le_mul_of_one_le_left (Real.exp_pos _).le hR1)
      calc 2 * (Fintype.card α : ℝ) * Real.exp (-((R : ℝ) ^ 2 / 2))
          ≤ 2 * Fintype.card α * (R * Real.exp (-(1 / 2 * R))) := by gcongr
        _ = _ := by ring
    have hB : ∀ m, Q (B m) ≤ ENNReal.ofReal (r / 2 / 2 / 2 ^ m) := fun m ↦ by
      refine (measure_exists_window_le hQ (hN0 m) (η := 1 / ((m : ℝ) + 1)) (by positivity)).trans ?_
      rw [← Nat.cast_mul, natCast_mul_two_mul_ofReal]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hNb m))
      push_cast
      ring_nf
    calc Q (KX ×ˢ Kτ)ᶜ ≤ Q ({ω | ∃ t, (R : ℝ) < ‖ω.1 t‖} ∪ ⋃ m, B m) := measure_mono_ae hsub
      _ ≤ Q {ω | ∃ t, (R : ℝ) < ‖ω.1 t‖} + ∑' m, Q (B m) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
      _ ≤ ENNReal.ofReal (r / 2) + ∑' m, ENNReal.ofReal (r / 2 / 2 / 2 ^ m) :=
        add_le_add hA (tsum_le_tsum hB)
      _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (summable_geometric_two' _),
          tsum_geometric_two', ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      _ ≤ ε := hrε.le

end Compact

end Incognita.P001

open Incognita.StochasticBandits.LimitGame Incognita.P001 in
/-- [INC-P001, Lemma `lem:g-compact`(iii)] The set `𝒲` of limit policies is convex and compact.
Convexity is `isLimitPolicy_convexComb` (Step 3 of the paper's proof); compactness is Prokhorov's
theorem (Mathlib's `isCompact_closure_of_isTightMeasureSet`) applied to the tight
(`exists_isCompact_measure_compl_le`, Step 4) and closed (`isClosed_setOf_isLimitPolicy`, Step 5)
set `𝒲`. -/
theorem Incognita.P001.limitPolicies_convex_compact
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ l ∈ Set.Icc (0 : ℝ) 1, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q')) ∧
    IsCompact {Q : MeasureTheory.ProbabilityMeasure
        (Incognita.StochasticBandits.LimitGame.Omega α) |
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _)} := by
  refine ⟨fun Q Q' hQ hQ' l hl ↦ isLimitPolicy_convexComb hQ hQ' hl, ?_⟩
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure (Omega α)) : Measure (Omega α)) |
      μ ∈ {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure (Omega α))}} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
    obtain ⟨K, hK, hKQ⟩ := exists_isCompact_measure_compl_le (α := α) hε
    exact ⟨K, hK, fun μ ⟨Q, hQ, hμ⟩ ↦ hμ ▸ hKQ _ hQ⟩
  have := isCompact_closure_of_isTightMeasureSet hT
  rwa [isClosed_setOf_isLimitPolicy.closure_eq] at this
