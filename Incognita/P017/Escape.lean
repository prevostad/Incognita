/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Elimination
public import Incognita.P017.SelfSimilar
public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:escape`: the mass of the priors does not escape

The proof of the frozen statement `Incognita.Statements.P017.escape` [INC-P017, Lemma `lem:escape`].

**The risk at large spreads.** Let `S` be the spread of the instance, `δ` the range at which the
policy `Incognita.P017.exists_elimination_policy` eliminates an arm, and `v = 1/M` a small time.

* The exploration costs at most `4 K δ + 2 S / N + 8 K / S` (`mul_sum_exploration_le`): between the
  best and the worst arm the drift is `S / K`.
* The elimination of the best arm costs at most `8 v / δ³` before the time `v`, because it needs a
  deviation of size `δ` in a short time, and `8 K / (S v)` after it, because the exploration rarely
  lasts until `v` (`mul_sum_wrong_elimination_le`).

Then `N → ∞`, with `δ` small, then `v` small, then `S` large (`exists_limitPolicy_escape`).

**The end.** The policies whose risk satisfies a bound that depends on the spread only form a
compact convex set that is stable by the translations, so one of them is invariant
(`exists_isInvariantPolicy_of_spread_bound`, by the Markov–Kakutani theorem). If a prior `ρ` puts
little mass on `{V_K / 2 ≤ sp ≤ β}`, its Bayes value is at most the mean risk of this policy, which
is less than `V_K - (V_K - V_{K-1}) / 4`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame Incognita.P001

/-- A sum of `N` terms at most `1` and at most `exp(S δ / 2 - S² l / (4 K N))`, times `S / N`. -/
lemma mul_sum_exploration_le {S δ K : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hK : 0 < K) {N : ℕ}
    (hN : 0 < N) {p : ℕ → ℝ} (h1 : ∀ l < N, p l ≤ 1)
    (h2 : ∀ l < N, p l ≤ Real.exp (S / 2 * δ - S ^ 2 / (4 * K) * (l / N))) :
    S / N * ∑ l ∈ Finset.range N, p l ≤ 4 * K * δ + 2 * S / N + 8 * K / S := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set a : ℝ := 4 * K * δ * N / S
  set c : ℝ := S ^ 2 / (8 * K * N)
  have ha : 0 ≤ a := by positivity
  have hc : 0 < c := by positivity
  have hterm : ∀ l ∈ Finset.range N, p l ≤ (if (l : ℝ) ≤ a then 1 else 0) + Real.exp (-c) ^ l :=
    fun l hl ↦ by
      have hl' := Finset.mem_range.1 hl
      split_ifs with hla
      · exact (h1 l hl').trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add, ← Real.exp_natCast_mul]
        refine (h2 l hl').trans (Real.exp_le_exp.2 ?_)
        have h3 : S / 2 * δ ≤ c * l := by
          calc S / 2 * δ = c * a := by simp only [a, c]; field_simp; ring
            _ ≤ c * l := by gcongr; exact (not_le.1 hla).le
        have h4 : S ^ 2 / (4 * K) * (l / N) = 2 * (c * l) := by simp only [c]; field_simp; ring
        linarith
  have hcount : ∑ l ∈ Finset.range N, (if (l : ℝ) ≤ a then (1 : ℝ) else 0) ≤ a + 1 := by
    rw [Finset.sum_boole]
    refine le_trans ?_ (add_le_add_left (Nat.floor_le ha) 1)
    exact_mod_cast (Finset.card_le_card fun l hl ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_floor (Finset.mem_filter.1 hl).2))).trans_eq (Finset.card_range (⌊a⌋₊ + 1))
  have hgeom : ∑ l ∈ Finset.range N, Real.exp (-c) ^ l ≤ 1 + 1 / c := by
    have h3 : Real.exp (-c) * (1 + c) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos c), mul_one, add_comm]
      exact Real.add_one_le_exp c
    have h4 := geom_sum_mul_neg (Real.exp (-c)) N
    have h5 : 0 ≤ Real.exp (-c) ^ N := by positivity
    have h6 : 0 ≤ ∑ l ∈ Finset.range N, Real.exp (-c) ^ l := by positivity
    have h7 : 1 + 1 / c = (1 + c) / c := by field_simp; ring
    rw [h7, le_div_iff₀ hc]
    nlinarith
  calc S / N * ∑ l ∈ Finset.range N, p l ≤ S / N * ((a + 1) + (1 + 1 / c)) := by
        gcongr
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_add_distrib]
        exact add_le_add hcount hgeom
    _ = _ := by simp only [a, c]; field_simp; ring

/-- The exponent of the change of instance for an early elimination of the best arm: with
`l = Δ + K δ / (2 v)` and `0 ≤ s ≤ v`, `-l δ + (s/K) l (l - Δ) ≤ -Δ δ / 2 - K δ² / (4 v)`. -/
lemma wrong_elimination_exponent_le {Δ δ K v s : ℝ} (hΔ : 0 ≤ Δ) (hδ : 0 < δ) (hK : 0 < K)
    (hv : 0 < v) (hsv : s ≤ v) :
    -((Δ + K * δ / (2 * v)) * δ) + s / K * ((Δ + K * δ / (2 * v)) *
      ((Δ + K * δ / (2 * v)) - Δ)) ≤ -(Δ * δ / 2) - K * δ ^ 2 / (4 * v) := by
  have h1 : 0 ≤ (Δ + K * δ / (2 * v)) * ((Δ + K * δ / (2 * v)) - Δ) := by
    rw [add_sub_cancel_left]; positivity
  refine (add_le_add_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsv hK.le) h1)
    _).trans_eq ?_
  field_simp
  ring

/-- `g exp(-g δ / 2) exp(-K δ² / (4 v)) K ≤ 8 v / δ³`, by `x ≤ exp x`. -/
lemma mul_exp_wrong_elimination_le {g δ K v : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hv : 0 < v) :
    g * (K * Real.exp (-(g * δ / 2) - K * δ ^ 2 / (4 * v))) ≤ 8 * v / δ ^ 3 := by
  have h : ∀ x : ℝ, x ≤ Real.exp x := fun x ↦ (lt_add_one x).le.trans (Real.add_one_le_exp x)
  rw [← neg_add', Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    Real.exp_add]
  calc g * K = 8 * v / δ ^ 3 * (g * δ / 2 * (K * δ ^ 2 / (4 * v))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (h _) (h _) (by positivity)
      (Real.exp_nonneg _)) (by positivity)

section Policy

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {U : Measure (Omega α)}

/-- Under the uniform exploration and in an instance `h` of spread `S > 0`, the range of the rewards
is less than `δ` at the time `t` with a probability at most `exp(S δ / 2 - S² t / (4 K))`. -/
lemma setLIntegral_range_lt_le (hU : IsLimitPolicy α U)
    (huni : ∀ᵐ ω ∂U, ∀ (t : I) (k : α), ω.2 t k = (t : ℝ) / Fintype.card α) (h : α → ℝ) {S : ℝ}
    (hS : (⨆ i, h i) - ⨅ i, h i = S) (hS0 : 0 < S) (δ : ℝ) (t : I) :
    ∫⁻ ω in {ω | ∀ i j, ω.1 t i - ω.1 t j < δ}, ENNReal.ofReal (likelihood α h ω) ∂U ≤
      ENNReal.ofReal (Real.exp (S / 2 * δ - S ^ 2 / (4 * Fintype.card α) * t)) := by
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := h)
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := h)
  have hbm : b ≠ m := by rintro rfl; rw [← hb, ← hm] at hS; linarith
  have hX : ∀ i, Measurable[filtration α t] fun ω : Omega α ↦ ω.1 t i := fun i ↦
    (stronglyMeasurable_comp_coord (g := fun p ↦ p.1 i) (by fun_prop) t).measurable
  have hB : MeasurableSet[filtration α t] {ω : Omega α | ω.1 t b - ω.1 t m < δ} :=
    ((hX b).sub (hX m)) measurableSet_Iio
  have hsub : {ω : Omega α | ∀ i j, ω.1 t i - ω.1 t j < δ} ⊆ {ω | ω.1 t b - ω.1 t m < δ} :=
    fun ω hω ↦ hω b m
  refine (lintegral_mono_set hsub).trans
    ((setLIntegral_likelihood_le hU huni h hbm (S / 2) (S / 2 * δ) hB fun ω hω ↦ ?_).trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity)
  · refine (mul_le_mul_right (setLIntegral_le_lintegral _ _) _).trans_eq ?_
    rw [show ∫⁻ ω, ENNReal.ofReal (likelihood α _ ω) ∂U = 1 from
      lintegral_likelihoodAt_unit hU _ 1, mul_one, hb, hm, hS]
    congr 2
    ring

/-- **The best arm is rarely eliminated.** In an instance of spread `S` with a best arm `b` and a
second best arm `k`, the gap of `k` times the probability that `b` is eliminated is at most
`8 v / δ³ + 8 K / (S v)`, where `v = t_n` is any time of the grid with `4 K δ ≤ S v`. -/
lemma mul_sum_wrong_elimination_le (hU : IsLimitPolicy α U)
    (huni : ∀ᵐ ω ∂U, ∀ (t : I) (k : α), ω.2 t k = (t : ℝ) / Fintype.card α) {t : ℕ → I}
    (ht : Monotone t) {δ : ℝ} (hδ : 0 < δ) {E : ℕ × α → Set (Omega α)}
    (hE : ∀ p, MeasurableSet[filtration α (t p.1)] (E p))
    (hEd : ∀ p q, p ≠ q → Disjoint (E p) (E q))
    (hEω : ∀ p, ∀ ω ∈ E p, (∀ l < p.1, ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ) ∧
      ∃ i, δ ≤ ω.1 (t p.1) i - ω.1 (t p.1) p.2) (h : α → ℝ) {S : ℝ}
    (hS : (⨆ i, h i) - ⨅ i, h i = S) (hS0 : 0 < S) {b k : α} (hb : h b = ⨆ i, h i)
    (hk : ∀ i ≠ b, h i ≤ h k) (N n : ℕ) (hv : 0 < t n)
    (hvS : 4 * Fintype.card α * δ ≤ S * t n) :
    ENNReal.ofReal ((⨆ i, h i) - h k) * ∑ j ∈ Finset.range N,
        ∫⁻ ω in E (j, b), ENNReal.ofReal (likelihood α h ω) ∂U ≤
      ENNReal.ofReal (8 * t n / δ ^ 3 + 8 * Fintype.card α / (S * t n)) := by
  set K : ℝ := (Fintype.card α : ℝ)
  set v : ℝ := (t n : ℝ)
  set g := (⨆ i, h i) - h k
  have hK : 0 < K := by simp only [K]; exact_mod_cast Fintype.card_pos
  have hv' : 0 < v := unitInterval.coe_pos.2 hv
  have hg : 0 ≤ g := sub_nonneg.2 (le_ciSup (Set.finite_range h).bddAbove k)
  have hgS : g ≤ S := hS ▸ sub_le_sub_left (ciInf_le (Set.finite_range h).bddBelow k) _
  have hE' : ∀ p, MeasurableSet (E p) := fun p ↦ (filtration α).le _ _ (hE p)
  have hone : ∀ h' : α → ℝ, ∫⁻ ω, ENNReal.ofReal (likelihood α h' ω) ∂U = 1 := fun h' ↦
    lintegral_likelihoodAt_unit hU h' 1
  -- disjoint events have a total mass at most that of their union
  have hsum : ∀ (h' : α → ℝ) (s : Finset ℕ) {B : ℕ → Set (Omega α)} {T : Set (Omega α)},
      (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ E (j, b)) → (∀ j ∈ s, B j ⊆ T) →
      ∑ j ∈ s, ∫⁻ ω in B j, ENNReal.ofReal (likelihood α h' ω) ∂U ≤
        ∫⁻ ω in T, ENNReal.ofReal (likelihood α h' ω) ∂U := fun h' s B T hB hBE hBT ↦ by
    rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ (hEd (i, b) (j, b)
      fun h ↦ hij (congrArg Prod.fst h)).mono (hBE i) (hBE j)) fun j _ ↦ hB j]
    exact lintegral_mono_set (Set.iUnion₂_subset hBT)
  -- a late elimination: the exploration lasts after `v`
  have hlate : ∑ j ∈ Finset.range N with n < j,
      ∫⁻ ω in E (j, b), ENNReal.ofReal (likelihood α h ω) ∂U ≤
      ENNReal.ofReal (Real.exp (-(S ^ 2 * v / (8 * K)))) := by
    refine (hsum h _ (T := {ω | ∀ i j, ω.1 (t n) i - ω.1 (t n) j < δ}) (fun j ↦ hE' _)
      (fun _ ↦ subset_rfl) fun j hj ω hω ↦ (hEω _ ω hω).1 n (Finset.mem_filter.1 hj).2).trans
      ((setLIntegral_range_lt_le hU huni h hS hS0 δ (t n)).trans ?_)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    calc S / 2 * δ - S ^ 2 / (4 * K) * v
        = S / (8 * K) * (4 * K * δ - S * v) - S ^ 2 * v / (8 * K) := by field_simp; ring
      _ ≤ -(S ^ 2 * v / (8 * K)) := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ S / (8 * K))
          (sub_nonpos.2 hvS)]
  -- an early elimination: another arm `i` is above `b` by `δ` before `v`
  have hearly : ∑ j ∈ Finset.range N with ¬ n < j,
      ∫⁻ ω in E (j, b), ENNReal.ofReal (likelihood α h ω) ∂U ≤
      ENNReal.ofReal (K * Real.exp (-(g * δ / 2) - K * δ ^ 2 / (4 * v))) := by
    let B : α → ℕ → Set (Omega α) := fun i j ↦ E (j, b) ∩ {ω | δ ≤ ω.1 (t j) i - ω.1 (t j) b}
    have hB : ∀ i j, MeasurableSet[filtration α (t j)] (B i j) := fun i j ↦ by
      have hX : ∀ i, Measurable[filtration α (t j)] fun ω : Omega α ↦ ω.1 (t j) i := fun i ↦
        (stronglyMeasurable_comp_coord (g := fun p ↦ p.1 i) (by fun_prop) (t j)).measurable
      exact (hE (j, b)).inter (((hX i).sub (hX b)) measurableSet_Ici)
    have hB' : ∀ i j, MeasurableSet (B i j) := fun i j ↦ (filtration α).le _ _ (hB i j)
    have hcov : ∀ j, ∫⁻ ω in E (j, b), ENNReal.ofReal (likelihood α h ω) ∂U ≤
        ∑ i, ∫⁻ ω in B i j, ENNReal.ofReal (likelihood α h ω) ∂U := fun j ↦ by
      refine (lintegral_mono_set (t := ⋃ i, B i j) fun ω hω ↦ ?_).trans
        ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _))
      obtain ⟨i, hi⟩ := (hEω _ ω hω).2
      exact Set.mem_iUnion.2 ⟨i, hω, hi⟩
    have harm : ∀ i, ∑ j ∈ Finset.range N with ¬ n < j,
        ∫⁻ ω in B i j, ENNReal.ofReal (likelihood α h ω) ∂U ≤
        ENNReal.ofReal (Real.exp (-(g * δ / 2) - K * δ ^ 2 / (4 * v))) := fun i ↦ by
      by_cases hib : i = b
      · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans_le bot_le
        have : B i j = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          have : δ ≤ ω.1 (t j) i - ω.1 (t j) b := hω.2
          rw [hib, sub_self] at this
          linarith
        rw [this]; simp
      set l := (h b - h i) + K * δ / (2 * v)
      have hgi : g ≤ h b - h i := by rw [hb]; exact sub_le_sub_left (hk i hib) _
      have hl : 0 ≤ l := add_nonneg (hg.trans hgi) (by positivity)
      set h' := h + l • (Pi.single i 1 - Pi.single b 1 : α → ℝ)
      calc _ ≤ ∑ j ∈ Finset.range N with ¬ n < j,
            ENNReal.ofReal (Real.exp (-(g * δ / 2) - K * δ ^ 2 / (4 * v))) *
              ∫⁻ ω in B i j, ENNReal.ofReal (likelihood α h' ω) ∂U := by
            refine Finset.sum_le_sum fun j hj ↦ (setLIntegral_likelihood_le hU huni h
              (Ne.symm hib) l (-(l * δ)) (hB i j) fun ω hω ↦ ?_).trans ?_
            · have h1 : δ ≤ ω.1 (t j) i - ω.1 (t j) b := hω.2
              have h2 := mul_le_mul_of_nonneg_left h1 hl
              linarith
            · gcongr
              refine (wrong_elimination_exponent_le (hg.trans hgi) hδ hK hv'
                (Subtype.coe_le_coe.2 (ht (not_lt.1 (Finset.mem_filter.1 hj).2)))).trans ?_
              gcongr
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            refine mul_le_of_le_one_right' ((hsum h' _ (T := Set.univ) (hB' i)
              (fun j ↦ Set.inter_subset_left) fun _ _ ↦ Set.subset_univ _).trans_eq ?_)
            rw [setLIntegral_univ, hone]
    calc _ ≤ ∑ i : α, ∑ j ∈ Finset.range N with ¬ n < j,
          ∫⁻ ω in B i j, ENNReal.ofReal (likelihood α h ω) ∂U := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun j _ ↦ hcov j
      _ ≤ ∑ _i : α, ENNReal.ofReal (Real.exp (-(g * δ / 2) - K * δ ^ 2 / (4 * v))) :=
          Finset.sum_le_sum fun i _ ↦ harm i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK.le,
            ENNReal.ofReal_natCast]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j ↦ n < j), add_comm (8 * v / δ ^ 3),
    ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  refine add_le_add ((mul_le_mul_right hlate _).trans ?_) ((mul_le_mul_right hearly _).trans ?_)
  · rw [← ENNReal.ofReal_mul hg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.add_one_le_exp (S ^ 2 * v / (8 * K))
    have h2 : 0 < S ^ 2 * v / (8 * K) := by positivity
    calc g * Real.exp (-(S ^ 2 * v / (8 * K))) ≤ S * (S ^ 2 * v / (8 * K))⁻¹ := by
          rw [Real.exp_neg]
          gcongr
          linarith
      _ = 8 * K / (S * v) := by field_simp
  · rw [← ENNReal.ofReal_mul hg]
    exact ENNReal.ofReal_le_ofReal (mul_exp_wrong_elimination_le hδ hK hv')

/-- **The risk at the instances of large spread** [INC-P017, proof of Lemma `lem:escape`]: for
`V > V_{K-1}` and `ε > 0` there is a limit policy whose risk is at most `V + ε` at every instance of
spread at least some `β`. -/
lemma exists_limitPolicy_escape {V : ℝ≥0∞} (hV : value (Fin (Fintype.card α - 1)) < V) {ε : ℝ}
    (hε : 0 < ε) : ∃ β : ℝ, 0 < β ∧ ∃ P : Measure (Omega α), IsLimitPolicy α P ∧
      ∀ h : α → ℝ, β ≤ (⨆ i, h i) - ⨅ i, h i → risk α P h ≤ V + ENNReal.ofReal ε := by
  obtain ⟨U, hU, huni⟩ := exists_isLimitPolicy_uniform α
  set K : ℝ := (Fintype.card α : ℝ)
  have hK : 0 < K := by simp only [K]; exact_mod_cast Fintype.card_pos
  set δ : ℝ := ε / (16 * K)
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (32 / (ε * δ ^ 3))
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hM1 : 1 ≤ M := by exact_mod_cast hM0
  -- the policies on the grids of step `1 / (M (n + 1))`
  let t : ℕ → ℕ → I := fun n j ↦
    ⟨min (1 : ℝ) ((j : ℝ) / (M * (n + 1) : ℕ)), by positivity, min_le_left _ _⟩
  have hN : ∀ n, 0 < M * (n + 1) := fun n ↦ by positivity
  have hmono : ∀ n, Monotone (t n) := fun n i j hij ↦ Subtype.coe_le_coe.1 (by
    change min _ _ ≤ min _ _; gcongr)
  have htn : ∀ n, (t n (n + 1) : ℝ) = 1 / M := fun n ↦ by
    have h1 : ((n + 1 : ℕ) : ℝ) / (M * (n + 1) : ℕ) = 1 / M := by push_cast; field_simp
    change min (1 : ℝ) _ = _
    rw [h1, min_eq_right ((div_le_one hM0).2 (by exact_mod_cast hM1))]
  choose P E hP hE hEd hEω hrisk using fun n ↦
    exists_elimination_policy hU hV (hN n) (t := t n) (fun _ ↦ rfl) δ
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ := exists_tendsto_riskAt_unit P hP
  refine ⟨4 * K * δ * M + 32 * K * M / ε, by positivity, Q, hQ, fun h hh ↦ ?_⟩
  set S := (⨆ i, h i) - ⨅ i, h i with hS
  have hS1 : 4 * K * δ * M ≤ S := le_trans (le_add_of_nonneg_right (by positivity)) hh
  have hS2 : 32 * K * M / ε ≤ S := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS1
  -- the best arm and the second best one
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := h)
  obtain ⟨k, hkb, hk⟩ : ∃ k ≠ b, ∀ i ≠ b, h i ≤ h k := by
    obtain ⟨i, hi⟩ := exists_ne b
    obtain ⟨k, hk, hk'⟩ := (Finset.univ.erase b).exists_max_image h ⟨i, by simp [hi]⟩
    exact ⟨k, Finset.ne_of_mem_erase hk, fun i hi ↦ hk' i (by simp [hi])⟩
  have hbound : ∀ n, risk α (P n) h ≤ V + ENNReal.ofReal (4 * K * δ +
      2 * S / (M * (n + 1) : ℕ) + 8 * K / S + (8 * (1 / M) / δ ^ 3 + 8 * K / (S * (1 / M)))) :=
    fun n ↦ by
      have hN' : (0 : ℝ) < (M * (n + 1) : ℕ) := Nat.cast_pos.2 (hN n)
      have hone : ∀ B : Set (Omega α), ∫⁻ ω in B, ENNReal.ofReal (likelihood α h ω) ∂U ≤ 1 :=
        fun B ↦ (setLIntegral_le_lintegral _ _).trans_eq (lintegral_likelihoodAt_unit hU h 1)
      set p : ℕ → ℝ≥0∞ := fun l ↦ ∫⁻ ω in {ω | ∀ i j, ω.1 (t n l) i - ω.1 (t n l) j < δ},
        ENNReal.ofReal (likelihood α h ω) ∂U
      have hp1 : ∀ l, p l ≠ ⊤ := fun l ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hone _)
      have h1 := mul_sum_exploration_le hS0 hδ hK (hN n) (p := fun l ↦ (p l).toReal)
        (fun l _ ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hone _))
        fun l hl ↦ ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) (by
          have h2 := setLIntegral_range_lt_le hU huni h hS.symm hS0 δ (t n l)
          have h3 : (t n l : ℝ) = l / (M * (n + 1) : ℕ) :=
            min_eq_right ((div_le_one hN').2 (by exact_mod_cast hl.le))
          rwa [h3] at h2)
      have h2 := mul_sum_wrong_elimination_le hU huni (hmono n) hδ (hE n) (hEd n) (hEω n) h
        hS.symm hS0 hb hk (M * (n + 1)) (n + 1)
        (unitInterval.coe_pos.1 (by rw [htn]; positivity))
        (by rw [htn, mul_one_div, le_div_iff₀ hM0]; exact hS1)
      rw [htn] at h2
      refine (hrisk n h b k hb hkb).trans ?_
      rw [add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      rw [← Finset.sum_congr rfl fun l _ ↦ ENNReal.ofReal_toReal (hp1 l),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h1
  -- the limit `n → ∞`
  have hlim1 : Tendsto (fun n ↦ risk α (P (φ n)) h) atTop (𝓝 (risk α Q h)) := by
    simpa only [riskAt_one] using hlim 1 one_pos h
  have hlim2 : Tendsto (fun n : ℕ ↦ 2 * S / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n ↦ ?_) tendsto_id))
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM1)
  have hlim3 := (ENNReal.tendsto_ofReal (((hlim2.const_add (4 * K * δ)).add_const
    (8 * K / S)).add_const (8 * (1 / M) / δ ^ 3 + 8 * K / (S * (1 / M))))).const_add V
  refine (le_of_tendsto_of_tendsto' hlim1 (hlim3.comp hφ.tendsto_atTop) fun n ↦
    hbound (φ n)).trans ?_
  gcongr
  have e1 : 4 * K * δ = ε / 4 := by simp only [δ]; field_simp; ring
  have e2 : 8 * K / (S * (1 / M)) ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hS2
    rw [mul_one_div, div_div_eq_mul_div, div_le_iff₀ hS0]
    linarith
  have e3 : 8 * K / S ≤ 8 * K / (S * (1 / M)) := by
    gcongr
    exact mul_le_of_le_one_right hS0.le ((div_le_one hM0).2 (by exact_mod_cast hM1))
  have e4 : 8 * (1 / M) / δ ^ 3 ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)] at hM
    rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Invariant policies with a bound that depends on the spread.** If a limit policy has a risk at
most `φ(sp h)` at every instance `h`, so has some limit policy that is invariant by the
translations. -/
lemma exists_isInvariantPolicy_of_spread_bound {φ : ℝ → ℝ≥0∞} {P : Measure (Omega α)}
    (hP : IsLimitPolicy α P) (hφ : ∀ h : α → ℝ, risk α P h ≤ φ ((⨆ i, h i) - ⨅ i, h i)) :
    ∃ Q : Measure (Omega α), IsInvariantPolicy α Q ∧
      ∀ h : α → ℝ, risk α Q h ≤ φ ((⨆ i, h i) - ⨅ i, h i) := by
  let M : Set (ProbabilityMeasure (Omega α)) := {Q | IsLimitPolicy α (Q : Measure _) ∧
    ∀ h : α → ℝ, risk α (Q : Measure _) h ≤ φ ((⨆ i, h i) - ⨅ i, h i)}
  suffices h : ∃ Q ∈ M, ∀ c : ℝ, translate α c (Q : Measure _) = Q by
    obtain ⟨Q, ⟨hQ, hQφ⟩, hQc⟩ := h
    exact ⟨Q, ⟨hQ, hQc⟩, hQφ⟩
  have hPM : (⟨P, hP.isProbabilityMeasure⟩ : ProbabilityMeasure (Omega α)) ∈ M := ⟨hP, hφ⟩
  refine ProbabilityMeasure.exists_forall_map_eq_of_commute ?_ ⟨_, hPM⟩
    (fun P hP P' hP' l hl ↦ ?_)
    (fun c ↦ translate α c) (fun c P hP ↦ ?_) (fun c Ps hPs P hP hlim ψ ↦
      tendsto_integral_translate c Ps P (fun n ↦ (hPs n).1) hlim ψ)
    (fun c P hP P' hP' l hl ↦
      (act_translate.{_, 0} (α := α) c).2.2.1 _ _ hP.1 hP'.1 l hl) fun c c' P hP ↦ ?_
  · refine (limitPolicies_convex_compact (α := α)).2.of_isClosed_subset
      (IsSeqClosed.isClosed fun Qs Q hQs hlim ↦ ?_) fun Q hQ ↦ hQ.1
    have hQ : IsLimitPolicy α (Q : Measure _) := isLimitPolicy_of_tendsto hlim fun n ↦ (hQs n).1
    refine ⟨hQ, fun h ↦ le_of_tendsto'
      (tendsto_riskAt_unit (fun n ↦ (hQs n).1) hQ hlim one_pos h) fun n ↦ ?_⟩
    exact (riskAt_one _ h).trans_le ((hQs n).2 h)
  · have h1 := isLimitPolicy_convexComb hP.1 hP'.1 hl
    refine ⟨⟨_, h1.isProbabilityMeasure⟩, ⟨h1, fun h ↦ ?_⟩, rfl⟩
    change ∫⁻ ω, _ ∂(ENNReal.ofReal l • (P : Measure (Omega α)) +
      ENNReal.ofReal (1 - l) • (P' : Measure (Omega α))) ≤ _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    calc _ ≤ ENNReal.ofReal l * φ ((⨆ i, h i) - ⨅ i, h i) +
          ENNReal.ofReal (1 - l) * φ ((⨆ i, h i) - ⨅ i, h i) :=
          add_le_add (mul_le_mul_right (hP.2 h) _) (mul_le_mul_right (hP'.2 h) _)
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add hl.1 (sub_nonneg.2 hl.2), add_sub_cancel,
            ENNReal.ofReal_one, one_mul]
  · have h1 := isLimitPolicy_translate hP.1 c
    refine ⟨⟨_, h1.isProbabilityMeasure⟩, ⟨h1, fun h ↦ ?_⟩, rfl⟩
    refine (((act_translate.{_, 0} (α := α) c).1 _ hP.1).2.1 h).trans_le ((hP.2 _).trans_eq ?_)
    have h2 : (⨆ i, (h - fun _ ↦ c : α → ℝ) i) = (⨆ i, h i) - c :=
      (ciSup_sub (Set.finite_range h).bddAbove c).symm
    have h3 : (⨅ i, (h - fun _ ↦ c : α → ℝ) i) = (⨅ i, h i) - c :=
      (ciInf_sub (Set.finite_range h).bddBelow c).symm
    rw [h2, h3, sub_sub_sub_cancel_right]
  · rw [translate_translate, translate_translate, add_comm]

end Policy

/-- [INC-P017, Lemma `lem:escape`] If `V_K > V_{K-1}`, the finitely supported exchangeable priors
whose Bayes value is at least `V_K - (V_K - V_{K-1}) / 4` put a mass at least `c > 0` on the
instances of spread in `[a, b]`, for some `0 < a < b` and `c` that depend on `K` only. -/
theorem escape
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (hV : Incognita.StochasticBandits.LimitGame.value (Fin (Fintype.card α - 1)) <
      Incognita.StochasticBandits.LimitGame.value α) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ 0 < c ∧
      ∀ ρ : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure ρ →
        (∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0) →
        Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ →
        Incognita.StochasticBandits.LimitGame.value α ≤
          Incognita.StochasticBandits.LimitGame.invariantBayesValue α ρ +
            (Incognita.StochasticBandits.LimitGame.value α -
              Incognita.StochasticBandits.LimitGame.value (Fin (Fintype.card α - 1))) / 4 →
        ENNReal.ofReal c ≤ ρ {g | a ≤ (⨆ k, g k) - ⨅ k, g k ∧ (⨆ k, g k) - ⨅ k, g k ≤ b} := by
  -- the values are finite: `v = V_K`, `w = V_{K-1}` and `d = v - w`
  have hVtop : value α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bounds (α := α)).2
  have hWtop := hV.ne_top
  set v := (value α).toReal with hv
  set w := (value (Fin (Fintype.card α - 1))).toReal with hw
  have hVv : value α = ENNReal.ofReal v := (ENNReal.ofReal_toReal hVtop).symm
  have hWw : value (Fin (Fintype.card α - 1)) = ENNReal.ofReal w :=
    (ENNReal.ofReal_toReal hWtop).symm
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hwv : w < v := (ENNReal.toReal_lt_toReal hWtop hVtop).2 hV
  have hd : value α - value (Fin (Fintype.card α - 1)) = ENNReal.ofReal (v - w) := by
    rw [hVv, hWw, ENNReal.ofReal_sub _ hw0]
  -- an invariant policy with a small risk at the instances of large spread
  obtain ⟨β₀, hβ₀, P, hP, hPβ⟩ := exists_limitPolicy_escape (α := α)
    (V := ENNReal.ofReal (w + (v - w) / 4)) (by
      rw [hWw]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    (ε := (v - w) / 4) (by linarith)
  obtain ⟨Q, hQ, hQφ⟩ := exists_isInvariantPolicy_of_spread_bound
    (φ := fun s ↦ min (ENNReal.ofReal s)
      (if β₀ ≤ s then ENNReal.ofReal (w + (v - w) / 4) + ENNReal.ofReal ((v - w) / 4) else ⊤)) hP
    fun h ↦ le_min (risk_le_spread hP h) (by
      split_ifs with hh
      exacts [hPβ h hh, le_top])
  have hQs := fun h ↦ (hQφ h).trans (min_le_left _ _)
  set β := max β₀ v
  have hβ : 0 < β := hβ₀.trans_le (le_max_left _ _)
  refine ⟨v / 2, β, (v - w) / (4 * β), by linarith,
    lt_of_lt_of_le (by linarith) (le_max_right _ _), div_pos (by linarith) (by positivity),
    fun ρ hρ _ _ hb ↦ ?_⟩
  set T := {g : α → ℝ | v / 2 ≤ (⨆ k, g k) - ⨅ k, g k ∧ (⨆ k, g k) - ⨅ k, g k ≤ β}
  have hT : MeasurableSet T :=
    ((isClosed_le continuous_const continuous_spread).inter
      (isClosed_le continuous_spread continuous_const)).measurableSet
  -- the risk of the invariant policy, for each spread
  have hrisk : ∀ g : α → ℝ, risk α Q g ≤ ENNReal.ofReal (w + (v - w) / 2) +
      T.indicator (fun _ ↦ ENNReal.ofReal β) g := fun g ↦ by
    by_cases hg : g ∈ T
    · rw [Set.indicator_of_mem hg]
      exact (hQs g).trans ((ENNReal.ofReal_le_ofReal hg.2).trans le_add_self)
    · rw [Set.indicator_of_notMem hg, add_zero]
      by_cases h1 : v / 2 ≤ (⨆ k, g k) - ⨅ k, g k
      · have h2 : β < (⨆ k, g k) - ⨅ k, g k := not_le.1 fun h ↦ hg ⟨h1, h⟩
        refine ((hQφ g).trans (min_le_right _ _)).trans_eq ?_
        rw [ite_eq_left ((le_max_left _ _).trans h2.le)]
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      · exact (hQs g).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hbayes : invariantBayesValue α ρ ≤
      ENNReal.ofReal (w + (v - w) / 2) + ENNReal.ofReal β * ρ T := by
    refine (iInf₂_le Q hQ).trans ((lintegral_mono hrisk).trans_eq ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const hT]
  -- so the mass of `T` is at least `(v - w) / (4 β)`
  have h4 : (value α - value (Fin (Fintype.card α - 1))) / 4 = ENNReal.ofReal ((v - w) / 4) := by
    rw [hd, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hmain : ENNReal.ofReal v ≤
      ENNReal.ofReal (w + (v - w) / 2 + β * ρ.real T + (v - w) / 4) := by
    rw [← hVv]
    refine hb.trans ?_
    rw [h4, ENNReal.ofReal_add (by positivity) (by linarith),
      ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_mul hβ.le,
      ofReal_measureReal]
    gcongr
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 ≤ β * ρ.real T := by positivity
    linarith)).1 hmain
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

end Incognita.P017
