/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Types
public import Incognita.TransferBandits.UnitRelations
public import LMLExplore.Algebra.Order.Antidiag.FinsuppEquiv

/-! # P013: exact type counting on the grid

[INC-P013, Lemma `lem:types-count`] (`types_count`). The types of `n` draws on a support of `m + 1`
points are the vectors `c / n`, for the counts `c` of sum `n`: there are `binom(n + m, m)` of them
(`ncard_types`, by LMLExplore's stars and bars, `Finset.card_piAntidiag_nat_eq_choose`). The
probability of one type is the method of types of [INC-P002]
(`Incognita.P002.measure_empVec_eq_le_ereal_exp`), and the generating series is Mathlib's
`hasSum_choose_mul_geometric_of_norm_lt_one`.

The two consequences used by [INC-P013, Lemmas `lem:types-source` and `lem:types-dev`]:

* `lintegral_comp_empVec_le`: if `g(r) e^{-n KL(r, p)} ≤ C` for every law `r` with `KL(r, p) < ∞`,
  then `E[g(p̂_n)] ≤ binom(n + m, m) C`;
* `tsum_choose_mul_exp`: `∑_{n ≥ 1} binom(n + m, m) e^{-b n} = 1/(1 - e^{-b})^{m + 1} - 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P013

variable {S : Finset ℝ} {m n : ℕ}

/-- The grid `S_m` has `m + 1` points. -/
lemma card_unitGrid (hm : 1 ≤ m) : (unitGrid m).card = m + 1 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [unitGrid, Finset.card_image_of_injective _ fun i j h ↦
    Nat.cast_injective ((div_left_inj₀ hm').1 h), Finset.card_range]

/-- [INC-P013, Lemma `lem:types-count`(a)] On a support of `m + 1` points, the set of the types of
`n ≥ 1` draws is finite and has `binom(n + m, m)` elements. -/
lemma ncard_types (hS : S.card = m + 1) (hn : 1 ≤ n) :
    {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.Finite ∧
      {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.ncard = (n + m).choose m := by
  classical
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have himg : {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k} =
      (fun c : S → ℕ ↦ empVec c n) '' (Finset.univ.piAntidiag n : Finset (S → ℕ)) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_piAntidiag,
      Finset.mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨hr, hk⟩
      choose c hc using hk
      refine ⟨c, ?_, funext fun y ↦ ?_⟩
      · have h : ((∑ y, c y : ℕ) : ℝ) = n := by
          push_cast
          simp_rw [← hc]
          rw [← Finset.mul_sum, hr.2, mul_one]
        exact_mod_cast h
      · rw [empVec, ← hc, mul_div_cancel_left₀ _ hn']
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨fun y ↦ by unfold empVec; positivity, ?_⟩, fun y ↦ ⟨c y, ?_⟩⟩
      · simp only [empVec]
        rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self hn']
      · rw [empVec, mul_div_cancel₀ _ hn']
  have hinj : Function.Injective fun c : S → ℕ ↦ empVec c n := fun c c' h ↦ funext fun y ↦
    Nat.cast_injective ((div_left_inj₀ hn').1 (congrFun h y))
  rw [himg]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    Finset.card_piAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_coe, hS,
    show m + 1 + n - 1 = m + n by omega, add_comm n m, Nat.choose_symm_add]

section Draws

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- The empirical law of `n ≥ 1` draws is almost surely a type. -/
lemma ae_empVec_mem_types [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂μ, empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈
      {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k} := by
  filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω
  refine ⟨empVec_mem_probVecs (by omega) fun j ↦ (hω j).imp fun _ h ↦ h.1, fun y ↦
    ⟨∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0, ?_⟩⟩
  rw [empVec, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]

/-- Every function of the empirical law of `n` draws is measurable: it is a function of the counts,
which are in a countable set. -/
lemma measurable_comp_empVec {β : Type*} [MeasurableSpace β] (hX : ∀ j, Measurable (X j)) (n : ℕ)
    (g : (S → ℝ) → β) :
    Measurable fun ω ↦ g (empVec (fun y : S ↦
      ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n) := by
  have hcnt : Measurable fun ω ↦ fun y : S ↦
      ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0 :=
    measurable_pi_iff.2 fun y ↦ Finset.measurable_sum _ fun j _ ↦
      Measurable.ite ((hX j) (measurableSet_singleton _)) measurable_const measurable_const
  exact (measurable_of_countable fun c : S → ℕ ↦ g (empVec c n)).comp hcnt

/-- **Sum over the types** [INC-P013, proofs of Lemmas `lem:types-source` and `lem:types-dev`]: for
`n ≥ 1` draws from a law `p` on a support of `m + 1` points, if `g(r) e^{-n KL(r, p)} ≤ C` for every
probability vector `r` with `KL(r, p) < ∞`, then `E[g(p̂_n)] ≤ binom(n + m, m) C`. -/
lemma lintegral_comp_empVec_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hS : S.card = m + 1) (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j))
    (hlaw : ∀ j, μ.map (X j) = P) (hind : iIndepFun X μ) (hn : 1 ≤ n) {g : (S → ℝ) → ℝ≥0∞}
    {C : ℝ≥0∞} (hg : ∀ r ∈ probVecs S, vecKL r (lawVec S P) ≠ ∞ →
      g r * ENNReal.ofReal (Real.exp (-(n * (vecKL r (lawVec S P)).toReal))) ≤ C) :
    ∫⁻ ω, g (empVec (fun y : S ↦
        ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n) ∂μ ≤
      ((n + m).choose m : ℝ≥0∞) * C := by
  classical
  obtain ⟨hfin, hcard⟩ := ncard_types (S := S) hS hn
  set F := hfin.toFinset
  have hF : F.card = (n + m).choose m := by rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  set T : Ω → S → ℝ := fun ω ↦
    empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n
  have hE (r : S → ℝ) : MeasurableSet {ω | T ω = r} :=
    measurableSet_setOfPred.2 (measurable_comp_empVec hX n fun r' ↦ r' = r)
  have hpt : ∀ᵐ ω ∂μ, g (T ω) ≤ ∑ r ∈ F, {ω | T ω = r}.indicator (fun _ ↦ g r) ω := by
    filter_upwards [ae_empVec_mem_types hP hX hlaw hn] with ω hω
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun r ↦ {ω | T ω = r}.indicator (fun _ ↦ g r) ω) (fun _ _ ↦ bot_le)
      (hfin.mem_toFinset.2 hω))
    rw [Set.indicator_of_mem (show ω ∈ {ω' | T ω' = T ω} from rfl)]
  have hterm : ∀ r ∈ F, g r * μ {ω | T ω = r} ≤ C := by
    intro r hr
    have hr' : r ∈ probVecs S := (hfin.mem_toFinset.1 hr).1
    have hμ := P002.measure_empVec_eq_le_ereal_exp hP hX hlaw hind n hr'
    by_cases hKL : vecKL r (lawVec S P) = ∞
    · rw [hKL, ENNReal.mul_top (Nat.cast_ne_zero.2 (by omega)), EReal.coe_ennreal_top,
        EReal.neg_top, EReal.exp_bot] at hμ
      rw [show μ {ω | T ω = r} = 0 from le_antisymm hμ bot_le, mul_zero]
      exact bot_le
    · rw [P002.ereal_exp_neg_coe_ennreal_eq (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hKL),
        ENNReal.toReal_mul, ENNReal.toReal_natCast] at hμ
      exact (mul_le_mul_right hμ _).trans (hg r hr' hKL)
  calc ∫⁻ ω, g (T ω) ∂μ
      ≤ ∫⁻ ω, ∑ r ∈ F, {ω | T ω = r}.indicator (fun _ ↦ g r) ω ∂μ := lintegral_mono_ae hpt
    _ = ∑ r ∈ F, g r * μ {ω | T ω = r} := by
        rw [lintegral_finsetSum _ fun r _ ↦ measurable_const.indicator (hE r)]
        simp only [lintegral_indicator_const (hE _)]
    _ ≤ ∑ _r ∈ F, C := Finset.sum_le_sum hterm
    _ = ((n + m).choose m : ℝ≥0∞) * C := by rw [Finset.sum_const, hF, nsmul_eq_mul]

end Draws

/-! ### The generating series -/

/-- [INC-P013, Lemma `lem:types-count`(b)] The generating series of the numbers of types. -/
lemma hasSum_choose_mul_exp (m : ℕ) {b : ℝ} (hb : 0 < b) :
    HasSum (fun n : ℕ ↦ ((n + m).choose m : ℝ) * Real.exp (-(b * n)))
      (1 / (1 - Real.exp (-b)) ^ (m + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) m (r := Real.exp (-b)) (by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by linarith))
  refine h.congr_fun fun n ↦ ?_
  rw [← Real.exp_natCast_mul]
  ring_nf

/-- The sum of the generating series is at least its first term `1`. -/
lemma one_le_one_div_one_sub_exp_pow (m : ℕ) {b : ℝ} (hb : 0 < b) :
    1 ≤ 1 / (1 - Real.exp (-b)) ^ (m + 1) := by
  simpa using le_hasSum (hasSum_choose_mul_exp m hb) 0 fun n _ ↦ by positivity

/-- The generating series without its first term:
`∑_{n ≥ 1} binom(n + m, m) e^{-b n} = 1/(1 - e^{-b})^{m + 1} - 1`, in `[0, ∞]`. -/
lemma tsum_choose_mul_exp (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑' n : ℕ, ((n + 1 + m).choose m : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(b * ((n + 1 : ℕ) : ℝ)))) =
      ENNReal.ofReal (1 / (1 - Real.exp (-b)) ^ (m + 1) - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_choose_mul_exp m hb)
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_self, Nat.cast_one,
    Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) h.summable]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- [INC-P013, Lemma `lem:types-count`(a); Lemma `lem:types-count`(b)] The empirical law of `n`
draws on the grid `S_m` has exactly `binom(n + m, m)` possible values, each of probability at most
`e^{-n KL(r, p)}`, and the generating series of these numbers. -/
theorem types_count {m : ℕ} (hm : 1 ≤ m) :
    (∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {P : Measure ℝ} [IsProbabilityMeasure P], P (↑(unitGrid m) : Set ℝ)ᶜ = 0 →
      ∀ {X : ℕ → Ω → ℝ}, (∀ j, Measurable (X j)) → (∀ j, μ.map (X j) = P) → iIndepFun X μ →
      ∀ {n : ℕ}, 1 ≤ n →
      (∀ᵐ ω ∂μ,
        empVec (fun y : unitGrid m ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈
          {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}) ∧
      {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.Finite ∧
      {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.ncard = (n + m).choose m ∧
      ∀ r ∈ {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k},
        μ {ω | empVec (fun y : unitGrid m ↦
            ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n = r} ≤
          EReal.exp (-(((n : ℝ≥0∞) * vecKL r (lawVec (unitGrid m) P) : ℝ≥0∞) : EReal))) ∧
    ∀ b : ℝ, 0 < b → HasSum (fun n : ℕ ↦ ((n + m).choose m : ℝ) * Real.exp (-(b * n)))
      (1 / (1 - Real.exp (-b)) ^ (m + 1)) :=
  ⟨fun hP _ hX hlaw hind n hn ↦ ⟨ae_empVec_mem_types hP hX hlaw hn,
    (ncard_types (card_unitGrid hm) hn).1, (ncard_types (card_unitGrid hm) hn).2,
    fun _ hr ↦ P002.measure_empVec_eq_le_ereal_exp hP hX hlaw hind n hr.1⟩,
    fun _ hb ↦ hasSum_choose_mul_exp m hb⟩

end Incognita.P013
