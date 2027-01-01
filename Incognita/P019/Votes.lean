/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Independence.CountEvents
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Real

/-! # P019, `lem:votes`: votes of independent verdicts

Among `4 m` independent verdicts, each wrong with probability at most `4 κ₀ b e^{-b}`, many wrong
ones are unlikely: `Incognita.P019.votes`. The three bounds come from one union bound
(`measureReal_le_card_filter_le`, at least `ρ` of `n` verdicts are wrong with probability at most
`2^n q^ρ`) and from the computation of its exponents (`exists_exponents`). For the third one the
paper uses Hoeffding's inequality; the union bound gives `e^{-m}`, which is smaller.

`exists_votes_le` states the three bounds for independent events, without measurability: this is the
form used for the duels, whose costs are only almost everywhere measurable in
[INC-P019, Lemma `lem:oneduel`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

namespace Incognita.P019

/-- [INC-P019, proof of Lemma `lem:votes`] Among the independent events `E i`, `i ∈ s`, each of
probability at most `q`, at least `ρ` occur with probability at most `2^#s q^ρ`. -/
private lemma measureReal_le_card_filter_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ι → Set Ω} (h : iIndepSet E P) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hE : ∀ i, P.real (E i) ≤ q) (s : Finset ι) (ρ : ℝ) [∀ ω i, Decidable (ω ∈ E i)] :
    P.real {ω | ρ ≤ #{i ∈ s | ω ∈ E i}} ≤ Real.exp (#s * Real.log 2 + ρ * Real.log q) := by
  classical
  have := h.isProbabilityMeasure
  have h1 : P {ω | ⌈ρ⌉₊ ≤ #{i ∈ s | ω ∈ E i}} ≤ ENNReal.ofReal (2 ^ #s * q ^ ⌈ρ⌉₊) := by
    have h0 := measure_le_card_filter_mem_le h (p := ENNReal.ofReal q) (fun i ↦ ?_) s ⌈ρ⌉₊
    · refine le_trans (le_of_eq ?_) (h0.trans ?_)
      · congr!
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0.le,
        ENNReal.ofReal_pow (by norm_num)]
      gcongr
      rw [ENNReal.ofReal_ofNat]
      exact_mod_cast Nat.choose_le_two_pow #s ⌈ρ⌉₊
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hE i)
  have h2 : P.real {ω | ρ ≤ #{i ∈ s | ω ∈ E i}} ≤ 2 ^ #s * q ^ ⌈ρ⌉₊ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun ω hω ↦ ?_).trans h1)
    exact Nat.ceil_le.2 hω
  refine h2.trans ?_
  rw [Real.exp_add, mul_comm (#s : ℝ), Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  gcongr
  rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (Nat.le_ceil ρ) ?_)
  exact Real.log_nonpos hq0.le hq1

/-- [INC-P019, proof of Lemma `lem:votes`] The exponents of the three union bounds, for
`q = 4 κ₀ b e^{-b}` and `b` large. -/
private lemma exists_exponents {κ₀ : ℝ} (hκ : 1 ≤ κ₀) : ∃ b₀ : ℝ, ∀ b, b₀ ≤ b → 1 ≤ b ∧
    Real.log (4 * κ₀ * b * Real.exp (-b)) ≤ 0 ∧
    ∀ j m : ℝ, 0 ≤ j → 0 ≤ m → (1 + 2 * b ^ (-(1 / 2 : ℝ))) * (j / b) ≤ m →
      m * Real.log 2 + (1 - b ^ (-(1 / 2 : ℝ))) * m * Real.log (4 * κ₀ * b * Real.exp (-b)) ≤
        -((1 + b ^ (-(1 / 2 : ℝ)) / 4) * j) ∧
      4 * m * Real.log 2 + 2 * m * Real.log (4 * κ₀ * b * Real.exp (-b)) ≤ -(3 * j / 2) ∧
      m * Real.log 2 + b ^ (-(1 / 2 : ℝ)) * m * Real.log (4 * κ₀ * b * Real.exp (-b)) ≤ -m := by
  have h1 : ∀ᶠ b : ℝ in atTop, 1 ≤ b ∧ Real.log (4 * κ₀) + Real.log b + 2 ≤ √b / 4 ∧ 5 ≤ √b := by
    have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def
      (show (0 : ℝ) < 1 / 8 by norm_num)
    have h3 := Real.tendsto_sqrt_atTop.eventually_ge_atTop (max 5 (8 * (Real.log (4 * κ₀) + 2)))
    filter_upwards [h2, h3, eventually_ge_atTop 1] with b h2 h3 hb
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg hb),
      Real.norm_of_nonneg (Real.sqrt_nonneg b)] at h2
    have := (le_max_left _ _).trans h3
    have := (le_max_right _ _).trans h3
    exact ⟨hb, by linarith, by linarith⟩
  obtain ⟨b₀, h1⟩ := eventually_atTop.1 h1
  refine ⟨b₀, fun b hb₀ ↦ ?_⟩
  obtain ⟨hb, h2, h3⟩ := h1 b hb₀
  have hL0 : 0 ≤ Real.log (4 * κ₀) + Real.log b :=
    add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hb)
  have hlog : Real.log (4 * κ₀ * b * Real.exp (-b)) = Real.log (4 * κ₀) + Real.log b - b := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
      (by positivity), Real.log_exp]
    ring
  have hx : b ^ (-(1 / 2 : ℝ)) = (√b)⁻¹ := by rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
  have hx0 : 0 < (√b)⁻¹ := by positivity
  have hxs : (√b)⁻¹ * √b = 1 := inv_mul_cancel₀ (by positivity)
  have hss : √b * √b = b := Real.mul_self_sqrt (by linarith)
  have hl2 := Real.log_two_lt_d9
  rw [hlog, hx]
  generalize Real.log (4 * κ₀) + Real.log b = L at *
  generalize (√b)⁻¹ = x at *
  generalize √b = s at *
  have hx5 : 5 * x ≤ 1 := by nlinarith
  have hsb : s = x * b := by rw [← hss, ← mul_assoc, hxs, one_mul]
  refine ⟨hb, by nlinarith, fun j m hj hm hM ↦ ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at hM
  have hmL : m * (L + 2) ≤ m * b * x / 4 := by
    calc m * (L + 2) ≤ m * (s / 4) := mul_le_mul_of_nonneg_left h2 hm
      _ = m * b * x / 4 := by rw [hsb]; ring
  have hxj : 0 ≤ x * j := mul_nonneg hx0.le hj
  have hM0 : 0 ≤ m * b := by positivity
  have hxM : 5 * (m * b * x) ≤ m * b := by nlinarith
  have hl : m * Real.log 2 ≤ m := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h4 : (1 - x) * m * L ≤ m * L := by nlinarith [mul_nonneg hm hL0]
    have h5 : (1 + 2 * x) * j * (1 - 5 / 4 * x) ≤ m * b * (1 - 5 / 4 * x) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith [mul_nonneg hxj (show 0 ≤ 1 - 5 * x by linarith)]
  · nlinarith
  · have h4 : x * m * L ≤ m * (1 / 4) := by
      have : x * L ≤ 1 / 4 := by nlinarith
      nlinarith
    have h5 : x * m * b = m * s := by rw [hsb]; ring
    nlinarith

/-- [INC-P019, Lemma `lem:votes`] The three bounds for `4 m` independent events `{ω | p i ω}`
("the verdict `i` is wrong"), each of probability at most `4 κ₀ b e^{-b}`. -/
lemma exists_votes_le {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀) :
    ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∀ j m : ℕ, (1 + 2 * b ^ (-(1 / 2 : ℝ))) * (j / b) ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ → Ω → Prop}
        [∀ i ω, Decidable (p i ω)], iIndepSet (fun i : Fin (4 * m) ↦ {ω | p i ω}) P →
        (∀ i < 4 * m, P.real {ω | p i ω} ≤ 4 * κ₀ * b * Real.exp (-b)) →
          P.real {ω | (1 - b ^ (-(1 / 2 : ℝ))) * m ≤ #{i ∈ range m | p i ω}} ≤
            Real.exp (-((1 + b ^ (-(1 / 2 : ℝ)) / 4) * j)) ∧
          P.real {ω | 2 * m ≤ #{i ∈ range (4 * m) | p i ω}} ≤ Real.exp (-(3 * j / 2)) ∧
          P.real {ω | b ^ (-(1 / 2 : ℝ)) * m < #{i ∈ range m | p i ω}} ≤
            Real.exp (-(m / (2 * b))) := by
  obtain ⟨b₀, hb₀⟩ := exists_exponents hκ₀
  refine ⟨b₀, fun b hb j m hm Ω _ P p _ hind hp ↦ ?_⟩
  have := hind.isProbabilityMeasure
  obtain ⟨hb1, hlog, hexp⟩ := hb₀ b hb
  obtain ⟨h1, h2, h3⟩ := hexp j m j.cast_nonneg m.cast_nonneg hm
  have hq0 : 0 < 4 * κ₀ * b * Real.exp (-b) := by positivity
  have hq1 := (Real.log_nonpos_iff hq0.le).1 hlog
  -- the count of the first `n` verdicts, as a count over `Fin (4 m)`
  have hcount (n : ℕ) (hn : n ≤ 4 * m) (r : ℕ → Prop) [DecidablePred r] :
      #{i ∈ range n | r i} =
        #((univ.filter fun i : Fin (4 * m) ↦ i.val < n).filter fun i ↦ r i.val) := by
    symm
    refine card_bij (fun i _ ↦ i.val) (fun i hi ↦ by simpa using hi)
      (fun i _ i' _ h ↦ Fin.ext h) fun i hi ↦ ?_
    have hi' : i < n ∧ r i := by simpa using hi
    exact ⟨⟨i, hi'.1.trans_le hn⟩, by simpa using hi', rfl⟩
  have hcard (n : ℕ) (hn : n ≤ 4 * m) : #(univ.filter fun i : Fin (4 * m) ↦ i.val < n) = n := by
    simpa using (hcount n hn fun _ ↦ True).symm
  have hbound (n : ℕ) (hn : n ≤ 4 * m) (ρ : ℝ) :
      P.real {ω | ρ ≤ #{i ∈ range n | p i ω}} ≤
        Real.exp (n * Real.log 2 + ρ * Real.log (4 * κ₀ * b * Real.exp (-b))) := by
    have h := measureReal_le_card_filter_le hind hq0 hq1 (fun i ↦ hp i i.isLt)
      (univ.filter fun i : Fin (4 * m) ↦ i.val < n) ρ
    rw [hcard n hn] at h
    simp only [hcount n hn]
    exact h
  refine ⟨(hbound m (by omega) _).trans (Real.exp_le_exp.2 h1), ?_, ?_⟩
  · refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((hbound (4 * m) le_rfl (2 * m)).trans (Real.exp_le_exp.2 ?_))
    · simp only [Set.mem_ofPred_eq] at hω ⊢
      exact_mod_cast hω
    · push_cast
      exact h2
  · refine (measureReal_mono fun ω hω ↦ ?_).trans ((hbound m (by omega) _).trans
      (Real.exp_le_exp.2 (h3.trans (neg_le_neg ?_))))
    · rw [Set.mem_ofPred_eq] at hω ⊢
      exact hω.le
    · exact div_le_self m.cast_nonneg (by linarith)

/-- Events that depend on independent variables are independent. -/
lemma iIndepSet_preimage {Ω ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {Y : ∀ i, Ω → β i} (h : iIndepFun Y P)
    {S : ∀ i, Set (β i)} (hS : ∀ i, MeasurableSet (S i)) : iIndepSet (fun i ↦ Y i ⁻¹' S i) P := by
  refine (iIndepSet_iff _ _).2 fun s f hf ↦ h.meas_biInter fun i hi ↦ ?_
  refine MeasurableSpace.generateFrom_le (fun t ht ↦ ?_) _ (hf i hi)
  rw [Set.mem_singleton_iff.1 ht]
  exact ⟨S i, hS i, rfl⟩

/-- [INC-P019, Lemma `lem:votes`] For every `κ₀ ≥ 1` there is `b₀ < ∞` with the following property.
Let `b ≥ b₀`, `η = b^{-1/2}`, and let `j ≥ 1` and `m ≥ (1 + 2 η) j / b` be integers. Let `4 m`
independent verdicts be wrong with the same probability `q ≤ 4 κ₀ b e^{-b}`. Then
(i) with probability at most `e^{-(1 + η/4) j}`, at least `(1 - η) m` of the first `m` verdicts are
wrong;
(ii) with probability at most `e^{-3j/2}`, at least `2 m` of the `4 m` verdicts are wrong;
(iii) with probability at most `e^{-m/(2b)}`, more than `η m` of the first `m` verdicts are wrong.
The hypothesis `j ≥ 1` and the measurability of the verdicts are not used. -/
theorem votes {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀) :
    ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∀ η : ℝ, η = b ^ (-(1 / 2 : ℝ)) → ∀ j m : ℕ, 1 ≤ j →
      (1 + 2 * η) * (j / b) ≤ m →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : ℕ → Ω → Bool) (q : ℝ), (∀ i < 4 * m, Measurable (W i)) →
        iIndepFun (fun i : Fin (4 * m) ↦ W i) P → (∀ i < 4 * m, P.real {ω | W i ω = true} = q) →
        q ≤ 4 * κ₀ * b * Real.exp (-b) →
          P.real {ω | (1 - η) * m ≤ #{i ∈ Finset.range m | W i ω = true}} ≤
            Real.exp (-((1 + η / 4) * j)) ∧
          P.real {ω | 2 * m ≤ #{i ∈ Finset.range (4 * m) | W i ω = true}} ≤
            Real.exp (-(3 * j / 2)) ∧
          P.real {ω | η * m < #{i ∈ Finset.range m | W i ω = true}} ≤
            Real.exp (-(m / (2 * b))) := by
  obtain ⟨b₀, hb₀⟩ := exists_votes_le hκ₀
  refine ⟨b₀, fun b hb η hη j m _ hm Ω _ P _ W q _ hW hq hqb ↦ ?_⟩
  subst hη
  exact hb₀ b hb j m hm (p := fun i ω ↦ W i ω = true)
    (iIndepSet_preimage hW fun _ ↦ measurableSet_singleton true) fun i hi ↦ (hq i hi).trans_le hqb

end Incognita.P019
