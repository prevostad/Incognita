/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.FamiliesTransfer
public import Incognita.P019.GuardGaussian
public import LMLExplore.Probability.LargeDeviations.Chernoff

/-! # P019, `prop:guards`(a): a strong guard for rewards in `[0, 1]`

The classes of [INC-P019, Proposition `prop:guards`] whose laws have exponential moments near `0`,
and which are stable by small exponential tilts, are treated together: the laws on `[0, 1]` here,
and the exponential families in `Incognita/P019/GuardExpFamily.lean`.

* The statistic is `Ψ(y; z) = q(z̄) n (1 + z̄ - ȳ)` if `ȳ < z̄`, and `0` otherwise, for a weight `q`
  (`exists_weightedStatistic`). This is the guard of the paper's case (c). For the laws on `[0, 1]`
  the weight is `q(x) = 1 + log (1 / (1 - x))`: this guard is a little larger than the paper's, and
  it does not need that the samples are in `[0, 1]`.
* (G1) is Chernoff's bound (`exists_measureReal_abs_mean_sub_ge_le`, `detects_weighted`).
* In (G2), `R'` is the exponential tilt of `R` with a small negative parameter
  (`isGuard_weighted`); `exists_reserve` gives the form of (G2) from a bound on the
  log-likelihoods.
* `guard_bounded`: the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- The statistic of the proof of [INC-P019, Proposition `prop:guards`(c)], for a weight `q`:
`q(z̄) n (1 + z̄ - ȳ)` if `ȳ < z̄`, and `0` otherwise. -/
lemma exists_weightedStatistic {q : ℝ → ℝ} (hq : Measurable q) : ∃ Ψ : TwoSampleStatistic,
    ∀ (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ), Ψ n n' y z =
      if (∑ i, y i) / n < (∑ i, z i) / n' then
        (q ((∑ i, z i) / n') * (n * (1 + (∑ i, z i) / n' - (∑ i, y i) / n))).toNNReal else 0 :=
  ⟨⟨fun n n' y z ↦ if (∑ i, y i) / n < (∑ i, z i) / n' then
      (q ((∑ i, z i) / n') * (n * (1 + (∑ i, z i) / n' - (∑ i, y i) / n))).toNNReal else 0,
    fun n n' ↦ Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const⟩, fun _ _ _ _ ↦ rfl⟩

section Concentration

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The mean of the exponential tilt of `P` of parameter `t` tends to `m(P)` as `t → 0`. -/
lemma tendsto_integral_expFamily (h0 : 0 ∈ interior (integrableExpSet id P)) :
    Tendsto (fun t ↦ (P.expFamily id t)[id]) (𝓝 0) (𝓝 P[id]) := by
  have h1 : Tendsto (deriv (cgf id P)) (𝓝 0) (𝓝 P[id]) := by
    have h := (analyticAt_cgf h0).deriv.continuousAt.tendsto
    rwa [deriv_cgf_zero h0, probReal_univ, div_one] at h
  refine h1.congr' ?_
  filter_upwards [isOpen_interior.mem_nhds h0] with t ht
  exact (Measure.integral_expFamily ht).symm

/-- The value at `0` of the tangent of the cumulant generating function at `t` is nonpositive. -/
lemma cgf_le_mul_integral_expFamily {t : ℝ} (h0 : 0 ∈ interior (integrableExpSet id P))
    (ht : t ∈ interior (integrableExpSet id P)) :
    cgf id P t ≤ t * (P.expFamily id t)[id] := by
  have h := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf ht (interior_subset h0)
  rw [cgf_zero, ← Measure.integral_expFamily ht] at h
  linarith

/-- Cramér's rate is positive at every point other than the mean. -/
lemma exists_le_rateFunction (h0 : 0 ∈ interior (integrableExpSet id P)) {x : ℝ}
    (hx : x ≠ P[id]) : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b ≤ LMLExplore.rateFunction id P x := by
  have hlim := tendsto_integral_expFamily h0
  obtain ⟨t, ht, hpos⟩ : ∃ t ∈ interior (integrableExpSet id P),
      0 < t * (x - (P.expFamily id t)[id]) := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((((isOpen_interior.eventually_mem h0).and
        (hlim.eventually (eventually_gt_nhds hlt))).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
      exact ⟨t, h1, mul_pos_of_neg_of_neg h3 (sub_neg.2 h2)⟩
    · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((((isOpen_interior.eventually_mem h0).and
        (hlim.eventually (eventually_lt_nhds hgt))).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      exact ⟨t, h1, mul_pos h3 (sub_pos.2 h2)⟩
  refine ⟨t * x - cgf id P t, ?_, LMLExplore.ofReal_le_rateFunction (interior_subset ht) x⟩
  linarith [cgf_le_mul_integral_expFamily h0 ht]

/-- **Chernoff's bound** for the mean of `n` independent variables of law `P`, when `P` has
exponential moments near `0`: it is at distance at least `δ` of `m(P)` with probability at most
`2 e^{-b n}`, for some `b > 0`. -/
lemma exists_measureReal_abs_mean_sub_ge_le (h0 : 0 ∈ interior (integrableExpSet id P)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → (Measure.pi fun _ : Fin n ↦ P).real
      {y | δ ≤ |(∑ i, y i) / n - P[id]|} ≤ 2 * Real.exp (-(b * n)) := by
  obtain ⟨b₁, hb₁, h₁⟩ := exists_le_rateFunction h0 (x := P[id] + δ) (by linarith)
  obtain ⟨b₂, hb₂, h₂⟩ := exists_le_rateFunction h0 (x := P[id] - δ) (by linarith)
  refine ⟨min b₁ b₂, lt_min hb₁ hb₂, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) (Measure.pi fun _ : Fin n ↦ P) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hident (i : Fin n) : IdentDistrib (fun y : Fin n → ℝ ↦ y i) id
      (Measure.pi fun _ : Fin n ↦ P) P :=
    ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq, Measure.map_id]⟩
  have hint : Integrable id P := integrable_of_mem_interior_integrableExpSet h0
  have hup := hind.measureReal_sum_ge_le_exp_of_le_rateFunction (s := Finset.univ)
    (fun i _ ↦ (hident i).mgfDominatedOn) hint (by linarith) h₁
  have hlo := hind.measureReal_sum_le_le_exp_of_le_rateFunction (s := Finset.univ)
    (fun i _ ↦ (hident i).mgfDominatedOn) hint (by linarith) h₂
  rw [Finset.card_univ, Fintype.card_fin] at hup hlo
  have hsub : {y : Fin n → ℝ | δ ≤ |(∑ i, y i) / n - P[id]|} ⊆
      {y | n * (P[id] + δ) ≤ ∑ i, y i} ∪ {y | ∑ i, y i ≤ n * (P[id] - δ)} := by
    intro y hy
    rcases le_abs'.1 (show δ ≤ |(∑ i, y i) / n - P[id]| from hy) with h | h
    · right
      have h' : (∑ i, y i) / n ≤ P[id] - δ := by linarith
      rw [div_le_iff₀ hn0] at h'
      exact h'.trans_eq (mul_comm _ _)
    · left
      have h' : P[id] + δ ≤ (∑ i, y i) / n := by linarith
      rw [le_div_iff₀ hn0] at h'
      exact (mul_comm _ _).trans_le h'
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul, mul_comm (min b₁ b₂)]
  refine add_le_add (hup.trans ?_) (hlo.trans ?_) <;> gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

end Concentration

/-- **(G1)** for the weighted statistic [INC-P019, proof of Proposition `prop:guards`(c), Step 2]:
the constant can be any number smaller than `q(m(Q)) (1 + m(Q) - m(P))`. -/
lemma detects_weighted {q : ℝ → ℝ} {Ψ : TwoSampleStatistic}
    (hΨ : ∀ (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ), Ψ n n' y z =
      if (∑ i, y i) / n < (∑ i, z i) / n' then
        (q ((∑ i, z i) / n') * (n * (1 + (∑ i, z i) / n' - (∑ i, y i) / n))).toNNReal else 0)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : 0 ∈ interior (integrableExpSet id P)) (hQ : 0 ∈ interior (integrableExpSet id Q))
    (hq : ContinuousAt q Q[id]) (hPQ : P[id] < Q[id]) {c : ℝ} (hc0 : 0 < c)
    (hc : c < q Q[id] * (1 + Q[id] - P[id])) : Ψ.Detects P Q c := by
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 (P[id], Q[id]), x.1 < x.2 ∧ c < q x.2 * (1 + x.2 - x.1) := by
    refine (continuousAt_fst.eventually_lt continuousAt_snd hPQ).and
      (ContinuousAt.eventually_lt continuousAt_const (ContinuousAt.mul ?_ (by fun_prop)) hc)
    exact ContinuousAt.comp (f := Prod.snd) (x := (P[id], Q[id])) hq continuousAt_snd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨b₁, hb₁, h₁⟩ := exists_measureReal_abs_mean_sub_ge_le hP hδ
  obtain ⟨b₂, hb₂, h₂⟩ := exists_measureReal_abs_mean_sub_ge_le hQ hδ
  obtain ⟨C, hC0, hC⟩ := exists_two_mul_exp_neg_le (lt_min hb₁ hb₂)
  refine ⟨hc0, 2 * C, by positivity, fun n n' hn hnn' ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
  have hsub : {x : (Fin n → ℝ) × (Fin n' → ℝ) | (Ψ n n' x.1 x.2 : ℝ) < c * n} ⊆
      {y : Fin n → ℝ | δ ≤ |(∑ i, y i) / n - P[id]|} ×ˢ Set.univ ∪
        Set.univ ×ˢ {z : Fin n' → ℝ | δ ≤ |(∑ i, z i) / n' - Q[id]|} := by
    rintro ⟨y, z⟩ h
    by_contra hout
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
      not_or, not_le] at hout
    have h : (Ψ n n' y z : ℝ) < c * n := h
    obtain ⟨h3, h4⟩ := @hball ((∑ i, y i) / n, (∑ i, z i) / n') (by
      rw [Prod.dist_eq]
      exact max_lt hout.1 hout.2)
    dsimp only at h3 h4
    rw [hΨ, ite_eq_left h3] at h
    have h5 := (Real.le_coe_toNNReal _).trans_lt h
    nlinarith
  have hbd (b : ℝ) (hb : min b₁ b₂ ≤ b) (k : ℕ) (hk : (n : ℝ) ≤ k) :
      2 * Real.exp (-(b * k)) ≤ C * Real.exp (-(n : ℝ) ^ (1 / (2 * C))) := by
    refine le_trans ?_ ((hC n hn).trans ?_)
    · have : 0 ≤ b := (lt_min hb₁ hb₂).le.trans hb
      gcongr
    · gcongr
      linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one, one_mul,
    mul_assoc, two_mul]
  exact add_le_add ((h₁ n hn).trans (hbd _ (min_le_left _ _) n le_rfl))
    ((h₂ n' (hn.trans hnn')).trans (hbd _ (min_le_right _ _) n' hnn))

/-- The form of the bound of **(G2)**: if the samples `z` are in `A` except with probability at most
`L e^{-b n'}`, and if `κ Ψ(y; z) - C ≤ ∑ log f(y_i)` for these `z` whenever `Ψ(y; z) ≠ 0`, then (G2)
holds for some `η`. -/
lemma exists_reserve {Q : Measure ℝ} [IsProbabilityMeasure Q] {Ψ : TwoSampleStatistic} {f : ℝ → ℝ}
    (hf : ∀ y, 0 < f y) {A : ∀ n' : ℕ, Set (Fin n' → ℝ)} (hA : ∀ n', MeasurableSet (A n'))
    {b L κ C : ℝ} (hb : 0 < b) (hL : 0 < L) (hκ : 0 < κ)
    (hQ : ∀ n', 1 ≤ n' → (Measure.pi fun _ : Fin n' ↦ Q).real (A n')ᶜ ≤ L * Real.exp (-(b * n')))
    (h : ∀ n', 1 ≤ n' → ∀ z ∈ A n', ∀ n, 1 ≤ n → ∀ y : Fin n → ℝ, Ψ n n' y z ≠ 0 →
      κ * Ψ n n' y z - C ≤ ∑ i, Real.log (f (y i))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ n' : ℕ, 1 ≤ n' → ∃ A : Set (Fin n' → ℝ), MeasurableSet A ∧
      1 - η⁻¹ * Real.exp (-(η * n')) ≤ (Measure.pi fun _ : Fin n' ↦ Q).real A ∧
      ∀ z ∈ A, ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → ℝ,
        η * Real.exp (η * Ψ n n' y z) ≤ ∏ i, f (y i) ∨ Ψ n n' y z = 0 := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨η, hη0, hη⟩ := exists_between (lt_min h4 (lt_min hb (lt_min (inv_pos.2 hL)
    (lt_min hκ (Real.exp_pos (-C))))))
  simp only [lt_min_iff] at hη
  obtain ⟨hη1, hη2, hη3, hη4, hη5⟩ := hη
  refine ⟨η, hη0, hη1.le, fun n' hn' ↦ ⟨A n', hA n', ?_, fun z hz n hn y ↦ ?_⟩⟩
  · have h1 := hQ n' hn'
    rw [probReal_compl_eq_one_sub (hA n')] at h1
    have h2 : L * Real.exp (-(b * n')) ≤ η⁻¹ * Real.exp (-(η * n')) := by
      gcongr
      exact (le_inv_comm₀ hL hη0).2 hη3.le
    linarith
  · refine (em (Ψ n n' y z = 0)).symm.imp_left fun h0 ↦ ?_
    have h1 := h n' hn' z hz n hn y h0
    calc η * Real.exp (η * Ψ n n' y z) ≤ Real.exp (-C) * Real.exp (κ * Ψ n n' y z) := by gcongr
      _ = Real.exp (κ * Ψ n n' y z - C) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (∑ i, Real.log (f (y i))) := Real.exp_le_exp.2 h1
      _ = ∏ i, f (y i) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hf _)

/-- **The weighted statistic is a guard** for a class of laws with exponential moments near `0`,
stable by small exponential tilts [INC-P019, proof of Proposition `prop:guards`(c), Steps 2
and 4]. -/
lemma isGuard_weighted {F : Set (Measure ℝ)} {q : ℝ → ℝ} {Ψ : TwoSampleStatistic}
    (hΨ : ∀ (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ), Ψ n n' y z =
      if (∑ i, y i) / n < (∑ i, z i) / n' then
        (q ((∑ i, z i) / n') * (n * (1 + (∑ i, z i) / n' - (∑ i, y i) / n))).toNNReal else 0)
    (hF : ∀ P ∈ F, IsProbabilityMeasure P ∧ 0 ∈ interior (integrableExpSet id P))
    (hq : ∀ Q ∈ F, ContinuousAt q Q[id] ∧ 0 < q Q[id])
    (htop : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] → dInf F P Q[id] ≠ ∞)
    (htilt : ∀ R ∈ F, ∀ᶠ t in 𝓝 (0 : ℝ), R.expFamily id t ∈ F) : IsGuard F Ψ := by
  refine ⟨htop, fun P hP Q hQ hPQ ↦ ?_, fun R hR Q hQ hQR ↦ ?_⟩
  · have := (hF P hP).1
    have := (hF Q hQ).1
    obtain ⟨c, hc0, hc⟩ := exists_between
      (mul_pos (hq Q hQ).2 (by linarith : (0 : ℝ) < 1 + Q[id] - P[id]))
    exact ⟨c, detects_weighted hΨ (hF P hP).2 (hF Q hQ).2 (hq Q hQ).1 hPQ hc0 hc⟩
  · have := (hF R hR).1
    have := (hF Q hQ).1
    have h0 := (hF R hR).2
    -- the parameter `t < 0` of the tilt
    obtain ⟨t, ⟨⟨ht, hmem⟩, hmean⟩, ht0⟩ :=
      ((((isOpen_interior.eventually_mem h0).and (htilt R hR)).and
      ((tendsto_integral_expFamily h0).eventually (eventually_gt_nhds hQR))).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
    have ht0 : t < 0 := ht0
    refine ⟨R.expFamily id t, hmem, hmean, fun y ↦ Real.exp (t * y - cgf id R t), by fun_prop,
      fun _ ↦ Real.exp_pos _, ?_, ?_⟩
    · have h := Measure.withDensity_expFamily (interior_subset ht) (interior_subset h0)
      simpa using h.symm
    set r := (R.expFamily id t)[id] with hr
    have hev : ∀ᶠ x in 𝓝 Q[id], q x < q Q[id] + 1 :=
      (hq Q hQ).1.eventually_lt_const (lt_add_one _)
    obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := min δ' ((r - Q[id]) / 2) with hδ
    have hδ0 : 0 < δ := lt_min hδ' (by linarith)
    have hδr : δ ≤ (r - Q[id]) / 2 := min_le_right _ _
    obtain ⟨b, hb, hconc⟩ := exists_measureReal_abs_mean_sub_ge_le (hF Q hQ).2 hδ0
    have hq0 := (hq Q hQ).2
    set κ := -t * min 1 δ / (q Q[id] + 1) with hκ
    have hκ0 : 0 < κ := div_pos (mul_pos (neg_pos.2 ht0) (lt_min one_pos hδ0)) (by linarith)
    have hS (n' : ℕ) : MeasurableSet {z : Fin n' → ℝ | δ ≤ |(∑ i, z i) / n' - Q[id]|} :=
      measurableSet_le measurable_const (by fun_prop)
    refine exists_reserve (Ψ := Ψ) (f := fun y ↦ Real.exp (t * y - cgf id R t)) (C := 0) (L := 2)
      (fun _ ↦ Real.exp_pos _) (fun n' ↦ (hS n').compl) hb two_pos hκ0
      (fun n' hn' ↦ by rw [compl_compl]; exact hconc n' hn') ?_
    intro n' _ z hz n hn y hne
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hz : |(∑ i, z i) / n' - Q[id]| < δ := not_le.1 hz
    rw [hΨ] at hne ⊢
    split_ifs at hne ⊢ with hyz
    · set w := (∑ i, z i) / n'
      set v := (∑ i, y i) / n with hv
      have h1 : q w < q Q[id] + 1 := hball (hz.trans_le (min_le_left _ _))
      have h2 : 0 < q w * (n * (1 + w - v)) := by
        by_contra hle
        exact hne (Real.toNNReal_of_nonpos (not_lt.1 hle))
      have h3 : 0 < n * (1 + w - v) := mul_pos hn0 (by linarith)
      have h4 : min 1 δ * (1 + w - v) ≤ r - v := by
        have h5 : min 1 δ * 1 ≤ δ := by rw [mul_one]; exact min_le_right _ _
        have h6 : min 1 δ * (w - v) ≤ 1 * (w - v) := by
          gcongr
          exact min_le_left _ _
        have h7 := (abs_lt.1 hz).2
        linarith
      have h5 : ∑ i, y i = n * v := by rw [hv]; field_simp
      simp only [Real.log_exp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero, h5]
      rw [Real.coe_toNNReal _ h2.le]
      calc κ * (q w * (n * (1 + w - v))) ≤ κ * ((q Q[id] + 1) * (n * (1 + w - v))) := by gcongr
        _ = n * (-t * (min 1 δ * (1 + w - v))) := by
          rw [hκ]
          field_simp
        _ ≤ n * (-t * (r - v)) := by
          have : 0 ≤ -t := by linarith
          gcongr
        _ ≤ t * (n * v) - n * cgf id R t := by
          have h8 := cgf_le_mul_integral_expFamily h0 ht
          nlinarith
    · exact absurd rfl hne

/-- A guard of `isGuard_weighted` is strong if `𝒦(P, m(Q)) < q(m(Q)) (1 + m(Q) - m(P))`. -/
lemma isStrongGuard_weighted {F : Set (Measure ℝ)} {q : ℝ → ℝ} {Ψ : TwoSampleStatistic}
    (hΨ : ∀ (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ), Ψ n n' y z =
      if (∑ i, y i) / n < (∑ i, z i) / n' then
        (q ((∑ i, z i) / n') * (n * (1 + (∑ i, z i) / n' - (∑ i, y i) / n))).toNNReal else 0)
    (hF : ∀ P ∈ F, IsProbabilityMeasure P ∧ 0 ∈ interior (integrableExpSet id P))
    (hq : ∀ Q ∈ F, ContinuousAt q Q[id] ∧ 0 < q Q[id])
    (htilt : ∀ R ∈ F, ∀ᶠ t in 𝓝 (0 : ℝ), R.expFamily id t ∈ F)
    (hlt : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] →
      dInf F P Q[id] < ENNReal.ofReal (q Q[id] * (1 + Q[id] - P[id]))) : IsStrongGuard F Ψ := by
  refine ⟨isGuard_weighted hΨ hF hq (fun P hP Q hQ h ↦ (hlt P hP Q hQ h).ne_top) htilt,
    fun P hP Q hQ h ↦ ?_⟩
  have := (hF P hP).1
  have := (hF Q hQ).1
  have htop := (hlt P hP Q hQ h).ne_top
  obtain ⟨c, hc1, hc2⟩ := exists_between
    ((ENNReal.lt_ofReal_iff_toReal_lt htop).1 (hlt P hP Q hQ h))
  exact ⟨c, (ENNReal.lt_ofReal_iff_toReal_lt htop).2 hc1, detects_weighted hΨ (hF P hP).2
    (hF Q hQ).2 (hq Q hQ).1 h (ENNReal.toReal_nonneg.trans_lt hc1) hc2⟩

/-- [INC-P019, Proposition `prop:guards`(a), rewards in `[0, 1]`] The class of the laws on `[0, 1]`
with mean smaller than `1` has a strong guard. -/
theorem guard_bounded :
    ∃ Ψ : TwoSampleStatistic, IsStrongGuard {P ∈ unitLaws | P[id] < 1} Ψ := by
  have h0 (P : Measure ℝ) (hP : P ∈ unitLaws) : interior (integrableExpSet id P) = Set.univ := by
    refine LMLExplore.interior_integrableExpSet_eq_univ fun t ↦
      integrable_of_abs_le_of_mem_unitLaws hP (by fun_prop) (Real.exp |t|) fun x hx ↦ ?_
    rw [Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_le.2 ⟨neg_one_lt_zero.le.trans hx.1, hx.2⟩)
  obtain ⟨Ψ, hΨ⟩ := exists_weightedStatistic (q := fun x ↦ 1 - Real.log (1 - x)) (by fun_prop)
  have hlog (Q : Measure ℝ) (hQ : Q ∈ {P ∈ unitLaws | P[id] < 1}) :
      0 < 1 - Q[id] ∧ Real.log (1 - Q[id]) ≤ 0 := by
    have h1 := (integral_id_mem_Icc_of_mem_unitLaws hQ.1).1
    have h2 : 0 < 1 - Q[id] := sub_pos.2 hQ.2
    exact ⟨h2, Real.log_nonpos h2.le (by linarith)⟩
  refine ⟨Ψ, isStrongGuard_weighted (q := fun x ↦ 1 - Real.log (1 - x)) hΨ
    (fun P hP ↦ ⟨hP.1.1, by rw [h0 P hP.1]; trivial⟩)
    (fun Q hQ ↦ ⟨?_, by linarith [(hlog Q hQ).2]⟩) (fun R hR ↦ ?_) fun P hP Q hQ hPQ ↦ ?_⟩
  · exact continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).log (hlog Q hQ).1.ne')
  · have := hR.1.1
    have h1 : 0 ∈ interior (integrableExpSet id R) := by rw [h0 R hR.1]; trivial
    filter_upwards [(tendsto_integral_expFamily h1).eventually (eventually_lt_nhds hR.2)] with t ht
    have ht' : t ∈ integrableExpSet id R := interior_subset (by rw [h0 R hR.1]; trivial)
    exact ⟨⟨Measure.isProbabilityMeasure_expFamily ht',
      (Measure.expFamily_absolutelyContinuous R id t).ae_le hR.1.2⟩, ht⟩
  · refine dInf_mean_lt_lt isLawClass_unitLaws convex_unitLaws
      (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hP.1 hPQ hQ.2 ?_
    obtain ⟨h1, h2⟩ := hlog Q hQ
    obtain ⟨h3, h4⟩ := hlog P hP
    rw [Real.log_div h3.ne' h1.ne']
    nlinarith

end Incognita.P019
