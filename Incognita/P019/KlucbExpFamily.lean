/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Analysis.PSeries
public import Incognita.P009.RaisedBoundary
public import Incognita.P019.FamiliesTransfer
public import Incognita.P019.WitnessesFamilies
public import Incognita.StochasticBandits.IndexPolicyRun

/-! # P019, `cor:families`(b): KL-UCB is an optimal box for an exponential family

The bound of [CGMMS13, Theorem 1] at the first order, for every learner that follows the index
`expFamilyIndex ρ ℓ`, whatever the rule on the ties. The proof is the one of LMLExplore's
`KLUCBFam.integral_pullCount_eventually_le`, which is for the level `log (1 + t log² t)` and one
rule on the ties. The level `ℓ` only has to be non-decreasing, with `∑ e^{-ℓ(t)} < ∞` and
`ℓ(t) / log t → 1`: in the underestimation of the better arm, the round `t` costs at most
`e^{-ℓ(t)} / d(μ_b - ε, μ_b)`.

* `integral_pullCount_le_of_isIndexPolicy`: the decomposition of the number of pulls, for an index
  policy with any rule on the ties.
* `expFamilyIndex_eventually_le`: the asymptotic bound.
* `summable_exp_neg_anytimeLevel`, `tendsto_anytimeLevel_div_log`: the level
  `log t + 3 log log t` of [CGMMS13].
* `isOptimalBox_of_eventually_le`: an optimal box from asymptotic bounds on the two instances.
* `isOptimalBox_expFamilyIndex`: KL-UCB is an optimal box on the family, and on its restriction to
  an open interval of parameters.
* `families_exp_family`: the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

section Policy

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {alg : Algorithm Unit α ℝ}

/-- The decomposition of the number of pulls of an arm `a` by an index policy, for every arm `b` and
every threshold `c`. It is LMLExplore's `IndexAlgorithm.integral_pullCount_le_sum_add_sum` for any
rule on the ties. -/
lemma integral_pullCount_le_of_isIndexPolicy {I : (n : ℕ) → Hist Unit α ℝ n → α → EReal}
    (halg : IsIndexPolicy alg I) (hI : ∀ n, Measurable (I n)) (env : Environment Unit α ℝ)
    (a b : α) (c : EReal) (n : ℕ) :
    ∫ ω, (pullCount IT.action a n ω : ℝ) ∂(trajMeasure alg env) ≤
      ∑ t ∈ Finset.range n, (trajMeasure alg env).real
        {ω | I t (history IT.obs IT.action IT.feedback t ω) b ≤ c} +
      ∑ t ∈ Finset.range n, (trajMeasure alg env).real
        {ω | IT.action t ω = a ∧ c < I t (history IT.obs IT.action IT.feedback t ω) a} := by
  rw [LMLExplore.integral_pullCount_eq_sum
    (IT.isAlgEnvSeq_trajMeasure alg env).measurable_action, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ le_trans ?_ (measureReal_union_le _ _)
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_index_le_action_of_isIndexPolicy halg hI env] with ω hω hωt
  have hωt' : IT.action t ω = a := hωt
  rcases le_or_gt (I t (history IT.obs IT.action IT.feedback t ω) b) c with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hωt', h.trans_le (hωt' ▸ hω t b)⟩

open LMLExplore.Bandits in
/-- **KL-UCB for an exponential family, with a general level** [CGMMS13, Theorem 1, at the first
order]. Let the laws of the arms `a` and `b` be in the exponential family of `ρ`, with means
`μ_a < μ_b`. If the level `ℓ` is nonnegative and non-decreasing, `∑ e^{-ℓ(t)} < ∞` and
`ℓ(t) / log t → 1`, every learner that follows the index `expFamilyIndex ρ ℓ` pulls `a` at most
`c log n` times in expectation, for `n` large, for every `c > 1 / d(μ_a, μ_b)`. -/
lemma expFamilyIndex_eventually_le {ρ : Measure ℝ} {ℓ : ℕ → ℝ}
    (halg : IsIndexPolicy alg (expFamilyIndex ρ ℓ)) (hℓ0 : ∀ n, 0 ≤ ℓ n) (hmono : Monotone ℓ)
    (hsum : Summable fun n ↦ Real.exp (-ℓ n))
    (hlim : Tendsto (fun n : ℕ ↦ ℓ n / Real.log n) atTop (𝓝 1))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] {a b : α}
    (ha : ν a ∈ ρ.expFamily id '' interior (integrableExpSet id ρ))
    (hb : ν b ∈ ρ.expFamily id '' interior (integrableExpSet id ρ)) (hab : (ν a)[id] < (ν b)[id])
    {c : ℝ} (hc : (ρ.expFamilyDiv id (ν a)[id] (ν b)[id])⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ c * Real.log n := by
  have hμa := Measure.integral_mem_expFamilyMeans_of_mem_image ha
  have hμb := Measure.integral_mem_expFamilyMeans_of_mem_image hb
  have hρ := Measure.not_ae_eq_const_of_mem_expFamilyMeans hμa hμb hab.ne
  have hdoma := mgfDominatedOn_expFamily_natParam_integral_of_mem_image hρ ha (Set.Ici 0)
  have hdomb := mgfDominatedOn_expFamily_natParam_integral_of_mem_image hρ hb (Set.Iic 0)
  simp only [id_eq] at hμa hμb hab hc hdoma hdomb
  set μa := ∫ x, x ∂(ν a)
  set μb := ∫ x, x ∂(ν b)
  have hM := Measure.isOpen_expFamilyMeans hρ
  have hd0 : 0 < ρ.expFamilyDiv id μa μb := Measure.expFamilyDiv_pos hμa hμb hab.ne
  -- the margin `ε`, by continuity of the divergence
  have h_tendsto : Tendsto (fun ε : ℝ ↦ (μa + ε, μb - ε)) (𝓝[>] 0) (𝓝 (μa, μb)) := by
    have : Continuous fun ε : ℝ ↦ (μa + ε, μb - ε) := by fun_prop
    simpa using (this.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h_div : Tendsto (fun ε : ℝ ↦ (ρ.expFamilyDiv id (μa + ε) (μb - ε))⁻¹) (𝓝[>] 0)
      (𝓝 (ρ.expFamilyDiv id μa μb)⁻¹) :=
    (((Measure.continuousOn_expFamilyDiv hρ).continuousAt
      ((hM.prod hM).mem_nhds ⟨hμa, hμb⟩)).tendsto.comp h_tendsto).inv₀ hd0.ne'
  obtain ⟨ε, ⟨hεa, hεb⟩, hεd, hε, hε2⟩ :=
    ((h_tendsto.eventually ((hM.prod hM).mem_nhds ⟨hμa, hμb⟩)).and
      ((h_div.eventually_lt_const hc).and (Ioo_mem_nhdsGT (half_pos (sub_pos.2 hab))))).exists
  have hd : 0 < ρ.expFamilyDiv id (μb - ε) μb :=
    Measure.expFamilyDiv_pos hεb hμb (by linarith)
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  set D := ρ.expFamilyDiv id (μa + ε) (μb - ε)
  set S := ∑' n, Real.exp (-ℓ n)
  set K := S * (ρ.expFamilyDiv id (μb - ε) μb)⁻¹ + (1 + 1 / ρ.expFamilyDiv id (μa + ε) μa)
  filter_upwards [Real.eventually_lt_mul_log_of_tendsto_div_log
    (Real.tendsto_div_add_div_log hlim D K) hεd] with n hn
  refine (integral_pullCount_le_of_isIndexPolicy halg (measurable_expFamilyIndex ρ ℓ) _ a b
    ((μb - ε : ℝ) : EReal) n).trans (le_trans (add_le_add
      (?_ : _ ≤ S * (ρ.expFamilyDiv id (μb - ε) μb)⁻¹)
      (?_ : _ ≤ 1 + ℓ n / D + 1 / ρ.expFamilyDiv id (μa + ε) μa)) ?_)
  · -- the underestimation of `b`
    calc _ ≤ ∑ t ∈ Finset.range n, Real.exp (-ℓ t) * (ρ.expFamilyDiv id (μb - ε) μb)⁻¹ := by
          refine Finset.sum_le_sum fun t _ ↦ le_trans (le_of_eq ?_)
            ((LMLExplore.Bandits.measureReal_pullCount_ne_zero_and_expFamilyUpper_le_le h b hdomb
              hμb hε hεb (ℓ t) t).trans (mul_le_mul_of_nonneg_left
                (Real.sum_range_exp_neg_mul_le hd t) (Real.exp_pos _).le))
          congr 1
          ext ω
          simp only [expFamilyIndex, ← pullCount_eq_pullCount', ← empMean_eq_empMean',
            Set.mem_ofPred_eq]
          split_ifs with h0 <;> simp [h0, -EReal.coe_sub]
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ fun t _ ↦ (Real.exp_pos _).le)
            (inv_nonneg.2 hd.le)
  · -- the overestimation of `a`
    refine le_trans (Finset.sum_le_sum fun t ht ↦ measureReal_mono ?_)
      (sum_measureReal_action_eq_and_pullCount_eq_zero_or_le_empMean_or_expFamilyRate_le_le h a
        hdoma hμa hε (by linarith) hεa hεb (hℓ0 n) n)
    intro ω hω
    simp only [expFamilyIndex, ← pullCount_eq_pullCount', ← empMean_eq_empMean',
      Set.mem_ofPred_eq] at hω ⊢
    refine ⟨hω.1, ?_⟩
    split_ifs at hω with h0
    · exact Or.inl h0
    · refine Or.inr (Measure.le_or_expFamilyRate_le_of_lt_expFamilyUpper hεb (hω.2.trans_le ?_))
      refine Measure.monotone_expFamilyUpper _ _ _ (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_right (hmono (Finset.mem_range.1 ht).le) (Nat.cast_nonneg _)
  · simp only [K] at hn
    linarith

end Policy

/-! ### The level of [CGMMS13] -/

/-- For `n ≥ 3`, `e^{-f(n)} = 1 / (n log³ n)` for the level `f(n) = log n + 3 log log n`, so the
series converges. -/
lemma summable_exp_neg_anytimeLevel : Summable fun n ↦ Real.exp (-anytimeLevel (-3) 0 0 n) := by
  refine (Real.summable_inv_mul_log_rpow (p := 3) (by norm_num)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, anytimeLevel_neg_three hn, Real.exp_neg,
    Real.exp_add, Real.exp_log hn0, mul_comm (3 : ℝ), Real.exp_mul, Real.exp_log hlog]

/-- The level `log n + 3 log log n` is equivalent to `log n`. -/
lemma tendsto_anytimeLevel_div_log :
    Tendsto (fun n : ℕ ↦ anytimeLevel (-3) 0 0 n / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog).const_mul 3).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hlog.eventually_gt_atTop 0] with n hn hn0
  rw [anytimeLevel_neg_three hn]
  simp only [Function.comp_apply, id_eq]
  field_simp

/-! ### The optimal box -/

/-- Asymptotic bounds on the two instances `(P, Q)` and `(Q, P)` with the constant `1 / d`, where
`𝒦(P, m(Q)) = d ∈ (0, ∞)`, make an optimal box. -/
lemma isOptimalBox_of_eventually_le {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ}
    (h : ∀ P ∈ F, ∀ Q ∈ F, ∀ [IsProbabilityMeasure P] [IsProbabilityMeasure Q], P[id] < Q[id] →
      ∃ d : ℝ, 0 < d ∧ LMLExplore.Bandits.dInf F P Q[id] = ENNReal.ofReal d ∧ ∀ c, d⁻¹ < c →
        (∀ᶠ T : ℕ in atTop, ∫ ω, (pullCount IT.action 0 T ω : ℝ)
          ∂(trajMeasure box (Environment.bandit (pairBandit P Q))) ≤ c * Real.log T) ∧
        ∀ᶠ T : ℕ in atTop, ∫ ω, (pullCount IT.action 1 T ω : ℝ)
          ∂(trajMeasure box (Environment.bandit (pairBandit Q P))) ≤ c * Real.log T) :
    IsOptimalBox F box where
  isLogarithmicBox P hP Q hQ _ _ hPQ := by
    obtain ⟨d, -, -, hd⟩ := h P hP Q hQ hPQ
    have h1 := hd _ (lt_add_one _)
    exact ⟨exists_le_log_of_eventually_le _ _ h1.1, exists_le_log_of_eventually_le _ _ h1.2⟩
  boxRate_le P hP Q hQ _ _ hPQ := by
    obtain ⟨d, hd0, hK, hd⟩ := h P hP Q hQ hPQ
    rw [hK, ← ENNReal.ofReal_inv_of_pos hd0]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (inv_nonneg.2 hd0.le) (NNReal.coe_nonneg δ)]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [(hd (d⁻¹ + δ) (lt_add_of_pos_right _ hδ)).1, eventually_ge_atTop 2]
      with n hn hn2
    exact ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ (Real.log_pos (by exact_mod_cast hn2))).2 hn)

/-- [INC-P019, Corollary `cor:families`(b), and proof of Corollary `cor:ends`] KL-UCB with the level
of [CGMMS13] and any rule on the ties is an optimal box on an exponential family, and on its
restriction to an open interval of parameters. -/
lemma isOptimalBox_expFamilyIndex {ρ : Measure ℝ} [NeZero ρ] {Θ : Set ℝ} (hΘ : IsOpen Θ)
    (hΘ' : Θ.OrdConnected) (hsub : Θ ⊆ integrableExpSet id ρ) {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsIndexPolicy box (expFamilyIndex ρ (anytimeLevel (-3) 0 0))) :
    IsOptimalBox (ρ.expFamily id '' Θ) box := by
  refine isOptimalBox_of_eventually_le fun P hP Q hQ _ _ hPQ ↦ ?_
  have hmem : ρ.expFamily id '' Θ ⊆ ρ.expFamily id '' interior (integrableExpSet id ρ) :=
    Set.image_mono (interior_maximal hsub hΘ)
  have hμP := Measure.integral_mem_expFamilyMeans_of_mem_image (hmem hP)
  have hμQ := Measure.integral_mem_expFamilyMeans_of_mem_image (hmem hQ)
  have hρ := Measure.not_ae_eq_const_of_mem_expFamilyMeans hμP hμQ hPQ.ne
  have hkl := Measure.klDiv_expFamily_natParam hμP hμQ
  rw [Measure.expFamily_natParam_integral_of_mem_image hρ (hmem hP),
    Measure.expFamily_natParam_integral_of_mem_image hρ (hmem hQ)] at hkl
  refine ⟨_, Measure.expFamilyDiv_pos hμP hμQ hPQ.ne,
    (isRegularPair_expFamily hΘ hΘ' hsub hP hQ hPQ).2.trans hkl, fun c hc ↦ ⟨?_, ?_⟩⟩
  · exact expFamilyIndex_eventually_le hbox (fun _ ↦ le_max_left _ _)
      (P009.monotone_anytimeLevel (by norm_num)) summable_exp_neg_anytimeLevel
      tendsto_anytimeLevel_div_log (pairBandit P Q) (a := 0) (b := 1) (hmem hP) (hmem hQ) hPQ hc
  · exact expFamilyIndex_eventually_le hbox (fun _ ↦ le_max_left _ _)
      (P009.monotone_anytimeLevel (by norm_num)) summable_exp_neg_anytimeLevel
      tendsto_anytimeLevel_div_log (pairBandit Q P) (a := 1) (b := 0) (hmem hP) (hmem hQ) hPQ hc

/-- [INC-P019, Corollary `cor:families`(b), with its sentence "In each case"] In a canonical regular
one-parameter exponential family, the pairs `(P, m(Q))` with `m(P) < m(Q)` are regular,
`𝒦_a = KL(ν_a, ν_o)` for every optimal arm `o`, and KL-UCB [CGMMS13] is an optimal box. -/
theorem families_exp_family {ρ : Measure ℝ} [NeZero ρ]
    (hreg : IsOpen (integrableExpSet id ρ)) (_hne : (integrableExpSet id ρ).Nonempty) :
    (∀ P ∈ ρ.expFamily id '' integrableExpSet id ρ, ∀ Q ∈ ρ.expFamily id '' integrableExpSet id ρ,
      P[id] < Q[id] → IsRegularPair (ρ.expFamily id '' integrableExpSet id ρ) P Q[id]) ∧
    (∀ {α : Type*} [Fintype α] [MeasurableSpace α] (ν : Kernel α ℝ),
      ν ∈ productClass (fun _ ↦ ρ.expFamily id '' integrableExpSet id ρ) →
        ∀ a o : α, 0 < gap ν a → gap ν o = 0 →
          LMLExplore.Bandits.dInf (ρ.expFamily id '' integrableExpSet id ρ) (ν a)
            (⨆ b, (ν b)[id]) = klDiv (ν a) (ν o)) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ,
      IsIndexPolicy box (expFamilyIndex ρ (anytimeLevel (-3) 0 0))) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ,
      IsIndexPolicy box (expFamilyIndex ρ (anytimeLevel (-3) 0 0)) →
        IsOptimalBox (ρ.expFamily id '' integrableExpSet id ρ) box := by
  have hconn := (convex_integrableExpSet (X := id) (μ := ρ)).ordConnected
  refine ⟨fun P hP Q hQ hPQ ↦ (isRegularPair_expFamily hreg hconn subset_rfl hP hQ hPQ).1,
    fun ν hν a o ha ho ↦ ?_, families_exp_family_satisfiable.2 ρ,
    fun box hbox ↦ isOptimalBox_expFamilyIndex hreg hconn subset_rfl hbox⟩
  have h1 : (⨆ b, (ν b)[id]) = (ν o)[id] := sub_eq_zero.1 ho
  rw [h1]
  exact (isRegularPair_expFamily hreg hconn subset_rfl (hν a) (hν o)
    (by rw [← h1]; exact sub_pos.1 ha)).2

end Incognita.P019
