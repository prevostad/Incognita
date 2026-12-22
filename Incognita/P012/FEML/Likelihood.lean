/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.TwoBatchesTight
public import Incognita.P012.Chernoff
public import Incognita.P012.FEML.Run
public import LMLExplore.Data.EReal.BigOperators
public import TauCeti.Analysis.SpecialFunctions.Log.ERealExp

/-! # P012, `lem:mle`: likelihood ratios with random counts

`likelihood_ratio_tail` [INC-P012, Lemma `lem:mle`]: for every learner and `s ∈ [0, 1]`,
`P_θ(Lik_t(λ) ≥ Lik_t(θ), N_c(t) ≥ n_c for every c) ≤ exp(-∑_c n_c Ch_s(θ_c, λ_c))`.

As in the paper, the weight of a round is `g_c(y) e^{Ch_s(θ_c, λ_c)}` with
`g_c = (f_λ / f_θ)^s 1(f_θ > 0, f_λ > 0)`, of integral at most `1` under `θ_c`; the product of the
weights has expectation at most `1` (P000's `lintegral_prod_map_hist_le_one`), and it is at least
`e^{∑_c n_c Ch_s(θ_c, λ_c)}` on the event. The weights are in `[0, ∞]`, with `e^∞ = ∞` and
`0 · ∞ = 0`, so that the arms with an infinite coefficient are not a separate case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

/-- The weight of a round, `e^{Ch_s(P, Q)} (q(y) / p(y))^s 1(p(y) > 0, q(y) > 0)`, has integral at
most `1` under `P` [INC-P012, proof of Lemma `lem:mle`, Step 1]. -/
private lemma lintegral_ratio_rpow_mul_exp_le_one {P Q γ : Measure ℝ} (hP : P ∈ unitLaws)
    (hQ : Q ∈ unitLaws) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) [SigmaFinite γ] (hPγ : P ≪ γ)
    (hQγ : Q ≪ γ) :
    ∫⁻ y, EReal.exp (chernoffCoeff s P Q : EReal) *
      Set.indicator {y | 0 < P.rnDeriv γ y ∧ 0 < Q.rnDeriv γ y}
        (fun y ↦ (Q.rnDeriv γ y / P.rnDeriv γ y) ^ s) y ∂P ≤ 1 := by
  have := hP.1
  have := hQ.1
  have hpm := Measure.measurable_rnDeriv P γ
  have hqm := Measure.measurable_rnDeriv Q γ
  have hPd := Measure.withDensity_rnDeriv_eq _ _ hPγ
  have hQd := Measure.withDensity_rnDeriv_eq _ _ hQγ
  have hptop := Measure.rnDeriv_ne_top P γ
  set p := P.rnDeriv γ
  set q := Q.rnDeriv γ
  have hS : MeasurableSet {y | 0 < p y ∧ 0 < q y} :=
    (measurableSet_lt measurable_const hpm).inter (measurableSet_lt measurable_const hqm)
  have hg : Measurable (Set.indicator {y | 0 < p y ∧ 0 < q y} fun y ↦ (q y / p y) ^ s) :=
    ((hqm.div hpm).pow_const s).indicator hS
  have hint : ∫⁻ y, Set.indicator {y | 0 < p y ∧ 0 < q y} (fun y ↦ (q y / p y) ^ s) y ∂P =
      EReal.exp (-(chernoffCoeff s P Q : EReal)) := by
    rw [← (chernoff_lintegral_eq_exp hP hQ hs γ hpm hqm hPd.symm hQd.symm).1,
      ← lintegral_indicator hS]
    nth_rw 1 [← hPd]
    rw [lintegral_withDensity_eq_lintegral_mul _ hpm hg]
    refine lintegral_congr_ae ?_
    filter_upwards [hptop] with y hy
    by_cases hyS : y ∈ {y | 0 < p y ∧ 0 < q y}
    · simp only [Pi.mul_apply, Set.indicator_of_mem hyS]
      rw [ENNReal.div_rpow_of_nonneg _ _ hs.1, ENNReal.rpow_sub _ _ hyS.1.ne' hy,
        ENNReal.rpow_one, div_eq_mul_inv, div_eq_mul_inv]
      ring
    · simp only [Pi.mul_apply, Set.indicator_of_notMem hyS, mul_zero]
  rw [lintegral_const_mul _ hg, hint, EReal.exp_neg]
  exact ENNReal.mul_inv_le_one _

/-- A property that holds almost surely under the law of every arm holds almost surely at every
round, for the arm pulled and its reward. -/
private lemma ae_forall_action_feedback {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (alg : Algorithm Unit α ℝ) (θ : Kernel α ℝ) [IsMarkovKernel θ]
    {S : α → Set ℝ} (hS : ∀ c, MeasurableSet (S c)) (hmem : ∀ c, ∀ᵐ y ∂(θ c), y ∈ S c) :
    ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit θ)), ∀ n,
      IT.feedback n ω ∈ S (IT.action n ω) := by
  have hA : MeasurableSet {p : α × ℝ | p.2 ∈ S p.1} := by
    have : {p : α × ℝ | p.2 ∈ S p.1} = ⋃ c, {c} ×ˢ S c := by
      ext ⟨c, y⟩
      simp
    rw [this]
    exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod (hS c)
  rw [ae_all_iff]
  intro n
  have h := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit θ)).hasCondDistrib_feedback n
  have hm : MeasurableSet {q : ((Hist Unit α ℝ n × Unit) × α) × ℝ | q.2 ∈ S q.1.2} :=
    (measurable_fst.snd.prodMk measurable_snd) hA
  have h1 : ∀ᵐ q ∂((trajMeasure alg (Environment.bandit θ)).map (fun ω ↦
      (((history IT.obs IT.action IT.feedback n ω, IT.obs n ω), IT.action n ω),
        IT.feedback n ω))), q.2 ∈ S q.1.2 := by
    rw [h.map_eq]
    refine Measure.ae_compProd_of_ae_ae hm (ae_of_all _ fun x ↦ ?_)
    rw [feedback_bandit, Kernel.prodMkLeft_apply]
    exact hmem x.2
  exact ae_of_ae_map (by fun_prop) h1

/-- [INC-P012, Lemma `lem:mle`] For `Θ` finite, `θ, λ ∈ Θ`, `s ∈ [0, 1]`, `n ∈ ℕ^α` and every
learner, `P_θ(Lik_t(λ) ≥ Lik_t(θ), N_c(t) ≥ n_c for every arm c) ≤ exp(-∑_c n_c Ch_s(θ_c, λ_c))`.
The hypotheses `t ≥ 1` and `[Nontrivial α]` are not used (frozen type). -/
@[nolint unusedArguments]
theorem likelihood_ratio_tail {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (hfin : Θ.Finite)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Θ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (_ht : 1 ≤ t) (n : α → ℕ) (alg : Learning.Algorithm Unit α ℝ) :
    Learning.trajMeasure alg (Learning.Environment.bandit θ)
        {ω | Incognita.BatchedBandits.FEML.likelihood Θ θ
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) t ≤
            Incognita.BatchedBandits.FEML.likelihood Θ l
              (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback t ω) t ∧
          ∀ c, n c ≤ Learning.pullCount Learning.IT.action c t ω} ≤
      EReal.exp (-((∑ c, (n c : ENNReal) *
        Incognita.BatchedBandits.chernoffCoeff s (θ c) (l c) : ENNReal) : EReal)) := by
  have := hfin.to_subtype
  have := Fintype.ofFinite Θ
  have hlm : ∀ c, IsProbabilityMeasure (l c) := fun c ↦ ((hΘ.1 hl).1 c).1
  let γ : α → Measure ℝ := fun c ↦ Measure.sum fun θ' : Θ ↦ (θ' : Kernel α ℝ) c
  have hγ : ∀ c, IsFiniteMeasure (γ c) := fun c ↦ by
    have : ∀ θ' : Θ, IsFiniteMeasure ((θ' : Kernel α ℝ) c) := fun θ' ↦
      have := ((hΘ.1 θ'.property).1 c).1
      inferInstance
    simp only [γ, Measure.sum_fintype]
    infer_instance
  have hac : ∀ θ' ∈ Θ, ∀ c, θ' c ≪ γ c := fun θ' h c ↦
    Measure.absolutelyContinuous_sum_right (μs := fun θ' : Θ ↦ (θ' : Kernel α ℝ) c) ⟨θ', h⟩
      Measure.AbsolutelyContinuous.rfl
  let p : α → ℝ → ℝ≥0∞ := fun c ↦ (θ c).rnDeriv (γ c)
  let q : α → ℝ → ℝ≥0∞ := fun c ↦ (l c).rnDeriv (γ c)
  have hpm : ∀ c, Measurable (p c) := fun c ↦ Measure.measurable_rnDeriv _ _
  have hqm : ∀ c, Measurable (q c) := fun c ↦ Measure.measurable_rnDeriv _ _
  let E : α → ℝ≥0∞ := fun c ↦ EReal.exp (chernoffCoeff s (θ c) (l c) : EReal)
  have hE : ∀ c, 1 ≤ E c := fun c ↦ by
    rw [← EReal.exp_zero]
    exact EReal.exp_monotone (EReal.coe_ennreal_nonneg _)
  let v : α → ℝ → ℝ≥0∞ := fun c ↦ Set.indicator {y | 0 < p c y ∧ 0 < q c y}
    (fun y ↦ (q c y / p c y) ^ s)
  have hvm : ∀ c, Measurable (v c) := fun c ↦
    (((hqm c).div (hpm c)).pow_const s).indicator
      ((measurableSet_lt measurable_const (hpm c)).inter
        (measurableSet_lt measurable_const (hqm c)))
  have hw : Measurable fun x : α × ℝ ↦ E x.1 * v x.1 x.2 :=
    measurable_from_prod_countable_right fun c ↦ (hvm c).const_mul (E c)
  -- the product of the weights has expectation at most `1`
  have hM := P000.lintegral_prod_map_hist_le_one alg (Environment.bandit θ)
    (w := fun _ c y ↦ E c * v c y) (fun _ ↦ hw) (fun m z ↦ by
      rw [feedback_bandit, Kernel.prodMkLeft_apply]
      exact lintegral_ratio_rpow_mul_exp_le_one ((hΘ.1 hθ).1 z.2) ((hΘ.1 hl).1 z.2) hs
        (hac θ hθ z.2) (hac l hl z.2)) t
  have hMm : Measurable fun h : Hist Unit α ℝ t ↦
      ∏ i : Fin t, E (h i).action * v (h i).action (h i).feedback :=
    Finset.measurable_prod _ fun i _ ↦ hw.comp
      ((Round.measurable_action.comp (measurable_pi_apply i)).prodMk
        (Round.measurable_feedback.comp (measurable_pi_apply i)))
  rw [lintegral_map hMm (IT.measurable_hist t)] at hM
  -- almost surely the densities along the run are positive and finite
  have hgood : ∀ c, ∀ᵐ y ∂(θ c), y ∈ {y | 0 < p c y ∧ p c y ≠ ∞ ∧ q c y ≠ ∞} := fun c ↦ by
    filter_upwards [Measure.rnDeriv_pos (hac θ hθ c),
      (hac θ hθ c).ae_le (Measure.rnDeriv_ne_top (θ c) (γ c)),
      (hac θ hθ c).ae_le (Measure.rnDeriv_ne_top (l c) (γ c))] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hae := ae_forall_action_feedback alg θ
    (S := fun c ↦ {y | 0 < p c y ∧ p c y ≠ ∞ ∧ q c y ≠ ∞})
    (fun c ↦ (measurableSet_lt measurable_const (hpm c)).inter
      (((hpm c) (measurableSet_singleton ∞).compl).inter
        ((hqm c) (measurableSet_singleton ∞).compl))) hgood
  have hexp : EReal.exp ((∑ c, (n c : ℝ≥0∞) * chernoffCoeff s (θ c) (l c) : ℝ≥0∞) : EReal) =
      ∏ c, E c ^ n c := by
    simp only [E, EReal.coe_ennreal_finsetSum, TauCeti.EReal.exp_sum, EReal.coe_ennreal_mul,
      ENNReal.toEReal_natCast, EReal.exp_nmul]
  rw [EReal.exp_neg, hexp, ENNReal.le_inv_iff_mul_le, mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_lintegral₀
    (hMm.comp (IT.measurable_hist t)).aemeasurable (∏ c, E c ^ n c)).trans hM)
  refine mul_le_mul' le_rfl (measure_mono_ae ?_)
  filter_upwards [hae] with ω hω hmem
  obtain ⟨hL, hn⟩ := hmem
  -- on the event, the product of the weights is large
  rw [likelihood_history _ _ _ _ _ le_rfl, likelihood_history _ _ _ _ _ le_rfl] at hL
  change ∏ i ∈ Finset.range t, (p (IT.action i ω) (IT.feedback i ω)).toReal ≤
    ∏ i ∈ Finset.range t, (q (IT.action i ω) (IT.feedback i ω)).toReal at hL
  rw [← ENNReal.toReal_prod, ← ENNReal.toReal_prod] at hL
  have hPtop : ∏ i ∈ Finset.range t, p (IT.action i ω) (IT.feedback i ω) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ (hω i).2.1
  have hQtop : ∏ i ∈ Finset.range t, q (IT.action i ω) (IT.feedback i ω) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ (hω i).2.2
  have hP0 : ∏ i ∈ Finset.range t, p (IT.action i ω) (IT.feedback i ω) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ (hω i).1.ne'
  rw [ENNReal.toReal_le_toReal hPtop hQtop] at hL
  have hq0 : ∀ i ∈ Finset.range t, q (IT.action i ω) (IT.feedback i ω) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (ne_bot_of_le_ne_bot hP0 hL)
  change ∏ c, E c ^ n c ≤ ∏ i : Fin t, E (IT.action i ω) * v (IT.action i ω) (IT.feedback i ω)
  rw [Fin.prod_univ_eq_prod_range
    (fun i ↦ E (IT.action i ω) * v (IT.action i ω) (IT.feedback i ω)) t, Finset.prod_mul_distrib]
  have hv : 1 ≤ ∏ i ∈ Finset.range t, v (IT.action i ω) (IT.feedback i ω) := by
    have hvi : ∀ i ∈ Finset.range t, v (IT.action i ω) (IT.feedback i ω) =
        (q (IT.action i ω) (IT.feedback i ω) / p (IT.action i ω) (IT.feedback i ω)) ^ s :=
      fun i hi ↦ Set.indicator_of_mem
        (show _ ∈ {y | 0 < p (IT.action i ω) y ∧ 0 < q (IT.action i ω) y} from
          ⟨(hω i).1, pos_iff_ne_zero.2 (hq0 i hi)⟩) _
    rw [Finset.prod_congr rfl hvi, ENNReal.prod_rpow_of_nonneg hs.1]
    refine (ENNReal.one_rpow s).ge.trans (ENNReal.rpow_le_rpow ?_ hs.1)
    simp only [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, ← ENNReal.prod_inv_distrib fun i _ j _ _ ↦ Or.inl (hω i).1.ne',
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPtop), one_mul]
    exact hL
  have hEc : ∏ i ∈ Finset.range t, E (IT.action i ω) =
      ∏ c, E c ^ pullCount IT.action c t ω := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun i ↦ IT.action i ω) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const]
    rfl
  rw [hEc]
  exact (Finset.prod_le_prod fun c _ ↦ pow_le_pow_right₀ (hE c) (hn c)).trans
    (le_mul_of_one_le_right' hv)

end Incognita.P012
