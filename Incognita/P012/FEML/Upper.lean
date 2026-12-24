/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.FEML.Likelihood

/-! # P012, `lem:wrong`, `thm:upper` and `thm:main`(ii)–(iii): the upper bound of `FEML`

* `feml_wrong_decision`: wrong decisions are rare [INC-P012, Lemma `lem:wrong`];
* `feml_count_le`: the counts at the batch ends [INC-P012, Theorem `thm:upper`(i)];
* `feml_limsup_count`, `feml_limsup_regret`, `feml_isConsistent`: the first-order constants and
  the consistency [INC-P012, Theorem `thm:upper`(ii), Theorem `thm:main`(ii)];
* `feml_limsup_lt_sq`: on a finite class the factor `x²` fails [INC-P012, Theorem `thm:main`(iii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Topology Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

/-- From the exponent `S ∈ [0, ∞]` of `lem:mle` to a power of `t_ℓ` [INC-P012, proof of Lemma
`lem:wrong`, Step 4]: if `a ≤ S + κ` with `κ < ∞`, then `e^{-S} ≤ e^κ e^{-a}`. -/
private lemma exp_neg_le_ofReal {S κ : ℝ≥0∞} (hκ : κ ≠ ∞) {a : ℝ}
    (h : ENNReal.ofReal a ≤ S + κ) :
    EReal.exp (-(S : EReal)) ≤ ENNReal.ofReal (Real.exp κ.toReal * Real.exp (-a)) := by
  rcases eq_or_ne S ∞ with rfl | hS
  · simp
  lift S to ℝ≥0 using hS
  lift κ to ℝ≥0 using hκ
  rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.exp_coe, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← ENNReal.coe_add, ENNReal.ofReal_le_coe] at h
  push_cast at h
  rw [ENNReal.coe_toReal]
  linarith

section Wrong

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)} [Nonempty Θ] {M : ℕ}

/-- [INC-P012, proof of Lemma `lem:wrong`, Steps 2 to 4] If `λ ∈ Θ` has another optimal arm than
`θ`, then `P_θ(Lik_{t_ℓ}(λ) ≥ Lik_{t_ℓ}(θ)) ≤ C t_ℓ^{-(1 + ε) x_ℓ}` for large `ℓ`. -/
private lemma exists_measure_likelihood_le (hΘ : IsStructuredClass Θ) (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → ℝ≥0} (hw : IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Grid (Fintype.card α)) (hbdd : BddAbove (Set.range g.ratio)) (θ : Kernel α ℝ)
    [IsMarkovKernel θ] (hθ : θ ∈ Θ) {l : Kernel α ℝ} (hl : l ∈ Θ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ (bestArm θ ≠ bestArm l → ∀ ℓ, L ≤ ℓ →
      trajMeasure (feml eΘ e w ε g) (Environment.bandit θ)
        {ω | FEML.likelihood Θ θ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ) ≤
          FEML.likelihood Θ l (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)} ≤
        ENNReal.ofReal (C * (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ)))) := by
  by_cases hne : bestArm θ = bestArm l
  · exact ⟨0, 0, le_rfl, fun h ↦ absurd hne h⟩
  obtain ⟨s, hs, hcov⟩ := hw θ hθ l hl hne
  have hfin : Θ.Finite := Set.finite_coe_iff.1 (Finite.of_equiv _ eΘ)
  set a : α → ℝ≥0∞ := fun c ↦ chernoffCoeff s (θ c) (l c) with ha
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℕ, r = max (g.t 1 + 1)
    ⌈4 * (1 + ε) * (∑ c, (w c : ℝ)) * ⨆ j, g.ratio j⌉₊ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (1 + ε) * (∑ c, (w c : ℝ)) * g.explorationLevel r₀ +
    2 * Fintype.card α + 1 := ⟨_, rfl⟩
  have hε1 : 0 < 1 + ε := by linarith
  let n : ℕ → α → ℕ := fun ℓ c ↦ ⌈(1 + ε) * w c * g.explorationLevel (g.t ℓ) - c₀⌉₊
  -- the deterministic lower bounds on the counts and `lem:mle`: a bound on the exponent is enough
  suffices h : ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ℓ, L ≤ ℓ →
      EReal.exp (-((∑ c, (n ℓ c : ℝ≥0∞) * a c : ℝ≥0∞) : EReal)) ≤
        ENNReal.ofReal (C * (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ))) by
    obtain ⟨L, C, hC, h⟩ := h
    refine ⟨max L (max (max (r₀ - 1) (g.t 1 + 1)) 1), C, hC, fun _ ℓ hℓ ↦
      le_trans (measure_mono_ae ?_) ((likelihood_ratio_tail hΘ hfin θ hθ hl hs (t := g.t ℓ)
        (by have := g.le_t ℓ; omega) (n ℓ) (feml eΘ e w ε g)).trans (h ℓ (le_of_max_le_left hℓ)))⟩
    filter_upwards [(IT.isAlgEnvSeq_trajMeasure (feml eΘ e w ε g)
      (Environment.bandit θ)).action_ae_all_eq_deterministic] with ω hω hL
    exact ⟨hL, fun c ↦ Nat.ceil_le.2 (feml_tracking hΘ eΘ e hw hε g IT.obs IT.action IT.feedback ω
      hω hbdd hr₀ hc₀ ((le_of_max_le_left (le_of_max_le_right hℓ)).trans (g.le_t ℓ)) c)⟩
  -- the level tends to infinity
  have hlevinf : Tendsto (fun ℓ ↦ g.explorationLevel (g.t ℓ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ g.tendsto_logEnd_atTop
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    refine le_trans ?_ (explorationLevel_t_eq g hℓ).2
    exact le_mul_of_one_le_left (g.logEnd_nonneg ℓ) (g.one_le_ratio ℓ)
  by_cases hinf : ∃ c, w c ≠ 0 ∧ a c = ∞
  · -- an infinite coefficient
    obtain ⟨c, hwc, hac⟩ := hinf
    have hwc' : 0 < (1 + ε) * (w c : ℝ) := mul_pos hε1 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hwc))
    obtain ⟨L, hL⟩ := eventually_atTop.1 ((hlevinf.const_mul_atTop hwc').eventually_gt_atTop c₀)
    refine ⟨L, 0, le_rfl, fun ℓ hℓ ↦ ?_⟩
    have hn : n ℓ c ≠ 0 := (Nat.ceil_pos.2 (sub_pos.2 (hL ℓ hℓ))).ne'
    have hS : ∑ c, (n ℓ c : ℝ≥0∞) * a c = ∞ := by
      refine ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ c, ?_⟩
      rw [hac, ENNReal.mul_top (Nat.cast_ne_zero.2 hn)]
    rw [hS]
    simp
  · -- finite coefficients
    push Not at hinf
    let κ : ℝ≥0∞ := ∑ c, if w c = 0 then 0 else ENNReal.ofReal c₀ * a c
    have hκ : κ ≠ ∞ := ENNReal.sum_ne_top.2 fun c _ ↦ by
      split_ifs with h
      · exact ENNReal.zero_ne_top
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hinf c h)
    refine ⟨2, Real.exp κ.toReal, (Real.exp_pos _).le, fun ℓ hℓ2 ↦ ?_⟩
    have hlev := explorationLevel_nonneg g (g.t ℓ)
    have hS : ENNReal.ofReal ((1 + ε) * g.explorationLevel (g.t ℓ)) ≤
        ∑ c, (n ℓ c : ℝ≥0∞) * a c + κ := by
      calc _ ≤ ENNReal.ofReal ((1 + ε) * g.explorationLevel (g.t ℓ)) *
            ∑ c, (w c : ℝ≥0∞) * a c := le_mul_of_one_le_right' hcov
        _ ≤ _ := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun c _ ↦ ?_
            split_ifs with h
            · simp [h]
            rw [← mul_assoc, ← add_mul]
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
            calc _ = ENNReal.ofReal (((1 + ε) * w c * g.explorationLevel (g.t ℓ) - c₀) + c₀) := by
                  congr 1
                  ring
              _ ≤ _ := ENNReal.ofReal_add_le.trans (by
                  gcongr
                  exact (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans
                    (ENNReal.ofReal_natCast _).le)
    refine (exp_neg_le_ofReal hκ hS).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.rpow_def_of_pos (g.t_pos (by omega)), Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (explorationLevel_t_eq g hℓ2).2 hε1.le
    linarith

end Wrong

/-- [INC-P012, Lemma `lem:wrong`] On a grid with `sup_j x_j < ∞`, for `θ ∈ Θ`, there are `ℓ_0 ≥ 2`
and `c_1 < ∞` such that, under `FEML(w, ε)`, `P_θ(a⋆(θ̂_ℓ) ≠ a⋆(θ)) ≤ c_1 t_ℓ^{-(1 + ε) x_ℓ}` for
every `ℓ ≥ ℓ_0`. -/
theorem feml_wrong_decision {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (hbdd : BddAbove (Set.range g.ratio))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧ ∃ c₁ : ℝ, ∀ ℓ, ℓ₀ ≤ ℓ →
      (Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
          (Learning.Environment.bandit θ)).real
        {ω | Bandits.bestArm (Incognita.BatchedBandits.FEML.mle eΘ
            (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback (g.t ℓ) ω)
            (g.t ℓ) : ProbabilityTheory.Kernel α ℝ) ≠ Bandits.bestArm θ} ≤
        c₁ * (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ)) := by
  have := Fintype.ofEquiv _ eΘ
  choose L C hC hLC using fun l : Θ ↦
    exists_measure_likelihood_le hΘ eΘ e hw hε g hbdd θ hθ l.property
  refine ⟨max 2 (Finset.univ.sup L), le_max_left _ _, ∑ l, C l, fun ℓ hℓ ↦ ?_⟩
  have hpow : 0 ≤ (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Finset.sum_nonneg fun l _ ↦ hC l) hpow) ?_
  let F : Finset Θ := {l : Θ | bestArm θ ≠ bestArm (l : Kernel α ℝ)}
  calc _ ≤ trajMeasure (feml eΘ e w ε g) (Environment.bandit θ) (⋃ l ∈ F,
        {ω | FEML.likelihood Θ θ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ) ≤
          FEML.likelihood Θ l (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)}) := by
        refine measure_mono fun ω hω ↦ Set.mem_iUnion₂.2 ⟨FEML.mle eΘ
          (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ), ?_,
          FEML.likelihood_le_mle eΘ _ _ hθ⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hω⟩
    _ ≤ ∑ l ∈ F, ENNReal.ofReal (C l * (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l hl ↦
          hLC l (Finset.mem_filter.1 hl).2 ℓ
            ((Finset.le_sup (Finset.mem_univ l)).trans (le_of_max_le_right hℓ)))
    _ ≤ ∑ l, ENNReal.ofReal (C l * (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ))) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (hC l) hpow, Finset.sum_mul]

/-- [INC-P012, Theorem `thm:upper`(i)] On every grid with ratio limit `x ∈ [1, ∞)`, for every
`θ ∈ Θ`, there is a constant `c` such that, for every arm `b ≠ a⋆(θ)` and every `ℓ ≥ 2`,
`E_θ[N_b(t_ℓ)] ≤ (1 + ε) w_b max_{2 ≤ i ≤ ℓ} x_i log t_i + c` under `FEML(w, ε)`. -/
theorem feml_count_le {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ∃ c : ℝ, ∀ b, b ≠ Bandits.bestArm θ → ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
            (Learning.Environment.bandit θ)) ≤
        (1 + ε) * w b * (Finset.Icc 2 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ)
          (fun i ↦ g.ratio i * Real.log (g.t i)) + c := by
  obtain ⟨ℓ₀, _, c₁, hc₁⟩ := feml_wrong_decision hΘ eΘ e hw hε g hg.bddAbove_range θ hθ
  set μ := trajMeasure (feml eΘ e w ε g) (Environment.bandit θ) with hμ
  let W : ℕ → Set (ℕ → Round Unit α ℝ) := fun j ↦ {ω | bestArm (FEML.mle eΘ
    (history IT.obs IT.action IT.feedback (g.t j) ω) (g.t j) : Kernel α ℝ) ≠ bestArm θ}
  have hW : ∀ j, MeasurableSet (W j) := fun j ↦
    ((FEML.measurable_bestArm_mle eΘ (g.t j)).comp (IT.measurable_hist (g.t j)))
      (measurableSet_singleton (bestArm θ)).compl
  have hB : ∀ j, 0 ≤ (g.t (j + 1) : ℝ) - g.t j := fun j ↦ sub_nonneg.2 (g.t_le_t (Nat.le_succ j))
  -- the expected cost of the wrong decisions is summable
  have hsum : Summable fun j : ℕ ↦ ((g.t (j + 2) : ℝ) - g.t (j + 1)) * μ.real (W (j + 1)) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_wrong_batches g hx hg hε).mul_left c₁) ?_
    filter_upwards [eventually_ge_atTop ℓ₀] with j hj
    rw [Real.norm_of_nonneg (mul_nonneg (hB (j + 1)) measureReal_nonneg)]
    exact (mul_le_mul_of_nonneg_left (hc₁ (j + 1) (by omega)) (hB (j + 1))).trans_eq (by ring)
  refine ⟨g.t 1 + 1 + ∑' j : ℕ, ((g.t (j + 2) : ℝ) - g.t (j + 1)) * μ.real (W (j + 1)),
    fun b hb ℓ hℓ ↦ ?_⟩
  have hind : ∀ j, Integrable (fun ω ↦ ((g.t (j + 1) : ℝ) - g.t j) *
      (W j).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun j ↦
    ((integrable_const (1 : ℝ)).indicator (hW j)).const_mul _
  have hdec : ∀ᵐ ω ∂μ, (pullCount IT.action b (g.t ℓ) ω : ℝ) ≤
      g.t 1 + 1 + (1 + ε) * w b * g.explorationLevel (g.t ℓ) +
        ∑ j ∈ Finset.Icc 1 (ℓ - 1), ((g.t (j + 1) : ℝ) - g.t j) *
          (W j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [(IT.isAlgEnvSeq_trajMeasure (feml eΘ e w ε g)
      (Environment.bandit θ)).action_ae_all_eq_deterministic] with ω hω
    refine (feml_count_decomposition hΘ eΘ e hw hε g IT.obs IT.action IT.feedback ω hω hℓ hθ
      hb).trans_eq ?_
    simp only [W, Set.indicator_apply, Set.mem_ofPred_eq]
  have hIcc : Finset.Icc 1 (ℓ - 1) = Finset.Ico (0 + 1) (ℓ - 1 + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  refine (integral_mono_ae (integrable_pullCount (fun n ↦ IT.measurable_action n) b _)
    ((integrable_const _).add (integrable_finsetSum _ fun j _ ↦ hind j)) hdec).trans ?_
  rw [integral_add' (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hind j),
    integral_finsetSum _ fun j _ ↦ hind j, hIcc, ← Finset.sum_Ico_add', ← Finset.range_eq_Ico,
    ← (explorationLevel_t_eq g hℓ).1]
  simp only [integral_const_mul, integral_indicator_const _ (hW _), smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_mul]
  have := hsum.sum_le_tsum (Finset.range (ℓ - 1))
    fun j _ ↦ mul_nonneg (hB (j + 1)) measureReal_nonneg
  linarith

/-- A real sequence with `u_ℓ ≤ a lev(t_ℓ) + c` for `ℓ ≥ 2` has `limsup_ℓ u_ℓ / log t_ℓ ≤ a x` on a
grid with ratio limit `x` [INC-P012, proof of Theorem `thm:upper`, Step 3]. -/
private lemma limsup_div_log_le {K : ℕ} (g : Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {u : ℕ → ℝ} {a c : ℝ}
    (hu : ∀ ℓ, 2 ≤ ℓ → u ℓ ≤ a * g.explorationLevel (g.t ℓ) + c) :
    limsup (fun ℓ ↦ ENNReal.ofReal (u ℓ / Real.log (g.t ℓ))) atTop ≤ ENNReal.ofReal (a * x) := by
  have h1 : Tendsto (fun ℓ ↦ a * (g.explorationLevel (g.t ℓ) / Real.log (g.t ℓ)) +
      c / Real.log (g.t ℓ)) atTop (𝓝 (a * x + 0)) :=
    ((tendsto_explorationLevel_div g hx hg).const_mul a).add
      (tendsto_const_nhds.div_atTop g.tendsto_logEnd_atTop)
  rw [add_zero] at h1
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp h1).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  refine ENNReal.ofReal_le_ofReal ?_
  simp only
  rw [mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (hu ℓ hℓ) (Real.log_natCast_nonneg _)

/-- [INC-P012, Theorem `thm:upper`(ii), bound on the counts] On every grid with ratio limit
`x ∈ [1, ∞)`, for every `θ ∈ Θ` and every arm `b ≠ a⋆(θ)`, `FEML(w, ε)` satisfies
`limsup_ℓ E_θ[N_b(t_ℓ)] / log t_ℓ ≤ (1 + ε) x w_b`. -/
theorem feml_limsup_count {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {b : α} (hb : b ≠ Bandits.bestArm θ) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal
        ((∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ≤ ENNReal.ofReal ((1 + ε) * x * w b) := by
  obtain ⟨c, hc⟩ := feml_count_le hΘ eΘ e hw hε g hx hg θ hθ
  rw [mul_right_comm]
  exact limsup_div_log_le g hx hg fun ℓ hℓ ↦ by
    rw [(explorationLevel_t_eq g hℓ).1]
    exact hc b hb ℓ hℓ

/-- [INC-P012, Theorem `thm:upper`(ii), bound on the regret; Theorem `thm:main`(ii), bound on the
regret] On every grid with ratio limit `x ∈ [1, ∞)`, for every `θ ∈ Θ`, `FEML(w, ε)` satisfies
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x c_w(θ)`. -/
theorem feml_limsup_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop ≤
      ENNReal.ofReal ((1 + ε) * x * Incognita.BatchedBandits.allocationCost w θ) := by
  obtain ⟨c, hc⟩ := feml_count_le hΘ eΘ e hw hε g hx hg θ hθ
  rw [mul_right_comm]
  refine limsup_div_log_le g hx hg (c := ∑ b, gap θ b * c) fun ℓ hℓ ↦ ?_
  calc _ ≤ ∑ b, gap θ b * ((1 + ε) * w b * g.explorationLevel (g.t ℓ) + c) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rcases eq_or_ne b (bestArm θ) with rfl | hb
        · simp [gap_bestArm]
        · refine mul_le_mul_of_nonneg_left ?_ gap_nonneg
          rw [(explorationLevel_t_eq g hℓ).1]
          exact hc b hb ℓ hℓ
    _ = _ := by
        rw [allocationCost, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- [INC-P012, Theorem `thm:upper`(ii), consistency; Theorem `thm:main`(ii), consistency] On every
grid with ratio limit `x ∈ [1, ∞)`, `FEML(w, ε)` is consistent at the batch ends on `Θ`. -/
theorem feml_isConsistent {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
      Θ := by
  intro θ hθ _ b hb p hp
  have hb' : b ≠ bestArm θ := by
    rintro rfl
    exact hb.ne' gap_bestArm
  obtain ⟨c, hc⟩ := feml_count_le hΘ eΘ e hw hε g hx hg θ hθ
  have hlog : Tendsto (fun ℓ ↦ Real.log (g.t ℓ) / (g.t ℓ : ℝ) ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop)
  have hlim := ((((tendsto_explorationLevel_div g hx hg).const_mul ((1 + ε) * w b)).add
    (tendsto_const_nhds (x := c).div_atTop g.tendsto_logEnd_atTop)).mul hlog)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun ℓ ↦ div_nonneg
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos (ℓ := ℓ) (by omega)
  have h1 := hc b hb' ℓ hℓ
  rw [← (explorationLevel_t_eq g hℓ).1] at h1
  refine (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (le_of_eq ?_)
  unfold Grid.logEnd
  field_simp

/-- [INC-P012, Theorem `thm:main`(iii), second claim] On every grid with ratio limit
`x ∈ [1, ∞)`, for every `θ ∈ Θ`, if `C(θ) > 0` and `x > (1 + ε) c_w(θ) / C(θ)`, then `FEML(w, ε)` is
consistent at the batch ends on `Θ` and `limsup_ℓ R_θ(t_ℓ) / log t_ℓ < x² C(θ)`. -/
theorem feml_limsup_lt_sq {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hC : 0 < Incognita.BatchedBandits.structuredConstant Θ θ)
    (hxC : ENNReal.ofReal ((1 + ε) * Incognita.BatchedBandits.allocationCost w θ) /
      Incognita.BatchedBandits.structuredConstant Θ θ < ENNReal.ofReal x) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
        Θ ∧
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop <
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  refine ⟨feml_isConsistent hΘ eΘ e hw hε g hx hg,
    (feml_limsup_regret hΘ eΘ e hw hε g hx hg θ hθ).trans_lt ?_⟩
  have hfin : Θ.Finite := Set.finite_coe_iff.1 (Finite.of_equiv _ eΘ)
  have hCtop : structuredConstant Θ θ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (structuredConstant_le_allocationCost hΘ hfin hw hθ)
  have hx0 : 0 < x := by linarith
  rw [ENNReal.div_lt_iff (Or.inl hC.ne') (Or.inl hCtop)] at hxC
  rw [mul_comm (1 + ε) x, mul_assoc x, ENNReal.ofReal_mul hx0.le, sq, ENNReal.ofReal_mul hx0.le,
    mul_assoc]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hx0).ne' ENNReal.ofReal_ne_top hxC

end Incognita.P012
