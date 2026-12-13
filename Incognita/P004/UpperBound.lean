/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Deviations
public import Incognita.P004.Chernoff
public import Incognita.P004.KInf
public import Incognita.P004.KInfEmpirical
public import Incognita.P004.Key
public import Incognita.P007.UCB
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
public import LMLExplore.Bandits.ArrayModel.Basic
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # P004, Theorem `thm:main`: the finite-time bound for IMED

Proof of the frozen statement `Incognita.Statements.P004.imed_pullCount_le` ([INC-P004, Theorem
`thm:main`, finite-time bound]): for `ν ∈ 𝒮^α` with `m⋆ < 1`, an optimal arm `j` with `ν_j ∈ 𝒮_2`,
a suboptimal arm `i`, `δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`, IMED with any tie rule, and `T ≥ 1`,
`E N_i(T) ≤ 1 + log T / (𝒦_i - 2 δ / (1 - m⋆)) + 1 / (1 - exp (-Λ̃_i(δ))) + Γ(ν_j, m⋆ - δ)`.

The proof works in LML's array model (`Bandits.ArrayModel`, `LMLExplore.Bandits.ArrayModel`),
where the rewards of each arm `a` are read in order from the i.i.d. stream `ω.2 · a`, and
transfers the expected pull count back to `trajMeasure` via
`Learning.IsAlgEnvSeq.lintegral_pullCount_eq_arrayMeasure`. The four lemmas of Appendix
`sec:proof-main` are proved in order:

* `lem:decomp` (`pullCount_le_one_add_card_add_card`): after the first `|α|` rounds (in which every
  arm is pulled once), split pulls of `i` according to `m̂⋆(t) ≤ μ` vs `m̂⋆(t) > μ`;
* `lem:sup` and `lem:termA` (`card_filter_bestMean_le_le_iSup_devWeight`): at the last counted
  round `t₀`, `|S_A| ≤ N_i(t₀)` and `log N_i(t₀) ≤ I_i(t₀) ≤ I_j(t₀) ≤ s 𝒦_inf(ν̂_{j,s}, μ) +`
  `log s`, giving `|S_A| ≤ sup_s w_s` and `E |S_A| ≤ Γ(ν_j, μ)`;
* `lem:termB` (`card_filter_lt_bestMean_le`): when `m̂⋆(t) > μ`, a leader has index `≤ log T`,
  forcing `s 𝒦_inf(ν̂_{i,s}, μ) ≤ log T`, and shifting the level to `m⋆` (`kinf_shift`) bounds
  `|S_B| ≤ M_T + ∑_{1 ≤ s < T} 1{𝒦_inf(ν̂_{i,s}, m⋆) ≤ u_i}`;
* `lem:termC` (`sum_measure_dInf_le_le`): `subopt_chernoff` and the geometric sum bound the
  expectation of the deviation sum by `1 / (1 - exp (-Λ̃_i(δ)))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Bandits.ArrayModel
  LMLExplore.Bandits Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P004

/-! ### Empirical laws and measurability -/

/-- The empirical law `s⁻¹ ∑_{l < s} δ_{x_l}` of `s ≥ 1` points at most `1` lies in `𝒮`. -/
lemma empirical_mem_semiBoundedLaws {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ} (hx : ∀ l < s, x l ≤ 1) :
    (s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l) ∈ semiBoundedLaws := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [smul_apply, _root_.sum_apply, smul_eq_mul]
    simp only [measure_univ, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hs0 (ENNReal.natCast_ne_top s)
  · rw [ae_iff, smul_apply, _root_.sum_apply, smul_eq_mul,
      sum_eq_zero fun l hl ↦ ?_, mul_zero]
    rw [show {a : ℝ | ¬a ≤ 1} = (Set.Iic (1 : ℝ))ᶜ by ext; simp,
      Measure.dirac_apply' _ measurableSet_Iic.compl]
    exact Set.indicator_of_notMem (not_not.mpr (hx l (mem_range.mp hl))) _
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hs0)
    exact integrable_finsetSum_measure.mpr fun l _ ↦ integrable_dirac eNorm_lt_top

/-- Under a measure on `ℕ → ℝ` whose coordinates are almost surely at most `1`, the empirical
divergence `x ↦ 𝒦_inf(P̂[x_{1:s}], μ)` is `AEMeasurable` for `s ≥ 1`. -/
lemma aemeasurable_dInf_empirical {Q : Measure (ℕ → ℝ)} {s : ℕ} (hs : 1 ≤ s) (μ : ℝ)
    (hle : ∀ᵐ x ∂Q, ∀ l < s, x l ≤ 1) :
    AEMeasurable (fun x : ℕ → ℝ ↦
        dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ) Q := by
  let clamp : (ℕ → ℝ) → {y : Fin s → ℝ // ∀ l, y l ≤ 1} :=
    fun x ↦ ⟨fun l ↦ min (x l) 1, fun _ ↦ min_le_right _ _⟩
  have hclamp : Measurable clamp :=
    Measurable.subtype_mk (Measurable.of_eval fun l : Fin s ↦
      (measurable_pi_apply (l : ℕ)).min measurable_const)
  refine ((kinf_empirical_measurable hs μ).comp hclamp).aemeasurable.congr ?_
  filter_upwards [hle] with x hx
  simp only [Function.comp_apply, clamp]
  congr 2
  rw [Finset.sum_range]
  exact sum_congr rfl fun l _ ↦ congrArg Measure.dirac (min_eq_left (hx l l.isLt))

/-- Under a measure on `ℕ → ℝ` whose coordinates are almost surely at most `1`, `devWeight μ s` is
`AEMeasurable` for `s ≥ 1`. -/
lemma aemeasurable_devWeight {Q : Measure (ℕ → ℝ)} {s : ℕ} (hs : 1 ≤ s) (μ : ℝ)
    (hle : ∀ᵐ x ∂Q, ∀ l < s, x l ≤ 1) :
    AEMeasurable (devWeight μ s) Q := by
  have hmean : Measurable fun x : ℕ → ℝ ↦ (∑ l ∈ range s, x l) / (s : ℝ) :=
    (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l).div_const _
  have hd := aemeasurable_dInf_empirical hs μ hle
  have hset : MeasurableSet {x : ℕ → ℝ | (∑ l ∈ range s, x l) / (s : ℝ) ≤ μ} :=
    measurableSet_le hmean measurable_const
  have hdev_eq : devWeight μ s =
      {x : ℕ → ℝ | (∑ l ∈ range s, x l) / (s : ℝ) ≤ μ}.indicator
        (fun x ↦ (s : ℝ≥0∞) *
          (fun d : ℝ≥0∞ ↦ if d = ∞ then ∞ else ENNReal.ofReal (Real.exp (s * d.toReal)))
            (dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ)) := by
    ext x
    simp [devWeight, Set.indicator]
  rw [hdev_eq]
  refine (AEMeasurable.const_mul ?_ _).indicator hset
  refine Measurable.comp_aemeasurable
    (g := fun d : ℝ≥0∞ ↦ if d = ∞ then ∞ else ENNReal.ofReal (Real.exp (s * d.toReal))) ?_ hd
  exact Measurable.ite (measurableSet_singleton ∞) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ENNReal.measurable_toReal)))

/-! ### Array-model bridge for IMED -/

section ArrayBridge

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [Nonempty α] [StandardBorelSpace α]

/-- Along an array-model run, `imedProd` over the history of the first `n` rounds equals the
product over the first `N_a(n)` rewards of arm `a` in the reward array. -/
lemma imedProd_hist_eq (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) (a : α) (lam μ : ℝ) (n : ℕ) :
    imedProd n (hist alg ω n) a lam μ =
      ∏ l ∈ range (pullCount (action alg) a n ω), (1 - lam * (ω.2 l a - μ)) := by
  induction n with
  | zero => simp [imedProd]
  | succ n ih =>
    rw [imedProd, Fin.prod_univ_castSucc]
    have hprev : (∏ i : Fin n, if (hist alg ω (n + 1) i.castSucc).action = a then
        1 - lam * ((hist alg ω (n + 1) i.castSucc).feedback - μ) else 1) =
        imedProd n (hist alg ω n) a lam μ := by
      unfold imedProd
      refine prod_congr rfl fun i _ ↦ ?_
      rw [hist_succ, Fin.snoc_castSucc]
    rw [hprev, ih, hist_apply_last]
    by_cases ha : action alg n ω = a
    · simp only [Round.action, Round.feedback, ha, ↓reduceIte, pullCount_add_one, prod_range_succ,
        reward_eq]
    · simp only [Round.action, ha, ↓reduceIte, mul_one, pullCount_eq_pullCount_of_action_ne ha]

/-- Along an array-model run, `empMean'` of arm `a` at round `n` is the average of the first
`N_a(n)` entries of row `a` in the reward array. -/
lemma empMean'_hist_eq (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) (a : α) (n : ℕ) :
    empMean' n (hist alg ω n) a =
      (∑ l ∈ range (pullCount (action alg) a n ω), ω.2 l a) /
        (pullCount (action alg) a n ω : ℝ) := by
  rw [hist_eq_history, ← empMean_eq_empMean' (O := noObs _), empMean, sumRewards_eq]

/-- Along an array-model run whose first `s = N_a(n) ≥ 1` rewards of arm `a` are at most `1`, the
empirical divergence `imedKinf` of IMED equals the primal `𝒦_inf` of the empirical law. -/
lemma imedKinf_hist_eq_dInf (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) {a : α} {n : ℕ}
    (hs : 1 ≤ pullCount (action alg) a n ω)
    (hle : ∀ l < pullCount (action alg) a n ω, ω.2 l a ≤ 1) (μ : ℝ) :
    imedKinf n (hist alg ω n) a μ =
      dInf semiBoundedLaws
        ((pullCount (action alg) a n ω : ℝ≥0∞)⁻¹ •
          ∑ l ∈ range (pullCount (action alg) a n ω), Measure.dirac (ω.2 l a)) μ := by
  set s := pullCount (action alg) a n ω with hs_def
  rcases le_or_gt 1 μ with hμ | hμ
  · rw [imedKinf_of_one_le hμ,
      (kinf_eq_zero_or_top (empirical_mem_semiBoundedLaws hs hle)).2 hμ]
  have h1μ : 0 < 1 - μ := by linarith
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨hDne, hgr⟩ := kinf_empirical_dual hμ hs hle
  set D := dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l a)) μ
  set F : ℝ → ℝ := fun lam ↦ ∏ l ∈ range s, (1 - lam * (ω.2 l a - μ)) with hF
  have hprod : ∀ lam, imedProd n (hist alg ω n) a lam μ = F lam := fun lam ↦
    imedProd_hist_eq alg ω a lam μ n
  simp only [imedKinf, hμ, ↓reduceIte, ← pullCount_action_eq, ← hs_def, hprod]
  refine le_antisymm (iSup_le fun q ↦ ?_) ?_
  · split_ifs with hq
    · have hqIcc : (q : ℝ) ∈ Set.Icc (0 : ℝ) (1 / (1 - μ)) :=
        ⟨hq.1, (le_div_iff₀ h1μ).2 hq.2⟩
      have hFq : F q ≤ Real.exp (s * D.toReal) := hgr.2 ⟨q, hqIcc, rfl⟩
      rw [← ENNReal.ofReal_toReal hDne]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (F q) 0 with hF0 | hF0
      · exact (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by
          exact Finset.prod_nonneg fun l hl ↦ by
            have := hle l (mem_range.1 hl)
            nlinarith [hq.1, hq.2]) (by linarith)) hsR.le).trans ENNReal.toReal_nonneg
      · rw [div_le_iff₀ hsR, mul_comm]
        exact (Real.log_le_log hF0 hFq).trans_eq (Real.log_exp _)
    · exact bot_le
  · -- rational points are dense in `[0, 1/(1-μ)]`
    obtain ⟨lstar, hlstar, hFl⟩ := hgr.1
    refine le_of_forall_lt fun r hr ↦ ?_
    have hDexp : 0 < Real.exp (s * D.toReal) := Real.exp_pos _
    have hcont : ContinuousAt (fun lam : ℝ ↦ ENNReal.ofReal (Real.log (F lam) / s)) lstar := by
      refine ENNReal.continuous_ofReal.continuousAt.comp
        ((ContinuousAt.log ?_ (by rw [hFl]; exact hDexp.ne')).div_const _)
      exact (continuous_finsetProd _ fun l _ ↦ by fun_prop).continuousAt
    have hval : ENNReal.ofReal (Real.log (F lstar) / s) = D := by
      rw [hFl, Real.log_exp, mul_div_cancel_left₀ _ hsR.ne', ENNReal.ofReal_toReal hDne]
    have hr' : r < ENNReal.ofReal (Real.log (F lstar) / s) := by rwa [hval]
    have hmem : ∀ᶠ lam in nhds lstar, r < ENNReal.ofReal (Real.log (F lam) / s) :=
      hcont.eventually (lt_mem_nhds hr')
    have hcl : lstar ∈ closure (Set.Ioo 0 (1 / (1 - μ)) ∩ Set.range ((↑) : ℚ → ℝ)) := by
      have h1 := closure_minimal
        (Dense.open_subset_closure_inter Rat.denseRange_cast
          (isOpen_Ioo (a := (0 : ℝ)) (b := 1 / (1 - μ)))) isClosed_closure
      rw [closure_Ioo (one_div_pos.2 h1μ).ne] at h1
      exact h1 hlstar
    obtain ⟨_, hlam_lt, hlam_Ioo, q, rfl⟩ := mem_closure_iff_nhds.1 hcl _ hmem
    have hq_cond : 0 ≤ (q : ℝ) ∧ (q : ℝ) * (1 - μ) ≤ 1 :=
      ⟨hlam_Ioo.1.le, ((lt_div_iff₀ h1μ).1 hlam_Ioo.2).le⟩
    refine hlam_lt.trans_le (le_trans ?_ (le_iSup _ q))
    simp [hq_cond]

omit [DecidableEq α] [Nonempty α] [StandardBorelSpace α] in
/-- Along almost every array-model run of `alg` on `ν ∈ 𝒮^α`, every entry of the reward array is
at most `1`. -/
lemma ae_rewards_le_one_arrayMeasure [Countable α] {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ∀ a, ν a ∈ semiBoundedLaws) :
    ∀ᵐ ω : ProbSpace α ℝ ∂(arrayMeasure ν), ∀ l a, ω.2 l a ≤ 1 := by
  rw [ae_all_iff]
  intro l
  rw [ae_all_iff]
  intro a
  have hlaw := hasLaw_snd_apply_arrayMeasure ν l a
  exact ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ (hν a).2.1)

/-- Along almost every array-model run of an IMED learner (`IsIMED alg`), the arm pulled at every
round minimizes `imedIndex`. -/
lemma ae_imedIndex_le_arrayMeasure [Countable α] [MeasurableSingletonClass α]
    {alg : Algorithm Unit α ℝ} (halg : IsIMED alg) (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    ∀ᵐ ω : ProbSpace α ℝ ∂(arrayMeasure ν), ∀ n b,
      imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b := by
  have hseq := LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit alg ν
  rw [ae_all_iff]
  intro n
  have h := hseq.hasCondDistrib_action n
  let S : Hist Unit α ℝ n × Unit → Set α :=
    fun x ↦ {a | ∀ b, imedIndex n x.1 a ≤ imedIndex n x.1 b}
  let G : Set ((Hist Unit α ℝ n × Unit) × α) := ⋃ a, {x | a ∈ S x} ×ˢ {a}
  have hG : MeasurableSet G := by
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.prod ?_ (measurableSet_singleton a)
    have : {x | a ∈ S x} = ⋂ b, {x : Hist Unit α ℝ n × Unit |
        imedIndex n x.1 a ≤ imedIndex n x.1 b} := by
      ext x; simp [S]
    rw [this]
    refine MeasurableSet.iInter fun b ↦
      measurableSet_le (f := fun x : Hist Unit α ℝ n × Unit ↦ imedIndex n x.1 a)
        (g := fun x : Hist Unit α ℝ n × Unit ↦ imedIndex n x.1 b) ?_ ?_ <;>
      exact (measurable_imedIndex _).comp measurable_fst
  have h_ae : ∀ᵐ q ∂((arrayMeasure ν).map
      (fun ω ↦ (history (noObs _) (action alg) (reward alg) n ω, ())) ⊗ₘ alg.policy n),
      q ∈ G := by
    refine Measure.ae_compProd_of_ae_ae hG (.of_forall fun x ↦ ?_)
    have h1 : ∀ᵐ y ∂(alg.policy n x), y ∈ S x := by
      rw [ae_iff_measure_eq (MeasurableSet.of_discrete).nullMeasurableSet, measure_univ]
      exact halg n x
    filter_upwards [h1] with y hy
    exact Set.mem_iUnion.mpr ⟨y, ⟨hy, rfl⟩⟩
  rw [← h.map_eq] at h_ae
  filter_upwards [ae_of_ae_map h.aemeasurable h_ae] with ω hω b
  obtain ⟨a, ha, heq⟩ : ∃ a, a ∈ S (history (noObs _) (action alg) (reward alg) n ω, ()) ∧
      a = action alg n ω := by
    obtain ⟨a, ha1, ha2⟩ := Set.mem_iUnion.mp hω
    exact ⟨a, ha1, (Set.mem_singleton_iff.mp ha2).symm⟩
  rw [← hist_eq_history] at ha
  exact heq ▸ ha b

end ArrayBridge

/-! ### Pathwise bounds (Lemmas `lem:decomp`, `lem:sup`, `lem:termA`, `lem:termB`) -/

section Pathwise

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [StandardBorelSpace α] {alg : Algorithm Unit α ℝ} {ω : ProbSpace α ℝ}

/-- If IMED minimizes the index at every round, then in every round `t < |α|` the arm pulled has
not been pulled before. -/
lemma pullCount_action_eq_zero_of_lt_card
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    {t : ℕ} (ht : t < Fintype.card α) :
    pullCount (action alg) (action alg t ω) t ω = 0 := by
  have hsum : ∑ b : α, pullCount (action alg) b t ω < ∑ _b : α, 1 := by
    rw [sum_pullCount, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact ht
  obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt hsum
  have hb0 : pullCount' t (hist alg ω t) b = 0 := by
    rw [← pullCount_action_eq]; omega
  have hle := hω t b
  rw [imedIndex_eq_bot_iff.mpr hb0, le_bot_iff, imedIndex_eq_bot_iff, ← pullCount_action_eq] at hle
  exact hle

/-- During the first `|α|` rounds, each arm is pulled at most once. -/
lemma pullCount_le_one_of_le_card
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (a : α) {n : ℕ} (hn : n ≤ Fintype.card α) :
    pullCount (action alg) a n ω ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases ha : action alg n ω = a
    · have h0 := pullCount_action_eq_zero_of_lt_card hω (by omega : n < Fintype.card α)
      rw [ha] at h0
      simp [pullCount_add_one, ha, h0]
    · rw [pullCount_eq_pullCount_of_action_ne ha]
      exact ih (by omega)

/-- From round `|α|` onwards, every arm has been pulled at least once. -/
lemma one_le_pullCount_of_card_le
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (a : α) {t : ℕ} (ht : Fintype.card α ≤ t) :
    1 ≤ pullCount (action alg) a t ω := by
  refine le_trans ?_ (pullCount_mono (A := action alg) a ht ω)
  by_contra hlt
  have ha0 : pullCount (action alg) a (Fintype.card α) ω = 0 := by omega
  have hsum : ∑ b : α, pullCount (action alg) b (Fintype.card α) ω < ∑ _b : α, 1 := by
    refine Finset.sum_lt_sum (fun b _ ↦ pullCount_le_one_of_le_card hω b le_rfl)
      ⟨a, Finset.mem_univ a, by omega⟩
  rw [sum_pullCount, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  exact lt_irrefl _ hsum

/-- [INC-P004, Lemma `lem:decomp`] On a run where IMED minimizes the index at every round,
`N_i(T) ≤ 1 + |{K ≤ t < T : A_t = i, m̂⋆(t) ≤ μ}| + |{K ≤ t < T : A_t = i, m̂⋆(t) > μ}|`. -/
lemma pullCount_le_one_add_card_add_card
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (i : α) (μ : ℝ) (T : ℕ) :
    pullCount (action alg) i T ω ≤
      1 + ((Ico (Fintype.card α) T).filter fun t ↦
            action alg t ω = i ∧ imedBestMean t (hist alg ω t) ≤ μ).card +
          ((Ico (Fintype.card α) T).filter fun t ↦
            action alg t ω = i ∧ μ < imedBestMean t (hist alg ω t)).card := by
  set K := Fintype.card α
  rcases le_or_gt T K with hTK | hTK
  · exact (pullCount_le_one_of_le_card hω i hTK).trans (by omega)
  have hsplit : range T = range K ∪ Ico K T := by
    ext t; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range K) (Ico K T) := by
    rw [Finset.disjoint_left]; intro t ht; simp only [mem_range, mem_Ico] at ht ⊢; omega
  have hpull : pullCount (action alg) i T ω =
      pullCount (action alg) i K ω +
        ((Ico K T).filter fun t ↦ action alg t ω = i).card := by
    simp only [pullCount, hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  have hpart : ((Ico K T).filter fun t ↦ action alg t ω = i).card =
      ((Ico K T).filter fun t ↦ action alg t ω = i ∧ imedBestMean t (hist alg ω t) ≤ μ).card +
      ((Ico K T).filter fun t ↦ action alg t ω = i ∧ μ < imedBestMean t (hist alg ω t)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp only [mem_filter, mem_union]; grind
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [mem_filter] at ht1 ht2; linarith
  have hK : pullCount (action alg) i K ω ≤ 1 := pullCount_le_one_of_le_card hω i le_rfl
  omega

/-- [INC-P004, Lemmas `lem:sup`(b) and `lem:termA`, pathwise] On a run where IMED minimizes the
index and every reward is at most `1`, the number of rounds `t ∈ [K, T)` where `A_t = i` and
`m̂⋆(t) ≤ μ` is at most `sup_{s ≥ 1} w_s(X_{j,·}; μ)`. -/
lemma card_filter_bestMean_le_le_iSup_devWeight
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (hle1 : ∀ l a, ω.2 l a ≤ 1) (i j : α) (μ : ℝ) (T : ℕ) :
    (((Ico (Fintype.card α) T).filter fun t ↦
        action alg t ω = i ∧ imedBestMean t (hist alg ω t) ≤ μ).card : ℝ≥0∞) ≤
      ⨆ s : ℕ, devWeight μ (s + 1) (fun l ↦ ω.2 l j) := by
  set S := (Ico (Fintype.card α) T).filter fun t ↦
    action alg t ω = i ∧ imedBestMean t (hist alg ω t) ≤ μ
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  set t₀ := S.max' hS
  have ht₀ : t₀ ∈ S := S.max'_mem hS
  have ht₀K : Fintype.card α ≤ t₀ := (mem_Ico.1 (mem_filter.1 ht₀).1).1
  have ht₀A : action alg t₀ ω = i := (mem_filter.1 ht₀).2.1
  have ht₀μ : imedBestMean t₀ (hist alg ω t₀) ≤ μ := (mem_filter.1 ht₀).2.2
  set nᵢ := pullCount (action alg) i t₀ ω with hnᵢ_def
  set s := pullCount (action alg) j t₀ ω with hs_def
  have hnᵢ : 1 ≤ nᵢ := one_le_pullCount_of_card_le hω i ht₀K
  have hs : 1 ≤ s := one_le_pullCount_of_card_le hω j ht₀K
  -- `|S| ≤ N_i(t₀)` since `t ↦ N_i(t)` injects `S` into `Icc 1 (N_i(t₀))`
  have hcard : S.card ≤ nᵢ := by
    have hinj : Set.InjOn (fun t ↦ pullCount (action alg) i t ω) (S : Set ℕ) :=
      (P007.injOn_pullCount (A := action alg) (ω := ω) i T).mono fun t ht ↦ by
        have ht' := mem_filter.1 (Finset.mem_coe.1 ht)
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        exact ⟨(mem_Ico.1 ht'.1).2, ht'.2.1⟩
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card (s := S.image _) (t := Icc 1 nᵢ) fun m hm ↦ ?_).trans (by simp)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hm
    exact mem_Icc.2 ⟨one_le_pullCount_of_card_le hω i (mem_Ico.1 (mem_filter.1 ht).1).1,
      pullCount_mono (A := action alg) i (S.le_max' t ht) ω⟩
  -- Compare indices at `t₀`: `log nᵢ ≤ I_i(t₀) ≤ I_j(t₀) ≤ s 𝒦_inf(P̂_{j,s}, μ) + log s`
  have hle_idx := hω t₀ j
  rw [ht₀A, imedIndex, imedIndex, ← pullCount_action_eq, ← pullCount_action_eq, ← hnᵢ_def,
    ← hs_def] at hle_idx
  simp only [show nᵢ ≠ 0 by omega, show s ≠ 0 by omega, ↓reduceIte] at hle_idx
  have hlow : ((Real.log nᵢ : ℝ) : EReal) ≤
      (((nᵢ : ℝ≥0∞) * imedDiv t₀ (hist alg ω t₀) i : ℝ≥0∞) : EReal) +
        ((Real.log nᵢ : ℝ) : EReal) := by
    simpa using add_le_add (EReal.coe_ennreal_nonneg ((nᵢ : ℝ≥0∞) * imedDiv t₀ (hist alg ω t₀) i))
      (le_refl ((Real.log nᵢ : ℝ) : EReal))
  have hdiv_le : imedDiv t₀ (hist alg ω t₀) j ≤
      dInf semiBoundedLaws
        ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l j)) μ := by
    unfold imedDiv
    split_ifs
    · exact bot_le
    · rw [imedKinf_hist_eq_dInf alg ω hs (fun l _ ↦ hle1 l j)]
      exact kinf_mono (empirical_mem_semiBoundedLaws hs fun l _ ↦ hle1 l j) ht₀μ
  set D := dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l j)) μ
    with hD_def
  have hhigh : (((s : ℝ≥0∞) * imedDiv t₀ (hist alg ω t₀) j : ℝ≥0∞) : EReal) +
        ((Real.log s : ℝ) : EReal) ≤
      (((s : ℝ≥0∞) * D : ℝ≥0∞) : EReal) + ((Real.log s : ℝ) : EReal) := by
    gcongr
  have hlog_le : ((Real.log nᵢ : ℝ) : EReal) ≤
      (((s : ℝ≥0∞) * D : ℝ≥0∞) : EReal) + ((Real.log s : ℝ) : EReal) :=
    hlow.trans (hle_idx.trans hhigh)
  -- `x̄_{j,s} ≤ m̂⋆(t₀) ≤ μ`, so `s` enters `devWeight`
  have hmean : (∑ l ∈ range s, ω.2 l j) / (s : ℝ) ≤ μ := by
    rw [← empMean'_hist_eq]
    exact (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) j).trans ht₀μ
  have hdev : (nᵢ : ℝ≥0∞) ≤ devWeight μ s (fun l ↦ ω.2 l j) := by
    rw [devWeight]
    simp only [hmean, ↓reduceIte, ← hD_def]
    by_cases hD : D = ∞
    · simp only [hD, ↓reduceIte]
      rw [ENNReal.mul_top (by exact_mod_cast (show s ≠ 0 by omega))]
      exact le_top
    · simp only [hD, ↓reduceIte]
      have hmul_ne : (s : ℝ≥0∞) * D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top s) hD
      rw [← ENNReal.ofReal_toReal hmul_ne, EReal.coe_ennreal_ofReal,
        ← EReal.coe_add, EReal.coe_le_coe_iff, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        max_eq_left (mul_nonneg (Nat.cast_nonneg s) ENNReal.toReal_nonneg)]
        at hlog_le
      have hnᵢR : (0 : ℝ) < nᵢ := by exact_mod_cast (show 0 < nᵢ by omega)
      have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hexp : (nᵢ : ℝ) ≤ (s : ℝ) * Real.exp ((s : ℝ) * D.toReal) := by
        calc (nᵢ : ℝ) = Real.exp (Real.log nᵢ) := (Real.exp_log hnᵢR).symm
          _ ≤ Real.exp ((s : ℝ) * D.toReal + Real.log s) := Real.exp_le_exp.2 hlog_le
          _ = Real.exp ((s : ℝ) * D.toReal) * s := by rw [Real.exp_add, Real.exp_log hsR]
          _ = (s : ℝ) * Real.exp ((s : ℝ) * D.toReal) := mul_comm _ _
      calc (nᵢ : ℝ≥0∞) = ENNReal.ofReal (nᵢ : ℝ) := (ENNReal.ofReal_natCast nᵢ).symm
        _ ≤ ENNReal.ofReal ((s : ℝ) * Real.exp ((s : ℝ) * D.toReal)) :=
            ENNReal.ofReal_le_ofReal hexp
        _ = (s : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((s : ℝ) * D.toReal)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg s), ENNReal.ofReal_natCast]
  calc (S.card : ℝ≥0∞) ≤ (nᵢ : ℝ≥0∞) := Nat.cast_le.2 hcard
    _ ≤ devWeight μ s (fun l ↦ ω.2 l j) := hdev
    _ = devWeight μ ((s - 1) + 1) (fun l ↦ ω.2 l j) := by rw [Nat.sub_add_cancel hs]
    _ ≤ ⨆ k : ℕ, devWeight μ (k + 1) (fun l ↦ ω.2 l j) :=
        le_iSup (fun k : ℕ ↦ devWeight μ (k + 1) (fun l ↦ ω.2 l j)) (s - 1)

/-- [INC-P004, proof of Lemma `lem:termB`, Step 1] At a round `t ∈ [K, T)` where `A_t = i` and
`m̂⋆(t) > μ`, arm `i` satisfies `s 𝒦_inf(P̂_{i,s}, μ) ≤ log T` for `s = N_i(t)`. -/
lemma mul_dInf_le_ofReal_log_of_lt_bestMean
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (hle1 : ∀ l a, ω.2 l a ≤ 1) {i : α} {μ : ℝ} {T t : ℕ}
    (htK : Fintype.card α ≤ t) (htT : t < T) (hA : action alg t ω = i)
    (hμ : μ < imedBestMean t (hist alg ω t)) :
    (pullCount (action alg) i t ω : ℝ≥0∞) *
      dInf semiBoundedLaws
        ((pullCount (action alg) i t ω : ℝ≥0∞)⁻¹ •
          ∑ l ∈ range (pullCount (action alg) i t ω), Measure.dirac (ω.2 l i)) μ ≤
      ENNReal.ofReal (Real.log T) := by
  set s := pullCount (action alg) i t ω with hs_def
  have hs : 1 ≤ s := one_le_pullCount_of_card_le hω i htK
  have hP := empirical_mem_semiBoundedLaws hs (fun l _ ↦ hle1 l i)
  -- Pick an empirical leader `a`
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ empMean' t (hist alg ω t) b)
  have ha_pull : 1 ≤ pullCount (action alg) a t ω := one_le_pullCount_of_card_le hω a htK
  have ha_le_T : pullCount (action alg) a t ω ≤ T :=
    (pullCount_le (A := action alg) a t ω).trans htT.le
  have hidx_a : imedIndex t (hist alg ω t) a =
      ((Real.log (pullCount (action alg) a t ω) : ℝ) : EReal) := by
    rw [imedIndex_of_leader, ← pullCount_action_eq]
    · rw [← pullCount_action_eq]; omega
    · exact ha
  have hlog_le : Real.log (pullCount (action alg) a t ω) ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast (show 0 < pullCount (action alg) a t ω by omega))
      (by exact_mod_cast ha_le_T)
  have hidx_i : imedIndex t (hist alg ω t) i ≤ ((Real.log T : ℝ) : EReal) := by
    calc imedIndex t (hist alg ω t) i
        = imedIndex t (hist alg ω t) (action alg t ω) := by rw [hA]
      _ ≤ imedIndex t (hist alg ω t) a := hω t a
      _ = ((Real.log (pullCount (action alg) a t ω) : ℝ) : EReal) := hidx_a
      _ ≤ ((Real.log T : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hlog_le
  by_cases hlead : empMean' t (hist alg ω t) i = imedBestMean t (hist alg ω t)
  · -- Arm `i` is a leader: its empirical mean exceeds `μ`, so `𝒦_inf = 0`
    have hmean_gt : μ < ∫ x, id x ∂((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) := by
      rw [P000.integral_empirical, ← div_eq_inv_mul]
      simp only [id_eq]
      rw [← empMean'_hist_eq, hlead]
      exact hμ
    rw [(kinf_eq_zero_or_top hP).1 (Or.inl hmean_gt), mul_zero]
    exact bot_le
  · -- Arm `i` is not a leader: `D_i(t) = 𝒦_inf(P̂_{i,s}, m̂⋆(t)) ≥ 𝒦_inf(P̂_{i,s}, μ)`
    rw [imedIndex, ← pullCount_action_eq, ← hs_def, imedDiv] at hidx_i
    simp only [show s ≠ 0 by omega, hlead, ↓reduceIte] at hidx_i
    rw [imedKinf_hist_eq_dInf alg ω hs (fun l _ ↦ hle1 l i)] at hidx_i
    have hlog_s : (0 : ℝ) ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs)
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    have hle_er : (((s : ℝ≥0∞) * dInf semiBoundedLaws
        ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) μ : ℝ≥0∞) : EReal) ≤
        ((ENNReal.ofReal (Real.log T) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg hT1)]
      calc (((s : ℝ≥0∞) * dInf semiBoundedLaws
              ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) μ : ℝ≥0∞) : EReal)
          ≤ (((s : ℝ≥0∞) * dInf semiBoundedLaws
              ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i))
              (imedBestMean t (hist alg ω t)) : ℝ≥0∞) : EReal) := by
            gcongr
            exact kinf_mono hP hμ.le
        _ ≤ (((s : ℝ≥0∞) * dInf semiBoundedLaws
              ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i))
              (imedBestMean t (hist alg ω t)) : ℝ≥0∞) : EReal) + ((Real.log s : ℝ) : EReal) := by
            simpa using add_le_add_right (EReal.coe_le_coe_iff.2 hlog_s) _
        _ ≤ ((Real.log T : ℝ) : EReal) := hidx_i
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 hle_er

/-- [INC-P004, Lemma `lem:termB`, pathwise] Bounding the number of rounds `t ∈ [K, T)` with
`A_t = i` and `m̂⋆(t) > m⋆ - δ` by `M_T` plus the count of `s ∈ [1, T)` where
`𝒦_inf(P̂_{i,s}, m⋆) ≤ u_i`. -/
lemma card_filter_lt_bestMean_le
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (hle1 : ∀ l a, ω.2 l a ≤ 1) {i : α} {mStar Kval δ : ℝ}
    (hm : mStar < 1) (hδ : 0 < δ) (hδK : δ < (1 - mStar) * Kval / 2) {T : ℕ} (hT : 1 ≤ T) :
    (((Ico (Fintype.card α) T).filter fun t ↦
        action alg t ω = i ∧ mStar - δ < imedBestMean t (hist alg ω t)).card : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.log T / (Kval - 2 * δ / (1 - mStar))) +
        ∑ s ∈ Ico 1 T,
          ({ω' : ProbSpace α ℝ | ((dInf semiBoundedLaws
            ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω'.2 l i)) mStar : ℝ≥0∞) : EReal) ≤
            ((Kval - δ / (1 - mStar) : ℝ) : EReal)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  have h1m : 0 < 1 - mStar := by linarith
  have hden : 0 < Kval - 2 * δ / (1 - mStar) := by
    have : 2 * δ / (1 - mStar) < Kval := by rw [div_lt_iff₀ h1m]; linarith
    linarith
  have hu_pos : 0 < Kval - δ / (1 - mStar) := by
    have : 0 < δ / (1 - mStar) := div_pos hδ h1m
    have h2 : 2 * δ / (1 - mStar) = 2 * (δ / (1 - mStar)) := mul_div_assoc 2 δ (1 - mStar)
    linarith
  set M_T := Real.log T / (Kval - 2 * δ / (1 - mStar)) with hMT
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hMT0 : 0 ≤ M_T := div_nonneg hlogT hden.le
  set S := (Ico (Fintype.card α) T).filter fun t ↦
    action alg t ω = i ∧ mStar - δ < imedBestMean t (hist alg ω t)
  set A : Finset ℕ := (Ico 1 T).filter fun s : ℕ ↦ (s : ℝ) < M_T
  set B : Finset ℕ := (Ico 1 T).filter fun s : ℕ ↦
    ((dInf semiBoundedLaws
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal) ≤
      ((Kval - δ / (1 - mStar) : ℝ) : EReal)
  -- `t ↦ N_i(t)` injects `S` into `A ∪ B`
  have hsub : S.image (fun t ↦ pullCount (action alg) i t ω) ⊆ A ∪ B := by
    intro s hs_im
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs_im
    have htIco := (mem_filter.1 ht).1
    have htK := (mem_Ico.1 htIco).1
    have htT := (mem_Ico.1 htIco).2
    have hA := (mem_filter.1 ht).2.1
    have hμ := (mem_filter.1 ht).2.2
    have hs1 : 1 ≤ pullCount (action alg) i t ω := one_le_pullCount_of_card_le hω i htK
    have hsT : pullCount (action alg) i t ω < T :=
      (pullCount_le (A := action alg) i t ω).trans_lt htT
    have hsIco : pullCount (action alg) i t ω ∈ Ico 1 T := mem_Ico.2 ⟨hs1, hsT⟩
    rw [mem_union]
    by_cases hlt : (pullCount (action alg) i t ω : ℝ) < M_T
    · exact Or.inl (mem_filter.2 ⟨hsIco, hlt⟩)
    · refine Or.inr (mem_filter.2 ⟨hsIco, ?_⟩)
      push Not at hlt
      set s' := pullCount (action alg) i t ω
      have hs'R : (0 : ℝ) < s' := by exact_mod_cast (show 0 < s' by omega)
      have hmul := mul_dInf_le_ofReal_log_of_lt_bestMean hω hle1 htK htT hA hμ
      have hd_le : dInf semiBoundedLaws
          ((s' : ℝ≥0∞)⁻¹ • ∑ l ∈ range s', Measure.dirac (ω.2 l i)) (mStar - δ) ≤
          ENNReal.ofReal (Real.log T / s') := by
        have hEq : (s' : ℝ≥0∞) * ENNReal.ofReal (Real.log T / s') =
            ENNReal.ofReal (Real.log T) := by
          rw [← ENNReal.ofReal_natCast s', ← ENNReal.ofReal_mul (Nat.cast_nonneg s'),
            mul_div_cancel₀ _ hs'R.ne']
        rw [← hEq] at hmul
        exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast (show s' ≠ 0 by omega))
          (ENNReal.natCast_ne_top s')).1 hmul
      have hP := empirical_mem_semiBoundedLaws hs1 (fun l _ ↦ hle1 l i)
      have hshift := kinf_shift hP (show mStar - δ < mStar by linarith) hm
      have hlog_div : Real.log T / s' ≤ Kval - 2 * δ / (1 - mStar) := by
        rw [div_le_iff₀ hs'R]
        have := (div_le_iff₀ hden).1 hlt
        linarith
      have h2 : 2 * δ / (1 - mStar) = 2 * (δ / (1 - mStar)) := mul_div_assoc 2 δ (1 - mStar)
      have hcomb : dInf semiBoundedLaws
          ((s' : ℝ≥0∞)⁻¹ • ∑ l ∈ range s', Measure.dirac (ω.2 l i)) mStar ≤
          ENNReal.ofReal (Kval - δ / (1 - mStar)) := by
        calc dInf semiBoundedLaws
              ((s' : ℝ≥0∞)⁻¹ • ∑ l ∈ range s', Measure.dirac (ω.2 l i)) mStar
            ≤ dInf semiBoundedLaws
              ((s' : ℝ≥0∞)⁻¹ • ∑ l ∈ range s', Measure.dirac (ω.2 l i)) (mStar - δ) +
              ENNReal.ofReal ((mStar - (mStar - δ)) / (1 - mStar)) :=
              hshift.1.trans hshift.2
          _ ≤ ENNReal.ofReal (Real.log T / s') + ENNReal.ofReal (δ / (1 - mStar)) := by
              rw [sub_sub_cancel]; gcongr
          _ = ENNReal.ofReal (Real.log T / s' + δ / (1 - mStar)) :=
              (ENNReal.ofReal_add (div_nonneg hlogT hs'R.le) (div_nonneg hδ.le h1m.le)).symm
          _ ≤ ENNReal.ofReal (Kval - δ / (1 - mStar)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
      calc ((dInf semiBoundedLaws
              ((s' : ℝ≥0∞)⁻¹ • ∑ l ∈ range s', Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal)
          ≤ ((ENNReal.ofReal (Kval - δ / (1 - mStar)) : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.2 hcomb
        _ = ((Kval - δ / (1 - mStar) : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hu_pos.le]
  -- Bound `|A| ≤ M_T` and `|B| = ∑_{s ∈ Ico 1 T} indicator`
  have hA_card : (A.card : ℝ≥0∞) ≤ ENNReal.ofReal M_T := by
    have hA_sub : A ⊆ Icc 1 (Nat.floor M_T) := fun s hs ↦ by
      have h1 := (mem_Ico.1 (mem_filter.1 hs).1).1
      have h2 := (mem_filter.1 hs).2
      exact mem_Icc.2 ⟨h1, Nat.le_floor h2.le⟩
    calc (A.card : ℝ≥0∞) ≤ ((Icc 1 (Nat.floor M_T)).card : ℝ≥0∞) :=
          Nat.cast_le.2 (Finset.card_le_card hA_sub)
      _ = (Nat.floor M_T : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal (Nat.floor M_T : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal M_T := ENNReal.ofReal_le_ofReal (Nat.floor_le hMT0)
  have hB_card : (B.card : ℝ≥0∞) =
      ∑ s ∈ Ico 1 T,
        ({ω' : ProbSpace α ℝ | ((dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω'.2 l i)) mStar : ℝ≥0∞) : EReal) ≤
          ((Kval - δ / (1 - mStar) : ℝ) : EReal)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hinj : Set.InjOn (fun t ↦ pullCount (action alg) i t ω) (S : Set ℕ) :=
    (P007.injOn_pullCount (A := action alg) (ω := ω) i T).mono fun t ht ↦ by
      have ht' := mem_filter.1 (Finset.mem_coe.1 ht)
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨(mem_Ico.1 ht'.1).2, ht'.2.1⟩
  calc (S.card : ℝ≥0∞) = ((S.image (fun t ↦ pullCount (action alg) i t ω)).card : ℝ≥0∞) := by
        rw [Finset.card_image_of_injOn hinj]
    _ ≤ ((A ∪ B).card : ℝ≥0∞) := Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ (A.card : ℝ≥0∞) + (B.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_union_le A B
    _ ≤ ENNReal.ofReal M_T + _ := by rw [← hB_card]; gcongr

end Pathwise

/-! ### Expectation bounds (Lemmas `lem:termA`, `lem:termC`) and Theorem `thm:main` -/

/-- [INC-P004, Lemma `lem:termC`] Under the array measure `arrayMeasure ν`, the sum over
`1 ≤ s < T` of the deviation probabilities `ℙ(𝒦_inf(P̂_{i,s}, m⋆) ≤ u)` is at most
`1 / (1 - exp (-Λ̃(ν_i, m⋆, u)))`. -/
lemma sum_measure_dInf_le_le {α : Type*} [MeasurableSpace α]
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {i : α} (hνi : ν i ∈ semiBoundedLaws)
    {mStar u : ℝ} (hmi : ∫ x, id x ∂(ν i) < mStar) (hm : mStar < 1)
    (hu : u < (dInf semiBoundedLaws (ν i) mStar).toReal) (T : ℕ) :
    ∑ s ∈ Ico 1 T, arrayMeasure ν
        {ω : ProbSpace α ℝ | ((dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal) ≤
          (u : EReal)} ≤
      ENNReal.ofReal (1 / (1 - Real.exp (-chernoffRate (ν i) mStar u))) := by
  set Λ := chernoffRate (ν i) mStar u with hΛ_def
  have hlaw : ∀ l, HasLaw (fun ω : ProbSpace α ℝ ↦ ω.2 l i) (ν i) (arrayMeasure ν) :=
    fun l ↦ hasLaw_snd_apply_arrayMeasure ν l i
  have hind : iIndepFun (fun l (ω : ProbSpace α ℝ) ↦ ω.2 l i) (arrayMeasure ν) :=
    (iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp
      (show Function.Injective (fun l : ℕ ↦ (l, i)) from fun _ _ h ↦ (Prod.mk.inj h).1)
  have hΛ : 0 < Λ := (subopt_chernoff hνi hlaw hind hmi hm le_rfl).2 u hu
  set q := Real.exp (-Λ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  calc ∑ s ∈ Ico 1 T, arrayMeasure ν
          {ω : ProbSpace α ℝ | ((dInf semiBoundedLaws
            ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal) ≤
            (u : EReal)}
      ≤ ∑ s ∈ Ico 1 T, ENNReal.ofReal (Real.exp (-((s : ℝ) * Λ))) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        exact (subopt_chernoff hνi hlaw hind hmi hm (mem_Ico.1 hs).1).1 u
    _ = ENNReal.ofReal (∑ s ∈ Ico 1 T, Real.exp (-((s : ℝ) * Λ))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (1 / (1 - q)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hterm : ∀ s ∈ Ico 1 T, Real.exp (-((s : ℝ) * Λ)) = q ^ s := fun s _ ↦ by
          rw [hq, ← Real.exp_natCast_mul]; congr 1; ring
        rw [sum_congr rfl hterm]
        exact (geom_sum_Ico_le_of_lt_one hq0 hq1).trans
          (div_le_div_of_nonneg_right (by simpa using hq1.le) (by linarith))

/-- [INC-P004, Theorem `thm:main`, finite-time bound] Let `ν ∈ 𝒮^α` be an instance with `m⋆ < 1`,
`j` an optimal arm with `ν_j ∈ 𝒮_2`, `i` a suboptimal arm, `𝒦_i = 𝒦_inf(ν_i, m⋆)` and
`δ ∈ (0, (1 - m⋆) 𝒦_i / 2)`. Then IMED, with any tie rule, satisfies for every `T ≥ 1`
`E N_i(T) ≤ 1 + log T / (𝒦_i - 2δ/(1 - m⋆)) + 1 / (1 - exp(-Λ̃_i(δ))) + Γ(ν_j, m⋆ - δ)`, where
`Λ̃_i(δ) = Λ̃(ν_i, m⋆, 𝒦_i - δ/(1 - m⋆))`. -/
theorem imed_pullCount_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {j : α} (hj : Bandits.gap ν j = 0)
    (hj2 : ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {i : α} (hi : 0 < Bandits.gap ν i) {δ : ℝ} (hδ : 0 < δ)
    (hδK : δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
      (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤
      1 + Real.log T /
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - 2 * δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))) +
        1 / (1 - Real.exp (-Incognita.StochasticBandits.chernoffRate (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))))) +
        (Incognita.StochasticBandits.devFunctional (ν j)
          ((⨆ a, ∫ x, id x ∂(ν a)) - δ)).toReal := by
  have : Fintype α := Fintype.ofFinite α
  have : DiscreteMeasurableSpace α := inferInstance
  have : StandardBorelSpace α := inferInstance
  set mStar := ⨆ a, ∫ x, id x ∂(ν a)
  set Kval := (dInf semiBoundedLaws (ν i) mStar).toReal
  set u := Kval - δ / (1 - mStar)
  set M_T := Real.log T / (Kval - 2 * δ / (1 - mStar))
  set Λ := chernoffRate (ν i) mStar u
  have hmc := main_constants hν hm hj hj2 hi
  have hΛ : 0 < Λ := (hmc.2.2 δ hδ hδK).1
  have hΓ_lt : devFunctional (ν j) (mStar - δ) < ⊤ := (hmc.2.2 δ hδ hδK).2
  have h1m : 0 < 1 - mStar := by linarith
  have hden : 0 < Kval - 2 * δ / (1 - mStar) := by
    have : 2 * δ / (1 - mStar) < Kval := by rw [div_lt_iff₀ h1m]; linarith
    linarith
  have hMT0 : 0 ≤ M_T := div_nonneg (Real.log_nonneg (by exact_mod_cast hT)) hden.le
  have hC0 : 0 ≤ 1 / (1 - Real.exp (-Λ)) := by
    have : Real.exp (-Λ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg zero_le_one (by linarith)
  -- Transfer expected pull count from `trajMeasure` to `arrayMeasure`
  have htraj_eq : ∫ ω, (pullCount IT.action i T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) =
      (∫⁻ ω, (pullCount (action alg) i T ω : ℝ≥0∞) ∂(arrayMeasure ν)).toReal := by
    have hmeas : Measurable fun ω ↦ (pullCount IT.action i T ω : ℝ) :=
      measurable_from_nat.comp (measurable_pullCount
        (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action i T)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      hmeas.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
    rw [(IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).lintegral_pullCount_eq_arrayMeasure
      alg ν i T]
  -- Pointwise bound in `ℝ≥0∞` along almost every array-model run
  set E : ℕ → Set (ProbSpace α ℝ) := fun s ↦
    {ω | ((dInf semiBoundedLaws
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar : ℝ≥0∞) : EReal) ≤ (u : EReal)}
  have h_ae : ∀ᵐ ω ∂(arrayMeasure ν),
      (pullCount (action alg) i T ω : ℝ≥0∞) ≤
        1 + (⨆ s : ℕ, devWeight (mStar - δ) (s + 1) (fun l ↦ ω.2 l j)) +
          ENNReal.ofReal M_T + ∑ s ∈ Ico 1 T, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    filter_upwards [ae_imedIndex_le_arrayMeasure halg ν,
      ae_rewards_le_one_arrayMeasure hν] with ω hω hle1
    have hdec : (pullCount (action alg) i T ω : ℝ≥0∞) ≤
        1 + (((Ico (Fintype.card α) T).filter fun t ↦
            action alg t ω = i ∧ imedBestMean t (hist alg ω t) ≤ mStar - δ).card : ℝ≥0∞) +
          (((Ico (Fintype.card α) T).filter fun t ↦
            action alg t ω = i ∧ mStar - δ < imedBestMean t (hist alg ω t)).card : ℝ≥0∞) := by
      exact_mod_cast pullCount_le_one_add_card_add_card hω i (mStar - δ) T
    have hA := card_filter_bestMean_le_le_iSup_devWeight hω hle1 i j (mStar - δ) T
    have hB := card_filter_lt_bestMean_le hω hle1 (i := i) hm hδ hδK hT
    calc (pullCount (action alg) i T ω : ℝ≥0∞)
        ≤ 1 + _ + _ := hdec
      _ ≤ 1 + (⨆ s : ℕ, devWeight (mStar - δ) (s + 1) (fun l ↦ ω.2 l j)) +
            (ENNReal.ofReal M_T + ∑ s ∈ Ico 1 T, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
          gcongr
      _ = _ := by rw [← add_assoc]
  -- Term A expectation: `∫⁻ sup_s w_s = Γ(ν_j, m⋆ - δ)`
  have hmp_j : MeasurePreserving (fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l j) (arrayMeasure ν)
      (Measure.infinitePi fun _ : ℕ ↦ ν j) :=
    ⟨by fun_prop, (hasLaw_row_arrayMeasure ν j).map_eq⟩
  have hae_j : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν j), ∀ l, x l ≤ 1 := by
    rw [ae_all_iff]
    intro l
    have hlaw := hasLaw_eval_infinitePi (fun _ : ℕ ↦ ν j) l
    exact ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ (hν j).2.1)
  have hmeas_sup : AEMeasurable (fun x : ℕ → ℝ ↦ ⨆ s : ℕ, devWeight (mStar - δ) (s + 1) x)
      (Measure.infinitePi fun _ : ℕ ↦ ν j) :=
    AEMeasurable.iSup fun s ↦ aemeasurable_devWeight (Nat.succ_pos s) (mStar - δ)
      (hae_j.mono fun x hx l _ ↦ hx l)
  have htermA : ∫⁻ ω, (⨆ s : ℕ, devWeight (mStar - δ) (s + 1) (fun l ↦ ω.2 l j))
      ∂(arrayMeasure ν) = devFunctional (ν j) (mStar - δ) := by
    rw [devFunctional, ← hmp_j.map_eq]
    exact (lintegral_map' (hmp_j.map_eq.symm ▸ hmeas_sup) (by fun_prop)).symm
  -- Term C expectation: each indicator is `AEMeasurable`
  have hmp_i : MeasurePreserving (fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l i) (arrayMeasure ν)
      (Measure.infinitePi fun _ : ℕ ↦ ν i) :=
    ⟨by fun_prop, (hasLaw_row_arrayMeasure ν i).map_eq⟩
  have hae_i : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ν i), ∀ l, x l ≤ 1 := by
    rw [ae_all_iff]
    intro l
    have hlaw := hasLaw_eval_infinitePi (fun _ : ℕ ↦ ν i) l
    exact ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ (hν i).2.1)
  have htermC_ind : ∀ s ∈ Ico 1 T,
      AEMeasurable ((E s).indicator (fun _ ↦ (1 : ℝ≥0∞))) (arrayMeasure ν) ∧
        ∫⁻ ω, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(arrayMeasure ν) =
          arrayMeasure ν (E s) := by
    intro s hs
    have hd_inf : AEMeasurable (fun x : ℕ → ℝ ↦
        dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) mStar)
        (Measure.infinitePi fun _ : ℕ ↦ ν i) :=
      aemeasurable_dInf_empirical (mem_Ico.1 hs).1 mStar (hae_i.mono fun x hx l _ ↦ hx l)
    have hd_arr : AEMeasurable (fun ω : ProbSpace α ℝ ↦
        ((dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l i)) mStar :
          ℝ≥0∞) : EReal)) (arrayMeasure ν) :=
      measurable_coe_ennreal_ereal.comp_aemeasurable
        (hd_inf.comp_quasiMeasurePreserving hmp_i.quasiMeasurePreserving)
    have hEs : NullMeasurableSet (E s) (arrayMeasure ν) :=
      hd_arr.nullMeasurable measurableSet_Iic
    exact ⟨aemeasurable_const.indicator₀ hEs, lintegral_indicator_one₀ hEs⟩
  -- Integrate the pointwise bound in `ℝ≥0∞`
  have hlint : ∫⁻ ω, (pullCount (action alg) i T ω : ℝ≥0∞) ∂(arrayMeasure ν) ≤
      1 + devFunctional (ν j) (mStar - δ) + ENNReal.ofReal M_T +
        ENNReal.ofReal (1 / (1 - Real.exp (-Λ))) := by
    refine (lintegral_mono_ae h_ae).trans ?_
    have hsupm : AEMeasurable (fun ω : ProbSpace α ℝ ↦
        ⨆ s : ℕ, devWeight (mStar - δ) (s + 1) (fun l ↦ ω.2 l j)) (arrayMeasure ν) :=
      hmeas_sup.comp_quasiMeasurePreserving hmp_j.quasiMeasurePreserving
    have hsum_m : AEMeasurable (fun ω : ProbSpace α ℝ ↦
        ∑ s ∈ Ico 1 T, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) (arrayMeasure ν) :=
      Finset.aemeasurable_fun_sum _ fun s hs ↦ (htermC_ind s hs).1
    rw [lintegral_add_right' _ hsum_m, lintegral_add_right' _ aemeasurable_const,
      lintegral_add_right' _ hsupm,
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one, htermA,
      lintegral_finsetSum' _ (fun s hs ↦ (htermC_ind s hs).1)]
    have hsum_eq : ∑ s ∈ Ico 1 T, ∫⁻ ω, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(arrayMeasure ν) =
        ∑ s ∈ Ico 1 T, arrayMeasure ν (E s) :=
      sum_congr rfl fun s hs ↦ (htermC_ind s hs).2
    rw [hsum_eq]
    gcongr
    have hmi : ∫ x, id x ∂(ν i) < mStar := by rw [Bandits.gap] at hi; linarith
    exact sum_measure_dInf_le_le (hν i) hmi hm (sub_lt_self Kval (div_pos hδ h1m)) T
  -- Convert back to `ℝ`
  rw [htraj_eq]
  have hrhs_ne : 1 + devFunctional (ν j) (mStar - δ) + ENNReal.ofReal M_T +
      ENNReal.ofReal (1 / (1 - Real.exp (-Λ))) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hΓ_lt.ne⟩, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩
  refine (ENNReal.toReal_mono hrhs_ne hlint).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, hΓ_lt.ne⟩, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hΓ_lt.ne⟩)
        ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top hΓ_lt.ne,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hMT0, ENNReal.toReal_ofReal hC0]
  ring

end Incognita.P004
