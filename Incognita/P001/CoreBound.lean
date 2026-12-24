/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BoundsValue
public import Incognita.P001.ScreenRun
public import Incognita.P001.ScreenSurvivors
public import Incognita.P001.TransferDiscretization
public import Incognita.P001.VarianceEstimate

/-! # P001, `thm:u-upper`, Step 4: the core on the good event

* `virtual_law`: the law of `X + √w G` has the mean of `X`, the variance `Var X + w` and a bounded
  fourth moment.
* `abs_mean_virtualArm_sub_le`, `iSup_sub_iSup_virtualArm_le`: after Stage 1 the virtual arms are
  within `5ρ_N + 3D` of the reference mean, and one of them is `2D`-optimal.
* `abs_variance_add_garble_sub_one_le`: the garbled variances are within `η σ̄²` of `σ̄²`.
* `exists_core_policy`: a continuous batched policy whose discretization has regret at most
  `σ̄ √T (V_K + 2ε)` on the instances with local parameters in a box and variances near `σ̄²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

/-- **The virtual rewards** [INC-P001, proof of `thm:u-upper`, Step 1]: for `ν ∈ 𝒞(a, b, σ̄, σ_p)`
and `0 ≤ w ≤ σ̄²`, the law `ν'` of `X + √w G`, `X ∼ ν`, `G ∼ 𝒩(0, 1)`, has the mean of `ν`, the
variance `Var ν + w`, and a centred fourth moment at most `16 (σ_p² + σ̄²)²`. -/
lemma virtual_law {a b σbar σp w : ℝ} {ν ν' : Measure ℝ} (hν : ν ∈ subGaussClass a b σbar σp)
    (hw0 : 0 ≤ w) (hw : w ≤ σbar ^ 2)
    (hν' : ν' = (ν.prod (gaussianReal 0 1)).map fun y ↦ y.1 + √w * y.2) :
    IsProbabilityMeasure ν' ∧ ∫ x, x ∂ν' = ∫ x, x ∂ν ∧ Var[id; ν'] = Var[id; ν] + w ∧
      MemLp id 4 ν' ∧ ∫ x, (x - ∫ y, y ∂ν') ^ 4 ∂ν' ≤ 16 * (σp ^ 2 + σbar ^ 2) ^ 2 := by
  obtain ⟨hP, -, -, hsub⟩ := hν
  set m := ∫ x, x ∂ν with hm
  have hZ : Measurable fun y : ℝ × ℝ ↦ y.1 + √w * y.2 := by fun_prop
  have hprob : IsProbabilityMeasure ν' :=
    hν' ▸ (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  set Q := ν.prod (gaussianReal 0 1)
  have hfst : Q.map Prod.fst = ν := measurePreserving_fst.map_eq
  have hsnd : Q.map Prod.snd = gaussianReal 0 1 := measurePreserving_snd.map_eq
  have hG : HasSubgaussianMGF (fun x : ℝ ↦ x) 1 (gaussianReal 0 1) := by
    simpa using hasSubgaussianMGF_gaussianReal 0 1
  have h1 : HasSubgaussianMGF (fun y : ℝ × ℝ ↦ y.1 - m) (σp ^ 2).toNNReal Q :=
    HasSubgaussianMGF.of_map (Y := Prod.fst) measurable_fst.aemeasurable (by rwa [hfst])
  have h2 : HasSubgaussianMGF (fun y : ℝ × ℝ ↦ y.2) 1 Q :=
    HasSubgaussianMGF.of_map (Y := Prod.snd) measurable_snd.aemeasurable (by rwa [hsnd])
  have hind := indepFun_prod (μ := ν) (ν := gaussianReal 0 1) (X := fun x ↦ x - m)
    (Y := fun x ↦ √w * x) (by fun_prop) (by fun_prop)
  have h3 : HasSubgaussianMGF (fun y : ℝ × ℝ ↦ y.1 + √w * y.2 - m)
      ((σp ^ 2).toNNReal + (σbar ^ 2).toNNReal) Q := by
    refine ((h1.add_of_indepFun (h2.const_mul √w) hind).congr (ae_of_all _ fun y ↦ by ring)).mono
      (add_le_add le_rfl ?_)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg _)]
    change √w ^ 2 * 1 ≤ σbar ^ 2
    rwa [mul_one, Real.sq_sqrt hw0]
  have hmean : ∫ x, x ∂ν' = m := by
    have hi : Integrable (fun y : ℝ × ℝ ↦ y.1) Q :=
      (h1.integrable.add (integrable_const m)).congr (ae_of_all _ fun y ↦ by simp)
    rw [hν', integral_map hZ.aemeasurable (by fun_prop),
      integral_add hi (h2.integrable.const_mul √w), integral_const_mul,
      integral_fun_fst (fun x ↦ x), integral_fun_snd (fun x ↦ x), integral_id_gaussianReal]
    simp [hm]
  have h4 : HasSubgaussianMGF (fun x ↦ x - m) ((σp ^ 2).toNNReal + (σbar ^ 2).toNNReal) ν' := by
    rw [← HasSubgaussianMGF.id_map_iff (by fun_prop), hν', Measure.map_map (by fun_prop) hZ]
    exact (HasSubgaussianMGF.id_map_iff (by fun_prop)).2 h3
  refine ⟨hprob, hmean, ?_, ?_, ?_⟩
  · have hX : MemLp (fun y : ℝ × ℝ ↦ y.1 - m) 2 Q := h1.memLp 2
    have hY : MemLp (fun y : ℝ × ℝ ↦ √w * y.2) 2 Q := (h2.memLp 2).const_mul √w
    have e1 : Var[fun y : ℝ × ℝ ↦ y.1 - m; Q] = Var[id; ν] := by
      rw [variance_sub_const (by fun_prop)]
      conv_rhs => rw [← hfst, variance_id_map (by fun_prop)]
    have e2 : Var[fun y : ℝ × ℝ ↦ √w * y.2; Q] = w := by
      rw [variance_const_mul, Real.sq_sqrt hw0, show Var[fun y : ℝ × ℝ ↦ y.2; Q] = 1 by
        rw [← variance_id_map (by fun_prop), hsnd]; simp, mul_one]
    rw [← e1, ← e2, ← hind.variance_add hX hY, hν', variance_id_map hZ.aemeasurable,
      ← variance_sub_const (c := m) (by fun_prop)]
    exact congrArg (Var[·; Q]) (funext fun y ↦ by simp only [Pi.add_apply]; ring)
  · have := (h4.memLp 4).add (memLp_const m)
    simpa [Function.id_def, Pi.add_def] using this
  · rw [hmean]
    refine (integral_pow_four_le_of_hasSubgaussianMGF h4).trans_eq ?_
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]

/-- **The garbled variances** [INC-P001, proof of `thm:u-upper`, Step 4]: if `v ≤ σ̄²` and the
estimate `s` of `v` has error at most `η σ̄²`, then `v + (σ̄² - s)_+` is `σ̄²` up to `η σ̄²`. -/
lemma abs_variance_add_garble_sub_one_le {v s η σbar : ℝ} (hσ : 0 < σbar) (hv : v ≤ σbar ^ 2)
    (h : |s - v| ≤ η * σbar ^ 2) : |(v + max (σbar ^ 2 - s) 0) / σbar ^ 2 - 1| ≤ η := by
  have hσ2 : 0 < σbar ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [div_sub_one hσ2.ne', abs_div, abs_of_pos hσ2, div_le_iff₀ hσ2, abs_le]
  rcases max_cases (σbar ^ 2 - s) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] <;>
    constructor <;> linarith

section Screened

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))

/-- After Stage 1 the means of the virtual arms are within `5ρ_N + 3D` of the reference mean
[INC-P001, Lemma `lem:u-survive`(iv)]. -/
lemma abs_mean_virtualArm_sub_le {σp : ℝ} (hσp : 0 ≤ σp) (A : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (x : α → ℕ → ℝ) (μ : α → ℝ) (k : α) :
    |μ (virtualArm e σp A N x k) - meanHat N x (refArm e σp A N x)| ≤
      5 * radius σp A N N + 3 * ∑ j, excess σp A N (μ j) (x j) := by
  have hD : ∀ i, excess σp A N (μ i) (x i) ≤ ∑ j, excess σp A N (μ j) (x j) := fun i ↦
    single_le_sum (f := fun j ↦ excess σp A N (μ j) (x j)) (fun j _ ↦ excess_nonneg _ _ _ _ _)
      (mem_univ i)
  have hdev : ∀ i, |meanHat N x i - μ i| ≤ radius σp A N N + excess σp A N (μ i) (x i) :=
    fun i ↦ abs_mean_sub_le_radius_add_excess σp A hN le_rfl (μ i) (x i)
  have hsurv : ∀ i ∈ active σp A N x N, ∀ j ∈ active σp A N x N,
      meanHat N x i - meanHat N x j ≤ 2 * radius σp A N N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact fun i hi j hj ↦ mean_sub_le_of_mem_active hi hj
  have h1 := abs_le.1 (hdev (virtualArm e σp A N x k))
  have h2 := hsurv _ (virtualArm_mem e hσp A N x k) _ (refArm_spec e hσp A N x).1
  have h3 := hsurv _ (refArm_spec e hσp A N x).1 _ (virtualArm_mem e hσp A N x k)
  have h4 := hD (virtualArm e σp A N x k)
  have h5 := excess_nonneg σp A N (μ (virtualArm e σp A N x k)) (x (virtualArm e σp A N x k))
  exact abs_le.2 ⟨by linarith [radius_nonneg hσp A N N], by linarith [radius_nonneg hσp A N N]⟩

/-- The best virtual arm is `2D`-optimal [INC-P001, Lemma `lem:u-survive`(ii)]. -/
lemma iSup_sub_iSup_virtualArm_le {σp : ℝ} (hσp : 0 ≤ σp) (A : ℝ) (N : ℕ) (x : α → ℕ → ℝ)
    (μ : α → ℝ) : (⨆ i, μ i) - ⨆ i, μ (virtualArm e σp A N x i) ≤
      2 * ∑ j, excess σp A N (μ j) (x j) := by
  obtain ⟨b, hb, h⟩ := exists_mem_active_ge hσp A N x μ N le_rfl
  have h1 : μ b ≤ ⨆ i, μ (virtualArm e σp A N x i) := by
    refine le_ciSup_of_le (Set.finite_range _).bddAbove b (le_of_eq ?_)
    rw [virtualArm, ite_eq_left hb]
  have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ (insert b (univ \ active σp A N x N)))
    fun j _ _ ↦ excess_nonneg σp A N (μ j) (x j)
  rw [sum_insert (by simp [hb])] at h2
  linarith [excess_nonneg σp A N (μ b) (x b)]

end Screened

/-- **The policy of the core** [INC-P001, proof of `thm:u-upper`, Steps 0 and 4]. For every box
`[-M, M]^K` there are a continuous batched policy `π°`, a tolerance `η ∈ (0, 1/2]` and a horizon
`T₀` such that, for `T ≥ T₀`, the discretization `π°_T[m₀, σ̄]` has regret at most
`σ̄ √T (V_K + 2ε)` on each instance with local means in the box, variances within `η σ̄²` of `σ̄²`,
and centred fourth moments at most `C₄ σ̄⁴`. -/
lemma exists_core_policy {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α)) {σbar : ℝ}
    (hσ : 0 < σbar) (M C₄ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : DiscretePolicy α, π.IsPathContinuous ∧ ∃ η ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ T₀ : ℕ,
      ∀ T ≥ T₀, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (m₀ : ℝ), (∀ k, MemLp id 4 (ν k)) →
        (∀ k, |((∫ x, x ∂(ν k)) - m₀) * √T / σbar| ≤ M) →
        (∀ k, |Var[id; ν k] / σbar ^ 2 - 1| ≤ η) →
        (∀ k, ∫ x, (x - ∫ y, y ∂(ν k)) ^ 4 ∂(ν k) ≤ C₄ * σbar ^ 4) →
        randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
          (fun r p ↦ coreArm e π T m₀ σbar u (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
          (measurable_coreArm_histReward_left e π T m₀ σbar u)) ν T ≤
        ENNReal.ofReal (σbar * √T) * (value α + ENNReal.ofReal (2 * ε)) := by
  obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
  set H : Set (α → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-M) M
  have hH : IsCompact H := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hV : value α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top bounds.2
  have hlt : valueOn α H < value α + ENNReal.ofReal ε :=
    ((valueOn_mono α (Set.subset_univ H)).trans (value_eq_valueOn_univ α).ge).trans_lt
      (ENNReal.lt_add_right hV (ENNReal.ofReal_pos.2 hε).ne')
  obtain ⟨π, hπ⟩ := iInf_lt_iff.1 ((iInf_iSup_risk_le_valueOn hM hH).trans_lt hlt)
  obtain ⟨hπc, hπ⟩ := iInf_lt_iff.1 hπ
  have hpc := hπc.isPathContinuous
  -- the risk is below `V_K + ε` for the variances near `1`, uniformly on the box
  obtain ⟨O, O', -, hO', hHO, h1O, hOO⟩ := generalized_tube_lemma hH
    (isCompact_singleton (x := (1 : α → ℝ))) (isOpen_lt (continuous_riskVar hM π hpc)
      (continuous_const (y := value α + ENNReal.ofReal ε))) (by
        rintro ⟨h, v⟩ ⟨hh, rfl⟩
        simp only [Set.mem_ofPred_eq, π.riskVar_one]
        exact (le_iSup₂ (f := fun h _ ↦ π.risk P U Y h) h hh).trans_lt hπ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' 1 (h1O rfl)
  obtain ⟨T₀, hT₀⟩ := transfer_discretization e π hM hpc M (3 / 2) C₄
    (vmin := 1 / 2) (by norm_num) hε
  refine ⟨π, hpc, min (r / 2) (1 / 2), ⟨by positivity, min_le_right _ _⟩, T₀,
    fun T hT ν _ m₀ h4 hh hv hm ↦ ?_⟩
  refine (hT₀ T hT ν m₀ σbar _ _ hσ h4 (fun _ ↦ rfl) (fun _ ↦ rfl) hh (fun k ↦ ?_) hm).1.trans ?_
  · have := abs_le.1 ((hv k).trans (min_le_right _ _))
    constructor <;> linarith
  · refine mul_le_mul_right ?_ _
    have hmem : (fun k ↦ Var[id; ν k] / σbar ^ 2) ∈ O' := hball <| Metric.mem_ball.2 <|
      ((dist_pi_le_iff (by positivity)).2 fun k ↦ (hv k).trans (min_le_left _ _)).trans_lt
        (half_lt_self hr)
    have hrisk := hOO (Set.mk_mem_prod (hHO fun k _ ↦ abs_le.1 (hh k)) hmem)
    rw [two_mul, ENNReal.ofReal_add hε.le hε.le, ← add_assoc]
    exact add_le_add (le_of_lt hrisk) le_rfl

end Incognita.P001
