/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Bernoulli
public import Incognita.P012.BoundaryInfo
public import Incognita.P012.WitnessesBSP

/-! # P012: joint satisfiability of the statements on the structured Bernoulli classes

The lemma `<name>_satisfiable` says that explicit objects satisfy all the hypotheses of
`Incognita.Statements.P012.<name>` at once (AGENTS.md §6.4), for Theorem `thm:struct-upper`, Lemma
`lem:affine-regular` and Corollaries `cor:linear`, `cor:unimodal`, `cor:lipschitz` and `cor:order`.
On two arms the class `Θ_B` is at once a linear class (canonical features of `ℝ²` on their maximal
domain, `linearClass_canonical`), a unimodal class (complete graph, `unimodalClass_top`) and a
Lipschitz class (distance `1` between the arms, `L = 1`, `lipschitzClass_discrete`). The instance is
`θ = (Ber(1/2), Ber(1/4))`, regular in `Θ_B` and with confusing instances, the grid is `𝖣_2` (ratio
limit `x = 2`), the learner of the lower bounds is HY and the margin is `ε = 1/2`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits Incognita.P000

open scoped ENNReal unitInterval

namespace Incognita.P012

/-- The instance `(Ber(1/2), Ber(1/4))`. -/
noncomputable abbrev thetaQuarter : Kernel Bool ℝ := twoArmInstance oneQuarter

lemma iSup_meanVec_thetaQuarter : ⨆ b, meanVec thetaQuarter b = 1 / 2 :=
  (iSup_meanVec_twoArmInstance oneQuarter).trans (max_eq_left (by norm_num))

/-- **Witness** for `IsRegularIn` in an infinite class: `(Ber(1/2), Ber(1/4))` is regular in `Θ_B`
on two arms. A limit `v` of mean vectors with optimal arm `false` and `v_true = 1/2` has
`v_false ∈ [1/2, 1]`, and is a limit of the means `(1/2, q)`, `1/2 < q < 1`. -/
lemma isRegularIn_bernoulliClass_bool : IsRegularIn (bernoulliClass Bool) thetaQuarter := by
  have hb := bestArm_of_lt_half oneQuarter_lt_half
  rintro v ⟨hv, hva⟩
  have hva' : v true = 1 / 2 := by
    rwa [Set.mem_ofPred_eq, hb, iSup_meanVec_thetaQuarter] at hva
  have hclosed : IsClosed {u : Bool → ℝ | u true ≤ u false ∧ u false ≤ 1} :=
    (isClosed_le (continuous_apply true) (continuous_apply false)).inter
      (isClosed_le (continuous_apply false) continuous_const)
  have hvf : v true ≤ v false ∧ v false ≤ 1 := by
    refine closure_minimal ?_ hclosed hv
    rintro _ ⟨l, ⟨hl, hla⟩, rfl⟩
    rw [hb] at hla
    have hlf : bestArm l = false := by simpa using hla
    refine ⟨?_, ?_⟩
    · have := meanVec_lt_bestArm_of_mem_bernoulliClass hl (c := true) (by rw [hlf]; decide)
      rw [hlf] at this
      exact this.le
    · obtain ⟨p, hp, -, rfl⟩ := hl
      exact (LMLExplore.Bandits.integral_id_bernoulliBandit p false).trans_le (hp false).2.le
  let f : ℝ → Bool → ℝ := fun q b ↦ if b then 1 / 2 else q
  have hf : Continuous f := continuous_pi fun b ↦ by
    cases b
    exacts [continuous_id, continuous_const]
  have hfv : f (v false) = v := by
    funext b
    cases b <;> simp [f, hva']
  have hmem : v false ∈ closure (Set.Ioo (1 / 2 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨hva' ▸ hvf.1, hvf.2⟩
  rw [← hfv]
  refine closure_mono ?_ (image_closure_subset_closure_image hf ⟨_, hmem, rfl⟩)
  rintro _ ⟨q, hq, rfl⟩
  have hq' : 1 / 2 < ((⟨q, by linarith [hq.1], hq.2.le⟩ : I) : ℝ) := hq.1
  exact ⟨twoArmInstance ⟨q, by linarith [hq.1], hq.2.le⟩,
    twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half hq'
      (twoArmInstance_mem_bernoulliClass_of_half_lt hq' hq.2),
    funext fun b ↦ meanVec_twoArmInstance _ b⟩

/-- The canonical features of `ℝ²`: arm `true` ↦ `e₀`, arm `false` ↦ `e₁`. -/
noncomputable abbrev canonicalFeature (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ)

/-- The maximal domain `{β : ⟨φ_b, β⟩ ∈ (0, 1) for every b}` of the canonical features. -/
abbrev canonicalDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {β | ∀ b, inner ℝ (canonicalFeature b) β ∈ Set.Ioo (0 : ℝ) 1}

/-- The parameter whose inner products with the canonical features are `m`. -/
noncomputable abbrev canonicalParam (m : Bool → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (m true) + EuclideanSpace.single 1 (m false)

lemma inner_canonicalParam (m : Bool → ℝ) (b : Bool) :
    inner ℝ (canonicalFeature b) (canonicalParam m) = m b := by
  cases b <;> simp [EuclideanSpace.inner_single_left]

/-- **Known case** for `linearClass`: for the canonical features on their maximal domain it is
`Θ_B` [INC-P012, after Definition `def:linear`]. -/
lemma linearClass_canonical :
    linearClass canonicalFeature canonicalDomain = bernoulliClass Bool := by
  ext θ
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, canonicalParam (meanVec θ), fun b ↦ ?_,
    fun b ↦ (inner_canonicalParam _ b).symm⟩⟩
  rw [inner_canonicalParam]
  obtain ⟨p, hp, -, rfl⟩ := h
  rw [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit]
  exact hp b

/-! ### `thm:struct-upper` and `lem:affine-regular` -/

/-- `thm:struct-upper`, first claim: `Θ_B`, any order of the arms and `ε = 1/2`. -/
lemma bsp_infoModel_zero_satisfiable : bernoulliClass Bool ⊆ bernoulliClass Bool ∧
    Nonempty (Fin (Fintype.card Bool) ≃ Bool) ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨subset_rfl, ⟨orderBool⟩, by norm_num⟩

/-- `thm:struct-upper`(i): moreover the grid `𝖣_2` with `x = 2`. -/
lemma bsp_isConsistent_satisfiable : bernoulliClass Bool ⊆ bernoulliClass Bool ∧
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) :=
  ⟨subset_rfl, by norm_num, by norm_num, tendsto_ratio_dExpTwo⟩

/-- `thm:struct-upper`(ii): moreover the regular instance `(Ber(1/2), Ber(1/4))`. -/
lemma bsp_limsup_regret_satisfiable : bernoulliClass Bool ⊆ bernoulliClass Bool ∧
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧
    thetaQuarter ∈ bernoulliClass Bool ∧ IsRegularIn (bernoulliClass Bool) thetaQuarter :=
  ⟨subset_rfl, by norm_num, by norm_num, tendsto_ratio_dExpTwo, twoArmInstance_oneQuarter_mem,
    isRegularIn_bernoulliClass_bool⟩

/-- `thm:struct-upper`, last claim: on `Θ_B`, `C_∂(θ) = C(θ)` by `bernoulli_constants`. -/
lemma batchEndConstant_eq_of_regular_satisfiable : bernoulliClass Bool ⊆ bernoulliClass Bool ∧
    (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧
    thetaQuarter ∈ bernoulliClass Bool ∧ IsRegularIn (bernoulliClass Bool) thetaQuarter ∧
    boundaryConstant (bernoulliClass Bool) thetaQuarter =
      structuredConstant (bernoulliClass Bool) thetaQuarter :=
  ⟨subset_rfl, by norm_num, tendsto_ratio_dExpTwo, twoArmInstance_oneQuarter_mem,
    isRegularIn_bernoulliClass_bool, (bernoulli_constants.2 _ twoArmInstance_oneQuarter_mem).1⟩

/-- `lem:affine-regular`: `Θ_{1/4,3/4}` and `θ = (Ber(1/2), Ber(1/4))`; `a`, `M`, `γ` and `mt` are
given by their defining equations. The only instance with another optimal arm gives the arm `true`
the mean `m⋆ = 1/2`, so that the rescaling does not move it. -/
lemma isRegularIn_of_affine_rescaling_satisfiable :
    ∃ (a : Bool) (M : ℝ) (γ : (Bool → ℝ) → ℝ) (mt : (Bool → ℝ) → Bool → ℝ),
      classQuarters ⊆ bernoulliClass Bool ∧ thetaQuarter ∈ classQuarters ∧
      a = bestArm thetaQuarter ∧ M = ⨆ c, meanVec thetaQuarter c ∧
      γ = (fun m' ↦ min (M / m' a) ((1 - M) / (1 - m' a))) ∧
      mt = (fun m' c ↦ M + γ m' * (m' c - m' a)) ∧
      ∀ l ∈ classQuarters, bestArm l ≠ a → ∀ p : Bool → I,
        (∀ c, (p c : ℝ) = mt (meanVec l) c) →
          LMLExplore.Bandits.bernoulliBandit p ∈ classQuarters := by
  refine ⟨_, _, _, _, classQuarters_subset, Or.inl rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro l (rfl | rfl) hl p hp
  · exact absurd rfl hl
  · refine Or.inr (congrArg LMLExplore.Bandits.bernoulliBandit (funext fun c ↦ Subtype.ext ?_))
    rw [hp c, iSup_meanVec_thetaQuarter, bestArm_of_lt_half oneQuarter_lt_half]
    simp only [meanVec_twoArmInstance]
    cases c <;> norm_num

/-! ### `cor:linear` -/

/-- `cor:linear`, the class and the constants: the canonical features of `ℝ²` on their maximal
domain, for which the class is `Θ_B`. -/
lemma linear_constants_satisfiable :
    (Function.Injective canonicalFeature ∧ canonicalDomain.Nonempty ∧ IsOpen canonicalDomain ∧
      Convex ℝ canonicalDomain ∧
      ∀ b, ∀ β ∈ canonicalDomain, inner ℝ (canonicalFeature b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
    thetaQuarter ∈ linearClass canonicalFeature canonicalDomain := by
  rw [linearClass_canonical]
  refine ⟨⟨fun b c h ↦ ?_, ⟨canonicalParam fun _ ↦ 1 / 2, fun b ↦ ?_⟩, ?_, ?_, fun b β hβ ↦ hβ b⟩,
    twoArmInstance_oneQuarter_mem⟩
  · have := inner_canonicalParam (fun b ↦ if b then 1 else 0) b
    rw [h, inner_canonicalParam] at this
    cases b <;> cases c <;> simp_all
  · rw [inner_canonicalParam]
    norm_num
  · simp only [canonicalDomain, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b ↦ isOpen_Ioo.preimage (by fun_prop)
  · simp only [canonicalDomain, Set.ofPred_forall]
    exact convex_iInter fun b ↦ (convex_Ioo (0 : ℝ) 1).linear_preimage
      (innerSL ℝ (canonicalFeature b)).toLinearMap

/-- `cor:linear`(i): moreover HY on the grid `𝖣_2`, `x = 2`; the counts are logarithmic. -/
lemma linear_regret_lower_satisfiable :
    (Function.Injective canonicalFeature ∧ canonicalDomain.Nonempty ∧ IsOpen canonicalDomain ∧
      Convex ℝ canonicalDomain ∧
      ∀ b, ∀ β ∈ canonicalDomain, inner ℝ (canonicalFeature b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
    (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧ IsBatched hyDExpTwo dExpTwo ∧
    IsConsistentAtBatchEnds hyDExpTwo dExpTwo (linearClass canonicalFeature canonicalDomain) ∧
    thetaQuarter ∈ linearClass canonicalFeature canonicalDomain ∧
    ∀ b, b ≠ bestArm thetaQuarter → Asymptotics.IsBigO atTop
      (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (dExpTwo.t ℓ) ω : ℝ)
        ∂(trajMeasure hyDExpTwo (Environment.bandit thetaQuarter)))
      (fun ℓ : ℕ ↦ Real.log (dExpTwo.t ℓ)) := by
  have ⟨_, h1, h2, h3, h4, _⟩ := bernoulli_hypotheses
  exact ⟨linear_constants_satisfiable.1, h1, h2, h3, linearClass_canonical ▸ h4,
    linear_constants_satisfiable.2, hyDExpTwo_log_of_lt_half oneQuarter_lt_half⟩

/-- `cor:linear`(ii): moreover `ε = 1/2`, and the instance is regular. -/
lemma linear_bsp_satisfiable :
    (Function.Injective canonicalFeature ∧ canonicalDomain.Nonempty ∧ IsOpen canonicalDomain ∧
      Convex ℝ canonicalDomain ∧
      ∀ b, ∀ β ∈ canonicalDomain, inner ℝ (canonicalFeature b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧
    thetaQuarter ∈ linearClass canonicalFeature canonicalDomain ∧
    IsRegularIn (linearClass canonicalFeature canonicalDomain) thetaQuarter :=
  ⟨linear_constants_satisfiable.1, by norm_num, by norm_num, tendsto_ratio_dExpTwo,
    linear_constants_satisfiable.2, linearClass_canonical ▸ isRegularIn_bernoulliClass_bool⟩

/-- `cor:linear`(iii): the condition of the first claim holds with the parameter `(1/2, 3/4)`; the
vector `(1, 1)` is an intercept, and the domain is maximal by definition. -/
lemma linear_isRegularIn_satisfiable :
    (Function.Injective canonicalFeature ∧ canonicalDomain.Nonempty ∧ IsOpen canonicalDomain ∧
      Convex ℝ canonicalDomain ∧
      ∀ b, ∀ β ∈ canonicalDomain, inner ℝ (canonicalFeature b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
    thetaQuarter ∈ linearClass canonicalFeature canonicalDomain ∧
    (∀ c, c ≠ bestArm thetaQuarter → ∃ β ∈ canonicalDomain,
      inner ℝ (canonicalFeature (bestArm thetaQuarter)) β = ⨆ b, meanVec thetaQuarter b ∧
        ⨆ b, meanVec thetaQuarter b < inner ℝ (canonicalFeature c) β) ∧
    ∃ u : EuclideanSpace ℝ (Fin 2), ∀ b, inner ℝ (canonicalFeature b) u = (1 : ℝ) := by
  refine ⟨linear_constants_satisfiable.1, linear_constants_satisfiable.2, fun c hc ↦ ?_,
    canonicalParam fun _ ↦ 1, inner_canonicalParam _⟩
  rw [bestArm_of_lt_half oneQuarter_lt_half] at hc ⊢
  obtain rfl : c = false := by simpa using hc
  refine ⟨canonicalParam fun b ↦ if b then 1 / 2 else 3 / 4, fun b ↦ ?_, ?_, ?_⟩
  · rw [inner_canonicalParam]
    cases b <;> norm_num
  all_goals
    rw [inner_canonicalParam, iSup_meanVec_thetaQuarter]
    norm_num

/-! ### `cor:unimodal`: the complete graph on two arms, for which the class is `Θ_B` -/

/-- `cor:unimodal`, the class and the constants. -/
lemma unimodal_constants_satisfiable : thetaQuarter ∈ unimodalClass (⊤ : SimpleGraph Bool) := by
  rw [unimodalClass_top]
  exact twoArmInstance_oneQuarter_mem

/-- `cor:unimodal`(i): HY on the grid `𝖣_2`, `x = 2`; the counts are logarithmic. -/
lemma unimodal_regret_lower_satisfiable :
    (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧ IsBatched hyDExpTwo dExpTwo ∧
    IsConsistentAtBatchEnds hyDExpTwo dExpTwo (unimodalClass (⊤ : SimpleGraph Bool)) ∧
    thetaQuarter ∈ unimodalClass (⊤ : SimpleGraph Bool) ∧
    ∀ b, b ≠ bestArm thetaQuarter → Asymptotics.IsBigO atTop
      (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (dExpTwo.t ℓ) ω : ℝ)
        ∂(trajMeasure hyDExpTwo (Environment.bandit thetaQuarter)))
      (fun ℓ : ℕ ↦ Real.log (dExpTwo.t ℓ)) := by
  rw [unimodalClass_top, ← linearClass_canonical]
  exact linear_regret_lower_satisfiable.2

/-- `cor:unimodal`(ii): the grid `𝖣_2`, `x = 2`. -/
lemma unimodal_hy_satisfiable : (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧
    thetaQuarter ∈ unimodalClass (⊤ : SimpleGraph Bool) :=
  ⟨by norm_num, tendsto_ratio_dExpTwo, unimodal_constants_satisfiable⟩

/-- `cor:unimodal`(iii): moreover `ε = 1/2`. -/
lemma unimodal_bsp_satisfiable : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ) < 2 ∧
    Tendsto dExpTwo.ratio atTop (nhds 2) ∧ thetaQuarter ∈ unimodalClass (⊤ : SimpleGraph Bool) :=
  ⟨by norm_num, unimodal_hy_satisfiable⟩

/-! ### `cor:lipschitz`: the distance `1` between two arms and `L = 1`, for which the class is `Θ_B`
-/

/-- The distance `1` between the two arms. -/
abbrev discreteDist (b c : Bool) : ℝ := if b = c then 0 else 1

/-- `cor:lipschitz`, the class and the constants. -/
lemma lipschitz_constants_satisfiable :
    ((∀ b c, discreteDist b c = 0 ↔ b = c) ∧ (∀ b c, discreteDist b c = discreteDist c b) ∧
      (∀ b c c', discreteDist b c' ≤ discreteDist b c + discreteDist c c') ∧ (0 : ℝ) < 1) ∧
    thetaQuarter ∈ lipschitzClass discreteDist 1 := by
  refine ⟨⟨fun b c ↦ by simp [discreteDist], fun b c ↦ by simp [discreteDist, eq_comm],
    fun b c c' ↦ ?_, one_pos⟩, ?_⟩
  · cases b <;> cases c <;> cases c' <;> norm_num [discreteDist]
  · exact lipschitzClass_discrete (α := Bool) ▸ twoArmInstance_oneQuarter_mem

/-- `cor:lipschitz`(i): HY on the grid `𝖣_2`, `x = 2`; the counts are logarithmic. -/
lemma lipschitz_regret_lower_satisfiable :
    ((∀ b c, discreteDist b c = 0 ↔ b = c) ∧ (∀ b c, discreteDist b c = discreteDist c b) ∧
      (∀ b c c', discreteDist b c' ≤ discreteDist b c + discreteDist c c') ∧ (0 : ℝ) < 1) ∧
    (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧ IsBatched hyDExpTwo dExpTwo ∧
    IsConsistentAtBatchEnds hyDExpTwo dExpTwo (lipschitzClass discreteDist 1) ∧
    thetaQuarter ∈ lipschitzClass discreteDist 1 ∧
    ∀ b, b ≠ bestArm thetaQuarter → Asymptotics.IsBigO atTop
      (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (dExpTwo.t ℓ) ω : ℝ)
        ∂(trajMeasure hyDExpTwo (Environment.bandit thetaQuarter)))
      (fun ℓ : ℕ ↦ Real.log (dExpTwo.t ℓ)) := by
  have ⟨_, h1, h2, h3, h4, _⟩ := bernoulli_hypotheses
  exact ⟨lipschitz_constants_satisfiable.1, h1, h2, h3,
    lipschitzClass_discrete (α := Bool) ▸ h4, lipschitz_constants_satisfiable.2,
    hyDExpTwo_log_of_lt_half oneQuarter_lt_half⟩

/-- `cor:lipschitz`(ii): the grid `𝖣_2`, `x = 2`. -/
lemma lipschitz_hy_satisfiable :
    ((∀ b c, discreteDist b c = 0 ↔ b = c) ∧ (∀ b c, discreteDist b c = discreteDist c b) ∧
      (∀ b c c', discreteDist b c' ≤ discreteDist b c + discreteDist c c') ∧ (0 : ℝ) < 1) ∧
    (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧
    thetaQuarter ∈ lipschitzClass discreteDist 1 :=
  ⟨lipschitz_constants_satisfiable.1, by norm_num, tendsto_ratio_dExpTwo,
    lipschitz_constants_satisfiable.2⟩

/-- `cor:lipschitz`(iii): moreover `ε = 1/2`. -/
lemma lipschitz_bsp_satisfiable :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ((∀ b c, discreteDist b c = 0 ↔ b = c) ∧ (∀ b c, discreteDist b c = discreteDist c b) ∧
      (∀ b c c', discreteDist b c' ≤ discreteDist b c + discreteDist c c') ∧ (0 : ℝ) < 1) ∧
    (1 : ℝ) < 2 ∧ Tendsto dExpTwo.ratio atTop (nhds 2) ∧
    thetaQuarter ∈ lipschitzClass discreteDist 1 :=
  ⟨by norm_num, lipschitz_hy_satisfiable⟩

/-! ### `cor:order` -/

/-- `cor:order`, the constant `C_𝒫` and HY: `Θ_B`, its instance `(Ber(1/2), Ber(1/4))` and the grid
`𝖣_2`, `x = 2`. -/
lemma order_hy_satisfiable : IsStructuredClass (bernoulliClass Bool) ∧ (1 : ℝ) ≤ 2 ∧
    Tendsto dExpTwo.ratio atTop (nhds 2) ∧ thetaQuarter ∈ bernoulliClass Bool :=
  ⟨isStructuredClass_bernoulliClass, by norm_num, tendsto_ratio_dExpTwo,
    twoArmInstance_oneQuarter_mem⟩

/-- `cor:order`, the bounds on `κ`: moreover `C_∂(θ) > 0`, since `θ` has an alternative at the
boundary. -/
lemma order_batchEndConstant_satisfiable :
    IsStructuredClass (bernoulliClass Bool) ∧ (1 : ℝ) ≤ 2 ∧
    Tendsto dExpTwo.ratio atTop (nhds 2) ∧ thetaQuarter ∈ bernoulliClass Bool ∧
    0 < boundaryConstant (bernoulliClass Bool) thetaQuarter :=
  ⟨isStructuredClass_bernoulliClass, by norm_num, tendsto_ratio_dExpTwo,
    twoArmInstance_oneQuarter_mem, boundaryConstant_pos isStructuredClass_bernoulliClass
      twoArmInstance_oneQuarter_mem ⟨_, twoArmInstance_half_mem_boundaryAlternatives⟩⟩

/-- `cor:order`, the four classes: `(Ber(1/2), Ber(1/4))` is in each of them, and it has a confusing
instance in the linear one, `(Ber(1/2), Ber(3/4))`. -/
lemma order_classes_satisfiable :
    thetaQuarter ∈ bernoulliClass Bool ∧ thetaQuarter ∈ unimodalClass (⊤ : SimpleGraph Bool) ∧
    (((∀ b c, discreteDist b c = 0 ↔ b = c) ∧ (∀ b c, discreteDist b c = discreteDist c b) ∧
      (∀ b c c', discreteDist b c' ≤ discreteDist b c + discreteDist c c') ∧ (0 : ℝ) < 1) ∧
      thetaQuarter ∈ lipschitzClass discreteDist 1) ∧
    ((Function.Injective canonicalFeature ∧ canonicalDomain.Nonempty ∧ IsOpen canonicalDomain ∧
      Convex ℝ canonicalDomain ∧
      ∀ b, ∀ β ∈ canonicalDomain, inner ℝ (canonicalFeature b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
      thetaQuarter ∈ linearClass canonicalFeature canonicalDomain) ∧
    (confusing (linearClass canonicalFeature canonicalDomain) thetaQuarter).Nonempty := by
  refine ⟨twoArmInstance_oneQuarter_mem, unimodal_constants_satisfiable,
    lipschitz_constants_satisfiable, linear_constants_satisfiable, ?_⟩
  rw [linearClass_canonical]
  exact ⟨twoArmInstance threeQuarters, twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half
    half_lt_threeQuarters (twoArmInstance_mem_bernoulliClass_of_half_lt half_lt_threeQuarters
      (by norm_num))⟩

end Incognita.P012
