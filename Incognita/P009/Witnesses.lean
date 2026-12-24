/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GlrIndex
public import LMLExplore.Bandits.UCB
public import LMLExplore.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.InfinitePi

/-! # Joint satisfiability of the hypotheses of the frozen statements of P009

For each frozen statement `Incognita.Statements.P009.<name>`, the lemma
`Incognita.P009.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once, including those of the learners its conclusion quantifies over: an index
policy of the algorithm exists at every horizon. The family is the Gaussian one
(`𝔪 = 𝒩(0, 1)`, non-degenerate: `gaussian_not_ae_eq_const`), with the parameter set `ℝ`
(`isParameterSet_gaussian`) or the compact parameter set `[0, 1]` of natural parameters
(`Icc_subset_interior_gaussian`); the arms are `Bool` (`K = 2`); the instance is
`exampleθ = (θ_true, θ_false) = (1, 0)`, in `[0, 1]^Bool`, whose arm `false` is sub-optimal. The
learners are LMLExplore's index policies (`isIndexPolicy_indexAlgorithm`), with the measurability
of the Gaussian index (`measurable_gaussianIndex`) and of the restricted index
(`measurable_klIndex`). The hypotheses "`(π_T) ∈ 𝒮_C(𝒜')`" of `thm:sc` are met by LML's `UCB`
on two arms `Fin 2`, in `𝒮_{100}((-1, 1))` for the Gaussian family
(`ucb_isUniformlySuperFastConvergent_gaussian`, from LMLExplore's bound on its pull counts). The
Gaussian random walks of `lem:crossing` are the coordinates of the product of `𝒩(0, 1)`
(`exists_iid_gaussian`); the windows of `lem:maximal` and `lem:robbins` are `[0, 1]`, on which
`ψ'' = 1` (`gaussian_window_hyps`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.StochasticBandits

namespace Incognita.P009

/-- The law `𝒩(0, 1)` is not supported on a single point. -/
lemma gaussian_not_ae_eq_const : ∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c :=
  LMLExplore.not_ae_eq_const_gaussianReal 0 one_ne_zero

/-- `[0, 1]` is a segment of natural parameters of the Gaussian family (all of `ℝ`). -/
lemma Icc_subset_interior_gaussian :
    Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1)) := by
  simp [integrableExpSet_id_gaussianReal]

/-- The two-armed instance `(θ_true, θ_false) = (1, 0)`. -/
noncomputable def exampleθ : Bool → ℝ := fun b ↦ if b then 1 else 0

lemma exampleθ_mem (k : Bool) : exampleθ k ∈ Set.Icc (0 : ℝ) 1 := by
  cases k <;> simp [exampleθ]

/-- The arm `false` of `exampleθ` is sub-optimal. -/
lemma exampleθ_false_lt : exampleθ false < ⨆ k, exampleθ k :=
  lt_of_lt_of_le (by simp [exampleθ]) (le_ciSup (Set.finite_range exampleθ).bddAbove true)

/-- Every Gaussian index, with any level, has an index policy on `Bool`. -/
lemma exists_isIndexPolicy_gaussianIndex (ℓ : ℕ → ℕ → ℝ) :
    ∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex ℓ) :=
  ⟨_, isIndexPolicy_indexAlgorithm _ (measurable_gaussianIndex ℓ)⟩

/-- The index of `KL-UCB_𝒜` of the Gaussian family on `[0, 1]`, with any level, has an index
policy on `Bool`. -/
lemma exists_isIndexPolicy_klIndex (ℓ : ℕ → ℕ → ℝ) :
    ∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (klIndex (gaussianReal 0 1) 0 1 ℓ) :=
  ⟨_, isIndexPolicy_indexAlgorithm _ (measurable_klIndex Icc_subset_interior_gaussian ℓ)⟩

/-- The hypotheses on the family and on a compact parameter set: `𝒩(0, 1)` and `[0, 1]`. -/
lemma gaussian_compact_hyps :
    SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1)) :=
  ⟨inferInstance, inferInstance, gaussian_not_ae_eq_const, one_pos, Icc_subset_interior_gaussian⟩

/-- The hypotheses on the family and on a parameter set: `𝒩(0, 1)` and `ℝ`. -/
lemma gaussian_hyps :
    SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ :=
  ⟨inferInstance, inferInstance, gaussian_not_ae_eq_const, isParameterSet_gaussian⟩

/-! ### `thm:main` -/

/-- `Incognita.Statements.P009.klucb_upper`: `𝒩(0, 1)` and `[0, 1]`; `KL-UCB_𝒜` exists at every
horizon; `exampleθ ∈ [0, 1]^Bool` with the sub-optimal arm `false`. -/
lemma klucb_upper_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (klIndex (gaussianReal 0 1) 0 1 fun _ _ ↦ constantLevel (3 / 2) 0 T)) ∧
    (∀ k, exampleθ k ∈ Set.Icc (0 : ℝ) 1) ∧ exampleθ false < ⨆ k, exampleθ k :=
  ⟨gaussian_compact_hyps, fun _ ↦ exists_isIndexPolicy_klIndex _, exampleθ_mem,
    exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.ucb2l_upper`: `UCB-2L` exists at every horizon; `exampleθ` with
the sub-optimal arm `false`. -/
lemma ucb2l_upper_satisfiable :
    (∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ N ↦ ucb2lLevel T N)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨fun _ ↦ exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.lower_bound`: `𝒩(0, 1)` and `ℝ` (the conclusion quantifies over
every learner and every `ε > 0`). -/
lemma lower_bound_satisfiable :
    SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ :=
  gaussian_hyps

/-- `Incognita.Statements.P009.uniformClass_nonempty`: `Bool`, `𝒩(0, 1)` and `ℝ`. -/
lemma uniformClass_nonempty_satisfiable :
    Nontrivial Bool ∧ SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ :=
  ⟨inferInstance, gaussian_hyps⟩

/-- `Incognita.Statements.P009.uniformClass_eq_empty`: `Bool`, `𝒩(0, 1)`, `ℝ` and `c = -2`. -/
lemma uniformClass_eq_empty_satisfiable :
    Nontrivial Bool ∧ (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧ (-2 : ℝ) < -3 / 2 :=
  ⟨inferInstance, gaussian_hyps, by norm_num⟩

/-- `Incognita.Statements.P009.ucb2l_upper_third`: as `ucb2l_upper`. -/
lemma ucb2l_upper_third_satisfiable :
    (∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ N ↦ ucb2lLevel T N)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ucb2l_upper_satisfiable

/-- `Incognita.Statements.P009.lower_bound_third`: its only hypothesis is `K ≥ 2`; `Bool`. -/
lemma lower_bound_third_satisfiable : Nontrivial Bool := inferInstance

/-- `Incognita.Statements.P009.klucbR_upper_anytime`: `𝒩(0, 1)` and `[0, 1]`; `KL-UCB-R_𝒜` with
the default parameters exists; `exampleθ ∈ [0, 1]^Bool` with the sub-optimal arm `false`. -/
lemma klucbR_upper_anytime_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (klIndex (gaussianReal 0 1) 0 1 (raisedLevel (1 / 2) 0 1 1))) ∧
    (∀ k, exampleθ k ∈ Set.Icc (0 : ℝ) 1) ∧ exampleθ false < ⨆ k, exampleθ k :=
  ⟨gaussian_compact_hyps, exists_isIndexPolicy_klIndex _, exampleθ_mem, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.ucbR_upper_anytime`: `UCB-R` with the default parameters exists;
`exampleθ` with the sub-optimal arm `false`. -/
lemma ucbR_upper_anytime_satisfiable :
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex (raisedLevel (1 / 2) 0 1 1))) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.lower_bound_anytime`: `Bool`, `𝒩(0, 1)`, `ℝ` and `c = -1`. -/
lemma lower_bound_anytime_satisfiable :
    Nontrivial Bool ∧ (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧ (-1 : ℝ) < -1 / 2 :=
  ⟨inferInstance, gaussian_hyps, by norm_num⟩

/-- `Incognita.Statements.P009.uniformClassAnytime_nonempty`: `Bool`, `𝒩(0, 1)` and `ℝ`. -/
lemma uniformClassAnytime_nonempty_satisfiable :
    Nontrivial Bool ∧ SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ :=
  ⟨inferInstance, gaussian_hyps⟩

/-- `Incognita.Statements.P009.uniformClassAnytime_eq_empty`: `Bool`, `𝒩(0, 1)`, `ℝ` and
`c = -1`. -/
lemma uniformClassAnytime_eq_empty_satisfiable :
    Nontrivial Bool ∧ (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
      IsParameterSet (gaussianReal 0 1) Set.univ) ∧ (-1 : ℝ) < -1 / 2 :=
  lower_bound_anytime_satisfiable

/-- `Incognita.Statements.P009.lower_bound_anytime_third`: its only hypothesis is `K ≥ 2`;
`Bool`. -/
lemma lower_bound_anytime_third_satisfiable : Nontrivial Bool := inferInstance

/-! ### `thm:ma3` -/

/-- `Incognita.Statements.P009.ma3_minimax`: `T = 3`, `MA-3` with the frozen values on `Bool`,
and the instance `exampleθ`. -/
lemma ma3_minimax_satisfiable :
    3 ≤ 3 ∧ ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg
        (gaussianIndex fun _ N ↦ ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card Bool) 3 N) :=
  ⟨le_rfl, exists_isIndexPolicy_gaussianIndex _⟩

/-- `Incognita.Statements.P009.ma3_upper_third`: the frozen values `k_M = 16`, `c_M = 1/2`,
`γ = 1`, `Y₀ = 3`, `y = 0` (`e^0 = 1 < 2 √π`), `ϑ = 1`; `MA-3` exists at every horizon; `exampleθ`
with the sub-optimal arm `false`. -/
lemma ma3_upper_third_satisfiable :
    ((0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi) ∧
    (∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg
        (gaussianIndex fun _ N ↦ ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card Bool) T N)) ∧
    exampleθ false < ⨆ k, exampleθ k := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    fun _ ↦ exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩
  have h1 : 1 < √Real.pi :=
    (Real.lt_sqrt zero_le_one).mpr (by nlinarith [Real.pi_gt_three])
  rw [Real.exp_zero]
  linarith

/-! ### `prop:fixed`, `thm:sc`, `thm:price`, `prop:sc-empty` -/

/-- LML's `UCB` with the exploration constant `3` is in the class `𝒮_{100}((-1, 1))` of the
Gaussian family on two arms: LMLExplore's bound `E[N_a(T)] ≤ 24 log (T + 1) / Δ² + 6` for
`1`-sub-Gaussian rewards, with `Δ < 2`, `log (T + 1) ≤ 2 log T` and `log T ≥ log 2` for `T ≥ 2`. -/
lemma ucb_isUniformlySuperFastConvergent_gaussian :
    IsUniformlySuperFastConvergent (ucbAlgorithm 2 3)
      (expFamilyClass (α := Fin 2) (gaussianReal 0 1) (Set.Ioo (-1) 1)) 100 := by
  rintro ν ⟨θ, hθ, rfl⟩
  rw [expFamilyBandit_gaussianReal_eq_gaussianBandit]
  intro _ a ha T hT
  have h := LMLExplore.Bandits.UCB.expectation_pullCount_le_of_gt_two
    (IT.isAlgEnvSeq_trajMeasure (ucbAlgorithm 2 3) _)
    (LMLExplore.Bandits.hasSubgaussianMGF_gaussianBandit θ 1) one_ne_zero (by norm_num) a ha T
  set Δ := gap (LMLExplore.Bandits.gaussianBandit θ 1) a with hΔ
  have hΔ2 : Δ < 2 := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := θ)
    rw [hΔ, gap]
    simp only [LMLExplore.Bandits.integral_id_gaussianBandit, ← hi]
    linarith [(hθ i).2, (hθ a).1]
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT'
  have hlog2 := Real.log_two_gt_d9
  have hlog1 : Real.log (T + 1) ≤ 2 * Real.log T := by
    rw [← Real.log_rpow (by linarith), show ((T : ℝ) ^ (2 : ℝ)) = T * T by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hsq : 0 < Δ ^ 2 := by positivity
  have hsq4 : Δ ^ 2 ≤ 4 := by nlinarith
  have h6 : (4 + 2 * ((1 : NNReal) : ℝ) / (3 - 2 * ((1 : NNReal) : ℝ))) * Δ ^ 2 ≤
      52 * Real.log T := by
    norm_num
    nlinarith
  rw [le_div_iff₀ hsq]
  refine (mul_le_mul_of_nonneg_right h hsq.le).trans ?_
  rw [add_mul, div_mul_cancel₀ _ hsq.ne']
  nlinarith

/-- `Incognita.Statements.P009.sc_lower_null`: `𝒩(0, 1)`, the open interval `(-1, 1)`, two arms,
`C = 100`, the constant family of LML's `UCB` (in `𝒮_{100}((-1, 1))`) and `c = -3`. -/
lemma sc_lower_null_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      ∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
    IsOpen (Set.Ioo (-1 : ℝ) 1) ∧ (Set.Ioo (-1 : ℝ) 1).OrdConnected ∧
    Set.Ioo (-1 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    Nontrivial (Fin 2) ∧ (0 : ℝ) < 100 ∧
    IsUniformlySuperFastConvergentFamily (fun _ ↦ ucbAlgorithm 2 3)
      (expFamilyClass (α := Fin 2) (gaussianReal 0 1) (Set.Ioo (-1) 1)) 100 ∧
    (-3 : ℝ) < -5 / 2 :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, isOpen_Ioo, Set.ordConnected_Ioo,
    by simp [integrableExpSet_id_gaussianReal], inferInstance, by norm_num,
    ucb_isUniformlySuperFastConvergent_gaussian, by norm_num⟩

/-- `Incognita.Statements.P009.sc_lower_null_anytime`: as `sc_lower_null`, with the anytime
learner LML's `UCB` and `c = -2`. -/
lemma sc_lower_null_anytime_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      ∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧
    IsOpen (Set.Ioo (-1 : ℝ) 1) ∧ (Set.Ioo (-1 : ℝ) 1).OrdConnected ∧
    Set.Ioo (-1 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    Nontrivial (Fin 2) ∧ (0 : ℝ) < 100 ∧
    IsUniformlySuperFastConvergent (ucbAlgorithm 2 3)
      (expFamilyClass (α := Fin 2) (gaussianReal 0 1) (Set.Ioo (-1) 1)) 100 ∧
    (-2 : ℝ) < -3 / 2 :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, isOpen_Ioo, Set.ordConnected_Ioo,
    by simp [integrableExpSet_id_gaussianReal], inferInstance, by norm_num,
    ucb_isUniformlySuperFastConvergent_gaussian, by norm_num⟩

/-- `Incognita.Statements.P009.sc_upper_pointwise`: two arms, `M = 1`, `C = 100 > 2`, and the class
`𝒮_{100}((-1, 1))` is not empty (the constant family of LML's `UCB`). -/
lemma sc_upper_pointwise_satisfiable :
    Nontrivial (Fin 2) ∧ (0 : ℝ) < 1 ∧ (2 : ℝ) < 100 ∧
    ∃ π : ℕ → Algorithm Unit (Fin 2) ℝ, IsUniformlySuperFastConvergentFamily π
      (expFamilyClass (gaussianReal 0 1) (Set.Ioo (-1) 1)) 100 :=
  ⟨inferInstance, one_pos, by norm_num, _, ucb_isUniformlySuperFastConvergent_gaussian⟩

/-- `Incognita.Statements.P009.ucbA_sc_upper_anytime`: `M = 2`, `κ = 0`, `ℓ_min = 1`; `UCB-A` with
`β = 3/2` exists on `Bool`; `exampleθ ∈ (-2, 2)^Bool` with the sub-optimal arm `false`. -/
lemma ucbA_sc_upper_anytime_satisfiable :
    (0 : ℝ) < 2 ∧ max 1 (1 - 0) ≤ (1 : ℝ) ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun t _ ↦ anytimeLevel (3 / 2) 0 1 t)) ∧
    (∀ k, exampleθ k ∈ Set.Ioo (-2 : ℝ) 2) ∧ exampleθ false < ⨆ k, exampleθ k := by
  refine ⟨by norm_num, by norm_num, exists_isIndexPolicy_gaussianIndex _, fun k ↦ ?_,
    exampleθ_false_lt⟩
  have := exampleθ_mem k
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- `Incognita.Statements.P009.ucbC_pointwise`: `β = 0`, `κ = 0`; `UCB-C` exists at every horizon on
`Bool`; `exampleθ` with the sub-optimal arm `false`. -/
lemma ucbC_pointwise_satisfiable :
    (0 : ℝ) ≤ 0 ∧ (∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ _ ↦ constantLevel 0 0 T)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨le_rfl, fun _ ↦ exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.ucbC_not_uniform`: `Bool`; `c = -2`; `β = 2 > 3/2`, `κ = 0`, and
`UCB-C` exists at every horizon. -/
lemma ucbC_not_uniform_satisfiable :
    Nontrivial Bool ∧ (-2 : ℝ) < -3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
    ∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ _ ↦ constantLevel 2 0 T) :=
  ⟨inferInstance, by norm_num, by norm_num, fun _ ↦ exists_isIndexPolicy_gaussianIndex _⟩

/-- `Incognita.Statements.P009.ucbC_price`: `β = 0`, `κ = 0`; `UCB-C` exists at every horizon on
`Bool`. -/
lemma ucbC_price_satisfiable :
    (0 : ℝ) ≤ 0 ∧ ∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ _ ↦ constantLevel 0 0 T) :=
  ⟨le_rfl, fun _ ↦ exists_isIndexPolicy_gaussianIndex _⟩

/-- `Incognita.Statements.P009.price_lower_eq_empty`: `Bool`, `p = 0`, `c = -2 < -3/2`, `B = 0`,
`T₀ = 3`. -/
lemma price_lower_eq_empty_satisfiable :
    Nontrivial Bool ∧ (0 : ℝ) ≤ 0 ∧ (-2 : ℝ) < -3 / 2 - 0 ∧ (0 : ℝ) ≤ 0 ∧ 3 ≤ 3 :=
  ⟨inferInstance, le_rfl, by norm_num, le_rfl, le_rfl⟩

/-- `Incognita.Statements.P009.price_lower_anytime_eq_empty`: `Bool`, `p = 0`, `c = -1 < -1/2`,
`B = 0`, `T₀ = 3`. -/
lemma price_lower_anytime_eq_empty_satisfiable :
    Nontrivial Bool ∧ (0 : ℝ) ≤ 0 ∧ (-1 : ℝ) < -1 / 2 - 0 ∧ (0 : ℝ) ≤ 0 ∧ 3 ≤ 3 :=
  ⟨inferInstance, le_rfl, by norm_num, le_rfl, le_rfl⟩

/-- `Incognita.Statements.P009.ucbP_price_upper`: `p = 0`, `κ = 2`, `c₀ = 1/500`; `UCB-P` exists at
every horizon on `Bool`. -/
lemma ucbP_price_upper_satisfiable :
    (0 : ℝ) ≤ 0 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 500 ∧ (1 / 500 : ℝ) ≤ 1 / 500 ∧
    ∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ n ↦ ucbpLevel 0 2 (1 / 500) T n) :=
  ⟨le_rfl, le_rfl, by norm_num, le_rfl, fun _ ↦ exists_isIndexPolicy_gaussianIndex _⟩

/-- `Incognita.Statements.P009.scClass_empty_gaussian`: `Bool`, `C = 1`, `T₀ = 2` (the conclusion
is about every learner). -/
lemma scClass_empty_gaussian_satisfiable : Nontrivial Bool ∧ (0 : ℝ) < 1 ∧ 2 ≤ 2 :=
  ⟨inferInstance, one_pos, le_rfl⟩

/-- `Incognita.Statements.P009.scClass_empty_gaussian_class`: `Bool` and `C = 1`. -/
lemma scClass_empty_gaussian_class_satisfiable : Nontrivial Bool ∧ (0 : ℝ) < 1 :=
  ⟨inferInstance, one_pos⟩

/-! ### `lem:continuity` -/

/-- `Incognita.Statements.P009.counts_continuity_bound`: `𝒩(0, 1)`, `Bool`, and the instances
`exampleθ` and `0`, whose parameters are natural parameters (the conclusion quantifies over every
horizon, learner and arm). -/
lemma counts_continuity_bound_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      ∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ Nontrivial Bool ∧
    (∀ j, exampleθ j ∈ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    ∀ j, (fun _ : Bool ↦ (0 : ℝ)) j ∈ interior (integrableExpSet id (gaussianReal 0 1)) :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, inferInstance,
    fun _ ↦ by simp [integrableExpSet_id_gaussianReal],
    fun _ ↦ by simp [integrableExpSet_id_gaussianReal]⟩

/-- `Incognita.Statements.P009.counts_continuous`: `𝒩(0, 1)` and `Bool`. -/
lemma counts_continuous_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      ∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ Nontrivial Bool :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, inferInstance⟩

/-- `Incognita.Statements.P009.counts_lipschitz_gaussian`: its only hypothesis is `K ≥ 2`;
`Bool`. -/
lemma counts_lipschitz_gaussian_satisfiable : Nontrivial Bool := inferInstance

/-! ### The tools of Appendix `sec:pf-hk` -/

/-- The divergence of two laws of the Gaussian family: `I(t, w) = (t - w)² / 2`. -/
lemma toReal_klDiv_expFamily_gaussian (t w : ℝ) :
    (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id t)
      ((gaussianReal 0 1).expFamily id w)).toReal = (t - w) ^ 2 / 2 := by
  rw [LMLExplore.expFamily_gaussianReal, LMLExplore.expFamily_gaussianReal,
    LMLExplore.klDiv_gaussianReal_gaussianReal_same_var one_ne_zero,
    ENNReal.toReal_ofReal (by positivity)]
  simp

/-- An i.i.d. sequence of law `P_θ` of the Gaussian family: the coordinates of the product
measure (`iIndepFun_infinitePi`, `Measure.infinitePi_map_eval`). -/
lemma exists_iid_expFamily_gaussian (θ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id θ) P) ∧ iIndepFun X P := by
  have : IsProbabilityMeasure ((gaussianReal 0 1).expFamily id θ) := by
    rw [LMLExplore.expFamily_gaussianReal]
    infer_instance
  exact ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ ↦ (gaussianReal 0 1).expFamily id θ,
    inferInstance, fun i ω ↦ ω i, fun i ↦ measurable_pi_apply i,
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩,
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id⟩

/-- On `[0, 1]`, for `w = 1/2`, every level `ℓ > 0` and every `n ≥ 1`, the function `s_n` of
`lem:glr-index`(iii) has a maximiser `λ* ∈ [0, 1/2)` (`exists_glr_halfLine`), and an i.i.d.
sequence of law `P_{λ*}` exists. -/
lemma exists_maximiser_iid_gaussian {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ lam ∈ Set.Ico (0 : ℝ) (1 / 2), (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) t - ℓ / n) / (1 / 2 - t) ≤
        (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) lam - ℓ / n) /
          (1 / 2 - lam)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → ℝ),
        (∀ i, HasLaw (Y i) ((gaussianReal 0 1).expFamily id lam) P) ∧ iIndepFun Y P := by
  obtain ⟨lam, hlam, z, hmax, hz, -⟩ := exists_glr_halfLine Icc_subset_interior_gaussian hℓ hn
    (w := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨Ω, mΩ, P, hP, Y, -, hY, hind⟩ := exists_iid_expFamily_gaussian lam
  exact ⟨lam, hlam, fun t ht ↦ hz ▸ hmax t ht, Ω, mΩ, P, hP, Y, hY, hind⟩

/-- `Incognita.Statements.P009.glr_index_event`: `𝒩(0, 1)` and `[0, 1]` (the conclusion
quantifies over the mean, the count and the level). -/
lemma glr_index_event_satisfiable :
    SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1)) :=
  gaussian_compact_hyps

/-- `Incognita.Statements.P009.glr_index_compare`: `𝒩(0, 1)`, `[0, 1]` and `λ = 1`. -/
lemma glr_index_compare_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨gaussian_compact_hyps, by norm_num⟩

/-- `Incognita.Statements.P009.glr_index_halfLine`: `𝒩(0, 1)`, `[0, 1]`, `ℓ = 1`, `n = 1` and
`w = 1`. -/
lemma glr_index_halfLine_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 ∧ 1 ≤ 1 ∧ (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨gaussian_compact_hyps, one_pos, le_rfl, by norm_num⟩

/-- `Incognita.Statements.P009.mills_identity`: `𝒩(0, 1)`, `[0, 1]`, `w = 1/2`, `θ = 1`, `ℓ = 1`,
`n = 1`, a maximiser `λ*`, and i.i.d. sequences of laws `P_1` and `P_{λ*}`. -/
lemma mills_identity_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ 1 ≤ 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id 1) P) ∧ iIndepFun X P) ∧
    ∃ lam ∈ Set.Ico (0 : ℝ) (1 / 2), (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) t - 1 / (1 : ℕ)) /
          (1 / 2 - t) ≤
        (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) lam - 1 / (1 : ℕ)) /
          (1 / 2 - lam)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → ℝ),
        (∀ i, HasLaw (Y i) ((gaussianReal 0 1).expFamily id lam) P) ∧ iIndepFun Y P :=
  ⟨gaussian_compact_hyps, by norm_num, by norm_num, le_rfl, one_pos, le_rfl,
    exists_iid_expFamily_gaussian 1, exists_maximiser_iid_gaussian one_pos le_rfl⟩

/-- `Incognita.Statements.P009.mills_bound`: the instance of `mills_identity_satisfiable` without
the sequence of law `P_θ`: `𝒩(0, 1)`, `[0, 1]`, `w = 1/2`, `θ = 1`, `ℓ = 1`, `n = 1`, a maximiser
`λ*`, and an i.i.d. sequence of law `P_{λ*}`. -/
lemma mills_bound_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ 1 ≤ 1 ∧
    ∃ lam ∈ Set.Ico (0 : ℝ) (1 / 2), (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) t - 1 / (1 : ℕ)) /
          (1 / 2 - t) ≤
        (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) lam - 1 / (1 : ℕ)) /
          (1 / 2 - lam)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → ℝ),
        (∀ i, HasLaw (Y i) ((gaussianReal 0 1).expFamily id lam) P) ∧ iIndepFun Y P :=
  ⟨gaussian_compact_hyps, by norm_num, by norm_num, le_rfl, one_pos, le_rfl,
    exists_maximiser_iid_gaussian one_pos le_rfl⟩

/-- `Incognita.Statements.P009.mills_gaussian_zone`: `𝒩(0, 1)`, `[0, 1]`, `w = 1/2`, `θ = 1`,
`ℓ = 1/16`, `n = 1`, in the Gaussian zone `ℓ/n = 1/16 < I(0, 1/2) = 1/8`, a maximiser `λ*`, and an
i.i.d. sequence of law `P_{λ*}`. -/
lemma mills_gaussian_zone_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 16 ∧ 1 ≤ 1 ∧
    (1 / 16 : ℝ) / (1 : ℕ) < (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id 0)
      ((gaussianReal 0 1).expFamily id (1 / 2))).toReal ∧
    ∃ lam ∈ Set.Ico (0 : ℝ) (1 / 2), (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) t - 1 / 16 / (1 : ℕ)) /
          (1 / 2 - t) ≤
        (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) lam - 1 / 16 / (1 : ℕ)) /
          (1 / 2 - lam)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℕ → Ω → ℝ),
        (∀ i, HasLaw (Y i) ((gaussianReal 0 1).expFamily id lam) P) ∧ iIndepFun Y P :=
  ⟨gaussian_compact_hyps, by norm_num, by norm_num, le_rfl, by norm_num, le_rfl,
    by rw [toReal_klDiv_expFamily_gaussian]; norm_num,
    exists_maximiser_iid_gaussian (by norm_num) le_rfl⟩

/-- `Incognita.Statements.P009.mills_restricted_zone`: `𝒩(0, 1)`, `[0, 1]`, `w = 1/2`, `θ = 1`,
`ℓ = 1`, `n = 1`, a maximiser `λ*`, in the restricted zone `I(0, 1/2) = 1/8 ≤ ℓ/n = 1`. -/
lemma mills_restricted_zone_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ 1 ≤ 1 ∧
    (∃ lam ∈ Set.Ico (0 : ℝ) (1 / 2), (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) t - 1 / (1 : ℕ)) /
          (1 / 2 - t) ≤
        (cgf id (gaussianReal 0 1) (1 / 2) - cgf id (gaussianReal 0 1) lam - 1 / (1 : ℕ)) /
          (1 / 2 - lam))) ∧
    (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id 0)
      ((gaussianReal 0 1).expFamily id (1 / 2))).toReal ≤ (1 : ℝ) / (1 : ℕ) := by
  obtain ⟨lam, hlam, hmax, -⟩ := exists_maximiser_iid_gaussian one_pos (le_refl 1)
  refine ⟨gaussian_compact_hyps, by norm_num, by norm_num, le_rfl, one_pos, le_rfl,
    ⟨lam, hlam, hmax⟩, ?_⟩
  rw [toReal_klDiv_expFamily_gaussian]
  norm_num

/-- `Incognita.Statements.P009.sum_failures`: `𝒩(0, 1)`, `[0, 1]`, `w = 1/2`, `θ = 1`, `ℓ = 1`,
and an i.i.d. sequence of law `P_1`. -/
lemma sum_failures_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id 1) P) ∧ iIndepFun X P) :=
  ⟨gaussian_compact_hyps, by norm_num, by norm_num, le_rfl, one_pos,
    exists_iid_expFamily_gaussian 1⟩

/-- `Incognita.Statements.P009.blocks_kl_window`: `𝒩(0, 1)`, `[0, 1]`, `λ = 1/2`, `ℓ = 1`, an
i.i.d. sequence of law `P_{1/2}`, `η = 1` and `N = 1`. -/
lemma blocks_kl_window_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 :=
  ⟨gaussian_compact_hyps, by norm_num, one_pos, exists_iid_expFamily_gaussian (1 / 2), one_pos,
    le_rfl⟩

/-- `Incognita.Statements.P009.blocks_kl_horizon`: `𝒩(0, 1)`, `[0, 1]`, `λ = 1/2`, `ℓ = 1`, an
i.i.d. sequence of law `P_{1/2}`, and `T = 3`. -/
lemma blocks_kl_horizon_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) ∧
    3 ≤ 3 :=
  ⟨gaussian_compact_hyps, by norm_num, one_pos, exists_iid_expFamily_gaussian (1 / 2), le_rfl⟩

/-- `Incognita.Statements.P009.normal_kl_passage`: `𝒩(0, 1)`, `[0, 1]`, `θ_a = 1/2`, `w = 1`,
`ℓ = 1`, and an i.i.d. sequence of law `P_{1/2}`. -/
lemma normal_kl_passage_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) < 1 ∧
    (0 : ℝ) < 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) :=
  ⟨gaussian_compact_hyps, by norm_num, by norm_num, by norm_num, one_pos,
    exists_iid_expFamily_gaussian (1 / 2)⟩

/-- `Incognita.Statements.P009.normal_kl_returns`: the instance of `normal_kl_passage_satisfiable`
(the two statements have the same hypotheses). -/
lemma normal_kl_returns_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) < 1 ∧
    (0 : ℝ) < 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) :=
  normal_kl_passage_satisfiable

/-- `Incognita.Statements.P009.gauss_mixture_martingale`: the coordinates of the product of
`𝒩(0, 1)` (the law `P_0` of the Gaussian family), measurable, and `ϱ = 1`. -/
lemma gauss_mixture_martingale_satisfiable :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧ (0 : ℝ) < 1 := by
  refine ⟨?_, one_pos⟩
  have h := exists_iid_expFamily_gaussian 0
  simp only [LMLExplore.expFamily_gaussianReal, mul_zero, add_zero] at h
  exact h

/-- `Incognita.Statements.P009.sum_exp_neg_sqrt`: `y = 1`. -/
lemma sum_exp_neg_sqrt_satisfiable : (0 : ℝ) < 1 :=
  one_pos

/-- `Incognita.Statements.P009.sum_rpow_exp_neg_sqrt`: `c = 1` and `ζ = 1`. -/
lemma sum_rpow_exp_neg_sqrt_satisfiable : (0 : ℝ) < 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨one_pos, by norm_num⟩

/-- `Incognita.Statements.P009.sum_unimodal_le_integral`: `φ = 1_{(0, 1]}`, bounded by `1`, of mode
`x* = 1`, and
`x_j = j + 1`, `h = 1`. -/
lemma sum_unimodal_le_integral_satisfiable :
    (∀ x : ℝ, 0 < x → 0 ≤ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ∧
    MeasureTheory.IntegrableOn ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioi 0) ∧
    BddAbove ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) '' Set.Ioi 0) ∧
    MonotoneOn ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioc 0 1) ∧
    AntitoneOn ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ici 1 ∩ Set.Ioi 0) ∧
    (0 : ℝ) < 1 ∧
    (0 : ℝ) < (fun j : ℕ ↦ (j : ℝ) + 1) 0 ∧
    ∀ j : ℕ, (fun j : ℕ ↦ (j : ℝ) + 1) j + 1 ≤ (fun j : ℕ ↦ (j : ℝ) + 1) (j + 1) := by
  refine ⟨fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_,
    ⟨1, by rintro _ ⟨y, -, rfl⟩; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y⟩, ?_, ?_,
    one_pos,
    by norm_num, fun j ↦ by push_cast; linarith⟩
  · refine MeasureTheory.Integrable.integrableOn ?_
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp)
  · intro x hx y hy _
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · intro x hx y hy hxy
    replace hx := hx.1
    replace hy := hy.1
    rcases (Set.mem_Ici.mp hx).lt_or_eq with h | h
    · simp [Set.indicator_of_notMem (show y ∉ Set.Ioc (0 : ℝ) 1 from fun h' ↦ by
        have := h'.2; linarith [Set.mem_Ici.mp hy]),
        Set.indicator_of_notMem (show x ∉ Set.Ioc (0 : ℝ) 1 from fun h' ↦ by linarith [h'.2])]
    · subst h
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y |>.trans (by simp)

/-- `Incognita.Statements.P009.sum_unimodal_le_integral_v2` (correction SC1, the hypotheses of
`sum_unimodal_le_integral`): `φ = 1_{(0, 1]}`, bounded by `1`, of mode `x* = 1`, and `x_j = j + 1`,
`h = 1`. -/
lemma sum_unimodal_le_integral_v2_satisfiable :
    (∀ x : ℝ, 0 < x → 0 ≤ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ∧
    MeasureTheory.IntegrableOn ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioi 0) ∧
    BddAbove ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) '' Set.Ioi 0) ∧
    MonotoneOn ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioc 0 1) ∧
    AntitoneOn ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Ici 1 ∩ Set.Ioi 0) ∧
    (0 : ℝ) < 1 ∧
    (0 : ℝ) < (fun j : ℕ ↦ (j : ℝ) + 1) 0 ∧
    ∀ j : ℕ, (fun j : ℕ ↦ (j : ℝ) + 1) j + 1 ≤ (fun j : ℕ ↦ (j : ℝ) + 1) (j + 1) :=
  sum_unimodal_le_integral_satisfiable

/-- An i.i.d. sequence of law `𝒩(0, 1)`, measurable: the coordinates of the product measure. -/
lemma exists_iid_gaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P :=
  gauss_mixture_martingale_satisfiable.1

/-- `Incognita.Statements.P009.crossing_drift`: an i.i.d. `𝒩(0, 1)` sequence, `b = γ = 1` and
`m = 1`. -/
lemma crossing_drift_satisfiable :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 1 ≤ 1 :=
  ⟨exists_iid_gaussian, one_pos, one_pos, le_rfl⟩

/-- `Incognita.Statements.P009.crossing_sqrt`: a measurable i.i.d. `𝒩(0, 1)` sequence, `b = 1`
and `m = 1`. -/
lemma crossing_sqrt_satisfiable :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (0 : ℝ) < 1 ∧ 1 ≤ 1 :=
  ⟨exists_iid_gaussian, one_pos, le_rfl⟩

/-- `Incognita.Statements.P009.psi2_neg_le`: `b = 1`. -/
lemma psi2_neg_le_satisfiable : (0 : ℝ) < 1 :=
  one_pos

/-- `Incognita.Statements.P009.sum_normal_tail`: `b = Δ = 1`. -/
lemma sum_normal_tail_satisfiable : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ⟨one_pos, one_pos⟩

/-- `Incognita.Statements.P009.pstar_bound`: `b = 1` and `m = 1`. -/
lemma pstar_bound_satisfiable : (1 : ℝ) ≤ 1 ∧ 1 ≤ 1 :=
  ⟨le_rfl, le_rfl⟩

/-- The window `[0, 1]` of the Gaussian family: its ends are natural parameters, and
`ψ'' = 1` on it. -/
lemma gaussian_window_hyps :
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
      (1 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
      ∀ t : ℝ, iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t = 1 := by
  refine ⟨Icc_subset_interior_gaussian (by norm_num), Icc_subset_interior_gaussian (by norm_num),
    fun t ↦ ?_⟩
  rw [LMLExplore.iteratedDeriv_two_cgf_gaussianReal]
  simp

/-- `Incognita.Statements.P009.glr_window_maximal`: `𝒩(0, 1)`, the window `[0, 1]`, `λ = 1/2`, an
i.i.d. sequence of law `P_{1/2}`, `N = 1` and `y = 1`. -/
lemma glr_window_maximal_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (1 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) ∧
    1 ≤ 1 ∧ (0 : ℝ) < 1 :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, gaussian_window_hyps.1,
    gaussian_window_hyps.2.1, by norm_num, by norm_num, exists_iid_expFamily_gaussian (1 / 2),
    le_rfl, one_pos⟩

/-- `Incognita.Statements.P009.glr_window_expected_max`: the instance of
`glr_window_maximal_satisfiable`, with `n̄ = 1`. -/
lemma glr_window_expected_max_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (1 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) ∧
    (1 : ℝ) ≤ 1 :=
  ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, gaussian_window_hyps.1,
    gaussian_window_hyps.2.1, by norm_num, by norm_num, exists_iid_expFamily_gaussian (1 / 2),
    le_rfl⟩

/-- `Incognita.Statements.P009.robbins_mixture`: `𝒩(0, 1)`, the window `[0, 1]`, `v₋ = v₊ = 1`
(`ψ'' = 1`), `λ = 1/2`, a measurable i.i.d. sequence of law `P_{1/2}`, and `n₁ = 1`. -/
lemma robbins_mixture_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t ≤ 1) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) ∧
    (0 : ℝ) < 1 :=
  ⟨gaussian_compact_hyps, one_pos, fun t _ ↦ (gaussian_window_hyps.2.2 t).ge,
    fun t _ ↦ (gaussian_window_hyps.2.2 t).le, by norm_num, exists_iid_expFamily_gaussian (1 / 2),
    one_pos⟩

/-- `Incognita.Statements.P009.robbins_expected_excess`: the instance of
`robbins_mixture_satisfiable`, with `n₀ = 8 = 8 / (v₋ |W⁻|²)`. -/
lemma robbins_expected_excess_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t ≤ 1) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) ∧
    (0 : ℝ) < 8 ∧ 8 / (1 * (1 - 0) ^ 2) ≤ (8 : ℝ) :=
  ⟨gaussian_compact_hyps, one_pos, fun t _ ↦ (gaussian_window_hyps.2.2 t).ge,
    fun t _ ↦ (gaussian_window_hyps.2.2 t).le, by norm_num, exists_iid_expFamily_gaussian (1 / 2),
    by norm_num, by norm_num⟩

/-- `Incognita.Statements.P009.gauss_tail_shift`: `b = 1` and `u = 0`. -/
lemma gauss_tail_shift_satisfiable : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 :=
  ⟨one_pos, le_rfl⟩

/-- `Incognita.Statements.P009.gauss_tail_sums`: `b = 1` (the conclusion quantifies over `ξ`, `x`
and `T`). -/
lemma gauss_tail_sums_satisfiable : (0 : ℝ) < 1 :=
  one_pos

/-- `Incognita.Statements.P009.pstar_bound_sharp`: `b = 1` and `m = 1`. -/
lemma pstar_bound_sharp_satisfiable : (1 : ℝ) ≤ 1 ∧ 1 ≤ 1 :=
  ⟨le_rfl, le_rfl⟩

/-- `Incognita.Statements.P009.concave_boundary_crossing`: `κ_M = 1`, `K = 2`, `c_M = 0`, `T = 3`,
`ℓ = 1`, an i.i.d. `𝒩(0, 1)` sequence and `x = 1`. -/
lemma concave_boundary_crossing_satisfiable :
    (0 : ℝ) < 1 ∧ 2 ≤ 2 ∧ (0 : ℝ) ≤ 0 ∧ 3 ≤ 3 ∧ (0 : ℝ) < 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (0 : ℝ) < 1 :=
  ⟨one_pos, le_rfl, le_rfl, le_rfl, one_pos, exists_iid_gaussian, one_pos⟩

/-- `Incognita.Statements.P009.gaussian_index_blocks`: an i.i.d. `𝒩(0, 1)` sequence (`θ₀ = 0`),
`x = 1`, `G = 0` and `m = M = 1`. -/
lemma gaussian_index_blocks_satisfiable :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) (gaussianReal 0 1) P) ∧ iIndepFun X P) ∧
    (0 : ℝ) < 1 ∧ (∀ t : ℝ, 1 ≤ t → (0 : ℝ) ≤ (fun _ ↦ 0 : ℝ → ℝ) t) ∧
    AntitoneOn (fun _ ↦ 0 : ℝ → ℝ) (Set.Ici 1) ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 :=
  ⟨exists_iid_gaussian, one_pos, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, le_rfl, le_rfl⟩

/-- The setting of the mixture lemma for the Gaussian family: under `ℙ t` (the product of
`P_t = 𝒩(t, 1)`) the coordinates are i.i.d. of law `P_t`; the randomization is trivial
(`U : Ω → Unit`) and the stopping time is `τ = 0`. -/
lemma exists_mixture_setting_gaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (U : Ω → Unit)
      (τ : Ω → ℕ∞), (∀ t, IsProbabilityMeasure (P t)) ∧ (∀ i, Measurable (X i)) ∧
      Measurable U ∧ (∀ t i, HasLaw (X i) ((gaussianReal 0 1).expFamily id t) (P t)) ∧
      (∀ t, iIndepFun X (P t)) ∧ (∀ t, IndepFun U (fun ω i ↦ X i ω) (P t)) ∧
      (∀ t, (P t).map U = (P 0).map U) ∧
      (∀ n : ℕ, @MeasurableSet Ω
        (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
        {ω | τ ω ≤ n}) ∧
      ∀ t, ∫⁻ ω, (τ ω : ENNReal) ∂(P t) = 0 := by
  have hP : ∀ t, IsProbabilityMeasure ((gaussianReal 0 1).expFamily id t) := fun t ↦ by
    rw [LMLExplore.expFamily_gaussianReal]
    infer_instance
  refine ⟨ℕ → ℝ, inferInstance,
    fun t ↦ Measure.infinitePi fun _ ↦ (gaussianReal 0 1).expFamily id t, fun i ω ↦ ω i,
    fun _ ↦ (), fun _ ↦ 0, fun t ↦ inferInstance, fun i ↦ measurable_pi_apply i, measurable_const,
    fun t i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩,
    fun t ↦ iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id,
    fun t ↦ indepFun_const_left _ _, fun t ↦ ?_, fun n ↦ ?_, fun t ↦ by simp⟩
  · simp [Measure.map_const]
  · simp

/-- The numbers of the witnesses of `lem:mixture`: `ϑ = 0`, `u₀ = 128`, `u₁ = 256`, `ℓ̄ = 64`,
`v₋ = v₊ = 1` (so `r = 1` and `n* = 1`). -/
lemma mixture_numbers :
    (4 : ℝ) * 64 ^ 2 / (1 * 128 ^ 2) = 1 ∧ Real.log (256 / 128) * √64 ≤ Real.exp 8 := by
  refine ⟨by norm_num, ?_⟩
  have h8 : √(64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : Real.log (256 / 128 : ℝ) ≤ 1 := by
    rw [show (256 / 128 : ℝ) = 2 by norm_num]
    exact (Real.log_two_lt_d9.trans (by norm_num)).le
  have hexp := Real.add_one_le_exp (8 : ℝ)
  rw [h8]
  nlinarith

/-- `Incognita.Statements.P009.mixture_lower`: `𝒩(0, 1)`, `ϑ = 0`, `u₀ = 128`, `u₁ = 256`,
`ε = 1`, `ℓ̄ = 64`, `δ = 0`, `v₋ = v₊ = 1`, the setting of `exists_mixture_setting_gaussian`
(`τ = 0`), and the two conditions of (i): `ℓ̄ ≥ 1/q_1 = 4` and
`log 2 · 8 ≤ e^{q_1 ℓ̄ / 2} = e^8`. -/
lemma mixture_lower_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) < 128 ∧ (128 : ℝ) < 256 ∧ (1 : ℝ) ∈ Set.Ioc 0 1 ∧ (0 : ℝ) < 64 ∧
    (0 : ℝ) ∈ Set.Icc 0 (128 / 64) ∧
    Set.Icc ((0 : ℝ) - (1 + 1) * 256) (0 + 0) ⊆ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) < 1 ∧
    (∀ t : ℝ, (1 : ℝ) ≤ iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t) ∧
    (∀ t : ℝ, iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t ≤ 1) ∧
    (1 : ℝ) ≤ 4 * 64 ^ 2 / (1 * 128 ^ 2) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (U : Ω → Unit)
      (τ : Ω → ℕ∞), (∀ t, IsProbabilityMeasure (P t)) ∧ (∀ i, Measurable (X i)) ∧
      Measurable U ∧ (∀ t i, HasLaw (X i) ((gaussianReal 0 1).expFamily id t) (P t)) ∧
      (∀ t, iIndepFun X (P t)) ∧ (∀ t, IndepFun U (fun ω i ↦ X i ω) (P t)) ∧
      (∀ t, (P t).map U = (P 0).map U) ∧
      (∀ n : ℕ, @MeasurableSet Ω
        (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
        {ω | τ ω ≤ n}) ∧
      ∀ u : ℝ, ENNReal.ofReal (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id (0 - u))
          ((gaussianReal 0 1).expFamily id 0)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(P (0 - u)) ≤
        ENNReal.ofReal 64) ∧
    1 / min (1 / (4 * (1 / 1 : ℝ))) ((1 ^ 2 / (1 / 1 * (1 + 2 * 1))) /
      (1 + 1 ^ 2 / (1 / 1 * (1 + 2 * 1)))) ≤ (64 : ℝ) ∧
    Real.log (256 / 128) * √64 ≤ Real.exp (min (1 / (4 * (1 / 1 : ℝ)))
      ((1 ^ 2 / (1 / 1 * (1 + 2 * 1))) / (1 + 1 ^ 2 / (1 / 1 * (1 + 2 * 1)))) * 64 / 2) := by
  obtain ⟨Ω, mΩ, P, X, U, τ, hP, hXm, hUm, hX, hXind, hU, hUlaw, hτ, hτ0⟩ :=
    exists_mixture_setting_gaussian
  have hq : min (1 / (4 * (1 / 1 : ℝ))) ((1 ^ 2 / (1 / 1 * (1 + 2 * 1))) /
      (1 + 1 ^ 2 / (1 / 1 * (1 + 2 * 1)))) = 1 / 4 := by norm_num
  refine ⟨⟨inferInstance, inferInstance, gaussian_not_ae_eq_const⟩, gaussian_window_hyps.1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun t _ ↦ by simp,
    one_pos, fun t ↦ (gaussian_window_hyps.2.2 t).ge, fun t ↦ (gaussian_window_hyps.2.2 t).le,
    mixture_numbers.1.ge, ⟨Ω, mΩ, P, X, U, τ, hP, hXm, hUm, hX, hXind, hU, hUlaw, hτ,
      fun u ↦ by simp [hτ0]⟩, by rw [hq]; norm_num, ?_⟩
  rw [hq, show (1 / 4 : ℝ) * 64 / 2 = 8 by norm_num]
  exact mixture_numbers.2

/-- `Incognita.Statements.P009.mixture_lower_localized`: the instance of
`mixture_lower_satisfiable` (`ε = 1`), and the three conditions of (ii): `ℓ̄ = 64 ≥ max {24, 20}`,
`log 2 · 8 ≤ e^{ℓ̄/8} = e^8` and `2 J(n*) = 2 J(1) = 2 ≤ e^{ℓ̄/64} = e`. -/
lemma mixture_lower_localized_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) < 128 ∧ (128 : ℝ) < 256 ∧ (0 : ℝ) < 64 ∧ (0 : ℝ) ∈ Set.Icc 0 (128 / 64) ∧
    Set.Icc ((0 : ℝ) - 2 * 256) (0 + 0) ⊆ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) < 1 ∧
    (∀ t : ℝ, (1 : ℝ) ≤ iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t) ∧
    (∀ t : ℝ, iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t ≤ 1) ∧
    (1 : ℝ) ≤ 4 * 64 ^ 2 / (1 * 128 ^ 2) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (U : Ω → Unit)
      (τ : Ω → ℕ∞), (∀ t, IsProbabilityMeasure (P t)) ∧ (∀ i, Measurable (X i)) ∧
      Measurable U ∧ (∀ t i, HasLaw (X i) ((gaussianReal 0 1).expFamily id t) (P t)) ∧
      (∀ t, iIndepFun X (P t)) ∧ (∀ t, IndepFun U (fun ω i ↦ X i ω) (P t)) ∧
      (∀ t, (P t).map U = (P 0).map U) ∧
      (∀ n : ℕ, @MeasurableSet Ω
        (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
        {ω | τ ω ≤ n}) ∧
      ∀ u : ℝ, ENNReal.ofReal (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id (0 - u))
          ((gaussianReal 0 1).expFamily id 0)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(P (0 - u)) ≤
        ENNReal.ofReal 64) ∧
    max (24 * (1 / 1 : ℝ)) 20 ≤ 64 ∧
    Real.log (256 / 128) * √64 ≤ Real.exp (64 / (8 * (1 / 1 : ℝ))) ∧
    2 * ((⌊Real.logb 2 (4 * 64 ^ 2 / (1 * 128 ^ 2))⌋₊ : ℝ) + 1) ≤
      Real.exp (64 / (64 * (1 / 1 : ℝ))) := by
  obtain ⟨h𝔪, h0, -, -, -, -, -, -, -, hv, hv', hn, hset, -, -⟩ := mixture_lower_satisfiable
  refine ⟨h𝔪, h0, by norm_num, by norm_num, by norm_num, by norm_num, fun t _ ↦ by simp,
    one_pos, hv, hv', hn, hset, by norm_num, ?_, ?_⟩
  · rw [show (64 : ℝ) / (8 * (1 / 1)) = 8 by norm_num]
    exact mixture_numbers.2
  · rw [mixture_numbers.1, show (64 : ℝ) / (64 * (1 / 1)) = 1 by norm_num]
    have := Real.exp_one_gt_d9
    simp only [Real.logb_one, Nat.floor_zero, Nat.cast_zero, zero_add]
    linarith

/-- `Incognita.Statements.P009.mixture_constants_gaussian` has no hypothesis. -/
lemma mixture_constants_gaussian_satisfiable : True :=
  trivial

/-! ### The anytime upper bounds of Appendix `sec:pf-anytime` -/

/-- `Incognita.Statements.P009.raised_boundary_monotone`: `ϑ = 1` and `n = s = 1`. -/
lemma raised_boundary_monotone_satisfiable : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ 1 ≤ 1 :=
  ⟨one_pos, le_rfl, le_rfl⟩

/-- `Incognita.Statements.P009.normal_raised`: `ϑ = ℓ = Δ = 1`. -/
lemma normal_raised_satisfiable : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 :=
  ⟨one_pos, le_rfl⟩

/-- `Incognita.Statements.P009.raised_crossing`: an i.i.d. `𝒩(0, 1)` sequence, measurable, and
`ϑ = ℓ = γ = 1`. -/
lemma raised_crossing_satisfiable :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 :=
  ⟨exists_iid_gaussian, one_pos, le_rfl⟩

/-- `Incognita.Statements.P009.decomposition`: an i.i.d. `𝒩(0, 1)` sequence, the constant level
`ℓ = 1` (the boundary `G = √2`, for which (`eq:3-D`) holds with equality: `D_t(n, s)` does not
depend on `t`), `T = 2`, an index policy of this Gaussian index on `Bool`, and `exampleθ` with the
sub-optimal arm `false`. -/
lemma decomposition_satisfiable :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (∀ t n : ℕ, 1 ≤ t → 1 ≤ n → (0 : ℝ) < (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) t n) ∧ 2 ≤ 2 ∧
    (∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
      √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) t s) * √((n : ℝ) / s) -
          √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) t n) ≤
        √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) s s) * √((n : ℝ) / s) -
          √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) s n)) ∧
    (∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ 2 - 1 →
      √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) t s) * √((n : ℝ) / s) -
          √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) t n) ≤
        √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) 2 s) * √((n : ℝ) / s) -
          √(2 * (fun _ _ ↦ 1 : ℕ → ℕ → ℝ) 2 n)) ∧
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex fun _ _ ↦ 1)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨exists_iid_gaussian, fun _ _ _ _ ↦ one_pos, le_rfl, fun _ _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ _ _ ↦ le_rfl, exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.decomposition_margins` has no hypothesis. -/
lemma decomposition_margins_satisfiable : True :=
  trivial

/-- `Incognita.Statements.P009.decomp_raised`: `ϑ = 1`, `κ = 0`, `ℓ_min = 1`, an i.i.d.
`𝒩(0, 1)` sequence, `T = 2`, `UCB-R` with these parameters on `Bool`, and `exampleθ` with the
sub-optimal arm `false`. -/
lemma decomp_raised_satisfiable :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧ 2 ≤ 2 ∧
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex (raisedLevel (1 / 2) 0 1 1))) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨one_pos, le_rfl, exists_iid_gaussian, le_rfl, exists_isIndexPolicy_gaussianIndex _,
    exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.ucba_upper`: the constant level `ℓ = 1` (positive,
non-decreasing), `UCB-A` with it on `Bool`, `exampleθ` with the sub-optimal arm `false`, and
`T = 2`. -/
lemma ucba_upper_satisfiable :
    (∀ t : ℕ, 1 ≤ t → (0 : ℝ) < (fun _ ↦ 1 : ℕ → ℝ) t) ∧
    (∀ t t' : ℕ, 1 ≤ t → t ≤ t' → (fun _ ↦ 1 : ℕ → ℝ) t ≤ (fun _ ↦ 1 : ℕ → ℝ) t') ∧
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex fun _ _ ↦ 1)) ∧
    exampleθ false < ⨆ k, exampleθ k ∧ 2 ≤ 2 :=
  ⟨fun _ _ ↦ one_pos, fun _ _ _ _ ↦ le_rfl, exists_isIndexPolicy_gaussianIndex _,
    exampleθ_false_lt, le_rfl⟩

/-- `Incognita.Statements.P009.ucba_upper_anytime`: `β = 0`, `κ = 0`, `ℓ_min = 1`; `UCB-A` with this
level exists on `Bool`, and `exampleθ` has the sub-optimal arm `false`. -/
lemma ucba_upper_anytime_satisfiable :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun t _ ↦ anytimeLevel 0 0 1 t)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨le_rfl, by norm_num, one_pos, exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.anytime_upper_ucbR`: `ϑ = 1`, `κ = 0`, `ℓ_min = 1 ∈ [ϑ, 2]`;
`UCB-R` with these parameters exists on `Bool`, and `exampleθ` has the sub-optimal arm `false`. -/
lemma anytime_upper_ucbR_satisfiable :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 ∧
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex (raisedLevel (1 / 2) 0 1 1))) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨one_pos, le_rfl, le_rfl, by norm_num, ucbR_upper_anytime_satisfiable⟩

/-- `Incognita.Statements.P009.anytime_upper_klucbR`: `𝒩(0, 1)` and `[0, 1]`, `ϑ = 1`, `κ = 0`,
`ℓ_min = 1`; `KL-UCB-R_𝒜` with these parameters exists on `Bool`; `exampleθ ∈ [0, 1]^Bool` with the
sub-optimal arm `false`. -/
lemma anytime_upper_klucbR_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (klIndex (gaussianReal 0 1) 0 1 (raisedLevel (1 / 2) 0 1 1))) ∧
    (∀ k, exampleθ k ∈ Set.Icc (0 : ℝ) 1) ∧ exampleθ false < ⨆ k, exampleθ k :=
  ⟨gaussian_compact_hyps, one_pos, le_rfl, one_pos, exists_isIndexPolicy_klIndex _, exampleθ_mem,
    exampleθ_false_lt⟩

/-- On `[0, 1]`, the largest divergence `Ī` of the Gaussian family is at most `1/2`
(`I(t, λ) = (t - λ)² / 2`). -/
lemma sSup_klDiv_gaussian_le :
    sSup ((fun p : ℝ × ℝ ↦ (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id p.1)
      ((gaussianReal 0 1).expFamily id p.2)).toReal) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      ≤ 1 / 2 := by
  refine csSup_le ⟨_, (0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨p, ⟨⟨h1, h1'⟩, h2, h2'⟩, rfl⟩
  simp only [toReal_klDiv_expFamily_gaussian]
  nlinarith

/-- `Incognita.Statements.P009.normal_raised_kl`: `𝒩(0, 1)`, `[0, 1]`, `ϑ = 1`, `θ_a = 1/2`,
`w = 1`, `ℓ = 2 ≥ 4 Ī` (`Ī ≤ 1/2`), and a measurable i.i.d. sequence of law `P_{1/2}`. -/
lemma normal_raised_kl_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) < 1 ∧
    4 * sSup ((fun p : ℝ × ℝ ↦ (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id p.1)
      ((gaussianReal 0 1).expFamily id p.2)).toReal) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      ≤ 2 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id (1 / 2)) P) ∧ iIndepFun X P) :=
  ⟨gaussian_compact_hyps, one_pos, le_rfl, by norm_num, by norm_num, by norm_num,
    by linarith [sSup_klDiv_gaussian_le], exists_iid_expFamily_gaussian (1 / 2)⟩

/-- `Incognita.Statements.P009.raised_crossing_kl`: `𝒩(0, 1)`, `[0, 1]`, `ϑ = 1`, `θ⋆ = 1`,
`g = 1/2` (`w = 1/2 > 0`), `ℓ = 1`, and a measurable i.i.d. sequence of law `P_1`. -/
lemma raised_crossing_kl_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 - 1 / 2 ∧ (1 : ℝ) ≤ 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧
        (∀ i, HasLaw (X i) ((gaussianReal 0 1).expFamily id 1) P) ∧ iIndepFun X P) :=
  ⟨gaussian_compact_hyps, one_pos, le_rfl, by norm_num, by norm_num, by norm_num, le_rfl,
    exists_iid_expFamily_gaussian 1⟩

/-! ### Appendices `sec:pf-hk`, `sec:pf-ma3`, `sec:pf-class`: the remaining nodes -/

/-- `Incognita.Statements.P009.mixture_lower_set`: the instance of `mixture_lower_satisfiable`
(`τ = 0`, so (`eq:H`) holds at every `u`), and the Borel set `S = [u₀, u₁] = [128, 256]`, with
`Λ_S = log 2 > 0`. -/
lemma mixture_lower_set_satisfiable :
    ((SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) < 128 ∧ (128 : ℝ) < 256 ∧ (1 : ℝ) ∈ Set.Ioc 0 1 ∧ (0 : ℝ) < 64 ∧
    (0 : ℝ) ∈ Set.Icc 0 (128 / 64) ∧
    Set.Icc ((0 : ℝ) - (1 + 1) * 256) (0 + 0) ⊆ interior (integrableExpSet id (gaussianReal 0 1)) ∧
    (0 : ℝ) < 1 ∧
    (∀ t : ℝ, (1 : ℝ) ≤ iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t) ∧
    (∀ t : ℝ, iteratedDeriv 2 (cgf id (gaussianReal 0 1)) t ≤ 1) ∧
    (1 : ℝ) ≤ 4 * 64 ^ 2 / (1 * 128 ^ 2) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (U : Ω → Unit)
      (τ : Ω → ℕ∞), (∀ t, IsProbabilityMeasure (P t)) ∧ (∀ i, Measurable (X i)) ∧
      Measurable U ∧ (∀ t i, HasLaw (X i) ((gaussianReal 0 1).expFamily id t) (P t)) ∧
      (∀ t, iIndepFun X (P t)) ∧ (∀ t, IndepFun U (fun ω i ↦ X i ω) (P t)) ∧
      (∀ t, (P t).map U = (P 0).map U) ∧
      (∀ n : ℕ, @MeasurableSet Ω
        (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
        {ω | τ ω ≤ n}) ∧
      ∀ u : ℝ, ENNReal.ofReal (InformationTheory.klDiv ((gaussianReal 0 1).expFamily id (0 - u))
          ((gaussianReal 0 1).expFamily id 0)).toReal * ∫⁻ ω, (τ ω : ENNReal) ∂(P (0 - u)) ≤
        ENNReal.ofReal 64) ∧
    1 / min (1 / (4 * (1 / 1 : ℝ))) ((1 ^ 2 / (1 / 1 * (1 + 2 * 1))) /
      (1 + 1 ^ 2 / (1 / 1 * (1 + 2 * 1)))) ≤ (64 : ℝ) ∧
    Real.log (256 / 128) * √64 ≤ Real.exp (min (1 / (4 * (1 / 1 : ℝ)))
      ((1 ^ 2 / (1 / 1 * (1 + 2 * 1))) / (1 + 1 ^ 2 / (1 / 1 * (1 + 2 * 1)))) * 64 / 2)) ∧
    MeasurableSet (Set.Icc (128 : ℝ) 256) ∧ Set.Icc (128 : ℝ) 256 ⊆ Set.Icc 128 256 ∧
    0 < ∫ u in Set.Icc (128 : ℝ) 256, u⁻¹ := by
  refine ⟨mixture_lower_satisfiable, measurableSet_Icc, subset_rfl, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_inv_of_pos (by norm_num) (by norm_num)]
  exact Real.log_pos (by norm_num)

/-- `Incognita.Statements.P009.constant_level_remainder`: `ℓ = 1`, `T = 2`, the Gaussian index at
the constant level `1` on `Bool`, and `exampleθ` with the sub-optimal arm `false`. -/
lemma constant_level_remainder_satisfiable :
    (0 : ℝ) < 1 ∧ 2 ≤ 2 ∧
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex fun _ _ ↦ 1)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨one_pos, le_rfl, exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.ucba_pointwise_remainder`: the instance of
`ucba_upper_satisfiable` (the same hypotheses). -/
lemma ucba_pointwise_remainder_satisfiable :
    (∀ t : ℕ, 1 ≤ t → (0 : ℝ) < (fun _ ↦ 1 : ℕ → ℝ) t) ∧
    (∀ t t' : ℕ, 1 ≤ t → t ≤ t' → (fun _ ↦ 1 : ℕ → ℝ) t ≤ (fun _ ↦ 1 : ℕ → ℝ) t') ∧
    (∃ alg : Algorithm Unit Bool ℝ, IsIndexPolicy alg (gaussianIndex fun _ _ ↦ 1)) ∧
    exampleθ false < ⨆ k, exampleθ k ∧ 2 ≤ 2 :=
  ucba_upper_satisfiable

/-- The level `log 3 - (3/2) log log 3 + 2` of `KL-UCB_𝒜` with `κ = -2` at `T = 3` is positive:
`log log 3 ≤ log 3 - 1` and `log 3 < 2`. -/
lemma constantLevel_three_pos : 0 < constantLevel (3 / 2) (-2) 3 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hll := Real.log_le_sub_one_of_pos h3
  have h2 : Real.log 3 < 3 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  simp only [constantLevel, Nat.cast_ofNat]
  linarith

/-- `Incognita.Statements.P009.hk_upper_klucb`: `𝒩(0, 1)` and `[0, 1]`, `Bool`, `κ = -2`, `T = 3`
(`ℓ > 0`: `constantLevel_three_pos`), `KL-UCB_𝒜` at this level, and `exampleθ ∈ [0, 1]^Bool`
(its Gaussian instance is Markov) with the sub-optimal arm `false`. -/
lemma hk_upper_klucb_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    Nontrivial Bool ∧ 3 ≤ 3 ∧ 0 < constantLevel (3 / 2) (-2) 3 ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (klIndex (gaussianReal 0 1) 0 1 fun _ _ ↦ constantLevel (3 / 2) (-2) 3)) ∧
    (∀ k, exampleθ k ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMarkovKernel (expFamilyBandit (gaussianReal 0 1) exampleθ) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ⟨gaussian_compact_hyps, inferInstance, le_rfl, constantLevel_three_pos,
    exists_isIndexPolicy_klIndex _, exampleθ_mem, inferInstance, exampleθ_false_lt⟩

/-- `Incognita.Statements.P009.hk_upper_klucb_const`: `𝒩(0, 1)`, `[0, 1]` and `κ = -2`; the
hypotheses of its conclusion hold together at `T = 3`, as in `hk_upper_klucb_satisfiable`. -/
lemma hk_upper_klucb_const_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    Nontrivial Bool ∧ 3 ≤ 3 ∧ 0 < constantLevel (3 / 2) (-2) 3 ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (klIndex (gaussianReal 0 1) 0 1 fun _ _ ↦ constantLevel (3 / 2) (-2) 3)) ∧
    (∀ k, exampleθ k ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMarkovKernel (expFamilyBandit (gaussianReal 0 1) exampleθ) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  hk_upper_klucb_satisfiable

/-- `Incognita.Statements.P009.hk_klucb_uniformClass`: `𝒩(0, 1)`, `[0, 1]`, `Bool`, `κ = 0`, and a
family of `KL-UCB_𝒜` (an index policy at every horizon). -/
lemma hk_klucb_uniformClass_satisfiable :
    (SigmaFinite (gaussianReal 0 1) ∧ NeZero (gaussianReal 0 1) ∧
      (∀ c : ℝ, ¬ id =ᵐ[gaussianReal 0 1] fun _ ↦ c) ∧ (0 : ℝ) < 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet id (gaussianReal 0 1))) ∧
    Nontrivial Bool ∧
    ∃ π : ℕ → Algorithm Unit Bool ℝ, ∀ T : ℕ, 3 ≤ T →
      IsIndexPolicy (π T) (klIndex (gaussianReal 0 1) 0 1 fun _ _ ↦ constantLevel (3 / 2) 0 T) :=
  ⟨gaussian_compact_hyps, inferInstance, fun _ ↦ (exists_isIndexPolicy_klIndex _).choose,
    fun _ _ ↦ (exists_isIndexPolicy_klIndex _).choose_spec⟩

/-- `Incognita.Statements.P009.hk_upper_ucb2l` has no hypothesis; the learners of its conclusion
exist at every horizon (`ucb2l_upper_satisfiable`). -/
lemma hk_upper_ucb2l_satisfiable :
    (∀ T : ℕ, ∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ N ↦ ucb2lLevel T N)) ∧
    exampleθ false < ⨆ k, exampleθ k :=
  ucb2l_upper_satisfiable

/-- `Incognita.Statements.P009.normal_cost_level`: `β = 1` (positive, non-increasing) and
`Δ = 1`. -/
lemma normal_cost_level_satisfiable :
    (∀ s : ℕ, 1 ≤ s → (0 : ℝ) < (fun _ ↦ 1 : ℕ → ℝ) s) ∧
    (∀ s s' : ℕ, 1 ≤ s → s ≤ s' → (fun _ ↦ 1 : ℕ → ℝ) s' ≤ (fun _ ↦ 1 : ℕ → ℝ) s) ∧
    (0 : ℝ) < 1 :=
  ⟨fun _ _ ↦ one_pos, fun _ _ _ _ ↦ le_rfl, one_pos⟩

/-- The frozen values `k_M = 16`, `c_M = 1/2`, `γ = 1`, `Y₀ = 3`, `y = 0`, `ϑ = 1` of `MA-3` are in
the setting of Appendix `sec:pf-ma3`. -/
lemma ma3_params :
    (0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi :=
  ma3_upper_third_satisfiable.1

/-- `Incognita.Statements.P009.ma3_normal_cost`: the frozen values (`ma3_params`), `K = 2`,
`T = 3` and an i.i.d. `𝒩(0, 1)` sequence. -/
lemma ma3_normal_cost_satisfiable :
    ((0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi) ∧ 2 ≤ 2 ∧ 3 ≤ 3 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) :=
  ⟨ma3_params, le_rfl, le_rfl, exists_iid_gaussian⟩

/-- `Incognita.Statements.P009.ma3_fall_split`: the frozen values (`ma3_params`), `K = 2`, `T = 3`
and an i.i.d. `𝒩(0, 1)` sequence. -/
lemma ma3_fall_split_satisfiable :
    ((0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi) ∧ 2 ≤ 2 ∧ 3 ≤ 3 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) :=
  ⟨ma3_params, le_rfl, le_rfl, exists_iid_gaussian⟩

/-- `Incognita.Statements.P009.ma3_fall_plateau`: the instance of `ma3_fall_split_satisfiable`,
with `x = z = 1`. -/
lemma ma3_fall_plateau_satisfiable :
    ((0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi) ∧ 2 ≤ 2 ∧ 3 ≤ 3 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ⟨ma3_params, le_rfl, le_rfl, exists_iid_gaussian, one_pos, one_pos⟩

/-- `Incognita.Statements.P009.ma3_fall_branch`: as `ma3_fall_plateau_satisfiable`. -/
lemma ma3_fall_branch_satisfiable :
    ((0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi) ∧ 2 ≤ 2 ∧ 3 ≤ 3 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) ∧
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ma3_fall_plateau_satisfiable

/-- `Incognita.Statements.P009.ma3_decomp`: the frozen values (`ma3_params`), `Bool` and
`T = 3 ≥ K = 2`, `MA-3` at this horizon, `exampleθ` with the sub-optimal arm `false`, `η = 1/2`,
and an i.i.d. `𝒩(0, 1)` sequence. -/
lemma ma3_decomp_satisfiable :
    ((0 : ℝ) < 16 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 3 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧
      Real.exp 0 < 2 * √Real.pi) ∧ Fintype.card Bool ≤ 3 ∧ 3 ≤ 3 ∧
    (∃ alg : Algorithm Unit Bool ℝ,
      IsIndexPolicy alg
        (gaussianIndex fun _ N ↦ ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card Bool) 3 N)) ∧
    exampleθ false < ⨆ k, exampleθ k ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ), (∀ i, Measurable (ξ i)) ∧
        (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) ∧ iIndepFun ξ P) :=
  ⟨ma3_params, by simp, le_rfl, exists_isIndexPolicy_gaussianIndex _, exampleθ_false_lt,
    by norm_num, exists_iid_gaussian⟩

end Incognita.P009
