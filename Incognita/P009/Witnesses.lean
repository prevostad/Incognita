/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import LMLExplore.Bandits.UCB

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
(`ucb_isUniformlySuperFastConvergent_gaussian`, from LMLExplore's bound on its pull counts).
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

end Incognita.P009
