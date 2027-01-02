/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BoundsValue
public import Incognita.P001.ValuesAttained
public import Incognita.P017.TwoArmSpider
public import Incognita.P017.ValueAttained
public import Incognita.P017.ValueBounds
public import Incognita.P017.ValueWindow
public import Incognita.StochasticBandits.AnytimeGameChecks
public import Incognita.StochasticBandits.FollowTheGame
public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.PosteriorStatesChecks
public import Incognita.StochasticBandits.WorstCaseRegret
public import TauCeti.Probability.Process.Filtration.NullAugmentation

/-! # Joint satisfiability of the hypotheses of the frozen statements of P017

For each frozen statement `Incognita.Statements.P017.<name>`, the lemma
`Incognita.P017.<name>_satisfiable` exhibits an explicit instance that satisfies all its hypotheses
at once. The arms are `Bool` (`K = 2`), the class is the set of the laws on `[0, 1]`, which is
regular with `σ̄ = 1/2` (`isRegular_unitLaws`), and the policies of the limit games are those that
always pull one arm (`exists_isHalfLinePolicy`, `exists_isLimitPolicy`). The statements about the
values of the games have no hypothesis but `K ≥ 2`: their witness is `K = 2`. The lemmas on the
priors use `V_1 = 0 < V_2` (`value_one_lt_value_two`), and those on the states the prior that gives
the mass `1/2` to `(1, -1)` and to `(-1, 1)` (`pairPrior_satisfiable`). The spider of
`lem:spider` and `lem:optspider` is the policy that follows the leader (`exists_isSpider_optimal`).
The policy of `lem:pulled` and `lem:invariant`(i) is the restriction to `[0, 1]` of a policy that
attains the anytime value `W_2`, which is finite (`exists_forall_riskAt_le`). The rewards of
`thm:upper`, `lem:virtual` and `lem:run` are Gaussian, of variance `1` and means in `[-1, 1]`. Two
statements are claims of the text after a theorem: `known_horizon` (after `thm:upper`) and
`fixed_ratio` (after `thm:lower`).

**Statements without a witness.** The seven statements `window`, `follow`, `blowup`, `one_leader`,
`excursions`, `ends` and `minimal` (Lemmas `lem:window`, `lem:follow`, `lem:blowup`,
`lem:oneleader`, `lem:excursions`, `lem:ends` and `lem:minimal`) have none, and cannot have one:
they are stated in the paper under Assumption `ass:good` (`LimitGame.IsGoodPolicy`), a policy that
is good at all times, and Theorem `thm:strict` says that there is no such policy. They are the steps
of its proof by contradiction. By the owner's decision (2026-12-27) they are frozen as printed,
without a witness; in its place the contradiction itself is to be proved, as `strict`, and each of
the seven is to be proved by its own argument, without `strict` nor any other proof that the
assumption is contradictory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- Two arms: `Bool` is nontrivial and has `K = 2`. -/
lemma two_arms : Nontrivial Bool ∧ Fintype.card Bool = 2 := ⟨inferInstance, rfl⟩

/-! ### Theorems `thm:main`, `thm:lower`, `thm:attain` and `thm:strict` -/

/-- `main_lower`: two arms, the laws on `[0, 1]`, which are rich with `σ̄ = 1/2 > 0`, and the policy
that always pulls the arm `true`. -/
lemma main_lower_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ RegularR2 C σbar ∧
      Nonempty (Algorithm Unit Bool ℝ) :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws.2,
    ⟨Algorithm.const (Measure.dirac true)⟩⟩

/-- `main_upper`: two arms, the laws on `[0, 1]`, which are regular with `σ̄ = 1/2`, and `ε = 1`. -/
lemma main_upper_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar ε : ℝ), IsRegular C σbar ∧ 0 < ε :=
  ⟨inferInstance, _, _, 1, isRegular_unitLaws, one_pos⟩

/-- `main_price`: two arms, the laws on `[0, 1]`, which are regular with `σ̄ = 1/2`, and the policy
that always pulls the arm `true`. -/
lemma main_price_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), IsRegular C σbar ∧
      Nonempty (Algorithm Unit Bool ℝ) :=
  ⟨inferInstance, _, _, isRegular_unitLaws, ⟨Algorithm.const (Measure.dirac true)⟩⟩

/-- `strict`: two arms. -/
lemma strict_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `lower_window`: two arms, the laws on `[0, 1]`, which are rich with `σ̄ = 1/2 > 0`, and
`ε = 1`. -/
lemma lower_window_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar ε : ℝ), 0 < σbar ∧ RegularR2 C σbar ∧ 0 < ε :=
  ⟨inferInstance, _, _, 1, by norm_num, isRegular_unitLaws.2, one_pos⟩

/-- `fixed_ratio`: two arms, and the laws on `[0, 1]`, which are rich with `σ̄ = 1/2 > 0`. -/
lemma fixed_ratio_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ RegularR2 C σbar :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws.2⟩

/-- `attain_upper`: two arms, the laws on `[0, 1]`, `[a, b] = [0, 1]`, `σ̄ = σ_p = 1/2` and
`ε = 1`. -/
lemma attain_upper_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (a b σbar σp ε : ℝ), C.Nonempty ∧ 0 < σbar ∧
      C ⊆ subGaussClass a b σbar σp ∧ 0 < ε :=
  ⟨inferInstance, _, 0, 1, 1 / 2, 1 / 2, 1, ⟨_, BatchedBandits.bernoulliMeasure_mem_unitLaws 0⟩,
    by norm_num, unitLaws_subset_subGaussClass, one_pos⟩

/-- `attain_exact`: two arms and the laws on `[0, 1]`, which are regular with `σ̄ = 1/2`. -/
lemma attain_exact_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), IsRegular C σbar :=
  ⟨inferInstance, _, _, isRegular_unitLaws⟩

/-! ### Propositions `prop:value`, `prop:selfsimilar` and `prop:known-average` -/

/-- `value_attained`: two arms. -/
lemma value_attained_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `value_window`: two arms. -/
lemma value_window_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `value_bounds`: two arms. -/
lemma value_bounds_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `value_mono`: two arms, and three arms on the right-hand side. -/
lemma value_mono_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `selfsimilar_policy`: two arms. -/
lemma selfsimilar_policy_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `selfsimilar_value`: two arms. -/
lemma selfsimilar_value_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `known_average`: the statement has no hypothesis; the policies `Q` of its inequality exist. -/
lemma known_average_satisfiable :
    ∃ Q : Measure (OmegaHalfLine (Fin 2)), IsHalfLinePolicy (Fin 2) Q :=
  exists_isHalfLinePolicy

/-! ### Lemma `lem:scaling` -/

/-- `scaling_rescale`: two arms, a policy on `[0, ∞)` and a policy on `[0, 1]`, at `t = 1`. -/
lemma scaling_rescale_satisfiable :
    Nontrivial Bool ∧
      (∃ (Q : Measure (OmegaHalfLine Bool)) (t : ℝ≥0), IsHalfLinePolicy Bool Q ∧ 0 < t) ∧
      ∃ (Q : Measure (Omega Bool)) (t : I), IsLimitPolicy Bool Q ∧ 0 < t :=
  ⟨inferInstance, exists_isHalfLinePolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩,
    Incognita.P001.exists_isLimitPolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩⟩

/-- `scaling_extend`: two arms, a policy on `[0, 1]` and `L = 1`. -/
lemma scaling_extend_satisfiable :
    Nontrivial Bool ∧ ∃ (Q : Measure (Omega Bool)) (L : ℝ≥0), IsLimitPolicy Bool Q ∧ 0 < L :=
  ⟨inferInstance, Incognita.P001.exists_isLimitPolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩⟩

/-- `scaling_translate`: two arms, `t = 1`, a limit policy that is invariant by every translation
(P001's `prop:four`(c)), so by that of `c = 1`, and the function `ψ = 1`. -/
lemma scaling_translate_satisfiable :
    Nontrivial Bool ∧ ∃ (t : I) (Q : Measure (Omega Bool)) (c : ℝ) (ψ : Omega Bool → ENNReal),
      0 < t ∧ IsLimitPolicy Bool Q ∧ c ≠ 0 ∧ translate Bool c Q = Q ∧
        Measurable[filtration Bool t] ψ := by
  obtain ⟨Q, hQ⟩ := exists_isInvariantPolicy (α := Bool)
  exact ⟨inferInstance, 1, Q, 1, fun _ ↦ 1, one_pos, hQ.isLimitPolicy, one_ne_zero,
    hQ.translate_eq 1, measurable_const⟩

/-- `scaling_compact`: two arms and a constant sequence of policies on `[0, ∞)`. -/
lemma scaling_compact_satisfiable :
    Nontrivial Bool ∧ ∃ Qs : ℕ → Measure (OmegaHalfLine Bool), ∀ n, IsHalfLinePolicy Bool (Qs n) :=
  ⟨inferInstance, exists_isHalfLinePolicy.elim fun Q hQ ↦ ⟨fun _ ↦ Q, fun _ ↦ hQ⟩⟩

/-! ### Lemmas `lem:local` and `lem:transfer` -/

/-- The class of the Gaussian laws with a mean in `[-1, 1]` and a variance at most `1`. -/
lemma gaussian_mem_class : ∀ m ∈ Set.Icc (-1 : ℝ) 1, gaussianReal m 1 ∈
    {ν | ∃ μ ∈ Set.Icc (-1 : ℝ) 1, ∃ v : ℝ≥0, (v : ℝ) ≤ 1 ^ 2 ∧ ν = gaussianReal μ v} :=
  fun m hm ↦ ⟨m, hm, 1, by simp, rfl⟩

/-- `local_family`: the Gaussian laws with means in `[-1, 1]` and variances at most `1`, which are
rich with `σ̄ = 1 > 0`, and `ε' = 1`. -/
lemma local_family_satisfiable :
    ∃ (C : Set (Measure ℝ)) (σbar ε' : ℝ), 0 < σbar ∧ RegularR2 C σbar ∧ 0 < ε' :=
  ⟨_, 1, 1, one_pos, (isRegular_gaussian (a := -1) (b := 1) (by norm_num) one_pos).2, one_pos⟩

/-- `transfer_regret`: two arms, the local family of the laws `𝒩(y/√T, 1)` around `𝒩(0, 1)` in the
class of `local_family_satisfiable`, the horizons `T_j = j`, and the policy that always pulls the
arm `true`. -/
lemma transfer_regret_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (ν₀ : Measure ℝ) (D : Set ℝ) (s : ℝ → ℝ) (c : ℝ)
      (p : ℕ → ℝ → ℝ → ℝ) (T : ℕ → ℕ), IsLocalFamily C ν₀ D s c p ∧
        Filter.Tendsto T Filter.atTop Filter.atTop ∧ Nonempty (ℕ → Algorithm Unit Bool ℝ) :=
  ⟨inferInstance, _, _, _, _, _, _, fun j ↦ j, isLocalFamily_gaussian gaussian_mem_class,
    Filter.tendsto_id, ⟨fun _ ↦ Algorithm.const (Measure.dirac true)⟩⟩

/-! ### Lemma `lem:flat` -/

/-- `flat_likelihood`: two arms, an invariant policy, `u = 1` and `φ = 1`. -/
lemma flat_likelihood_satisfiable :
    Nontrivial Bool ∧ ∃ (Q : Measure (Omega Bool)) (u : I) (φ : Omega Bool → ENNReal),
      IsInvariantPolicy Bool Q ∧ 0 < u ∧ Measurable[invariantFiltration Bool u] φ :=
  ⟨inferInstance, exists_isInvariantPolicy.imp fun _ hQ ↦
    ⟨1, fun _ ↦ 1, hQ, one_pos, measurable_const⟩⟩

/-- `flat_martingale`: two arms and an invariant policy. -/
lemma flat_martingale_satisfiable :
    Nontrivial Bool ∧ ∃ Q : Measure (Omega Bool), IsInvariantPolicy Bool Q :=
  ⟨inferInstance, exists_isInvariantPolicy⟩

/-- `flat_mean`: two arms, an invariant policy and `u = 1`. -/
lemma flat_mean_satisfiable :
    Nontrivial Bool ∧ ∃ (Q : Measure (Omega Bool)) (u : I), IsInvariantPolicy Bool Q ∧ 0 < u :=
  ⟨inferInstance, exists_isInvariantPolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩⟩

/-! ### Lemmas `lem:escape` and `lem:prior` -/

/-- With one arm there is no regret: `V_1 = 0`, the paper's convention. -/
lemma value_eq_zero_of_subsingleton {α : Type*} [Fintype α] [Nonempty α] [Subsingleton α]
    [DecidableEq α] : value α = 0 := by
  obtain ⟨Q, hQ⟩ := Incognita.P001.exists_isLimitPolicy (α := α)
  refine le_antisymm ((iInf₂_le Q hQ).trans (iSup_le fun h ↦ ?_)) bot_le
  have hsup : ∀ k, ⨆ i, h i = h k := fun k ↦
    le_antisymm (ciSup_le fun i ↦ (congrArg h (Subsingleton.elim i k)).le)
      (le_ciSup (Set.finite_range h).bddAbove k)
  have hloss : ∀ ω, loss α h ω = 0 := fun ω ↦
    Finset.sum_eq_zero fun k _ ↦ by rw [hsup k, sub_self, zero_mul]
  simp [risk, hloss]

/-- `V_1 = 0 < V_2`. -/
lemma value_one_lt_value_two : value (Fin (Fintype.card Bool - 1)) < value Bool := by
  have h1 : value (Fin (Fintype.card Bool - 1)) = 0 := value_eq_zero_of_subsingleton (α := Fin 1)
  rw [h1]
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 ?_) (Incognita.P001.bounds (α := Bool)).1
  exact mul_pos (mul_pos kappa_pos (lambdaK_pos _)) (Real.sqrt_pos.2 (by norm_num))

/-- `escape`: two arms, for which `V_1 = 0 < V_2`. -/
lemma escape_satisfiable :
    Nontrivial Bool ∧ value (Fin (Fintype.card Bool - 1)) < value Bool :=
  ⟨inferInstance, value_one_lt_value_two⟩

/-- `prior_limit`: two arms, for which `V_1 = 0 < V_2`. -/
lemma prior_limit_satisfiable :
    Nontrivial Bool ∧ value (Fin (Fintype.card Bool - 1)) < value Bool :=
  ⟨inferInstance, value_one_lt_value_two⟩

/-! ### Lemmas `lem:gauss` and `lem:informative` -/

/-- With two arms, the prior `½ δ_{(1, -1)} + ½ δ_{(-1, 1)}` is a probability, it is exchangeable
and carried by `S`, and it charges the instances with two different coordinates. -/
lemma pairPrior_satisfiable :
    ∃ ρ : Measure (Bool → ℝ), ρ = (2⁻¹ : ENNReal) • Measure.dirac (fun b ↦ if b then 1 else -1) +
        (2⁻¹ : ENNReal) • Measure.dirac (fun b ↦ if b then -1 else 1) ∧
      IsProbabilityMeasure ρ ∧ IsExchangeablePrior ρ ∧ ∀ j l, j ≠ l → 0 < ρ {g | g j ≠ g l} := by
  refine ⟨_, rfl, ⟨by simp [ENNReal.inv_two_add_inv_two]⟩, ⟨?_, ?_⟩, fun j l hjl ↦ ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩
  · refine mem_exchangeableLaws.2 fun e ↦ ?_
    have hmap : ∀ g : Bool → ℝ, ((2⁻¹ : ENNReal) • Measure.dirac g).map (fun g k ↦ g (e k)) =
        (2⁻¹ : ENNReal) • Measure.dirac fun k ↦ g (e k) := fun g ↦ by
      rw [Measure.map_smul, Measure.map_dirac' (measurable_perm_coord e)]
      exact (measurable_perm_coord e).aemeasurable
    rw [Measure.map_add _ _ (measurable_perm_coord e), hmap, hmap]
    rcases Bool.eq_false_or_eq_true (e true) with h | h
    · have h' : e false = false := by
        rcases Bool.eq_false_or_eq_true (e false) with h' | h'
        · exact absurd (e.injective (h.trans h'.symm)) (by simp)
        · exact h'
      congr 3 <;> · ext b; cases b <;> simp [h, h']
    · have h' : e false = true := by
        rcases Bool.eq_false_or_eq_true (e false) with h' | h'
        · exact h'
        · exact absurd (e.injective (h.trans h'.symm)) (by simp)
      rw [add_comm]
      congr 3 <;> · ext b; cases b <;> simp [h, h']
  · refine lt_of_lt_of_le ?_ (Measure.le_add_right le_rfl _)
    have : (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∈ {g : Bool → ℝ | g j ≠ g l} := by
      cases j <;> cases l <;> simp_all <;> norm_num
    simp [Measure.dirac_apply_of_mem this]

/-- The state `y = 0`, `a = (1/2, 1/4)` for two arms: the arm `true` has been pulled more. -/
lemma state_mem : ((fun _ ↦ 0, fun b ↦ if b then 1 / 2 else 1 / 4) : (Bool → ℝ) × (Bool → ℝ)) ∈
    stateSpace Bool :=
  ⟨by simp, fun b ↦ by cases b <;> norm_num, by norm_num⟩

/-- `gauss_bound`: two arms, a state and the instance `g = (1, -1)`. -/
lemma gauss_bound_satisfiable :
    Nontrivial Bool ∧ ∃ (s : (Bool → ℝ) × (Bool → ℝ)) (g : Bool → ℝ),
      s ∈ stateSpace Bool ∧ ∑ k, g k = 0 ∧ g ≠ 0 :=
  ⟨inferInstance, _, fun b ↦ if b then 1 else -1, state_mem, by simp,
    fun h ↦ by simpa using congrFun h true⟩

/-- `gauss_smooth`: two arms, the prior of `pairPrior_satisfiable`, `t = 1` and a state. -/
lemma gauss_smooth_satisfiable :
    Nontrivial Bool ∧ ∃ (ρ : Measure (Bool → ℝ)) (t : ℝ) (s : (Bool → ℝ) × (Bool → ℝ)),
      IsFiniteMeasure ρ ∧ IsExchangeablePrior ρ ∧ t ∈ Set.Ioc (0 : ℝ) 1 ∧ s ∈ stateSpace Bool :=
  let ⟨ρ, _, _, hρ, _⟩ := pairPrior_satisfiable
  ⟨inferInstance, ρ, 1, _, inferInstance, hρ, by simp, state_mem⟩

/-- `informative`: two arms, the prior of `pairPrior_satisfiable`, `t = 1`, and the state `y = 0`,
`a = (1/2, 1/4)`. It is a tie, `m_true = m_false = 0`, in which the arm `true` has been pulled
more, so the hypothesis of (ii) holds too. -/
lemma informative_satisfiable :
    Nontrivial Bool ∧ ∃ (ρ : Measure (Bool → ℝ)) (t : ℝ) (s : (Bool → ℝ) × (Bool → ℝ)) (i k : Bool),
      IsFiniteMeasure ρ ∧ IsExchangeablePrior ρ ∧ (∀ j l, j ≠ l → 0 < ρ {g | g j ≠ g l}) ∧
        t ∈ Set.Ioc (0 : ℝ) 1 ∧ s ∈ stateSpace Bool ∧ i ≠ k ∧
        postMean ρ t s i = postMean ρ t s k ∧ s.2 k < s.2 i := by
  obtain ⟨ρ, hρ, hP, hex, hnd⟩ := pairPrior_satisfiable
  refine ⟨inferInstance, ρ, 1, _, true, false, inferInstance, hex, hnd, by simp, state_mem, by simp,
    ?_, by norm_num⟩
  have key : ∀ k, postMean ρ 1 (fun _ ↦ 0, fun b ↦ if b then 1 / 2 else 1 / 4) k = 0 := fun k ↦ by
    rw [postMean, scaledPrior_one, hρ, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    cases k <;> simp [stateLikelihood, clockMean] <;> ring_nf
  rw [key, key]

/-! ### Lemmas `lem:spider` and `lem:optspider` -/

/-- `spider_law`: two arms, `v = (1, -1)` in `ℝ`, the weights `w = (1/2, 1/2)`, and the policy that
follows the leader. -/
lemma spider_law_satisfiable :
    Nontrivial (Fin 2) ∧ ∃ (v : Fin 2 → ℝ) (w : Fin 2 → ℝ) (R : Measure (Omega (Fin 2))),
      AffineIndependent ℝ v ∧ IsLocalWeights v w ∧ (∀ j, w ≠ Pi.single j 1) ∧ IsSpider v w R :=
  let ⟨hv, hw, hne, R, hR, _⟩ := exists_isSpider_optimal
  ⟨inferInstance, _, _, R, hv, hw, hne, hR⟩

/-- `spider_payoff`: the instance of `spider_law_satisfiable`. -/
lemma spider_payoff_satisfiable :
    Nontrivial (Fin 2) ∧ ∃ (v : Fin 2 → ℝ) (w : Fin 2 → ℝ) (R : Measure (Omega (Fin 2))),
      AffineIndependent ℝ v ∧ IsLocalWeights v w ∧ (∀ j, w ≠ Pi.single j 1) ∧ IsSpider v w R :=
  spider_law_satisfiable

/-- `optspider`: the instance of `spider_law_satisfiable`, whose payoff is maximal at every
horizon. -/
lemma optspider_satisfiable :
    Nontrivial (Fin 2) ∧ ∃ (v : Fin 2 → ℝ) (w : Fin 2 → ℝ) (R : Measure (Omega (Fin 2))),
      AffineIndependent ℝ v ∧ IsLocalWeights v w ∧ IsSpider v w R ∧
        ∀ r : I, 0 < r → ∀ R' : Measure (Omega (Fin 2)), IsLimitPolicy (Fin 2) R' →
          localPayoff v r R' ≤ localPayoff v r R :=
  let ⟨hv, hw, _, R, hR, hmax⟩ := exists_isSpider_optimal
  ⟨inferInstance, _, _, R, hv, hw, hR, fun r _ ↦ hmax r⟩

/-! ### Lemmas `lem:pulled`, `lem:invariant` and `lem:affine` -/

/-- A limit policy on `[0, 1]` for two arms with `r_u(Q, h) ≤ V √u` for all `u ∈ (0, 1]` and `h`:
the restriction to `[0, 1]` of a policy that attains `W_2`, with `V = W_2 < ∞`. -/
lemma exists_forall_riskAt_le :
    ∃ (V : ℝ≥0) (Q : Measure (Omega Bool)), IsLimitPolicy Bool Q ∧
      ∀ u : I, 0 < u → ∀ h : Bool → ℝ, riskAt Q h u ≤ V * ENNReal.ofReal √(u : ℝ) := by
  obtain ⟨Q, hQ, hW⟩ := (value_attained (α := Bool)).1
  have hfin : anytimeValue Bool ≠ ⊤ :=
    ((value_bounds (α := Bool)).2.2.1.trans_lt (value_bounds (α := Bool)).2.2.2.1).ne
  refine ⟨(anytimeValue Bool).toNNReal, rescaleHalfLine Bool 1 Q,
    isLimitPolicy_rescaleHalfLine hQ one_pos, fun u hu h ↦ ?_⟩
  have hu' : (0 : ℝ) < u := unitInterval.coe_pos.2 hu
  have hpos : 0 < unitToHalfLine 1 u := by
    rw [← NNReal.coe_pos, coe_unitToHalfLine]
    simpa using hu'
  rw [ENNReal.coe_toNNReal hfin, ← ENNReal.div_le_iff
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hu')).ne' ENNReal.ofReal_ne_top]
  have key := riskAt_div_sqrt_rescaleHalfLine one_pos Q h u
  rw [NNReal.coe_one, Real.sqrt_one, one_smul] at key
  rw [← key, ← hW]
  exact le_iSup₂_of_le (unitToHalfLine 1 u) hpos (le_iSup_of_le h le_rfl)

/-- `pulled`: two arms and the policy of `exists_forall_riskAt_le`, at `u = 1`. -/
lemma pulled_satisfiable :
    Nontrivial Bool ∧ (∃ (V : ℝ≥0) (Q : Measure (Omega Bool)), IsLimitPolicy Bool Q ∧
      ∀ u : I, 0 < u → ∀ h : Bool → ℝ, riskAt Q h u ≤ V * ENNReal.ofReal √(u : ℝ)) ∧
        ∃ u : I, 0 < u :=
  ⟨inferInstance, exists_forall_riskAt_le, 1, one_pos⟩

/-- `invariant_policy`: two arms and the policy of `exists_forall_riskAt_le`. -/
lemma invariant_policy_satisfiable :
    Nontrivial Bool ∧ ∃ (V : ℝ≥0) (Q : Measure (Omega Bool)), IsLimitPolicy Bool Q ∧
      ∀ u : I, 0 < u → ∀ h : Bool → ℝ, riskAt Q h u ≤ V * ENNReal.ofReal √(u : ℝ) :=
  ⟨inferInstance, exists_forall_riskAt_le⟩

/-- `invariant_minimax`: two arms; the prior of `pairPrior_satisfiable` is one of the priors of the
supremum. -/
lemma invariant_minimax_satisfiable :
    Nontrivial Bool ∧ ∃ ρ : Measure (Bool → ℝ), IsProbabilityMeasure ρ ∧
      (∃ F : Finset (Bool → ℝ), ρ (↑F)ᶜ = 0) ∧ IsExchangeablePrior ρ := by
  classical
  obtain ⟨ρ, hρ, hP, hex, _⟩ := pairPrior_satisfiable
  refine ⟨inferInstance, ρ, hP,
    ⟨{fun b ↦ if b then 1 else -1, fun b ↦ if b then -1 else 1}, ?_⟩, hex⟩
  rw [hρ]
  simp

/-- `invariant_scaled`: two arms, `t = 1`, the prior of `pairPrior_satisfiable` and an invariant
policy. -/
lemma invariant_scaled_satisfiable :
    Nontrivial Bool ∧ ∃ (t : I) (ρ : Measure (Bool → ℝ)) (Q : Measure (Omega Bool)), 0 < t ∧
      IsProbabilityMeasure ρ ∧ (∃ F : Finset (Bool → ℝ), ρ (↑F)ᶜ = 0) ∧ IsExchangeablePrior ρ ∧
        IsInvariantPolicy Bool Q :=
  let ⟨_, ρ, hP, hF, hex⟩ := invariant_minimax_satisfiable
  let ⟨Q, hQ⟩ := exists_isInvariantPolicy (α := Bool)
  ⟨inferInstance, 1, ρ, Q, one_pos, hP, hF, hex, hQ⟩

/-- `affine`: two arms, the prior of `pairPrior_satisfiable` and the state of `state_mem`. -/
lemma affine_satisfiable :
    Nontrivial Bool ∧ ∃ (ρ : Measure (Bool → ℝ)) (s₀ : (Bool → ℝ) × (Bool → ℝ)),
      IsFiniteMeasure ρ ∧ IsExchangeablePrior ρ ∧ (∀ j l, j ≠ l → 0 < ρ {g | g j ≠ g l}) ∧
        s₀ ∈ stateSpace Bool :=
  let ⟨ρ, _, _, hρ, hnd⟩ := pairPrior_satisfiable
  ⟨inferInstance, ρ, _, inferInstance, hρ, hnd, state_mem⟩

/-! ### Theorem `thm:upper` and Lemmas `lem:fresh`, `lem:virtual` and `lem:run` -/

/-- `fresh_arms`: two arms, a policy on `[0, ∞)` and the constant time `θ = 1`. -/
lemma fresh_arms_satisfiable :
    Nontrivial Bool ∧ ∃ (Q : Measure (OmegaHalfLine Bool)) (θ : OmegaHalfLine Bool → WithTop ℝ≥0),
      IsHalfLinePolicy Bool Q ∧
        IsStoppingTime ((halfLineFiltration Bool).rightCont.nullAugment Q) θ ∧
          ∀ᵐ ω ∂Q, θ ω ≠ ⊤ :=
  ⟨inferInstance, exists_isHalfLinePolicy.imp fun _ hQ ↦
    ⟨fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0), hQ, isStoppingTime_const _ 1,
      Filter.Eventually.of_forall fun _ ↦ WithTop.coe_ne_top⟩⟩

/-- Two Gaussian arms of variance `1`: the arm `true` has the mean `1` and the arm `false` the
mean `0`. They satisfy the conditions of Assumption `ass:blocks` for `[a, b] = [-1, 1]` and
`σ̄ = σ_p = 1`. -/
lemma exists_gaussian_arms :
    ∃ (μ : Bool → ℝ) (ν : Kernel Bool ℝ), IsMarkovKernel ν ∧ μ false < μ true ∧
      (∀ k, ν k = gaussianReal (μ k) ((1 : ℝ) ^ 2).toNNReal) ∧
        ∀ k, ν k ∈ subGaussClass (-1) 1 1 1 :=
  ⟨fun k ↦ if k then 1 else 0,
    Kernel.ofFunOfCountable fun k ↦ gaussianReal (if k then 1 else 0) ((1 : ℝ) ^ 2).toNNReal,
    ⟨fun k ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩, by simp, fun _ ↦ rfl,
    fun k ↦ gaussianReal_mem_subGaussClass (by cases k <;> norm_num) (by simp)⟩

/-- `upper_gaussian`: two arms, a policy that attains `W_2`, `σ = 1`, the arms of
`exists_gaussian_arms` and `n = 2`. -/
lemma upper_gaussian_satisfiable :
    Nontrivial Bool ∧ (∃ Q : Measure (OmegaHalfLine Bool), IsProbabilityMeasure Q ∧
      IsHalfLinePolicy Bool Q ∧ ⨆ (t : ℝ≥0) (_ : 0 < t), ⨆ h : Bool → ℝ,
        riskAt Q h t / ENNReal.ofReal √t = anytimeValue Bool) ∧
      ∃ (s : ℝ) (μ : Bool → ℝ) (ν : Kernel Bool ℝ) (n : ℕ), 0 < s ∧ IsMarkovKernel ν ∧
        (∀ k, ν k = gaussianReal (μ k) (s ^ 2).toNNReal) ∧ 1 ≤ n :=
  let ⟨Q, hQ, hW⟩ := (value_attained (α := Bool)).1
  let ⟨μ, ν, hν, _, hg, _⟩ := exists_gaussian_arms
  ⟨inferInstance, ⟨Q, hQ.isProbabilityMeasure, hQ, hW⟩, 1, μ, ν, 2, one_pos, hν, hg, by norm_num⟩

/-- `known_horizon`: two arms, `σ = 1`, `T = 1` and the arms of `exists_gaussian_arms`. -/
lemma known_horizon_satisfiable :
    Nontrivial Bool ∧ ∃ (s : ℝ) (T : ℕ) (μ : Bool → ℝ) (ν : Kernel Bool ℝ), 0 < s ∧ 1 ≤ T ∧
      IsMarkovKernel ν ∧ ∀ k, ν k = gaussianReal (μ k) (s ^ 2).toNNReal :=
  let ⟨μ, ν, hν, _, hg, _⟩ := exists_gaussian_arms
  ⟨inferInstance, 1, 1, μ, ν, one_pos, le_rfl, hν, hg⟩

/-- `virtual_domination`: the law `𝒩(0, 1)`, `[a, b] = [-1, 1]`, `σ̄ = σ_p = 1`, `δ = 1/2`, `B = 1`,
and the set `A = {0}`. -/
lemma virtual_domination_satisfiable :
    ∃ (a b σbar σp δ : ℝ) (ν : Measure ℝ) (B : ℕ) (A : Set ℝ), 0 < σbar ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ν ∈ subGaussClass a b σbar σp ∧ 1 ≤ B ∧ MeasurableSet A ∧ A.Nonempty ∧
        A ⊆ {z | |z - B * ∫ x, x ∂ν| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)} :=
  ⟨-1, 1, 1, 1, 1 / 2, gaussianReal 0 1, 1, {0}, one_pos, by norm_num,
    gaussianReal_mem_subGaussClass (by norm_num) (by simp), le_rfl, measurableSet_singleton 0,
    Set.singleton_nonempty 0, by simp⟩

/-- `virtual_tail`: the law `𝒩(0, 1)`, `[a, b] = [-1, 1]`, `σ̄ = σ_p = 1`, `δ = 1/2` and `B = 1`. -/
lemma virtual_tail_satisfiable :
    ∃ (a b σbar σp δ : ℝ) (ν : Measure ℝ) (B : ℕ), 0 < σbar ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ν ∈ subGaussClass a b σbar σp ∧ 1 ≤ B :=
  let ⟨a, b, σbar, σp, δ, ν, B, _, hσ, hδ, hν, hB, _⟩ := virtual_domination_satisfiable
  ⟨a, b, σbar, σp, δ, ν, B, hσ, hδ, hν, hB⟩

/-- `one_run`: two arms, `[a, b] = [-1, 1]`, `σ̄ = σ_p = 1`, `δ = 1/2`, `m = 8 = 2/δ²`, any run
`r`, a policy that attains `W_2`, the arms of `exists_gaussian_arms` and `T = 1`. -/
lemma one_run_satisfiable :
    Nontrivial Bool ∧ (∃ Q : Measure (OmegaHalfLine Bool), IsProbabilityMeasure Q ∧
      IsHalfLinePolicy Bool Q ∧ ⨆ (t : ℝ≥0) (_ : 0 < t), ⨆ h : Bool → ℝ,
        riskAt Q h t / ENNReal.ofReal √t = anytimeValue Bool) ∧
      ∃ (a b σbar σp δ : ℝ) (m T : ℕ) (ν : Kernel Bool ℝ), 0 < σbar ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        2 / δ ^ 2 ≤ m ∧ IsMarkovKernel ν ∧ (∀ k, ν k ∈ subGaussClass a b σbar σp) ∧ 1 ≤ T :=
  let ⟨_, ν, hν, _, _, hc⟩ := exists_gaussian_arms
  ⟨inferInstance, upper_gaussian_satisfiable.2.1, -1, 1, 1, 1, 1 / 2, 8, 1, ν, one_pos,
    by norm_num, by norm_num, hν, hc, le_rfl⟩

end Incognita.P017
