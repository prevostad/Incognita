/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.MinimaxConstants
public import Incognita.StochasticBandits.LimitGameChecks

/-! # Joint satisfiability of the hypotheses of the frozen statements of P001

For each frozen statement `Incognita.Statements.P001.<name>`, the lemma
`Incognita.P001.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once. The arms are `Bool` (two arms, `K = 2`), which has every instance the
statements ask for (`Fintype`, `Nontrivial`, `DecidableEq`, `MeasurableSingletonClass`). The
statements about the value of the limit game have no other hypothesis: their witness is `K = 2`.
The regular class is the set of the laws on `[0, 1]`, with variance `1/2`
(`isRegular_unitLaws`).

The statements on a limit policy (`likelihood_martingale`, `likelihood_moment`,
`likelihood_girsanov`, `act_relabel`, `act_dup`, `act_mixture`, `huntStein_average`) are
satisfiable given a Brownian motion relative to a filtration with
continuous paths starting at `0` (`limitPolicy_of_brownian`): Mathlib defines Brownian motion but
does not construct one, as for the witness `isLimitPolicy_singleArmPolicy` of `IsLimitPolicy`.
The other statements on the limit game have no hypothesis on a limit policy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits

/-- Two arms: `Bool` is nontrivial and has `K = 2`. -/
lemma two_arms : Nontrivial Bool ∧ Fintype.card Bool = 2 := ⟨inferInstance, rfl⟩

/-- `tendsto_minimaxRegret`: the laws on `[0, 1]` form a regular class with variance `1/2`. -/
lemma tendsto_minimaxRegret_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ IsRegular C σbar :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws⟩

/-- `lower_bound`: the laws on `[0, 1]` satisfy (R2) with `σ̄ = 1/2 > 0`. -/
lemma lower_bound_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ RegularR2 C σbar :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws.2⟩

/-- `upper_bound`: the laws on `[0, 1]` satisfy (R1) with `σ̄ = 1/2`. -/
lemma upper_bound_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), RegularR1 C σbar :=
  ⟨inferInstance, _, _, isRegular_unitLaws.1⟩

/-- `four_minimax`: two arms. -/
lemma four_minimax_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `four_local`: two arms. -/
lemma four_local_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `four_translate`: two arms and the compact box `H = [-1, 1]²`, which is nonempty. -/
lemma four_translate_satisfiable :
    Nontrivial Bool ∧ ∃ H : Set (Bool → ℝ), IsCompact H ∧ H.Nonempty :=
  ⟨inferInstance, Set.univ.pi fun _ ↦ Set.Icc (-1) 1, isCompact_univ_pi fun _ ↦ isCompact_Icc,
    ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩⟩

/-- `four_invariant`: two arms. -/
lemma four_invariant_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `four_mono`: two arms. -/
lemma four_mono_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `bounds`: two arms. -/
lemma bounds_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `bounds_gaussian`: two arms and `T = 4 ≥ 2u⋆(K - 1) = 2u⋆` (`u⋆ < 2`). -/
lemma bounds_gaussian_satisfiable :
    Nontrivial Bool ∧ ∃ T : ℕ, 2 * uStar * ((Fintype.card Bool : ℝ) - 1) ≤ T :=
  ⟨inferInstance, 4, by
    have := uStar_lt_two
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    linarith⟩

/-- `examples_unitLaws`: two arms. -/
lemma examples_unitLaws_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `examples_bernoulli`: two arms. -/
lemma examples_bernoulli_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `examples_bernoulli_half`: two arms. -/
lemma examples_bernoulli_half_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `examples_interval`: two arms and `[a, b] = [0, 1]`. -/
lemma examples_interval_satisfiable : Nontrivial Bool ∧ ∃ a b : ℝ, a < b :=
  ⟨inferInstance, 0, 1, zero_lt_one⟩

/-- `examples_gaussian`: two arms, `[a, b] = [0, 1]` and `σ̄ = 1`. -/
lemma examples_gaussian_satisfiable : Nontrivial Bool ∧ ∃ a b σbar : ℝ, a < b ∧ 0 < σbar :=
  ⟨inferInstance, 0, 1, 1, zero_lt_one, zero_lt_one⟩

/-- `examples_gaussian_box`: two arms, `[a, b] = [0, 1]`, `σ̄ = 1`, `M = 1` and
`T = 4 = (2 σ̄ M / (b - a))²`. -/
lemma examples_gaussian_box_satisfiable :
    Nontrivial Bool ∧ ∃ (a b σbar M : ℝ) (T : ℕ), a < b ∧ 0 < σbar ∧
      (2 * σbar * M / (b - a)) ^ 2 ≤ T :=
  ⟨inferInstance, 0, 1, 1, 1, 4, zero_lt_one, zero_lt_one, by norm_num⟩

/-- `vitali_weak`: two arms, `Θ = ℝ`, `f = 0`, the constant sequences `θ_n = 0` and
`Q_n = δ_{(0, 0)}`, whose second moments are `0`. -/
lemma vitali_weak_satisfiable :
    Nontrivial Bool ∧
      ∃ (f : ℝ × LimitGame.Omega Bool → ℝ) (Q : ProbabilityMeasure (LimitGame.Omega Bool)),
        Continuous f ∧ Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun _ : ℕ ↦ Q) Filter.atTop (nhds Q) ∧
        (⨆ _ : ℕ, ∫⁻ ω, ENNReal.ofReal (f (0, ω) ^ 2) ∂(Q : Measure _)) < ⊤ :=
  ⟨inferInstance, 0, ⟨Measure.dirac 0, inferInstance⟩, continuous_const, tendsto_const_nhds,
    tendsto_const_nhds, by simp⟩

/-- A limit policy on two arms, given a Brownian motion `W` relative to a filtration, with
continuous paths starting at `0`: the policy that observes `W` on one arm
(`isLimitPolicy_singleArmPolicy`). -/
lemma limitPolicy_of_brownian {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
    {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    ∃ Q : Measure (LimitGame.Omega Bool), LimitGame.IsLimitPolicy Bool Q :=
  ⟨_, LimitGame.isLimitPolicy_singleArmPolicy hW hcont h0 true⟩

/-- `likelihood_martingale`: two arms and a limit policy, given a Brownian motion; any `h`. -/
lemma likelihood_martingale_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ ∃ Q : Measure (LimitGame.Omega Bool), LimitGame.IsLimitPolicy Bool Q :=
  ⟨inferInstance, limitPolicy_of_brownian hW hcont h0⟩

/-- `likelihood_moment`: two arms and a limit policy, given a Brownian motion; `p = 2`. -/
lemma likelihood_moment_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ (∃ Q : Measure (LimitGame.Omega Bool), LimitGame.IsLimitPolicy Bool Q) ∧
      ∃ p : ℝ, 1 ≤ p :=
  ⟨inferInstance, limitPolicy_of_brownian hW hcont h0, 2, by norm_num⟩

/-- `likelihood_girsanov`: two arms and a limit policy, given a Brownian motion; any `h`. -/
lemma likelihood_girsanov_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ ∃ Q : Measure (LimitGame.Omega Bool), LimitGame.IsLimitPolicy Bool Q :=
  ⟨inferInstance, limitPolicy_of_brownian hW hcont h0⟩

/-- `isLimitPolicy_iff`: two arms and the Dirac mass at `(0, t e_true)`, a probability carried by
`C₀ × 𝒜` (the path `0` starts at `0`, `t ↦ t e_true` is an allocation). -/
lemma isLimitPolicy_iff_satisfiable :
    Nontrivial Bool ∧ ∃ Q : Measure (LimitGame.Omega Bool), IsProbabilityMeasure Q ∧
      ∀ᵐ ω ∂Q, ω.1 0 = 0 ∧ ω.2 ∈ LimitGame.allocations Bool :=
  ⟨inferInstance, Measure.dirac (0, LimitGame.singleArm Bool true), inferInstance,
    (ae_dirac_iff (LimitGame.measurableSet_setOf_mem_allocations Bool)).2
      ⟨rfl, LimitGame.singleArm_mem_allocations Bool true⟩⟩

/-- `limitPolicy_fourth_moment`: no hypothesis; two arms. -/
lemma limitPolicy_fourth_moment_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 :=
  two_arms

/-- `limitPolicies_convex_compact`: two arms. -/
lemma limitPolicies_convex_compact_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 :=
  two_arms

/-- `risk_continuous_affine`: two arms. -/
lemma risk_continuous_affine_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `supRisk_semicontinuous`: two arms and `H = {0}`, nonempty. -/
lemma supRisk_semicontinuous_satisfiable :
    Nontrivial Bool ∧ ∃ H : Set (Bool → ℝ), H.Nonempty :=
  ⟨inferInstance, {0}, Set.singleton_nonempty 0⟩

/-- `bayesRisk_semicontinuous`: two arms and the prior `δ_0`, a probability. -/
lemma bayesRisk_semicontinuous_satisfiable :
    Nontrivial Bool ∧ ∃ prior : Measure (Bool → ℝ), IsProbabilityMeasure prior :=
  ⟨inferInstance, Measure.dirac 0, inferInstance⟩

/-- `values_attained`: two arms, `H = {0}` and the prior `δ_0`. -/
lemma values_attained_satisfiable :
    Nontrivial Bool ∧ ∃ (H : Set (Bool → ℝ)) (prior : Measure (Bool → ℝ)),
      H.Nonempty ∧ IsProbabilityMeasure prior :=
  ⟨inferInstance, {0}, Measure.dirac 0, Set.singleton_nonempty 0, inferInstance⟩

/-! ### Symmetries of the limit game and the local Gaussian minimax regret -/

/-- `act_translate`: no hypothesis but `K ≥ 2` (its claims are about every limit policy); two
arms. -/
lemma act_translate_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `act_relabel`: two arms, a limit policy (given a Brownian motion) and the identity
permutation. -/
lemma act_relabel_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
    {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ (∃ Q : Measure (LimitGame.Omega Bool), LimitGame.IsLimitPolicy Bool Q) ∧
      ∃ _σ : Equiv.Perm Bool, True :=
  ⟨inferInstance, limitPolicy_of_brownian hW hcont h0, 1, trivial⟩

/-- `act_dup`: two arms, the duplicated arm `true`, and a limit policy on the three arms
`Option Bool`, given a Brownian motion: the policy that observes it on the arm `none`. -/
lemma act_dup_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
    {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ ∃ Q' : Measure (LimitGame.Omega (Option Bool)),
      LimitGame.IsLimitPolicy (Option Bool) Q' :=
  ⟨inferInstance, _, LimitGame.isLimitPolicy_singleArmPolicy hW hcont h0 none⟩

/-- `act_mixture`: two arms, `Θ = Unit`, the constant family at a limit policy (given a Brownian
motion), whose evaluations are constant hence measurable, and `λ = δ_()`. -/
lemma act_mixture_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
    {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ ∃ Qθ : Unit → Measure (LimitGame.Omega Bool),
      (∀ θ, LimitGame.IsLimitPolicy Bool (Qθ θ)) ∧
      (∀ A, MeasurableSet A → Measurable fun θ ↦ Qθ θ A) ∧
      IsProbabilityMeasure (Measure.dirac ()) := by
  obtain ⟨Q, hQ⟩ := limitPolicy_of_brownian hW hcont h0
  exact ⟨inferInstance, fun _ ↦ Q, fun _ ↦ hQ, fun _ _ ↦ measurable_const, inferInstance⟩

/-- `huntStein_average`: two arms, a limit policy (given a Brownian motion), and the family of its
averages over the translations, which satisfies its defining equation by definition. -/
lemma huntStein_average_satisfiable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
    {ℱ : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧ ∃ Q : Measure (LimitGame.Omega Bool), LimitGame.IsLimitPolicy Bool Q ∧
      ∃ Qb : ℝ → Measure (LimitGame.Omega Bool), ∀ C : ℝ, Qb C = ENNReal.ofReal (1 / (2 * C)) •
        (volume.restrict (Set.Icc (-C) C)).bind fun c ↦ LimitGame.translate Bool c Q := by
  obtain ⟨Q, hQ⟩ := limitPolicy_of_brownian hW hcont h0
  exact ⟨inferInstance, Q, hQ, _, fun _ ↦ rfl⟩

/-- `embed_gaussian`: two arms, `T = 1`, `μ₀ = 0` and `σ = 1`. -/
lemma embed_gaussian_satisfiable :
    Nontrivial Bool ∧ ∃ (T : ℕ) (_μ₀ σ : ℝ), 1 ≤ T ∧ 0 < σ :=
  ⟨inferInstance, 1, 0, 1, le_rfl, zero_lt_one⟩

/-- `local_gaussian_lower`: two arms, the compact set `H = {0}` and `T = 1`. -/
lemma local_gaussian_lower_satisfiable :
    Nontrivial Bool ∧ ∃ (H : Set (Bool → ℝ)) (T : ℕ), IsCompact H ∧ 1 ≤ T :=
  ⟨inferInstance, {0}, 1, isCompact_singleton, le_rfl⟩

/-- `local_gaussian_tendsto`: two arms and the compact set `H = {0}`. -/
lemma local_gaussian_tendsto_satisfiable :
    Nontrivial Bool ∧ ∃ H : Set (Bool → ℝ), IsCompact H :=
  ⟨inferInstance, {0}, isCompact_singleton⟩

/-- `local_gaussian`: two arms and `M = 1`. -/
lemma local_gaussian_satisfiable : Nontrivial Bool ∧ ∃ M : ℝ, 0 < M :=
  ⟨inferInstance, 1, zero_lt_one⟩

/-- `gaussian_box_fixed_variance`: two arms, `[a, b] = [0, 1]`, `σ̄ = 1`, `M = 1` and
`T = 4 = (2 σ̄ M / (b - a))²`. -/
lemma gaussian_box_fixed_variance_satisfiable :
    Nontrivial Bool ∧ ∃ (a b σbar M : ℝ) (T : ℕ), a < b ∧ 0 < σbar ∧ 0 < M ∧
      (2 * σbar * M / (b - a)) ^ 2 ≤ T :=
  ⟨inferInstance, 0, 1, 1, 1, 4, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num⟩

end Incognita.P001
