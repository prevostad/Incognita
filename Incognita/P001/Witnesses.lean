/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.MinimaxConstants
public import Incognita.StochasticBandits.LimitGameChecks
public import Incognita.StochasticBandits.LimitGameSim
public import Incognita.StochasticBandits.LimitGameStrongChecks
public import Incognita.StochasticBandits.LimitGameVariance
public import Incognita.StochasticBandits.TwoArmData
public import Incognita.StochasticBandits.TwoArmPolicies
public import Incognita.StochasticBandits.TwoArmScheme
public import Incognita.StochasticBandits.TwoArmTest
public import LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.WienerMeasure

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

The statements on the screening of Screen-Core (`screen_deviation`, `variance_estimate`,
`screen_survivors`, `screen_cost`) are satisfied by degenerate data: the laws `𝒩(0, 0) = δ_0`,
which lie in `𝒞(0, 1, 1, 1)`, a constant sample on the one-point space, any reward table.

The statements `four_batched_tendsto`, `upper_bound_screenCore` and `transfer_uniform` have
witnesses without a conditional hypothesis: their strong model is on Tau Ceti's Wiener measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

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

/-- `transfer_expFamily`: two arms; the standard Gaussian law `ϱ = 𝒩(0, 1)` (its natural parameter
space is `ℝ`, and it is not concentrated on one point), `θ₀ = 0`, `β = 1` and `S = {𝟙}`, with
`H = 1 > 0`. The other hypotheses are the defining equations of `μ₀`, `σ`, `C₃`, `m₄`, `v̄`, `H`,
`T₁`, `η_T`, `ε_T` and of the instances, which these values satisfy by definition. -/
lemma transfer_expFamily_satisfiable :
    Nontrivial Bool ∧ ∃ (ρ : Measure ℝ) (θ₀ β : ℝ) (S : Set (Bool → ℝ)),
      SigmaFinite ρ ∧ (∀ c : ℝ, ¬ ∀ᵐ x ∂ρ, x = c) ∧ θ₀ ∈ interior (integrableExpSet id ρ) ∧
      0 < β ∧ Set.Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ) ∧ IsCompact S ∧
      0 < sSup ((fun h : Bool → ℝ ↦ ‖h‖) '' S) := by
  refine ⟨inferInstance, gaussianReal 0 1, 0, 1, {fun _ ↦ 1}, inferInstance,
    fun c ↦ LMLExplore.not_ae_eq_const_gaussianReal 0 one_ne_zero c, ?_, zero_lt_one, ?_,
    isCompact_singleton, ?_⟩
  · simp [integrableExpSet_id_gaussianReal]
  · simp [integrableExpSet_id_gaussianReal]
  · simp

/-- `transfer_perturbation`: two arms; `ν₀ = (δ₀ + δ₁)/2` (mean `1/2`) and the bounded Borel
function `g = 2 · 𝟙{1} - 1` (`g(0) = -1`, `g(1) = 1`): `∫ g dν₀ = 0`, `I = ∫ g² dν₀ = 1 > 0`,
`ṁ = ∫ (x - 1/2) g(x) ν₀(dx) = 1/2 > 0`; `S = {𝟙}`, with `H = 1 > 0`. The other hypotheses are the
defining equations of `μ₀`, `I`, `G`, `ṁ`, `c_g`, `H`, `Ḡ`, `m₄`, `v̄`, `λ'_T`, `ε'_T` and of the
instances, which these values satisfy by definition. -/
lemma transfer_perturbation_satisfiable :
    Nontrivial Bool ∧ ∃ (ν₀ : Measure ℝ) (g : ℝ → ℝ) (S : Set (Bool → ℝ)),
      IsProbabilityMeasure ν₀ ∧ Integrable id ν₀ ∧ Measurable g ∧ (∃ B : ℝ, ∀ x, |g x| ≤ B) ∧
      ∫ x, g x ∂ν₀ = 0 ∧ 0 < ∫ x, g x ^ 2 ∂ν₀ ∧ 0 < ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀ ∧
      IsCompact S ∧ 0 < sSup ((fun h : Bool → ℝ ↦ ‖h‖) '' S) := by
  set ν₀ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) with hν₀
  set g : ℝ → ℝ := fun x ↦ if x = 1 then 1 else -1 with hg
  have hgm : Measurable g := Measurable.ite (measurableSet_singleton 1) measurable_const
    measurable_const
  have hint : ∀ f : ℝ → ℝ, Integrable f ν₀ := fun f ↦
    ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      (by simp)
  have hI : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν₀ = (f 0 + f 1) / 2 := fun f ↦ by
    rw [hν₀, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
    ring
  have hprob : IsProbabilityMeasure ν₀ := ⟨by
    simp only [hν₀, smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  refine ⟨inferInstance, ν₀, g, {fun _ ↦ 1}, hprob, hint id, hgm, ⟨1, fun x ↦ ?_⟩, ?_, ?_, ?_,
    isCompact_singleton, by simp⟩
  · by_cases hx : x = 1 <;> simp [hg, hx]
  · rw [hI]; norm_num [hg]
  · rw [hI]; norm_num [hg]
  · rw [hI, hI]; norm_num [hg]

/-- `staircase_properties`: two arms, `T = 1`, the constant sequence of arms `a = (true, true)` and
the round length `ℓ_0 = 1 ≥ 0`. -/
lemma staircase_properties_satisfiable :
    Nontrivial Bool ∧ ∃ (T : ℕ) (_a : Fin (T + 1) → Bool) (ℓ : Fin T → ℝ), 1 ≤ T ∧ ∀ r, 0 ≤ ℓ r :=
  ⟨inferInstance, 1, fun _ ↦ true, fun _ ↦ 1, le_rfl, fun _ ↦ zero_le_one⟩

section Skorokhod

/-! ### Witnesses of `lem:skor` and `lem:timechange`

Given a Brownian motion `B₁` with continuous paths on a probability space `(Ω₁, P₁)` (Mathlib
defines Brownian motion but does not construct one, as for `limitPolicy_of_brownian`), the setting
of `lem:skor` holds on `Ω₁ × (ℕ → ℝ)` with `P₁ ⊗ U^{⊗ℕ}` (`U` the uniform law on `[0, 1]`): the
process `B(t)(ω) = B₁(t)(ω.1)`, the coordinates `V_j(ω) = ω.2 j`, and their filtration `𝔅`. The
law is `ν̄ = 𝒩(0, 1)`. For `lem:timechange`, the deterministic times `ρ_j = j` have the properties
that `lem:skor` asserts for this `ν̄` (the pairs `(1, B(j + 1) - B(j))` are i.i.d. by the
independent increments of `B`, and `B(1) ∼ 𝒩(0, 1)`). -/

variable {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
  {B₁ : ℝ≥0 → Ω₁ → ℝ}

/-- The setting of `lem:skor` on `Ω₁ × (ℕ → ℝ)`, given a Brownian motion `B₁` with continuous paths
and measurable coordinates on `(Ω₁, P₁)`. -/
lemma skorokhod_setting_of_brownian (hB : IsPreBrownianReal B₁ P₁) (hBm : ∀ t, Measurable (B₁ t))
    (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    ∃ (P : Measure (Ω₁ × (ℕ → ℝ))) (_ : IsProbabilityMeasure P) (V : ℕ → Ω₁ × (ℕ → ℝ) → ℝ)
      (𝔅 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₁ × (ℕ → ℝ)))),
      IsPreBrownianReal (fun t ω ↦ B₁ t ω.1) P ∧
      (∀ t, Measurable fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ t ω.1) ∧
      (∀ ω : Ω₁ × (ℕ → ℝ), Continuous fun t ↦ B₁ t ω.1) ∧ (∀ j, Measurable (V j)) ∧
      (∀ j, pdf.IsUniform (V j) (Set.Icc 0 1) P) ∧ iIndepFun V P ∧
      IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B₁ t ω.1) P ∧
      ∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u),
          MeasurableSpace.comap (fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ v ω.1) inferInstance := by
  have : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  set U : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ volume[|Set.Icc (0 : ℝ) 1]
  have hBm' : ∀ t, Measurable fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ t ω.1 :=
    fun t ↦ (hBm t).comp measurable_fst
  have hVm : ∀ j, Measurable fun ω : Ω₁ × (ℕ → ℝ) ↦ ω.2 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hmap : (P₁.prod U).map Prod.snd = U := by simp
  have hVlaw : ∀ j, (P₁.prod U).map (fun ω ↦ ω.2 j) = volume[|Set.Icc (0 : ℝ) 1] := fun j ↦ by
    rw [show (fun ω : Ω₁ × (ℕ → ℝ) ↦ ω.2 j) = (fun f ↦ f j) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, hmap,
      Measure.infinitePi_map_eval]
  refine ⟨P₁.prod U, inferInstance, fun j ω ↦ ω.2 j,
    { seq := fun u ↦ (⨆ j, MeasurableSpace.comap (fun ω : Ω₁ × (ℕ → ℝ) ↦ ω.2 j) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ v ω.1) inferInstance
      mono' := fun u w huw ↦ sup_le_sup_left
        (iSup₂_le fun v hv ↦ le_iSup₂_of_le (f := fun v (_ : v ≤ w) ↦
          MeasurableSpace.comap (fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ v ω.1) inferInstance) v
          (hv.trans huw) le_rfl) _
      le' := fun u ↦ sup_le (iSup_le fun j ↦ (hVm j).comap_le)
        (iSup₂_le fun v _ ↦ (hBm' v).comap_le) },
    ⟨fun I ↦ (hB.hasLaw I).comp measurePreserving_fst.hasLaw⟩, hBm', fun ω ↦ hBc ω.1, hVm,
    fun j ↦ ⟨(hVm j).aemeasurable, hVlaw j⟩, ?_, ?_, fun u ↦ rfl⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hVm]
    simp_rw [hVlaw]
    exact hmap
  · exact (indepFun_prod (μ := P₁) (ν := U) (X := fun ω₁ t ↦ B₁ t ω₁) (Y := id)
      (measurable_pi_iff.2 hBm) measurable_id).symm

/-- The moments of `𝒩(0, 1)` that `lem:skor` asks of `ν̄`, and `∫ y⁴ ≥ 1`. -/
lemma gaussianReal_moments :
    ∫ y, y ∂gaussianReal 0 1 = 0 ∧ ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 ∧
      Integrable (fun y ↦ y ^ 4) (gaussianReal 0 1) ∧ 1 ≤ ∫ y, y ^ 4 ∂gaussianReal 0 1 := by
  have h0 : ∫ y, y ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have h2 : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_of_integral_eq_zero (X := fun y : ℝ ↦ y) (μ := gaussianReal 0 1)
      aemeasurable_id' h0
    rw [variance_fun_id_gaussianReal] at this
    simpa using this.symm
  have hint : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y ^ n) (gaussianReal 0 1) := fun n ↦ by
    simpa using integrable_pow_of_mem_interior_integrableExpSet (X := id)
      (μ := gaussianReal 0 1) (by simp [integrableExpSet_id_gaussianReal]) n
  refine ⟨h0, h2, hint 4, ?_⟩
  have hmem : MemLp (fun y : ℝ ↦ y ^ 2) 2 (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa [← pow_mul] using hint 4)
  have hv := variance_eq_sub hmem
  have hnn := variance_nonneg (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1)
  simp only [Pi.pow_apply, ← pow_mul, h2] at hv
  norm_num at hv
  linarith

/-- `skorokhod_embedding`: `ν̄ = 𝒩(0, 1)`, and the setting on `Ω₁ × (ℕ → ℝ)` built from a
Brownian motion `B₁` with continuous paths (`skorokhod_setting_of_brownian`). -/
lemma skorokhod_embedding_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    (∫ y, y ∂gaussianReal 0 1 = 0 ∧ ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 ∧
      Integrable (fun y ↦ y ^ 4) (gaussianReal 0 1)) ∧
    ∃ (P : Measure (Ω₁ × (ℕ → ℝ))) (_ : IsProbabilityMeasure P) (V : ℕ → Ω₁ × (ℕ → ℝ) → ℝ)
      (𝔅 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₁ × (ℕ → ℝ)))),
      IsPreBrownianReal (fun t ω ↦ B₁ t ω.1) P ∧
      (∀ t, Measurable fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ t ω.1) ∧
      (∀ ω : Ω₁ × (ℕ → ℝ), Continuous fun t ↦ B₁ t ω.1) ∧ (∀ j, Measurable (V j)) ∧
      (∀ j, pdf.IsUniform (V j) (Set.Icc 0 1) P) ∧ iIndepFun V P ∧
      IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B₁ t ω.1) P ∧
      ∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u),
          MeasurableSpace.comap (fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ v ω.1) inferInstance :=
  ⟨⟨gaussianReal_moments.1, gaussianReal_moments.2.1, gaussianReal_moments.2.2.1⟩,
    skorokhod_setting_of_brownian hB hBm hBc⟩

/-- `timechange_errors`: the setting of `skorokhod_embedding_satisfiable` and the deterministic
times `ρ_j = j`, which have the properties that `lem:skor` asserts for `ν̄ = 𝒩(0, 1)`: stopping
times of every filtration, i.i.d. pairs `(1, B(j + 1) - B(j))`, `B(1) ∼ 𝒩(0, 1)`, `E ρ_1 = 1` and
`E ρ_1² = 1 ≤ v̄ = (5/3 + 2√(2/3)) ∫ y⁴ d𝒩(0, 1)`. -/
lemma timechange_errors_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    ∃ (P : Measure (Ω₁ × (ℕ → ℝ))) (_ : IsProbabilityMeasure P) (V : ℕ → Ω₁ × (ℕ → ℝ) → ℝ)
      (𝔅 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₁ × (ℕ → ℝ))))
      (ρ : ℕ → Ω₁ × (ℕ → ℝ) → WithTop ℝ≥0),
      IsPreBrownianReal (fun t ω ↦ B₁ t ω.1) P ∧
      (∀ t, Measurable fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ t ω.1) ∧
      (∀ ω : Ω₁ × (ℕ → ℝ), Continuous fun t ↦ B₁ t ω.1) ∧ (∀ j, Measurable (V j)) ∧
      (∀ j, pdf.IsUniform (V j) (Set.Icc 0 1) P) ∧ iIndepFun V P ∧
      IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B₁ t ω.1) P ∧
      (∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u),
          MeasurableSpace.comap (fun ω : Ω₁ × (ℕ → ℝ) ↦ B₁ v ω.1) inferInstance) ∧
      (∀ j, IsStoppingTime 𝔅 (ρ j)) ∧
      (∀ ω, ρ 0 ω = 0) ∧ (∀ j ω, ρ j ω ≤ ρ (j + 1) ω) ∧ (∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤) ∧
      iIndepFun (fun j ω ↦
        (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ (j + 1)) ω -
            stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ j) ω)) P ∧
      (∀ j, IdentDistrib
        (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ (j + 1)) ω -
            stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ j) ω))
        (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
          stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ 1) ω -
            stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ 0) ω)) P P) ∧
      HasLaw (stoppedValue (fun t ω ↦ B₁ t ω.1) (ρ 1)) (gaussianReal 0 1) P ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ℝ≥0∞) ∂P = 1 ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
        ENNReal.ofReal ((5 / 3 + 2 * Real.sqrt (2 / 3)) * ∫ y, y ^ 4 ∂gaussianReal 0 1) := by
  obtain ⟨P, hP, V, 𝔅, hBP, hset⟩ := skorokhod_setting_of_brownian hB hBm hBc
  set B : ℝ≥0 → Ω₁ × (ℕ → ℝ) → ℝ := fun t ω ↦ B₁ t ω.1 with hBdef
  -- the increments `B(j + 1) - B(j)` are independent, with law `𝒩(0, 1)`
  have hinc : iIndepFun (fun (j : ℕ) ω ↦ B ((j + 1 : ℕ) : ℝ≥0) ω - B (j : ℝ≥0) ω) P := by
    simpa using hBP.hasIndepIncrements.nat (t := fun j : ℕ ↦ (j : ℝ≥0))
      (fun i j hij ↦ by simpa using hij)
  have hlaw : ∀ j : ℕ, HasLaw (fun ω ↦ B ((j + 1 : ℕ) : ℝ≥0) ω - B (j : ℝ≥0) ω)
      (gaussianReal 0 1) P := fun j ↦ by
    convert hBP.hasLaw_sub ((j + 1 : ℕ) : ℝ≥0) (j : ℝ≥0) using 2
    rw [← NNReal.coe_inj, coe_nndist, Real.dist_eq]
    push_cast
    norm_num
  have hpair : ∀ j : ℕ, (fun ω ↦ (((((j + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0).untopA : ℝ) -
      (((j : ℝ≥0) : WithTop ℝ≥0).untopA : ℝ),
      stoppedValue B (fun _ ↦ (((j + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)) ω -
        stoppedValue B (fun _ ↦ ((j : ℝ≥0) : WithTop ℝ≥0)) ω)) =
      (fun x ↦ ((1 : ℝ), x)) ∘ fun ω ↦ B ((j + 1 : ℕ) : ℝ≥0) ω - B (j : ℝ≥0) ω := fun j ↦ by
    ext ω
    · simp only [WithTop.untopA, WithTop.untopD_coe, Function.comp_apply]
      push_cast
      ring
    · rfl
  refine ⟨P, hP, V, 𝔅, fun j _ ↦ ((j : ℝ≥0) : WithTop ℝ≥0), hBP, hset.1, hset.2.1, hset.2.2.1,
    hset.2.2.2.1, hset.2.2.2.2.1, hset.2.2.2.2.2.1, hset.2.2.2.2.2.2,
    fun j ↦ isStoppingTime_const 𝔅 (j : ℝ≥0), fun ω ↦ by simp,
    fun j ω ↦ WithTop.coe_le_coe.2 (by simp), fun j ↦ ae_of_all _ fun ω ↦ WithTop.coe_ne_top,
    ?_, fun j ↦ ?_, ?_, by simp, ?_⟩
  · have h := hinc.comp (fun _ x ↦ ((1 : ℝ), x)) (fun _ ↦ by fun_prop)
    convert h using 2 with j
    exact hpair j
  · have hid : IdentDistrib (fun ω ↦ B ((j + 1 : ℕ) : ℝ≥0) ω - B (j : ℝ≥0) ω)
        (fun ω ↦ B ((0 + 1 : ℕ) : ℝ≥0) ω - B ((0 : ℕ) : ℝ≥0) ω) P P :=
      ⟨(hlaw j).aemeasurable, (hlaw 0).aemeasurable, (hlaw j).map_eq.trans (hlaw 0).map_eq.symm⟩
    convert hid.comp (u := fun x ↦ ((1 : ℝ), x)) (by fun_prop) using 1
    · exact hpair j
    · exact hpair 0
  · convert hBP.hasLaw_eval 1 using 1
    ext ω
    simp [stoppedValue, WithTop.untopA]
  · simp only [WithTop.untopA, WithTop.untopD_coe, Nat.cast_one, ENNReal.coe_one, one_pow,
      lintegral_const, measure_univ, mul_one]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have := gaussianReal_moments.2.2.2
        nlinarith [Real.sqrt_nonneg (2 / 3)])

end Skorokhod

section TwoArm

/-! ### Witnesses of the minorant scheme of Appendix `sec:app-K2`

The hypotheses of `twoArm_majorant`, `twoArm_semiconcave`, `twoArm_step_monotone`,
`twoArm_certificate` and `twoArm_minorant_exact` are numerical: `d = λ = 1`, `n = 2`,
`(a, b) = (1, 1)`, the grid `h = u_max = 1`, `N = 2`, the margin `δ = 0`. The certificate of
`twoArm_certificate` is the output of the scheme with margin `0` (`minorantVec_zero_eq_stepMap`). -/

/-- `twoArm_majorant` and `twoArm_semiconcave`: `d = λ = 1`, `n = 2`, `(a, b) = (1, 1)`. -/
lemma twoArm_majorant_satisfiable :
    ∃ (d lam : ℝ) (n a b : ℕ), 0 < d ∧ 0 < lam ∧ 2 ≤ n ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n + 1 :=
  ⟨1, 1, 2, 1, 1, one_pos, one_pos, le_rfl, le_rfl, le_rfl, by norm_num⟩

/-- `twoArm_semiconcave`: the same instance as `twoArm_majorant`. -/
lemma twoArm_semiconcave_satisfiable :
    ∃ (d lam : ℝ) (n a b : ℕ), 0 < d ∧ 0 < lam ∧ 2 ≤ n ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n + 1 :=
  twoArm_majorant_satisfiable

/-- `twoArm_step_monotone`: `d = λ = 1`, `n = 2`, `h = u_max = 1`, `N = 2`, `(a, b) = (1, 1)`. -/
lemma twoArm_step_monotone_satisfiable :
    ∃ (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N a b : ℕ), 0 < d ∧ 0 < lam ∧ 2 ≤ n ∧ 0 < h ∧
      0 < umax ∧ (N : ℝ) = 2 * umax / h ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n :=
  ⟨1, 1, 2, 1, 1, 2, 1, 1, one_pos, one_pos, le_rfl, one_pos, one_pos, by norm_num, le_rfl,
    le_rfl, le_rfl⟩

/-- `twoArm_certificate`: `d = λ = 1`, `n = 2`, `h = u_max = 1`, `N = 2`, and the vectors computed
by the scheme of Definition `def:K2-inf` with margin `0`, which satisfy the hypotheses with
equality. -/
lemma twoArm_certificate_satisfiable :
    ∃ (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N : ℕ) (c : ℕ → ℕ → Fin (N + 1) → ℝ),
      0 < d ∧ 0 < lam ∧ 2 ≤ n ∧ 0 < h ∧ 0 < umax ∧ (N : ℝ) = 2 * umax / h ∧
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = n + 1 → c a b = 0) ∧
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n →
        c a b ≤ TwoArm.stepMap d lam n umax h N a b (c (a + 1) b) (c a (b + 1)) :=
  ⟨1, 1, 2, 1, 1, 2, TwoArm.minorantVec 1 1 2 1 1 2 0, one_pos, one_pos, le_rfl, one_pos,
    one_pos, by norm_num, fun _ _ _ _ hab ↦ TwoArm.minorantVec_of_add_eq 1 1 1 1 0 hab,
    fun _ _ _ _ hab ↦ (TwoArm.minorantVec_zero_eq_stepMap 1 1 1 1 hab).le⟩

/-- `twoArm_minorant_exact`: `d = λ = 1`, `n = 2`, `h = u_max = 1`, `N = 2`, `δ = 0`. -/
lemma twoArm_minorant_exact_satisfiable :
    ∃ (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N : ℕ) (δ : ℝ), 0 < d ∧ 0 < lam ∧ 2 ≤ n ∧ 0 < h ∧
      0 < umax ∧ (N : ℝ) = 2 * umax / h ∧ 0 ≤ δ :=
  ⟨1, 1, 2, 1, 1, 2, 0, one_pos, one_pos, le_rfl, one_pos, one_pos, by norm_num, le_rfl⟩

end TwoArm

section TwoArmTest

/-! ### Witnesses of the test-then-commit statements of Appendix `sec:K2-upper`

`twoArm_tc_series`, `twoArm_tc_tail`, `twoArm_tc_cell` and `twoArm_tc_lipschitz` assume a standard
Brownian motion on a probability space (Mathlib defines Brownian motion but does not construct
one, as for `skorokhod_setting_of_brownian`); their other hypotheses are numerical: the paper's
`(b, S) = (0.30, 0.21)`, `v = 0`, `J = 1`. -/

variable {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
  {B₁ : ℝ≥0 → Ω₁ → ℝ}

/-- `twoArm_tc_series`: given a Brownian motion `B₁` with measurable coordinates and continuous
paths on `(Ω₁, P₁)`, `b = 0.30`, `S = 0.21`, `v = 0`. -/
lemma twoArm_tc_series_satisfiable (hB : IsPreBrownianReal B₁ P₁) (hBm : ∀ t, Measurable (B₁ t))
    (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsProbabilityMeasure P₁ ∧ IsPreBrownianReal B₁ P₁ ∧ (∀ t, Measurable (B₁ t)) ∧
      (∀ ω, Continuous fun t ↦ B₁ t ω) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (v : ℝ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 0 ≤ v :=
  ⟨inferInstance, hB, hBm, hBc, 3 / 10, (21 / 100 : ℝ≥0), 0, by norm_num,
    by norm_num, by norm_num, le_rfl⟩

/-- `twoArm_tc_tail` and `twoArm_tc_lipschitz`: given a Brownian motion, `b = 0.30`, `S = 0.21`. -/
lemma twoArm_tc_tail_satisfiable (hB : IsPreBrownianReal B₁ P₁) (hBm : ∀ t, Measurable (B₁ t))
    (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsProbabilityMeasure P₁ ∧ IsPreBrownianReal B₁ P₁ ∧ (∀ t, Measurable (B₁ t)) ∧
      (∀ ω, Continuous fun t ↦ B₁ t ω) ∧
      ∃ (b : ℝ) (S : ℝ≥0), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 :=
  ⟨inferInstance, hB, hBm, hBc, 3 / 10, (21 / 100 : ℝ≥0), by norm_num, by norm_num,
    by norm_num⟩

/-- `twoArm_tc_lipschitz`: the same instance as `twoArm_tc_tail`. -/
lemma twoArm_tc_lipschitz_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsProbabilityMeasure P₁ ∧ IsPreBrownianReal B₁ P₁ ∧ (∀ t, Measurable (B₁ t)) ∧
      (∀ ω, Continuous fun t ↦ B₁ t ω) ∧
      ∃ (b : ℝ) (S : ℝ≥0), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 :=
  twoArm_tc_tail_satisfiable hB hBm hBc

/-- `twoArm_tc_cell`: given a Brownian motion, `b = 0.30`, `S = 0.21`, `J = 1`. -/
lemma twoArm_tc_cell_satisfiable (hB : IsPreBrownianReal B₁ P₁) (hBm : ∀ t, Measurable (B₁ t))
    (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsProbabilityMeasure P₁ ∧ IsPreBrownianReal B₁ P₁ ∧ (∀ t, Measurable (B₁ t)) ∧
      (∀ ω, Continuous fun t ↦ B₁ t ω) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (J : ℕ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 1 ≤ J :=
  ⟨inferInstance, hB, hBm, hBc, 3 / 10, (21 / 100 : ℝ≥0), 1, by norm_num,
    by norm_num, by norm_num, le_rfl⟩

end TwoArmTest

/-! ### The strong model of the limit game

The statements on discrete and batched policies (`lem:g-disc`(b), (c), `lem:g-step`,
`lem:g-dense`, `lem:g-bridge`, `cor:g-cont`) assume a strong model: it exists given one Brownian
motion `B₁` with measurable coordinates and continuous paths on some `(Ω₁, P₁)`
(`LimitGame.isStrongModel_of_brownian`, on `ℝ × (Bool → Ω₁)`), and the constant policy is a
discrete, batched policy with continuous rules. -/

section StrongModel

open LimitGame

variable {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
  {B₁ : ℝ≥0 → Ω₁ → ℝ}

/-- `discrete_isLimitPolicy`: two arms, a strong model (given a Brownian motion) and the constant
policy. -/
lemma discrete_isLimitPolicy_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      Nonempty (DiscretePolicy Bool) :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB, ⟨DiscretePolicy.constant⟩⟩

/-- `discrete_likelihood`: as `discrete_isLimitPolicy`; any `h`. -/
lemma discrete_likelihood_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      Nonempty (DiscretePolicy Bool) :=
  discrete_isLimitPolicy_satisfiable hB hBm hBc

/-- `bridge_batched`: as `discrete_isLimitPolicy`. -/
lemma bridge_batched_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      Nonempty (DiscretePolicy Bool) :=
  discrete_isLimitPolicy_satisfiable hB hBm hBc

/-- `batched_continuous_values`: two arms, a strong model (given a Brownian motion), the compact
set `H = {0}` and the prior `Π = δ_0`, whose spread is `0`. -/
lemma batched_continuous_values_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      IsCompact ({0} : Set (Bool → ℝ)) ∧
      IsProbabilityMeasure (Measure.dirac (0 : Bool → ℝ)) ∧
      ∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂(Measure.dirac (0 : Bool → ℝ)) < ⊤ := by
  refine ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB, isCompact_singleton,
    inferInstance, ?_⟩
  rw [lintegral_dirac]
  simp

/-- `discrete_dense`: two arms, a strong model and a limit policy, given a Brownian motion `W`
relative to a filtration, with continuous paths starting at `0` (the same Brownian motion gives
both). -/
lemma discrete_dense_satisfiable {ℱ : Filtration ℝ≥0 mΩ₁} {W : ℝ≥0 → Ω₁ → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P₁)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths W hcont) ∧
      ∃ Q : Measure (Omega Bool), IsLimitPolicy Bool Q :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ W hW.measurable hcont hW.toIsPreBrownianReal,
    limitPolicy_of_brownian hW hcont h0⟩

/-- `batched_dense`: as `discrete_dense`. -/
lemma batched_dense_satisfiable {ℱ : Filtration ℝ≥0 mΩ₁} {W : ℝ≥0 → Ω₁ → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P₁)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths W hcont) ∧
      ∃ Q : Measure (Omega Bool), IsLimitPolicy Bool Q :=
  discrete_dense_satisfiable hW hcont h0

/-- `discrete_cell_law`: two arms, a strong model (given a Brownian motion), the constant policy
and its unique cell `0`. -/
lemma discrete_cell_law_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (π : DiscretePolicy Bool) (_ : Bool → ℝ), Nonempty (Fin π.grid.m) :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB,
    DiscretePolicy.constant, 0, ⟨⟨0, one_pos⟩⟩⟩

/-- `four_batched`: two arms and a strong model (given a Brownian motion). -/
lemma four_batched_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB⟩

/-- `local_gaussian_lower_batched`: two arms, a strong model, `H = {0}` and `T = 1`. -/
lemma local_gaussian_lower_batched_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      IsCompact ({0} : Set (Bool → ℝ)) ∧ 1 ≤ (1 : ℕ) :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB, isCompact_singleton, le_rfl⟩

/-- `embed_gaussian_batched`: two arms, a strong model, `T = 1`, `μ₀ = 0`, `σ = 1`. -/
lemma embed_gaussian_batched_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      1 ≤ (1 : ℕ) ∧ (0 : ℝ) < 1 :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB, le_rfl, one_pos⟩

/-- `usual_augmentation`: two arms, a Dirac probability on `Omega Bool`, and the zero process. -/
lemma usual_augmentation_satisfiable :
    Nontrivial Bool ∧
      ∃ (Q : Measure (Omega Bool)) (M : unitInterval → Omega Bool → ℝ),
        IsProbabilityMeasure Q ∧
        Adapted (filtration Bool) M ∧
        (∀ t, Integrable (M t) Q) ∧
        (∀ ω, Continuous fun t ↦ M t ω) :=
  ⟨inferInstance, Measure.dirac (0, singleArm Bool false), fun _ _ ↦ 0, inferInstance,
    fun _ ↦ measurable_const, fun _ ↦ integrable_zero _ _ _, fun _ ↦ continuous_const⟩

/-- `simulated_isLimitPolicy`: two arms, a strong model (given a Brownian motion), `T = 1`, a
constant learner, zero marks, and zero reward/randomization maps. -/
lemma simulated_isLimitPolicy_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    let P := productModelMeasure (α := Bool) P₁
    let U : ℝ × (Bool → Ω₁) → ℝ := Prod.fst
    let Y := productModelPaths (α := Bool) B₁ hBc
    Nontrivial Bool ∧
      ∃ (hM : IsStrongModel Bool P U Y),
        1 ≤ (1 : ℕ) ∧
        Nonempty (Learning.Algorithm Unit Bool ℝ) ∧
        ∃ (ϱ : Bool → ℕ → (ℝ × (Bool → Ω₁)) → WithTop ℝ≥0)
          (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → unitInterval) (u' : Bool → ℕ → ℝ → ℝ),
          (∀ k ω, ϱ k 0 ω = 0) ∧
          (∀ k j, j < 1 → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω) ∧
          (∀ k j, j ≤ 1 →
            IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j)) ∧
          (∀ k j, j ≤ 1 → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤) ∧
          Measurable z ∧ Measurable u₀ ∧ (∀ k j, Measurable (u' k j)) := by
  refine ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB, le_rfl,
    ⟨⟨fun _ ↦ Kernel.const _ (Measure.dirac false)⟩⟩,
    fun _ _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl,
    fun _ _ _ ↦ isStoppingTime_const _ 0,
    fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ WithTop.zero_ne_top,
    measurable_const, measurable_const, fun _ _ ↦ measurable_const⟩

private lemma indep_prod_of_indep (m₁ m₂ : MeasurableSpace Ω₁)
    (hm₁ : m₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₁) (h : Indep m₁ m₂ P₁) :
    @Indep (Ω₁ × Ω₁) (m₁.comap Prod.fst ⊔ m₁.comap Prod.snd)
      (m₂.comap Prod.fst ⊔ m₂.comap Prod.snd) (Prod.instMeasurableSpace (m₁ := mΩ₁) (m₂ := mΩ₁))
      (@Measure.prod Ω₁ Ω₁ mΩ₁ mΩ₁ P₁ P₁) := by
  have hgen : ∀ (m : MeasurableSpace Ω₁),
      m.comap Prod.fst ⊔ m.comap Prod.snd =
        MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) {A | MeasurableSet[m] A}
          {A | MeasurableSet[m] A}) := fun m ↦ by
    have hsp : IsCountablySpanning {A : Set Ω₁ | MeasurableSet[m] A} :=
      ⟨fun _ ↦ Set.univ, fun _ ↦ @MeasurableSet.univ Ω₁ m, Set.iUnion_const _⟩
    have hm : MeasurableSpace.generateFrom {A : Set Ω₁ | MeasurableSet[m] A} = m :=
      @MeasurableSpace.generateFrom_measurableSet Ω₁ m
    change @Prod.instMeasurableSpace Ω₁ Ω₁ m m = _
    conv_lhs => rw [← hm]
    exact generateFrom_prod_eq hsp hsp
  have hle : ∀ (m : MeasurableSpace Ω₁), m ≤ mΩ₁ →
      m.comap Prod.fst ⊔ m.comap Prod.snd ≤ Prod.instMeasurableSpace (m₁ := mΩ₁) (m₂ := mΩ₁) :=
    fun m hm ↦ sup_le
      ((MeasurableSpace.comap_mono hm).trans (@measurable_fst Ω₁ Ω₁ mΩ₁ mΩ₁).comap_le)
      ((MeasurableSpace.comap_mono hm).trans (@measurable_snd Ω₁ Ω₁ mΩ₁ mΩ₁).comap_le)
  have hpi : ∀ (m : MeasurableSpace Ω₁),
      IsPiSystem (Set.image2 (· ×ˢ ·) {A | MeasurableSet[m] A} {A | MeasurableSet[m] A}) :=
    fun _ ↦ IsPiSystem.prod (fun _ hA _ hB _ ↦ hA.inter hB) (fun _ hA _ hB _ ↦ hA.inter hB)
  refine @IndepSets.indep (Ω₁ × Ω₁) _ _ (Prod.instMeasurableSpace (m₁ := mΩ₁) (m₂ := mΩ₁))
    (@Measure.prod Ω₁ Ω₁ mΩ₁ mΩ₁ P₁ P₁) inferInstance _ _
    (hle m₁ hm₁) (hle m₂ hm₂) (hpi m₁) (hpi m₂) (hgen m₁) (hgen m₂) ?_
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  have h1 : P₁ (A₁ ∩ A₂) = P₁ A₁ * P₁ A₂ := by simpa using h A₁ A₂ hA₁ hA₂
  have h2 : P₁ (B₁ ∩ B₂) = P₁ B₁ * P₁ B₂ := by simpa using h B₁ B₂ hB₁ hB₂
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  simp only [Kernel.const_apply]
  rw [Set.prod_inter_prod, @Measure.prod_prod Ω₁ Ω₁ mΩ₁ mΩ₁ P₁ P₁,
    @Measure.prod_prod Ω₁ Ω₁ mΩ₁ mΩ₁ P₁ P₁, @Measure.prod_prod Ω₁ Ω₁ mΩ₁ mΩ₁ P₁ P₁, h1, h2]
  ring

private lemma hasLaw_boolFun_of_hasLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : Ω₁ → ℝ} (hfm : Measurable f) (hf : HasLaw f μ P₁) :
    HasLaw (fun ω : Ω₁ × Ω₁ ↦ fun b : Bool ↦ if b then f ω.2 else f ω.1)
      (Measure.pi fun _ : Bool ↦ μ) (P₁.prod P₁) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ fun b : Bool ↦ if b then p.2 else p.1) :=
    Measurable.of_eval fun b ↦ by cases b <;> [exact measurable_fst; exact measurable_snd]
  have hmap : (μ.prod μ).map (fun p : ℝ × ℝ ↦ fun b : Bool ↦ if b then p.2 else p.1) =
      Measure.pi fun _ : Bool ↦ μ := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : ℝ × ℝ ↦ fun b : Bool ↦ if b then p.2 else p.1) ⁻¹' Set.univ.pi s =
        s false ×ˢ s true := by
      ext ⟨x, y⟩; simp
    rw [hpre, Measure.prod_prod, Fintype.prod_bool, mul_comm]
  refine ⟨(hm.comp (hfm.prodMap hfm)).aemeasurable, ?_⟩
  change (P₁.prod P₁).map
      ((fun p : ℝ × ℝ ↦ fun b : Bool ↦ if b then p.2 else p.1) ∘ Prod.map f f) = _
  rw [← Measure.map_map hm (hfm.prodMap hfm), ← Measure.map_prod_map _ _ hfm hfm, hf.map_eq, hmap]

private lemma twoDimBrownian_props {ℱ : Filtration ℝ≥0 mΩ₁} {W : ℝ≥0 → Ω₁ → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P₁)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) :
    let G : Filtration unitInterval (inferInstance : MeasurableSpace (Ω₁ × Ω₁)) :=
      { seq t := (ℱ ⟨t, t.property.1⟩).comap Prod.fst ⊔ (ℱ ⟨t, t.property.1⟩).comap Prod.snd
        mono' _ _ hst := sup_le_sup (MeasurableSpace.comap_mono (ℱ.mono hst))
          (MeasurableSpace.comap_mono (ℱ.mono hst))
        le' _ := sup_le ((MeasurableSpace.comap_mono (ℱ.le _)).trans measurable_fst.comap_le)
          ((MeasurableSpace.comap_mono (ℱ.le _)).trans measurable_snd.comap_le) }
    let B : unitInterval → (Ω₁ × Ω₁) → Bool → ℝ :=
      fun t ω b ↦ if b then W ⟨t, t.property.1⟩ ω.2 else W ⟨t, t.property.1⟩ ω.1
    Adapted G B ∧ (∀ ω, Continuous fun t ↦ B t ω) ∧ (∀ ω, B 0 ω = 0) ∧
      (∀ s t : unitInterval, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
          (G s) (P₁.prod P₁)) ∧
      (∀ s t : unitInterval, s ≤ t →
        HasLaw (fun ω ↦ B t ω - B s ω)
          (Measure.pi fun _ : Bool ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - s)))
          (P₁.prod P₁)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h₁ : @Measurable (Ω₁ × Ω₁) ℝ ((ℱ ⟨t, t.property.1⟩).comap Prod.fst) _
        (fun ω ↦ W ⟨t, t.property.1⟩ ω.1) :=
      (hW.adapted ⟨t, t.property.1⟩).comp (comap_measurable Prod.fst)
    have h₂ : @Measurable (Ω₁ × Ω₁) ℝ ((ℱ ⟨t, t.property.1⟩).comap Prod.snd) _
        (fun ω ↦ W ⟨t, t.property.1⟩ ω.2) :=
      (hW.adapted ⟨t, t.property.1⟩).comp (comap_measurable Prod.snd)
    refine @Measurable.of_eval _ _ _
        ((ℱ ⟨t, t.property.1⟩).comap Prod.fst ⊔ (ℱ ⟨t, t.property.1⟩).comap Prod.snd) _ _ fun b ↦ ?_
    cases b
    · exact h₁.mono le_sup_left le_rfl
    · exact h₂.mono le_sup_right le_rfl
  · intro ω
    refine continuous_pi fun b ↦ ?_
    have hsub : Continuous fun t : unitInterval ↦ (⟨t, t.property.1⟩ : ℝ≥0) := by fun_prop
    cases b <;> exact (hcont _).comp hsub
  · intro ω; ext b; cases b <;> exact h0 _
  · intro s t hst
    have hle : (⟨s, s.property.1⟩ : ℝ≥0) ≤ ⟨t, t.property.1⟩ := hst
    have hind := indep_prod_of_indep
      (MeasurableSpace.comap (W ⟨t, t.property.1⟩ - W ⟨s, s.property.1⟩) inferInstance)
      (ℱ ⟨s, s.property.1⟩)
      ((hW.measurable _).sub (hW.measurable _)).comap_le (ℱ.le _) (hW.indep_sub hle)
    refine indep_of_indep_of_le_left hind ?_
    let mΔ := MeasurableSpace.comap (W ⟨t, t.property.1⟩ - W ⟨s, s.property.1⟩) inferInstance
    have hmeas : @Measurable (Ω₁ × Ω₁) (Bool → ℝ)
        (mΔ.comap Prod.fst ⊔ mΔ.comap Prod.snd) _
        (fun ω b ↦ (if b then W ⟨t, t.property.1⟩ ω.2 else W ⟨t, t.property.1⟩ ω.1) -
          (if b then W ⟨s, s.property.1⟩ ω.2 else W ⟨s, s.property.1⟩ ω.1)) := by
      refine @Measurable.of_eval _ _ _ (mΔ.comap Prod.fst ⊔ mΔ.comap Prod.snd) _ _ fun b ↦ ?_
      cases b
      · exact ((comap_measurable (W ⟨t, t.property.1⟩ - W ⟨s, s.property.1⟩)).comp
          (comap_measurable Prod.fst)).mono le_sup_left le_rfl
      · exact ((comap_measurable (W ⟨t, t.property.1⟩ - W ⟨s, s.property.1⟩)).comp
          (comap_measurable Prod.snd)).mono le_sup_right le_rfl
    exact hmeas.comap_le
  · intro s t hst
    have hle : (⟨s, s.property.1⟩ : ℝ≥0) ≤ ⟨t, t.property.1⟩ := hst
    have hsub : (⟨t, t.property.1⟩ : ℝ≥0) - ⟨s, s.property.1⟩ = Real.toNNReal ((t : ℝ) - s) := by
      apply NNReal.coe_injective
      change ((⟨t, t.property.1⟩ - ⟨s, s.property.1⟩ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
      rfl
    have hlaw : HasLaw (W ⟨t, t.property.1⟩ - W ⟨s, s.property.1⟩)
        (gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) P₁ :=
      hsub ▸ hW.toIsPreBrownianReal.hasLaw_sub_of_le hle
    convert hasLaw_boolFun_of_hasLaw ((hW.measurable _).sub (hW.measurable _)) hlaw using 1
    ext ω b; cases b <;> rfl

/-- `realize_discrete`: two arms, a strong model, the two-dimensional filtered Brownian motion on
`Ω₁ × Ω₁` built from a 1D filtered Brownian motion `W`, the one-cell grid `{0, 1}`, constant
proportions `(1/2, 1/2)`, `τ(t) = t/2`, and `X = √(1/2) B`. -/
lemma realize_discrete_satisfiable {ℱ : Filtration ℝ≥0 mΩ₁} {W : ℝ≥0 → Ω₁ → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P₁)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths W hcont) ∧
      ∃ (G : Filtration unitInterval (inferInstance : MeasurableSpace (Ω₁ × Ω₁)))
        (B : unitInterval → (Ω₁ × Ω₁) → Bool → ℝ)
        (g : TimeGrid) (p : Fin g.m → (Ω₁ × Ω₁) → Bool → ℝ)
        (X τ : (Ω₁ × Ω₁) → C(unitInterval, Bool → ℝ)),
        IsProbabilityMeasure (P₁.prod P₁) ∧
        Adapted G B ∧ (∀ ω, Continuous fun t ↦ B t ω) ∧ (∀ ω, B 0 ω = 0) ∧
        (∀ s t : unitInterval, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
            (G s) (P₁.prod P₁)) ∧
        (∀ s t : unitInterval, s ≤ t →
          HasLaw (fun ω ↦ B t ω - B s ω)
            (Measure.pi fun _ : Bool ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - s)))
            (P₁.prod P₁)) ∧
        (∀ i : Fin g.m, @Measurable (Ω₁ × Ω₁) (Bool → ℝ) (G (g.t i.castSucc)) _ (p i)) ∧
        (∀ i ω, p i ω ∈ LMLExplore.simplex Bool) ∧
        (∀ ω, X ω 0 = 0) ∧ (∀ ω, τ ω 0 = 0) ∧
        (∀ ω (i : Fin g.m) (t : unitInterval), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
          ∀ k, τ ω t k = τ ω (g.t i.castSucc) k + ((t : ℝ) - g.t i.castSucc) * p i ω k) ∧
        (∀ ω (i : Fin g.m) (t : unitInterval), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
          ∀ k, X ω t k = X ω (g.t i.castSucc) k +
            √(p i ω k) * (B t ω k - B (g.t i.castSucc) ω k)) := by
  obtain ⟨hBa, hBc, hB0, hBi, hBl⟩ := twoDimBrownian_props hW hcont h0
  let B : unitInterval → (Ω₁ × Ω₁) → Bool → ℝ :=
    fun t ω b ↦ if b then W ⟨t, t.property.1⟩ ω.2 else W ⟨t, t.property.1⟩ ω.1
  let g : TimeGrid := TimeGrid.uniform 1 one_pos
  let p : Fin g.m → (Ω₁ × Ω₁) → Bool → ℝ := fun _ _ _ ↦ 1 / 2
  let τ : (Ω₁ × Ω₁) → C(unitInterval, Bool → ℝ) := fun _ ↦ ⟨fun t _ ↦ (t : ℝ) / 2, by fun_prop⟩
  let X : (Ω₁ × Ω₁) → C(unitInterval, Bool → ℝ) := fun ω ↦
    ⟨fun t b ↦ √(1 / 2) * B t ω b, continuous_pi fun b ↦
      continuous_const.mul ((continuous_apply b).comp (hBc ω))⟩
  have hgt : ∀ i : Fin g.m, g.t i.castSucc = 0 := fun i ↦ by
    have hi : i.castSucc = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi, g.t_zero]
  refine ⟨inferInstance, isStrongModel_of_brownian P₁ W hW.measurable hcont hW.toIsPreBrownianReal,
    _, B, g, p, X, τ, inferInstance, hBa, hBc, hB0, hBi, hBl,
    fun _ ↦ measurable_const, fun i ω ↦ by
      have h : (fun _ : Bool ↦ (1 : ℝ) / 2) = fun _ ↦ (Fintype.card Bool : ℝ)⁻¹ := by
        ext; norm_num
      rw [show p i ω = fun _ : Bool ↦ (1 : ℝ) / 2 from rfl, h]
      exact LMLExplore.uniform_mem_simplex Bool,
    ?_, ?_, ?_, ?_⟩
  · intro ω; ext b; simp only [X, ContinuousMap.coe_mk, Pi.zero_apply, B]
    have h0' : W ⟨0, le_rfl⟩ ω.1 = 0 ∧ W ⟨0, le_rfl⟩ ω.2 = 0 := ⟨h0 _, h0 _⟩
    cases b <;> simp [h0'.1, h0'.2]
  · intro ω; ext b; simp [τ]
  · intro ω i t _ _ k
    simp [hgt i, τ, p, div_eq_mul_inv]
  · intro ω i t _ _ k
    simp only [X, ContinuousMap.coe_mk, hgt i, p, B]
    cases k <;> ring

/-- `transfer_continuous`: two arms, a strong model (given a Brownian motion) and the constant
policy, which is continuous. -/
lemma transfer_continuous_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      (DiscretePolicy.constant : DiscretePolicy Bool).IsPathContinuous :=
  ⟨inferInstance, isStrongModel_of_brownian P₁ B₁ hBm hBc hB,
    DiscretePolicy.isPathContinuous_constant⟩

/-! ### The two-arm reduction (`lem:K2-gauss`, `lem:K2-cost`)

The data of the two-armed limit game are those of a strong model with the two arms `Fin 2`. -/

/-- `twoArm_reduction_integral`: a strong model on `Fin 2` (given a Brownian motion), `λ = 1`,
`o = 0` (`t(o) + λ = 1 > 0`). -/
lemma twoArm_reduction_integral_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (lam : ℝ) (o : Fin 2 → ℝ≥0), 0 ≤ lam ∧ 0 < (o 0 : ℝ) + o 1 + lam :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 0, zero_le_one, by simp⟩

/-- `twoArm_reduction_prior`: a strong model on `Fin 2` (given a Brownian motion), `λ = 1`,
`o = o' = 0`. -/
lemma twoArm_reduction_prior_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (lam : ℝ) (o o' : Fin 2 → ℝ≥0), 0 < lam ∧ o ≤ o' :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 0, 0, one_pos, le_rfl⟩

/-- `twoArm_reduction_fixed`: a strong model on `Fin 2` (given a Brownian motion),
`o = o' = (1, 1)` (`t(o) = 2 > 0`). -/
lemma twoArm_reduction_fixed_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ o o' : Fin 2 → ℝ≥0, 0 < (o 0 : ℝ) + o 1 ∧ o ≤ o' :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 1, by norm_num, le_rfl⟩

/-- `twoArm_cost`: a strong model on `Fin 2` (given a Brownian motion), `λ = d = 1`, `o = 0` and
the event `E = univ ∈ 𝒦_o`. -/
lemma twoArm_cost_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (lam d : ℝ) (o : Fin 2 → ℝ≥0) (E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))),
        0 < lam ∧ 0 < d ∧ MeasurableSet[TwoArm.obsSigma o] E :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 1, 0, Set.univ, one_pos, one_pos,
    @MeasurableSet.univ _ (TwoArm.obsSigma 0)⟩

/-- `twoArm_box_prior`: a strong model on `Fin 2` (given a Brownian motion), `λ = d = 1`. -/
lemma twoArm_box_prior_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ lam d : ℝ, 0 < lam ∧ 0 < d :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 1, one_pos, one_pos⟩

/-- `twoArm_relaxation`: a strong model on `Fin 2` (given a Brownian motion), `λ = d = 1`,
`n = 2`. -/
lemma twoArm_relaxation_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (lam d : ℝ) (n : ℕ), 0 < lam ∧ 0 < d ∧ 2 ≤ n :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 1, 2, one_pos, one_pos, le_rfl⟩

/-! ### The Bayes recursion and test-then-commit (`lem:K2-dp`, `lem:K2-rho`, `lem:K2-conv`,
`lem:K2-lip`) -/

/-- `twoArm_bayes_recursion`: a strong model on `Fin 2` (given a Brownian motion), `d = 1`,
`n = 3`. -/
lemma twoArm_bayes_recursion_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (d : ℝ) (n : ℕ), 0 < d ∧ 3 ≤ n :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 1, 3, one_pos, le_rfl⟩

/-- `twoArm_tc_risk`: a strong model on `Fin 2` built from a Brownian motion `B₁`, the same `B₁`
as the Brownian motion of the formula, `b = 3/10`, `S = 21/100`, `v = 0`. -/
lemma twoArm_tc_risk_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      IsProbabilityMeasure P₁ ∧ IsPreBrownianReal B₁ P₁ ∧ (∀ t, Measurable (B₁ t)) ∧
      (∀ ω, Continuous fun t ↦ B₁ t ω) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (v : ℝ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 0 ≤ v :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, inferInstance, hB, hBm, hBc, 3 / 10,
    (21 / 100 : ℝ≥0), 0, by norm_num, by norm_num, by norm_num, le_rfl⟩

/-- `twoArm_tc_batched`: a strong model on `Fin 2` (given a Brownian motion), `b = 3/10`,
`S = 21/100`, `M = 1`. -/
lemma twoArm_tc_batched_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (M : ℝ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 0 < M :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 3 / 10, (21 / 100 : ℝ≥0), 1, by norm_num,
    by norm_num, by norm_num, one_pos⟩

/-- `twoArm_tc_lipschitz_batched`: a strong model on `Fin 2` (given a Brownian motion),
`b = 3/10`, `S = 1/4` and the batch length `δ = 1/N = 1` (`4SN = 1 ∈ ℕ`). -/
lemma twoArm_tc_lipschitz_batched_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (N : ℕ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 0 < N ∧
        ∃ L : ℕ, (L : ℝ) = 4 * S * N :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 3 / 10, (1 / 4 : ℝ≥0), 1, by norm_num,
    by norm_num, by norm_num, one_pos, 1, by norm_num⟩

/-- `twoArm_tc_batched_v2`: a strong model on `Fin 2` (given a Brownian motion), `b = 3/10`,
`S = 21/100`, `M = 1` (the hypotheses are those of `twoArm_tc_batched`; version 4 of `def:K2-tc`
changes only the policy `TC_δ(b, S)` and the batch lengths of the limit). -/
lemma twoArm_tc_batched_v2_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (M : ℝ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 0 < M :=
  twoArm_tc_batched_satisfiable hB hBm hBc

/-- `twoArm_tc_lipschitz_batched_v2`: a strong model on `Fin 2` (given a Brownian motion),
`b = 3/10`, `S = 21/100` and the batch length `δ = 1/N = 1`, for which `4SN = 0.84 ∉ ℕ` (the grid
of `TC_δ(b, S)` is then `0, 0.84, 1`). -/
lemma twoArm_tc_lipschitz_batched_v2_satisfiable (hB : IsPreBrownianReal B₁ P₁)
    (hBm : ∀ t, Measurable (B₁ t)) (hBc : ∀ ω, Continuous fun t ↦ B₁ t ω) :
    IsStrongModel (Fin 2) (productModelMeasure P₁) Prod.fst (productModelPaths B₁ hBc) ∧
      ∃ (b : ℝ) (S : ℝ≥0) (N : ℕ), 0 < b ∧ 0 < S ∧ (S : ℝ) ≤ 1 / 4 ∧ 0 < N :=
  ⟨isStrongModel_of_brownian P₁ B₁ hBm hBc hB, 3 / 10, (21 / 100 : ℝ≥0), 1, by norm_num,
    by norm_num, by norm_num, one_pos⟩

end StrongModel


section Screening

/-- A family of constant functions `0` on the one-point space is independent. -/
lemma iIndepFun_zero_dirac_unit (ι : Type*) :
    iIndepFun (fun (_ : ι) (_ : Unit) ↦ (0 : ℝ)) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, (0 : ℝ) ∈ sets i
  · have h1 : ⋂ i ∈ S, (fun _ : Unit ↦ (0 : ℝ)) ⁻¹' sets i = Set.univ := by
      ext
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact h
    rw [h1, Finset.prod_eq_one]
    · simp
    · intro i hi
      simp [Set.preimage, h i hi]
  · push Not at h
    obtain ⟨i, hi, h0⟩ := h
    have h1 : ⋂ i ∈ S, (fun _ : Unit ↦ (0 : ℝ)) ⁻¹' sets i = ∅ := by
      ext
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      push Not
      exact ⟨i, hi, h0⟩
    rw [h1, Finset.prod_eq_zero hi] <;> simp [Set.preimage, h0]

/-- The Dirac law at `0`, `𝒩(0, 0)`, lies in `𝒞(0, 1, 1, 1)`. -/
lemma gaussianReal_zero_mem_subGaussClass : gaussianReal 0 0 ∈ subGaussClass 0 1 1 1 :=
  gaussianReal_mem_subGaussClass ⟨le_rfl, zero_le_one⟩ (by norm_num)

/-- `screen_deviation`: the constant sequence `X_i = 0` on the one-point space, `μ = 0`,
`σ_p = 1`, `A = 1`, `N = 1`. -/
lemma screen_deviation_satisfiable :
    IsProbabilityMeasure (Measure.dirac ()) ∧
      iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ (0 : ℝ)) (Measure.dirac ()) ∧
      (∀ _ : ℕ, IdentDistrib (fun _ : Unit ↦ (0 : ℝ)) (fun _ : Unit ↦ (0 : ℝ))
        (Measure.dirac ()) (Measure.dirac ())) ∧
      ∫ _ : Unit, (0 : ℝ) ∂(Measure.dirac ()) = 0 ∧ (0 : ℝ) < 1 ∧
      HasSubgaussianMGF (fun _ : Unit ↦ (0 : ℝ) - 0) ((1 : ℝ) ^ 2).toNNReal
        (Measure.dirac ()) ∧
      1 ≤ 1 ∧ (0 : ℝ) < 1 := by
  refine ⟨inferInstance, iIndepFun_zero_dirac_unit ℕ,
    fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable, by simp, one_pos, ?_, le_rfl,
    one_pos⟩
  simp only [sub_self]
  exact HasSubgaussianMGF.fun_zero.mono bot_le

/-- `variance_estimate`: `[a, b] = [0, 1]`, `σ̄ = σ_p = 1`, the law `ν = 𝒩(0, 0) = δ_0`, `N = 1`,
the sample `X_1 = 0` on the one-point space, `η = 1`. -/
lemma variance_estimate_satisfiable :
    IsProbabilityMeasure (Measure.dirac ()) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      gaussianReal 0 0 ∈ subGaussClass 0 1 1 1 ∧ 1 ≤ 1 ∧
      iIndepFun (fun (_ : Fin 1) (_ : Unit) ↦ (0 : ℝ)) (Measure.dirac ()) ∧
      (∀ _ : Fin 1, HasLaw (fun _ : Unit ↦ (0 : ℝ)) (gaussianReal 0 0) (Measure.dirac ())) ∧
      (1 : ℝ) ∈ Set.Ioc 0 1 := by
  refine ⟨inferInstance, one_pos, one_pos, le_rfl, gaussianReal_zero_mem_subGaussClass, le_rfl,
    iIndepFun_zero_dirac_unit (Fin 1), fun _ ↦ ⟨measurable_const.aemeasurable, ?_⟩,
    ⟨one_pos, le_rfl⟩⟩
  rw [gaussianReal_zero_var, Measure.map_const]
  simp

/-- The arms `Bool`, with their linear order, have the means `μ = 0` of the laws `𝒩(0, 0)`. -/
lemma integral_id_gaussianReal_zero : ∫ y, y ∂(gaussianReal 0 0) = 0 :=
  integral_id_gaussianReal

/-- `screen_survivors`: two arms (`Bool`, with its linear order), `[a, b] = [0, 1]`,
`σ̄ = σ_p = 1`, the laws `ν_k = 𝒩(0, 0)` with means `0`, `A = 1`, `N = 1`, any table. -/
lemma screen_survivors_satisfiable :
    Nontrivial Bool ∧ Nonempty (LinearOrder Bool) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      (∀ _ : Bool, gaussianReal 0 0 ∈ subGaussClass 0 1 1 1) ∧
      (∀ _ : Bool, (0 : ℝ) = ∫ y, y ∂(gaussianReal 0 0)) ∧ (0 : ℝ) < 1 ∧ 1 ≤ 1 :=
  ⟨inferInstance, ⟨inferInstance⟩, one_pos, one_pos, le_rfl,
    fun _ ↦ gaussianReal_zero_mem_subGaussClass, fun _ ↦ integral_id_gaussianReal_zero.symm,
    one_pos, le_rfl⟩

/-- `screen_cost`: as `screen_survivors`, with `A = 8`. -/
lemma screen_cost_satisfiable :
    Nontrivial Bool ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      (∀ _ : Bool, gaussianReal 0 0 ∈ subGaussClass 0 1 1 1) ∧
      (∀ _ : Bool, (0 : ℝ) = ∫ y, y ∂(gaussianReal 0 0)) ∧ (8 : ℝ) ≤ 8 ∧ 1 ≤ 1 :=
  ⟨inferInstance, one_pos, one_pos, le_rfl, fun _ ↦ gaussianReal_zero_mem_subGaussClass,
    fun _ ↦ integral_id_gaussianReal_zero.symm, le_rfl, le_rfl⟩

/-- `screenCore_upper`: two arms (`Bool`, enumerated by `Fintype.equivFin`), `[a, b] = [0, 1]`,
`σ̄ = σ_p = 1`, `ε = 1`. -/
lemma screenCore_upper_satisfiable :
    Nontrivial Bool ∧ Nonempty (Bool ≃ Fin (Fintype.card Bool)) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 :=
  ⟨inferInstance, ⟨Fintype.equivFin Bool⟩, one_pos, one_pos, le_rfl, one_pos, le_rfl⟩

end Screening

section Restart

/-! ### Witnesses of `lem:g-time` and `lem:g-restart`

Each witness has one arm (`α = Unit`) and lives on Wiener measure (Tau Ceti's
`TauCeti.wienerMeasure` on `C(ℝ≥0, ℝ)`, under which the coordinate process `ω ↦ ω t` is a Brownian
motion: `TauCeti.isPreBrownianReal_eval_wienerMeasure`).

For `lem:g-restart`: `Y t ω = ω t`, the trivial σ-algebra `𝒢 = ⊥` (independent of everything),
the level `b = 0` and the proportion `c = 1`.

For `lem:g-time`: the Brownian motion `W t ω = ω t - ω 0` (`0` at time `0` for every `ω`) with its
natural filtration (`IsPreBrownianReal.isFilteredPreBrownianReal_natural`), `Z = W`, the clock
`C t = t`, the slopes `c₋ = c₊ = 1` and `Ŷ x = W x⁺`. With one arm, `(eq:g-expmart)` for `h` is
the exponential martingale `exp(h W_t - h² t / 2)` of `W`
(`IsFilteredPreBrownianReal.martingale_exponentialMartingale` with `θ = h ()`). -/

/-- `restart_level`: one arm, `Y` the coordinate process of Wiener measure, `𝒢 = ⊥`, `b = 0`. -/
lemma restart_level_satisfiable :
    (⊥ : MeasurableSpace C(ℝ≥0, ℝ)) ≤ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ∧
    (∀ t, Measurable fun (ω : C(ℝ≥0, ℝ)) (_ : Unit) ↦ ω t) ∧
    (∀ ω : C(ℝ≥0, ℝ), Continuous fun t (_ : Unit) ↦ ω t) ∧
    (∀ _ : Unit, IsPreBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) TauCeti.wienerMeasure) ∧
    iIndepFun (fun (_ : Unit) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ ω t) TauCeti.wienerMeasure ∧
    Indep (MeasurableSpace.comap (fun (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) (_ : Unit) ↦ ω t) inferInstance)
      ⊥ TauCeti.wienerMeasure ∧
    @Measurable C(ℝ≥0, ℝ) (Unit → ℝ≥0) ⊥ _ (fun _ _ ↦ 0) :=
  ⟨bot_le, fun t ↦ Measurable.of_eval fun _ ↦ (continuous_eval_const t).measurable,
    fun ω ↦ continuous_pi fun _ ↦ ω.continuous,
    fun _ ↦ TauCeti.isPreBrownianReal_eval_wienerMeasure, iIndepFun.of_subsingleton,
    indep_bot_right _, @measurable_const _ _ _ ⊥ _⟩

/-- `restart_scaling`: one arm, `Y` the coordinate process of Wiener measure, `𝒢 = ⊥`,
`c = 1`. -/
lemma restart_scaling_satisfiable :
    (⊥ : MeasurableSpace C(ℝ≥0, ℝ)) ≤ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ∧
    (∀ t, Measurable fun (ω : C(ℝ≥0, ℝ)) (_ : Unit) ↦ ω t) ∧
    (∀ ω : C(ℝ≥0, ℝ), Continuous fun t (_ : Unit) ↦ ω t) ∧
    (∀ _ : Unit, IsPreBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) TauCeti.wienerMeasure) ∧
    iIndepFun (fun (_ : Unit) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ ω t) TauCeti.wienerMeasure ∧
    Indep (MeasurableSpace.comap (fun (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) (_ : Unit) ↦ ω t) inferInstance)
      ⊥ TauCeti.wienerMeasure ∧
    @Measurable C(ℝ≥0, ℝ) (Unit → ℝ≥0) ⊥ _ (fun _ _ ↦ 1) ∧
    ∀ (_ : C(ℝ≥0, ℝ)) (_ : Unit), (0 : ℝ≥0) < 1 :=
  let h := restart_level_satisfiable
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, @measurable_const _ _ _ ⊥ _,
    fun _ _ ↦ one_pos⟩

/-- `clock_brownian`: one arm, the Brownian motion `W t ω = ω t - ω 0` of Wiener measure with its
natural filtration `H`, `Z = W`, the clock `C t = t`, `c₋ = c₊ = 1`, `Ŷ x = W x⁺`. -/
lemma clock_brownian_satisfiable :
    let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω t - ω 0
    ∃ H : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)),
      let Z : ℝ≥0 → C(ℝ≥0, ℝ) → Unit → ℝ := fun t ω _ ↦ W t ω
      let C : ℝ≥0 → C(ℝ≥0, ℝ) → Unit → ℝ := fun t _ _ ↦ t
      let Yhat : ℝ → C(ℝ≥0, ℝ) → Unit → ℝ := fun x ω _ ↦ W x.toNNReal ω
      Adapted H Z ∧ Adapted H C ∧ (∀ ω, Continuous fun t ↦ Z t ω) ∧
      (∀ ω, Continuous fun t ↦ C t ω) ∧ (∀ ω, Z 0 ω = 0) ∧ (∀ ω, C 0 ω = 0) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      (∀ ω k (u t : ℝ≥0), u ≤ t →
        1 * ((t : ℝ) - u) ≤ C t ω k - C u ω k ∧ C t ω k - C u ω k ≤ 1 * ((t : ℝ) - u)) ∧
      (∀ h : Unit → ℝ, Martingale
        (fun t ω ↦ Real.exp (∑ k, h k * Z t ω k - 1 / 2 * ∑ k, h k ^ 2 * C t ω k)) H
          TauCeti.wienerMeasure) ∧
      ∀ t ω k, Yhat (C t ω k) ω k = Z t ω k := by
  intro W
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    ((continuous_eval_const t).sub (continuous_eval_const 0)).stronglyMeasurable
  have hB : IsPreBrownianReal W TauCeti.wienerMeasure :=
    TauCeti.isPreBrownianReal_eval_wienerMeasure.congr fun _ ↦
      TauCeti.ae_eval_zero_wienerMeasure.mono fun ω h ↦ by simp [W, h]
  have hW := hB.isFilteredPreBrownianReal_natural hmeas
  refine ⟨Filtration.natural W hmeas, ?_⟩
  intro Z C Yhat
  refine ⟨fun t ↦ (Measurable.of_eval fun _ ↦ measurable_id).comp (hW.adapted t),
    fun _ ↦ measurable_const,
    fun ω ↦ continuous_pi fun _ ↦ ω.continuous.sub continuous_const,
    fun _ ↦ continuous_pi fun _ ↦ NNReal.continuous_coe, fun _ ↦ funext fun _ ↦ sub_self _,
    fun _ ↦ funext fun _ ↦ NNReal.coe_zero, one_pos, le_rfl, fun _ _ _ _ _ ↦ by simp [C],
    fun h ↦ ?_, fun t ω k ↦ by simp [Yhat, C, Z]⟩
  have heq : (fun t ω ↦ Real.exp (∑ k, h k * Z t ω k - 1 / 2 * ∑ k, h k ^ 2 * C t ω k)) =
      TauCeti.Probability.exponentialMartingale (h ()) W := by
    funext t ω
    simp only [Z, C, Fintype.univ_unit, Finset.sum_singleton,
      TauCeti.Probability.exponentialMartingale_def]
    ring_nf
  rw [heq]
  exact hW.martingale_exponentialMartingale (h ())

end Restart

section Corrections

open Incognita.StochasticBandits.LimitGame

/-! ### Witnesses of the statements of `statement-corrections.md` (SC1–SC3)

The strong model is that of `isStrongModel_of_brownian` on Wiener measure (Tau Ceti's
`TauCeti.wienerMeasure`), whose coordinate process is a Brownian motion with continuous paths. -/

/-- A strong model with two arms exists: the product model on Wiener measure. -/
lemma isStrongModel_wienerMeasure :
    IsStrongModel Bool (productModelMeasure TauCeti.wienerMeasure) Prod.fst
      (productModelPaths (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) fun ω ↦ ω.continuous) :=
  isStrongModel_of_brownian _ _ (fun t ↦ (continuous_eval_const t).measurable)
    (fun ω ↦ ω.continuous) TauCeti.isPreBrownianReal_eval_wienerMeasure

/-- `four_batched_tendsto`: two arms and the strong model on Wiener measure. -/
lemma four_batched_tendsto_satisfiable :
    Nontrivial Bool ∧
      IsStrongModel Bool (productModelMeasure TauCeti.wienerMeasure) Prod.fst
        (productModelPaths (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) fun ω ↦ ω.continuous) :=
  ⟨inferInstance, isStrongModel_wienerMeasure⟩

/-- `upper_bound_screenCore`: two arms (`Bool`, enumerated by `Fintype.equivFin`), the class
`𝒞 = {𝒩(0, 1), 𝒩(1, 1)}` in `𝒞(0, 1, 1, 1)`, `ε = 1`. -/
lemma upper_bound_screenCore_satisfiable :
    Nontrivial Bool ∧ Nonempty (Bool ≃ Fin (Fintype.card Bool)) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ 1 ∧ ({gaussianReal 0 1, gaussianReal 1 1} : Set (Measure ℝ)) ⊆
        subGaussClass 0 1 1 1 ∧ (0 : ℝ) < 1 := by
  refine ⟨inferInstance, ⟨Fintype.equivFin Bool⟩, one_pos, one_pos, le_rfl, ?_, one_pos⟩
  rintro _ (rfl | rfl)
  · exact gaussianReal_mem_subGaussClass ⟨le_rfl, zero_le_one⟩ (by norm_num)
  · exact gaussianReal_mem_subGaussClass ⟨zero_le_one, le_rfl⟩ (by norm_num)

/-- The third absolute centred moment of `𝒩(μ, 1)` is finite and does not depend on `μ`. -/
lemma lintegral_abs_sub_pow_three_gaussianReal (μ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (|x - ∫ y, y ∂(gaussianReal μ 1)| ^ 3) ∂(gaussianReal μ 1) =
      ENNReal.ofReal (∫ x, |x| ^ 3 ∂(gaussianReal 0 1)) := by
  have hi : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (by norm_num)
    simpa using h
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ by positivity),
    integral_id_gaussianReal]
  have h0 : (gaussianReal μ 1).map (· - μ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [← h0, lintegral_map (by fun_prop) (by fun_prop)]

/-- `transfer_uniform`: two arms (`Bool`, enumerated by `Fintype.equivFin`), the strong model on
Wiener measure, the constant policy, `Θ = {(h, 𝟙)}` with `h = (0, 1)`, and `C₃` the third absolute
moment of `𝒩(0, 1)`. For every `T ≥ 1`, the laws `ν_k = 𝒩(h_k / √T, 1)` with `m_0 = 0` and `σ = 1`
satisfy the hypotheses: the set of triples over which the convergence is uniform is not empty, and
the two arms have different means. -/
lemma transfer_uniform_satisfiable :
    let h : Bool → ℝ := fun k ↦ if k then 1 else 0
    let Θ : Set ((Bool → ℝ) × (Bool → ℝ)) := {(h, 1)}
    let C₃ : ℝ≥0 := (∫ x, |x| ^ 3 ∂(gaussianReal 0 1)).toNNReal
    Nontrivial Bool ∧ Nonempty (Bool ≃ Fin (Fintype.card Bool)) ∧
      IsStrongModel Bool (productModelMeasure TauCeti.wienerMeasure) Prod.fst
        (productModelPaths (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) fun ω ↦ ω.continuous) ∧
      (DiscretePolicy.constant : DiscretePolicy Bool).IsPathContinuous ∧
      IsCompact Θ ∧ Θ ⊆ Set.univ ×ˢ {v | ∀ k, 0 ≤ v k} ∧
      ∀ T : ℕ, 1 ≤ T → ∃ ν : Kernel Bool ℝ, IsMarkovKernel ν ∧ (0 : ℝ) < 1 ∧
        (∀ k, MemLp id 2 (ν k)) ∧
        (∀ k, h k = ((∫ x, x ∂(ν k)) - 0) * √T / 1) ∧
        (∀ k, (1 : Bool → ℝ) k = Var[id; ν k] / 1 ^ 2) ∧ (h, 1) ∈ Θ ∧
        ∀ k, ∫⁻ x, ENNReal.ofReal (|x - ∫ y, y ∂(ν k)| ^ 3) ∂(ν k) ≤
          C₃ * ENNReal.ofReal (1 ^ 3) := by
  intro h Θ C₃
  refine ⟨inferInstance, ⟨Fintype.equivFin Bool⟩, isStrongModel_wienerMeasure,
    DiscretePolicy.isPathContinuous_constant, isCompact_singleton, ?_, fun T hT ↦ ?_⟩
  · rintro _ rfl
    exact ⟨trivial, fun _ ↦ zero_le_one⟩
  · have hT0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hT)).ne'
    refine ⟨Kernel.ofFunOfCountable fun k ↦ gaussianReal (h k / √T) 1,
      ⟨fun k ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (h k / √T) 1))⟩, one_pos,
      fun k ↦ memLp_id_gaussianReal 2, fun k ↦ ?_, fun k ↦ ?_, rfl, fun k ↦ ?_⟩
    · change h k = ((∫ x, x ∂(gaussianReal (h k / √T) 1)) - 0) * √T / 1
      rw [integral_id_gaussianReal, sub_zero, div_one, div_mul_cancel₀ _ hT0]
    · change (1 : ℝ) = Var[id; gaussianReal (h k / √T) 1] / 1 ^ 2
      simp [variance_id_gaussianReal]
    · refine (lintegral_abs_sub_pow_three_gaussianReal (h k / √T)).le.trans ?_
      simp [C₃, ENNReal.ofReal]

end Corrections

end Incognita.P001
