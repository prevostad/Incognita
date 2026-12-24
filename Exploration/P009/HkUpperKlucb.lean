/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.BlocksKl
public import Incognita.P009.FrozenReduction
public import Incognita.P009.Ghosts
public import Incognita.P009.LowerBound
public import Incognita.P009.NormalKl
public import Incognita.P009.SumFailures
public import Incognita.P009.Ucb2l
public import Incognita.StochasticBandits.IndexPolicyRun

/-! # P009, `thm:hk-upper`(i): `KL-UCB_𝒜` at a constant level, and `thm:main`(i)

Draft (not reviewed, namespace `Incognita.Exploration.P009`): complete proofs of the frozen
statements `hk_upper_klucb`, `hk_upper_klucb_const`, `hk_klucb_uniformClass`, `klucb_upper` and
`uniformClass_nonempty` of `Incognita.Statements.P009`, kept here only because of the size limit of
the pull request of `sum_failures`, `normal_kl_passage` and `normal_kl_returns`. The next proof pull
request moves them to `Incognita/P009/`, in the namespace `Incognita.P009`.

The proofs are the paper's.

* `klIndex_history_of_ne_zero` and `forall_glrIndex_le_of_klIndex_le` read the index of `KL-UCB_𝒜`
  along a run: it is a frozen index, to which `lem:reduction` (`frozen_index_reduction`) applies.
* `lintegral_passage_split` is Step 1, the splitting on the position of `M_⋆` with respect to `w`
  and `θ⋆`, `w` being the midpoint of `θ_a` and `θ⋆`.
* `hk_upper_klucb` bounds the three terms by `normal_kl_passage`, `blocks_kl_horizon` and
  `sum_failures` (Steps 2 and 3).
* `eventually_constantLevel` and `half_le_log_sub_log_log` are the elementary facts of Step 4, which
  gives the constant `C₂` (`hk_upper_klucb_const`) and the class (`hk_klucb_uniformClass`).
* `klucb_upper` and `uniformClass_nonempty` [INC-P009, Theorem `thm:main`(i)] follow.
-/

@[expose] public section

open MeasureTheory Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (HasLaw iIndepFun IndepFun cgf integrableExpSet IsMarkovKernel)

open InformationTheory (klDiv)

open scoped ENNReal

namespace Incognita.Exploration.P009

open Incognita.P009

section Run

variable {α Ω : Type*} [DecidableEq α] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {𝔪 : Measure ℝ} {a₁ a₂ : ℝ} {ω : Ω}

/-- Along a run, the index of `KL-UCB_𝒜` of an arm already pulled is the restricted index of its
empirical mean. -/
lemma klIndex_history_of_ne_zero {ℓ : ℕ → ℕ → ℝ} {n : ℕ} {b : α} (hb : pullCount A b n ω ≠ 0) :
    klIndex 𝔪 a₁ a₂ ℓ n (history O A R n ω) b =
      ((glrIndex 𝔪 a₁ a₂ (ℓ n (pullCount A b n ω)) (pullCount A b n ω)
        (empMean A R b n ω) : ℝ) : EReal) := by
  rw [pullCount_eq_pullCount' (O := O) (R' := R)] at hb
  simp only [klIndex, hb, ↓reduceIte, empMean_eq_empMean' (O := O),
    pullCount_eq_pullCount' (O := O) (R' := R)]

/-- Along a run that pulls at every round an arm of largest index of `KL-UCB_𝒜`, at a constant
level: the first `K` rounds pull each arm once, and then the arm pulled has the largest restricted
index. -/
lemma forall_glrIndex_le_of_klIndex_le [Fintype α] {ℓ : ℝ}
    (hω : ∀ n b, klIndex 𝔪 a₁ a₂ (fun _ _ ↦ ℓ) n (history O A R n ω) b ≤
      klIndex 𝔪 a₁ a₂ (fun _ _ ↦ ℓ) n (history O A R n ω) (A n ω)) :
    (∀ t < Fintype.card α, pullCount A (A t ω) t ω = 0) ∧
      ∀ t, Fintype.card α ≤ t → ∀ k,
        glrIndex 𝔪 a₁ a₂ ℓ (pullCount A k t ω) (empMean A R k t ω) ≤
          glrIndex 𝔪 a₁ a₂ ℓ (pullCount A (A t ω) t ω) (empMean A R (A t ω) t ω) := by
  have h₀ : ∀ t < Fintype.card α, pullCount A (A t ω) t ω = 0 := by
    intro t ht
    obtain ⟨b, hb⟩ := LMLExplore.exists_pullCount_eq_zero_of_lt_card (A := A) (ω := ω) ht
    have h := hω t b
    rw [pullCount_eq_pullCount' (O := O) (R' := R)] at hb ⊢
    rwa [klIndex_eq_top_iff.2 hb, top_le_iff, klIndex_eq_top_iff] at h
  refine ⟨h₀, fun t ht k ↦ ?_⟩
  have hne : ∀ b, pullCount A b t ω ≠ 0 := fun b ↦ Nat.one_le_iff_ne_zero.1 <|
    (LMLExplore.pullCount_card_eq_one_of_forall_pullCount_action_eq_zero h₀ b).symm.trans_le
      (pullCount_mono b ht ω)
  have h := hω t k
  rwa [klIndex_history_of_ne_zero (hne _), klIndex_history_of_ne_zero (hne _),
    EReal.coe_le_coe_iff] at h

end Run

/-- [INC-P009, proof of Theorem `thm:hk-upper`(i), Step 1] Let `τ` be a non-increasing random
function with `τ ≥ 1`, independent of `M`, and `N ≤ min {T, τ(M)}`. For `w ≤ s`,
`E N ≤ 1 + (E τ(s) - 1) + (E τ(w) - 1) P(M < s) + T P(M < w)`. -/
lemma lintegral_passage_split {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {τ : ℝ → Ω → ℕ∞} {M : Ω → ℝ} {N : Ω → ℕ} {T : ℕ}
    (hτm : ∀ γ, Measurable (τ γ)) (hM : Measurable M) (hτ1 : ∀ γ ω, 1 ≤ τ γ ω)
    (hτ : ∀ ω, Antitone fun γ ↦ τ γ ω) (hind : ∀ γ, IndepFun (τ γ) M ℙ)
    (hN : ∀ᵐ ω ∂ℙ, (N ω : ℕ∞) ≤ min (T : ℕ∞) (τ (M ω) ω)) (w s : ℝ) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂ℙ ≤ 1 + (∫⁻ ω, (τ s ω : ℝ≥0∞) ∂ℙ - 1) +
      (∫⁻ ω, (τ w ω : ℝ≥0∞) ∂ℙ - 1) * ℙ {ω | M ω < s} + T * ℙ {ω | M ω < w} := by
  have hcast : Measurable fun n : ℕ∞ ↦ (n : ℝ≥0∞) := .of_discrete
  have hsub : ∀ γ, ∫⁻ ω, ((τ γ ω : ℝ≥0∞) - 1) ∂ℙ = ∫⁻ ω, (τ γ ω : ℝ≥0∞) ∂ℙ - 1 := by
    intro γ
    rw [lintegral_sub measurable_const (by simp)
      (ae_of_all _ fun ω ↦ by beta_reduce; exact_mod_cast hτ1 γ ω)]
    simp
  have hlt : ∀ γ, MeasurableSet {ω | M ω < γ} := fun γ ↦ measurableSet_lt hM measurable_const
  have hm1 : Measurable fun ω ↦ (τ s ω : ℝ≥0∞) - 1 := (hcast.comp (hτm s)).sub_const 1
  have hm2 : Measurable fun ω ↦ (τ w ω : ℝ≥0∞) - 1 := (hcast.comp (hτm w)).sub_const 1
  have hm3 : ∀ γ, Measurable ({ω | M ω < γ}.indicator (1 : Ω → ℝ≥0∞)) := fun γ ↦
    measurable_one.indicator (hlt γ)
  -- the bound along a run
  have hpt : ∀ᵐ ω ∂ℙ, (N ω : ℝ≥0∞) ≤ 1 + ((τ s ω : ℝ≥0∞) - 1) +
      ((τ w ω : ℝ≥0∞) - 1) * {ω | M ω < s}.indicator (1 : Ω → ℝ≥0∞) ω +
        T * {ω | M ω < w}.indicator (1 : Ω → ℝ≥0∞) ω := by
    filter_upwards [hN] with ω hω
    have h1 : (N ω : ℝ≥0∞) ≤ T := by
      exact_mod_cast (hω.trans (min_le_left _ _))
    have h2 : ∀ γ ≤ M ω, (N ω : ℝ≥0∞) ≤ 1 + ((τ γ ω : ℝ≥0∞) - 1) := by
      intro γ hγ
      rw [add_tsub_cancel_of_le (by exact_mod_cast hτ1 γ ω)]
      have : (N ω : ℕ∞) ≤ τ γ ω := (hω.trans (min_le_right _ _)).trans (hτ ω hγ)
      exact_mod_cast ENat.toENNReal_le.2 this
    rcases le_or_gt s (M ω) with hs | hs
    · exact (h2 s hs).trans (le_add_right le_self_add)
    rcases le_or_gt w (M ω) with hw | hw
    · refine (h2 w hw).trans (le_add_right ?_)
      rw [Set.indicator_of_mem (show ω ∈ {ω | M ω < s} from hs), Pi.one_apply, mul_one]
      gcongr
      exact le_self_add
    · refine h1.trans (le_add_left ?_)
      rw [Set.indicator_of_mem (show ω ∈ {ω | M ω < w} from hw), Pi.one_apply, mul_one]
  refine (lintegral_mono_ae hpt).trans_eq ?_
  have hprod : ∫⁻ ω, ((τ w ω : ℝ≥0∞) - 1) * {ω | M ω < s}.indicator (1 : Ω → ℝ≥0∞) ω ∂ℙ =
      (∫⁻ ω, (τ w ω : ℝ≥0∞) ∂ℙ - 1) * ℙ {ω | M ω < s} := by
    have hi : IndepFun (fun ω ↦ (τ w ω : ℝ≥0∞) - 1)
        ({ω | M ω < s}.indicator (1 : Ω → ℝ≥0∞)) ℙ :=
      (hind w).comp (φ := fun n : ℕ∞ ↦ (n : ℝ≥0∞) - 1)
        (ψ := (Set.Iio s).indicator (1 : ℝ → ℝ≥0∞)) .of_discrete
        (measurable_one.indicator measurableSet_Iio)
    rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hm2.aemeasurable
      (hm3 s).aemeasurable hi, hsub, lintegral_indicator_one (hlt s)]
  have hm4 : Measurable fun ω ↦
      ((τ w ω : ℝ≥0∞) - 1) * {ω | M ω < s}.indicator (1 : Ω → ℝ≥0∞) ω := hm2.mul (hm3 s)
  rw [lintegral_add_right _ ((hm3 w).const_mul _), lintegral_add_right _ hm4,
    lintegral_add_right _ hm1, hprod, hsub, lintegral_const_mul _ (hm3 w),
    lintegral_indicator_one (hlt w)]
  simp

/-- `T e^{-ℓ} ℓ^{-3/2} = e^κ (log T / ℓ)^{3/2}` for `ℓ = log T - (3/2) log log T - κ > 0`
[INC-P009, proof of Theorem `thm:hk-upper`(i), Step 3]. -/
lemma mul_exp_neg_constantLevel {κ : ℝ} {T : ℕ} (hT : 3 ≤ T)
    (hℓ : 0 < constantLevel (3 / 2) κ T) :
    T * (Real.exp (-constantLevel (3 / 2) κ T) * constantLevel (3 / 2) κ T ^ (-(3 / 2) : ℝ)) =
      Real.exp κ * (Real.log T / constantLevel (3 / 2) κ T) ^ (3 / 2 : ℝ) := by
  have hT0 : (0 : ℝ) < T := by positivity
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h1 : Real.exp (-constantLevel (3 / 2) κ T) =
      Real.exp κ * Real.log T ^ (3 / 2 : ℝ) / T := by
    have h2 : Real.exp (-constantLevel (3 / 2) κ T) * Real.exp (Real.log T) =
        Real.exp (κ + Real.log (Real.log T) * (3 / 2)) := by
      rw [← Real.exp_add, constantLevel]
      ring_nf
    rw [Real.rpow_def_of_pos hL, ← Real.exp_add, eq_div_iff hT0.ne', ← h2, Real.exp_log hT0]
  rw [h1, Real.div_rpow hL.le hℓ.le, Real.rpow_neg hℓ.le]
  field_simp

/-- The constants `r = v₊ / v₋` and `A_F` of a compact parameter set are positive and
nonnegative. -/
lemma klucb_constants_nonneg {𝔪 : Measure ℝ} (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂) (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) :
    let ψ := cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    let AF := CJ * (vmax ^ (5 / 2 : ℝ) / (2 * √2 * vmin ^ 2) +
      4 * √2 * vmax / (Real.exp 1 ^ 2 * √vmin))
    0 < vmin ∧ 0 < vmax ∧ 0 ≤ AF := by
  intro ψ vmin vmax ρbar CJ AF
  obtain ⟨hvm, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  have hvp : 0 < vmax := by
    have h1 := hquad a₁ ⟨le_rfl, h₁₂.le⟩ a₂ ⟨h₁₂.le, le_rfl⟩
    have h2 : 0 < (a₂ - a₁) ^ 2 := pow_pos (sub_pos.2 h₁₂) 2
    nlinarith [h1.1.trans h1.2, mul_pos hvm h2]
  have hρ : 0 ≤ ρbar := Real.sSup_nonneg <| by
    rintro _ ⟨t, -, rfl⟩
    exact integral_nonneg fun x ↦ by positivity
  have hCJ : 0 ≤ CJ := by
    have h1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : 0 ≤ a₂ - a₁ := by linarith
    positivity
  exact ⟨hvm, hvp, by positivity⟩

/-- **[INC-P009, Theorem `thm:hk-upper`(i), the explicit bound]**, by the paper's proof. -/
theorem hk_upper_klucb (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : ℝ) {T : ℕ} (hT : 3 ≤ T)
    (hℓ : 0 < Incognita.StochasticBandits.constantLevel (3 / 2) κ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
        (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) κ T)))
    (θ : α → ℝ) (hθ : ∀ k, θ k ∈ Set.Icc a₁ a₂)
    [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
    (a : α) (ha : θ a < ⨆ k, θ k) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let r := vmax / vmin
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    let AF := CJ * (vmax ^ (5 / 2 : ℝ) / (2 * √2 * vmin ^ 2) +
      4 * √2 * vmax / (Real.exp 1 ^ 2 * √vmin))
    let ℓ := Incognita.StochasticBandits.constantLevel (3 / 2) κ T
    let pbar := min 1 (Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ))
    (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
      ℓ + 2 * r + 4 * r * (ℓ + 2 * r) * pbar +
        4 * r * AF * Real.exp κ * (Real.log T / ℓ) ^ (3 / 2 : ℝ) := by
  intro ψ vmin vmax r ρbar CJ AF ℓ pbar
  have : Fintype α := Fintype.ofFinite α
  have : Nonempty α := ⟨a⟩
  obtain ⟨s, hs⟩ := exists_eq_ciSup_of_finite (f := θ)
  have has : a ≠ s := by rintro rfl; exact ha.ne hs
  rw [← hs] at ha
  -- the constants
  have hquad := (sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl).2
  obtain ⟨hvm, hvp, hAF⟩ : 0 < vmin ∧ 0 < vmax ∧ 0 ≤ AF := klucb_constants_nonneg h𝔪 h₁₂ hA
  have hr : 0 < r := div_pos hvp hvm
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hℓ' : 0 < ℓ := hℓ
  have hp : 0 ≤ pbar := le_min zero_le_one (by positivity)
  have hKeq : (expFamilyKinf 𝔪 θ a).toReal =
      (klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id (θ s))).toReal := by
    rw [expFamilyKinf_eq_klDiv h𝔪 (hA (hθ a)) (hs ▸ hA (hθ s)), ← hs]
  rw [hKeq]
  set K := (klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id (θ s))).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  set P := trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ)) with hP
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  set B := ℓ + 2 * r + 4 * r * (ℓ + 2 * r) * pbar +
    4 * r * AF * Real.exp κ * (Real.log T / ℓ) ^ (3 / 2 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hrun : ∀ᵐ ω ∂P, _ := (ae_index_le_action_of_isIndexPolicy halg (measurable_klIndex hA _)
    (Environment.bandit (expFamilyBandit 𝔪 θ))).mono fun ω hω ↦
      forall_glrIndex_le_of_klIndex_le hω
  -- Step 0: `T < K`
  rcases lt_or_ge T (Fintype.card α) with hTK | hTK
  · have h1 : ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P ≤ ∫ _, (1 : ℝ) ∂P := by
      refine integral_mono_ae (integrable_pullCount hAm a T) (integrable_const _) ?_
      filter_upwards [hrun] with ω hω
      have : pullCount IT.action a T ω ≤ 1 :=
        LMLExplore.pullCount_le_of_forall_lt_imp fun t ht hAt ↦ by
          have := hω.1 t (ht.trans hTK)
          rw [hAt] at this
          omega
      exact_mod_cast this
    rw [integral_const, probReal_univ, one_smul] at h1
    exact (mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)).trans hB0
  -- Step 1: the reduction
  set Q := P.prod (streamMeasure (expFamilyBandit 𝔪 θ)) with hQ
  let J : α → (n : ℕ) → (Fin n → ℝ) → ℝ := fun _ n x ↦ glrIndex 𝔪 a₁ a₂ ℓ n ((∑ i, x i) / n)
  have hJ : ∀ k n, Measurable (J k n) := fun _ n ↦
    (monotone_glrIndex hA ℓ n).measurable.comp (by fun_prop)
  let X : α → ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun k i ω ↦ rewardByCount IT.action IT.feedback k (i + 1) ω
  have hX : ∀ k i, HasLaw (X k i) (𝔪.expFamily id (θ k)) Q := fun k i ↦ by
    simpa using hasLaw_rewardByCount_add_one h k i
  have hXind : ∀ k, iIndepFun (X k) Q := fun k ↦ iIndepFun_rewardByCount_add_one_action h k
  have hXm : ∀ k i, Measurable (X k i) := fun k i ↦ measurable_rewardByCount hAm hRm k (i + 1)
  let I : α → ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun k n ω ↦ glrIndex 𝔪 a₁ a₂ ℓ n ((∑ i ∈ Finset.range n, X k i ω) / n)
  have hIJ : ∀ k n ω, J k n (fun i ↦ rewardByCount IT.action IT.feedback k (i + 1) ω) =
      I k n ω := fun k n ω ↦ by
    simp only [J, I, X]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ rewardByCount IT.action IT.feedback k (i + 1) ω]
  have hIm : ∀ k n, Measurable (I k n) := fun k n ↦
    (monotone_glrIndex hA ℓ n).measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ hXm k i).div_const _)
  have hmean : ∀ k t (ω : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)),
      I k (pullCount IT.action k t ω.1) ω = glrIndex 𝔪 a₁ a₂ ℓ (pullCount IT.action k t ω.1)
        (empMean IT.action IT.feedback k t ω.1) := by
    intro k t ω
    simp only [I, X, empMean]
    rw [← sum_rewardByCount_eq_sumRewards (A := IT.action) (R := IT.feedback) k t ω,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have hrunQ := (Measure.quasiMeasurePreserving_fst (μ := P)
    (ν := streamMeasure (expFamilyBandit 𝔪 θ))).ae hrun
  have hred := frozen_index_reduction 𝔪 h𝔪 (fun k ↦ hA (hθ k)) hTK h J hJ hs has
    (hrunQ.mono fun ω hω ↦ hω.1)
    (hrunQ.mono fun ω hω t ht _ k ↦ by
      beta_reduce
      rw [hIJ, hIJ, hmean, hmean]
      exact hω.2 t ht k)
  simp only [hIJ] at hred
  obtain ⟨hN, hanti, hind⟩ := hred
  let τ : ℝ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℕ∞ := fun γ ω ↦
    sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧ I a n ω < γ})
  let M : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ := fun ω ↦ ⨅ i : Fin T, I s (i + 1) ω
  set w := (θ a + θ s) / 2 with hw
  have hwa : θ a < w := by linarith
  have hws : w < θ s := by linarith
  have hwA : w ∈ Set.Icc a₁ a₂ := ⟨by linarith [(hθ a).1], by linarith [(hθ s).2]⟩
  have hsplit := lintegral_passage_split (ℙ := Q) (τ := τ) (M := M)
    (N := fun ω ↦ pullCount IT.action a T ω.1) (T := T)
    (fun γ ↦ (measurable_pi_iff.1 (measurable_fst.comp measurable_passage_returns) γ).comp
      (measurable_pi_iff.2 fun n ↦ hIm a n))
    (Measurable.iInf fun i ↦ hIm s _)
    (fun γ ω ↦ le_sInf (by rintro _ ⟨n, hn, rfl⟩; exact Nat.one_le_cast.2 hn.1))
    hanti (fun γ ↦ hind.comp (φ := fun p : (ℝ → ℕ∞) × (ℝ → ℕ∞) ↦ p.1 γ) (ψ := id)
      ((measurable_pi_apply γ).comp measurable_fst) measurable_id) hN w (θ s)
  -- Step 2: the three terms
  have hT0 : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have hc1 := normal_kl_passage 𝔪 h𝔪 h₁₂ hA (hθ a) (hθ s) ha hℓ' (hX a) (hXind a)
  have hc2 := normal_kl_passage 𝔪 h𝔪 h₁₂ hA (hθ a) hwA hwa hℓ' (hX a) (hXind a)
  have hc3 : Q {ω | M ω < θ s} ≤ ENNReal.ofReal pbar := by
    refine (measure_mono fun ω hω ↦ ?_).trans
      (blocks_kl_horizon 𝔪 h𝔪 h₁₂ hA (hθ s) hℓ' (hX s) (hXind s) hT)
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin T ↦ I s (i + 1) ω)
    exact ⟨i + 1, by omega, by omega, hi.trans_lt hω⟩
  have hc4 := sum_failures 𝔪 h𝔪 h₁₂ hA hwA.1 hws (hθ s).2 hℓ' (hX s) (hXind s)
  have hc5 : Q {ω | M ω < w} ≤ ∑' n : ℕ, Q {ω | I s (n + 1) ω < w} := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_iUnion_le _)
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin T ↦ I s (i + 1) ω)
    exact Set.mem_iUnion.2 ⟨i, hi.trans_lt hω⟩
  -- the ratios of the informations
  have hrv : r * vmin = vmax := div_mul_cancel₀ _ hvm.ne'
  have hsq : 0 ≤ (θ s - θ a) ^ 2 := sq_nonneg _
  have hK1 : K ≤ 4 * r * (klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id w)).toReal := by
    refine (hquad _ (hθ a) _ (hθ s)).2.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hquad _ (hθ a) _ hwA).1 (by positivity : 0 ≤ 4 * r)
    refine le_trans (le_of_eq ?_) h1
    rw [← hrv, hw]
    ring
  have hK2 : K ≤ 4 * r * (klDiv (𝔪.expFamily id w) (𝔪.expFamily id (θ s))).toReal := by
    refine (hquad _ (hθ a) _ (hθ s)).2.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hquad _ hwA _ (hθ s)).1 (by positivity : 0 ≤ 4 * r)
    refine le_trans (le_of_eq ?_) h1
    rw [← hrv, hw]
    ring
  -- Step 3: assembly
  have hE : ∫⁻ ω, (pullCount IT.action a T ω.1 : ℝ≥0∞) ∂Q =
      ENNReal.ofReal (∫ ω, (pullCount IT.action a T ω : ℝ) ∂P) := by
    rw [← LMLExplore.lintegral_pullCount_eq_ofReal_integral hAm a T]
    exact (measurePreserving_fst (μ := P)
      (ν := streamMeasure (expFamilyBandit 𝔪 θ))).lintegral_comp
        (f := fun ω ↦ (pullCount IT.action a T ω : ℝ≥0∞)) (by fun_prop)
  have hterm2 : ENNReal.ofReal K * ((∫⁻ ω, (τ w ω : ℝ≥0∞) ∂Q - 1) * Q {ω | M ω < θ s}) ≤
      ENNReal.ofReal (4 * r * (ℓ + 2 * r) * pbar) := by
    calc _ ≤ ENNReal.ofReal (4 * r) *
          (ENNReal.ofReal (klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id w)).toReal *
            (∫⁻ ω, (τ w ω : ℝ≥0∞) ∂Q - 1)) * Q {ω | M ω < θ s} := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
      _ ≤ ENNReal.ofReal (4 * r) * ENNReal.ofReal (ℓ + 2 * r) * ENNReal.ofReal pbar := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hterm3 : ENNReal.ofReal K * (T * Q {ω | M ω < w}) ≤
      ENNReal.ofReal (4 * r * AF * Real.exp κ * (Real.log T / ℓ) ^ (3 / 2 : ℝ)) := by
    calc _ ≤ ENNReal.ofReal (4 * r) * T *
          (ENNReal.ofReal (klDiv (𝔪.expFamily id w) (𝔪.expFamily id (θ s))).toReal *
            ∑' n : ℕ, Q {ω | I s (n + 1) ω < w}) := by
          calc _ ≤ ENNReal.ofReal
                (4 * r * (klDiv (𝔪.expFamily id w) (𝔪.expFamily id (θ s))).toReal) *
                (T * ∑' n : ℕ, Q {ω | I s (n + 1) ω < w}) := by gcongr
            _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ENNReal.ofReal (4 * r) * T *
          ENNReal.ofReal (AF * Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          linear_combination (4 * r * AF) * mul_exp_neg_constantLevel hT hℓ
  have hfin : ENNReal.ofReal (K * ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P) ≤
      ENNReal.ofReal (K + B) := by
    rw [ENNReal.ofReal_mul hK0, ← hE]
    refine (mul_le_mul_right hsplit _).trans ?_
    rw [mul_add, mul_add, mul_add, mul_one]
    refine (add_le_add (add_le_add (add_le_add le_rfl hc1) hterm2) hterm3).trans_eq ?_
    rw [← ENNReal.ofReal_add hK0 (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hB]
    ring
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  linarith

/-- For `T ≥ 3`, `log T - (3/2) log log T ≥ 1/2` [INC-P009, proof of Theorem `thm:hk-upper`(i),
Step 4]. -/
lemma half_le_log_sub_log_log {T : ℕ} (hT : 3 ≤ T) :
    1 / 2 ≤ Real.log T - 3 / 2 * Real.log (Real.log T) := by
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / 3 * Real.log T)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have h3 : Real.log (2 / 3 * Real.log T) + Real.log (3 / 2) = Real.log (Real.log T) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have h4 : Real.log (3 / 2 : ℝ) ≤ 5 / 12 := by
    have h5 := Real.log_two_lt_d9
    have h6 : Real.log (3 / 2 : ℝ) + Real.log (3 / 2) ≤ Real.log 2 + Real.log (9 / 8) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    linarith
  linarith

/-- [INC-P009, proof of Theorem `thm:hk-upper`(i), Step 4] For `T` large, the level
`ℓ = log T - (3/2) log log T - κ` satisfies `log T ≤ 2 ℓ` and
`(ℓ + 2r) e ((ℓ + 1) log T + 1) e^{-ℓ} ≤ 1`. -/
lemma eventually_constantLevel (r κ : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ T : ℕ in Filter.atTop, Real.log T ≤ 2 * constantLevel (3 / 2) κ T ∧
      (constantLevel (3 / 2) κ T + 2 * r) *
        (Real.exp 1 * ((constantLevel (3 / 2) κ T + 1) * Real.log T + 1) *
          Real.exp (-constantLevel (3 / 2) κ T)) ≤ 1 := by
  have hlog : Filter.Tendsto (fun T : ℕ ↦ Real.log T) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, x ≤ 2 * (x - 3 / 2 * Real.log x - κ) := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 6),
      Filter.eventually_ge_atTop (4 * κ), Filter.eventually_ge_atTop 0] with x hx hκ h0
    simp only [Real.norm_eq_abs, id, abs_of_nonneg h0] at hx
    linarith [le_abs_self (Real.log x)]
  have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
  have h2 : Filter.Tendsto (fun y : ℝ ↦ (y + 2 * r) *
      (Real.exp 1 * ((y + 1) * (2 * y) + 1) * Real.exp (-y))) Filter.atTop (nhds 0) := by
    have h3 := ((((hpow 3).const_mul 2).add ((hpow 2).const_mul (2 + 4 * r))).add
      (((hpow 1).const_mul (1 + 4 * r)).add ((hpow 0).const_mul (2 * r)))).const_mul (Real.exp 1)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun y ↦ ?_
    ring
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 (h2.eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [hlog.eventually h1, hlog.eventually_ge_atTop (2 * Y),
    hlog.eventually_ge_atTop 0] with T hT hTY hT0
  have hT' : Real.log T ≤ 2 * constantLevel (3 / 2) κ T := hT
  refine ⟨hT', le_trans ?_ (hY (constantLevel (3 / 2) κ T) (by linarith))⟩
  have hℓ : 0 ≤ constantLevel (3 / 2) κ T := by linarith
  gcongr

/-- **[INC-P009, Theorem `thm:hk-upper`(i), the constant `C₂`]**, by the paper's proof. -/
theorem hk_upper_klucb_const (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (κ : ℝ) :
    ∃ C₂ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, 3 ≤ T →
      0 < Incognita.StochasticBandits.constantLevel (3 / 2) κ T →
      ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) κ T)) →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
            (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
          Real.log T - 3 / 2 * Real.log (Real.log T) + C₂ := by
  let ψ := cgf id 𝔪
  let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
  let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
  let r := vmax / vmin
  let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
  let CJ := Real.exp 1 / (Real.exp 1 - 1) *
    (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
  let AF := CJ * (vmax ^ (5 / 2 : ℝ) / (2 * √2 * vmin ^ 2) +
    4 * √2 * vmax / (Real.exp 1 ^ 2 * √vmin))
  obtain ⟨hvm, hvp, hAF⟩ : 0 < vmin ∧ 0 < vmax ∧ 0 ≤ AF := klucb_constants_nonneg h𝔪 h₁₂ hA
  have hr : 0 < r := div_pos hvp hvm
  have hquad := (sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl).2
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (eventually_constantLevel r κ hr.le)
  refine ⟨max (6 * r + 4 * r * AF * Real.exp κ * 2 ^ (3 / 2 : ℝ) - κ)
    (vmax * (a₂ - a₁) ^ 2 / 2 * T₀), ?_⟩
  intro α _ _ _ _ _ T hT hℓ alg halg θ hθ _ a ha
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rcases le_or_gt T₀ T with hTT | hTT
  · -- large horizons: the explicit bound
    obtain ⟨h1, h2⟩ := hT₀ T hTT
    set ℓ := constantLevel (3 / 2) κ T with hℓdef
    have key : (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
        ℓ + 2 * r + 4 * r * (ℓ + 2 * r) *
          min 1 (Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ)) +
          4 * r * AF * Real.exp κ * (Real.log T / ℓ) ^ (3 / 2 : ℝ) :=
      hk_upper_klucb 𝔪 h𝔪 h₁₂ hA κ hT hℓ alg halg θ hθ a ha
    refine key.trans ?_
    have h3 : 4 * r * (ℓ + 2 * r) *
        min 1 (Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ)) ≤ 4 * r * 1 := by
      rw [mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h2
    have h4 : 4 * r * AF * Real.exp κ * (Real.log T / ℓ) ^ (3 / 2 : ℝ) ≤
        4 * r * AF * Real.exp κ * 2 ^ (3 / 2 : ℝ) := by
      gcongr
      exact (div_le_iff₀ hℓ).2 h1
    have h5 : ℓ = Real.log T - 3 / 2 * Real.log (Real.log T) - κ := rfl
    linarith [le_max_left (6 * r + 4 * r * AF * Real.exp κ * 2 ^ (3 / 2 : ℝ) - κ)
      (vmax * (a₂ - a₁) ^ 2 / 2 * T₀)]
  · -- small horizons: `N_a(T) ≤ T₀` and `𝒦_a` is bounded on `𝒜`
    have : Nonempty α := ⟨a⟩
    obtain ⟨s, hs⟩ := exists_eq_ciSup_of_finite (f := θ)
    have hK : (expFamilyKinf 𝔪 θ a).toReal ≤ vmax * (a₂ - a₁) ^ 2 / 2 := by
      rw [expFamilyKinf_eq_klDiv h𝔪 (hA (hθ a)) (hs ▸ hA (hθ s)), ← hs]
      refine (hquad _ (hθ a) _ (hθ s)).2.trans ?_
      have h1 : (θ s - θ a) ^ 2 ≤ (a₂ - a₁) ^ 2 := by
        rw [← hs] at ha
        have := (hθ a).1
        have := (hθ s).2
        gcongr
      gcongr
    have hN : ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) ≤ T := by
      have hAm := (IT.isAlgEnvSeq_trajMeasure alg
        (Environment.bandit (expFamilyBandit 𝔪 θ))).measurable_action
      refine (integral_mono (integrable_pullCount hAm a T) (integrable_const (T : ℝ))
        fun ω ↦ by exact_mod_cast pullCount_le a T ω).trans_eq ?_
      simp
    have hTT' : (T : ℝ) ≤ T₀ := by exact_mod_cast hTT.le
    have h1 : (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
        vmax * (a₂ - a₁) ^ 2 / 2 * T₀ :=
      (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg).trans
        (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg T₀))
    linarith [half_le_log_sub_log_log hT, le_max_right
      (6 * r + 4 * r * AF * Real.exp κ * 2 ^ (3 / 2 : ℝ) - κ) (vmax * (a₂ - a₁) ^ 2 / 2 * T₀)]

/-- **[INC-P009, Theorem `thm:hk-upper`(i), the class]**: the family of `KL-UCB_𝒜` is in
`𝒰_{-3/2}`. -/
theorem hk_klucb_uniformClass (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : ℝ) (π : ℕ → Learning.Algorithm Unit α ℝ)
    (hπ : ∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
      (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
        (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) κ T))) :
    π ∈ Incognita.StochasticBandits.uniformClass 𝔪 (Set.Icc a₁ a₂) (-3 / 2) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨C₂, hC₂⟩ := hk_upper_klucb_const 𝔪 h𝔪 h₁₂ hA κ
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (eventually_constantLevel 0 κ le_rfl)
  refine ⟨C₂, max 3 T₀, le_max_left _ _, fun T hT θ hθ _ a ha ↦ ?_⟩
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hℓ : 0 < constantLevel (3 / 2) κ T := by
    linarith [(hT₀ T ((le_max_right _ _).trans hT)).1]
  have h := hC₂ α T hT3 hℓ (π T) (hπ T hT3) θ hθ a ha
  rw [← sub_le_iff_le_add, le_div_iff₀ (toReal_expFamilyKinf_pos h𝔪
    (.inl ⟨a₁, a₂, h₁₂, rfl, hA⟩) hθ ha), mul_comm]
  linarith

/-- **[INC-P009, Theorem `thm:main`(i), upper bound, compact `𝒜`]**: `thm:hk-upper`(i) at
`κ = 0`, where the level is positive for every `T ≥ 3`, divided by `𝒦_inf > 0`. -/
theorem klucb_upper (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∃ C₂ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) 0 T)) →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) ≤
          (Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 := by
  obtain ⟨C₂, hC₂⟩ := hk_upper_klucb_const 𝔪 h𝔪 h₁₂ hA 0
  refine ⟨C₂, fun α _ _ _ _ _ ↦ ⟨3, fun T hT alg halg θ hθ _ a ha ↦ ?_⟩⟩
  have hℓ : 0 < constantLevel (3 / 2) 0 T := by
    have := half_le_log_sub_log_log hT
    rw [constantLevel]
    linarith
  have h := hC₂ α T hT hℓ alg halg θ hθ a ha
  rwa [← sub_le_iff_le_add, le_div_iff₀ (toReal_expFamilyKinf_pos h𝔪
    (.inl ⟨a₁, a₂, h₁₂, rfl, hA⟩) hθ ha), mul_comm]

/-- **[INC-P009, Theorem `thm:main`(i), "in particular"]**: `𝒰_{-3/2} ≠ ∅`. The witness is the
family of `KL-UCB_𝒜` (`hk_klucb_uniformClass` with `κ = 0`) for a compact `𝒜`, and that of
`UCB-2L` (`ucb2l_upper`) for `𝒜 = ℝ` and the Gaussian family. -/
theorem uniformClass_nonempty {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) :
    (Incognita.StochasticBandits.uniformClass (α := α) 𝔪 A (-3 / 2)).Nonempty := by
  have : Fintype α := Fintype.ofFinite α
  rcases hA with ⟨a₁, a₂, h₁₂, rfl, hA⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hk_klucb_uniformClass 𝔪 h𝔪 h₁₂ hA 0 _ fun T _ ↦
      isIndexPolicy_indexAlgorithm _ (measurable_klIndex hA _)⟩
  · obtain ⟨C₂, hC₂⟩ := ucb2l_upper
    obtain ⟨T₀, hT₀⟩ := hC₂ α
    refine ⟨fun T ↦ _, C₂, max 3 T₀, le_max_left _ _, fun T hT θ _ _ a ha ↦
      (hT₀ T ((le_max_right _ _).trans hT) _ (isIndexPolicy_indexAlgorithm _
        (measurable_gaussianIndex _)) θ a ha).trans_eq ?_⟩
    ring

end Incognita.Exploration.P009
