/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.AnytimeRaisedKl
public import Incognita.P009.HkUpperKlucb
public import Incognita.P009.ScEmpty
public import Incognita.P009.Witnesses
public import Incognita.StochasticBandits.Minimax

/-! # Relations between the results of P009, and with the minimax regret of P001

[INC-P009, Theorem `thm:main`] states its upper bounds for four learners with their default
parameters; the propositions of the paper state them with general parameters or with a finer
remainder. Each upper bound of `thm:main` is a case of one of them, with the same constant. The
implying results are hypotheses, in the form of their frozen statements.

## Main statements

* `Relations.klucb_upper_of_hk_upper_klucb_const`: [INC-P009, Theorem `thm:hk-upper`(i)] at `κ = 0`
  implies `thm:main`(i), upper bound, on a compact parameter set.
* `Relations.ucb2l_upper_third_of_hk_upper_ucb2l`: [INC-P009, Theorem `thm:hk-upper`(ii)] implies
  `thm:main`(ii), upper bound.
* `Relations.ucb2l_upper_of_ucb2l_upper_third`: [INC-P009, Theorem `thm:main`(ii)], upper bound,
  implies the upper bound of `thm:main`(i) for the Gaussian family on `ℝ`.
* `Relations.klucbR_upper_anytime_of_anytime_upper_klucbR`,
  `Relations.ucbR_upper_anytime_of_anytime_upper_ucbR`: [INC-P009, Theorem `thm:anytime-upper`] at
  `ϑ = 1`, `κ = 0`, `ℓ_min = 1` implies the upper bounds of `thm:main`(iii).
* `Relations.scClass_empty_gaussian_class_of_scClass_empty_gaussian`: the two sentences of
  [INC-P009, Proposition `prop:sc-empty`]: the first, at `T₀ = 2`, implies the second.
* `Relations.minimaxRegret_gaussian_le_of_ma3_minimax`: the bound of [INC-P009, Theorem
  `thm:ma3`(i)] on the regret of `MA3` gives `K + 51.1 √(K T)` as a bound on the minimax regret of
  [INC-P001] for the laws `𝒩(m, 1)`, `m ∈ [0, 1]`, at every horizon `T ≥ 3`. It is compatible with
  the lower bound of [INC-P001, Theorem `thm:bounds`] on the same class; P001 has no upper bound at
  a finite horizon on this class, and its limit `V_K ≤ 2 √2 √K` has a smaller constant, so none of
  the two results implies the other.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits

open scoped ENNReal Topology

namespace Incognita.StochasticBandits.Relations

universe u

section Compact

variable {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}

/-- **Implication** [INC-P009, `thm:hk-upper`(i) ⇒ `thm:main`(i), upper bound, compact `𝒜`]: the
bound for the levels `log T - (3/2) log log T + κ` at `κ = 0`, with the same constant `C₂`. -/
lemma klucb_upper_of_hk_upper_klucb_const (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (h : ∀ κ : ℝ, ∃ C₂ : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α]
      [MeasurableSpace α] [MeasurableSingletonClass α], ∀ T : ℕ, 3 ≤ T →
      0 < constantLevel (3 / 2) κ T → ∀ alg : Algorithm Unit α ℝ,
        IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (fun _ _ ↦ constantLevel (3 / 2) κ T)) →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) → ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
          Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) :
    ∃ C₂ : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Algorithm Unit α ℝ,
        IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (fun _ _ ↦ constantLevel (3 / 2) 0 T)) →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) → ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (pullCount IT.action a T ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) ≤
          (Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) / (expFamilyKinf 𝔪 θ a).toReal + 1 := by
  obtain ⟨C₂, hC₂⟩ := h 0
  refine ⟨C₂, fun α _ _ _ _ _ ↦ ⟨3, fun T hT alg halg θ hθ _ a ha ↦ ?_⟩⟩
  have hℓ : 0 < constantLevel (3 / 2) 0 T := by
    have := P009.half_le_log_sub_log_log hT
    rw [constantLevel]
    linarith
  exact P009.le_div_kinf_add_one_of_mul_sub_one_le h𝔪 (.inl ⟨a₁, a₂, h₁₂, rfl, hA⟩) hθ ha
    (hC₂ α T hT hℓ alg halg θ hθ a ha)

/-- **Implication** [INC-P009, `thm:anytime-upper`(ii) ⇒ `thm:main`(iii), upper bound, compact
`𝒜`]: the case `ϑ = 1`, `κ = 0`, `ℓ_min = 1`, with the same constant. -/
lemma klucbR_upper_anytime_of_anytime_upper_klucbR (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (h₁₂ : a₁ < a₂) (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (h : ∀ {ϑ : ℝ}, 0 < ϑ → ϑ ≤ 1 → ∀ (κ : ℝ) {ℓmin : ℝ}, 0 < ℓmin →
      ∃ CR : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ alg : Algorithm Unit α ℝ,
          IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (raisedLevel (1 / 2) κ ℓmin ϑ)) →
        (∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) → ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)],
          ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
            (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
                ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
              Real.log t - 1 / 2 * Real.log (Real.log t) + CR) ∧
        alg ∈ uniformClassAnytime 𝔪 (Set.Icc a₁ a₂) (-1 / 2)) :
    ∃ C₃ : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Algorithm Unit α ℝ,
        IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (raisedLevel (1 / 2) 0 1 1)) →
      ∀ t : ℕ, 3 ≤ t → ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (pullCount IT.action a t ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) ≤
          (Real.log t - 1 / 2 * Real.log (Real.log t) + C₃) / (expFamilyKinf 𝔪 θ a).toReal + 1 := by
  obtain ⟨CR, hCR⟩ := h one_pos le_rfl 0 one_pos
  exact ⟨CR, fun α _ _ _ _ _ alg halg t ht θ hθ _ a ha ↦
    P009.le_div_kinf_add_one_of_mul_sub_one_le h𝔪 (.inl ⟨a₁, a₂, h₁₂, rfl, hA⟩) hθ ha
      ((hCR α alg halg).1 θ hθ a ha t ht)⟩

end Compact

section Gaussian

/-- **Implication** [INC-P009, `thm:anytime-upper`(i) ⇒ `thm:main`(iii), upper bound, `𝒜 = ℝ`]: the
case `ϑ = 1`, `κ = 0`, `ℓ_min = 1`, with the same constant. -/
lemma ucbR_upper_anytime_of_anytime_upper_ucbR
    (h : ∀ {ϑ : ℝ}, 0 < ϑ → ϑ ≤ 1 → ∀ {κ : ℝ}, 0 ≤ κ → ∀ {ℓmin : ℝ}, ℓmin ∈ Set.Icc ϑ 2 →
      ∃ CR : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ alg : Algorithm Unit α ℝ,
          IsIndexPolicy alg (gaussianIndex (raisedLevel (1 / 2) κ ℓmin ϑ)) →
        (∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
          (expFamilyKinf (gaussianReal 0 1) θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
            Real.log t - 1 / 2 * Real.log (Real.log t) + CR) ∧
        alg ∈ uniformClassAnytime (gaussianReal 0 1) Set.univ (-1 / 2)) :
    ∃ C₃ : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Algorithm Unit α ℝ,
        IsIndexPolicy alg (gaussianIndex (raisedLevel (1 / 2) 0 1 1)) →
      ∀ t : ℕ, 3 ≤ t → ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (pullCount IT.action a t ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
          (Real.log t - 1 / 2 * Real.log (Real.log t) + C₃) /
            (expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1 := by
  obtain ⟨CR, hCR⟩ := h one_pos le_rfl le_rfl (⟨le_rfl, one_le_two⟩ : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
  exact ⟨CR, fun α _ _ _ _ _ alg halg t ht θ a ha ↦
    P009.le_div_kinf_add_one_of_mul_sub_one_le P009.gaussian_not_ae_eq_const (.inr ⟨rfl, rfl⟩)
      (fun _ ↦ Set.mem_univ _) ha ((hCR α alg halg).1 θ a ha t ht)⟩

/-- **Implication** [INC-P009, `thm:hk-upper`(ii) ⇒ `thm:main`(ii), upper bound]: the bound by the
level `ℓ_h + 1/2 + ε_T`, with the expansion of `ℓ_h`, gives the third-order bound for `UCB-2L`. The
threshold `max {T₂, K}` of the hypothesis is explicit in `K`; the conclusion only says that there is
one. -/
lemma ucb2l_upper_third_of_hk_upper_ucb2l
    (h : ∃ T₂ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun T : ℕ ↦ ucb2lHighLevel T -
          (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
            Real.log (4 * √Real.pi))) atTop (𝓝 0) ∧
      ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ T : ℕ, max T₂ (Fintype.card α) ≤ T →
        ∀ alg : Algorithm Unit α ℝ, IsIndexPolicy alg (gaussianIndex (fun _ N ↦ ucb2lLevel T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          (expFamilyKinf (gaussianReal 0 1) θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
            ucb2lHighLevel T + 1 / 2 + ε T) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ∀ alg : Algorithm Unit α ℝ, IsIndexPolicy alg (gaussianIndex (fun _ N ↦ ucb2lLevel T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          ∫ ω, (pullCount IT.action a T ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
            (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
                Real.log (4 * √Real.pi) + 1 / 2 + ε T) /
              (expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1 := by
  obtain ⟨T₂, ε, hε, hH, hcost⟩ := h
  refine ⟨_, by simpa using hε.add hH, fun α _ _ _ _ _ ↦ ⟨max T₂ (Fintype.card α), ?_⟩⟩
  intro T hT alg halg θ a ha
  refine P009.le_div_kinf_add_one_of_mul_sub_one_le P009.gaussian_not_ae_eq_const (.inr ⟨rfl, rfl⟩)
    (fun _ ↦ Set.mem_univ _) ha ((hcost α T hT alg halg θ a ha).trans (le_of_eq ?_))
  ring

/-- **Implication** [INC-P009, `thm:main`(ii) ⇒ `thm:main`(i), upper bounds for the Gaussian family
on `ℝ`]: the third-order bound for `UCB-2L` implies the second-order one, with `C₂ = 1`: the terms
`- log log log T - log (4 √π)` are nonpositive for `T` large. -/
lemma ucb2l_upper_of_ucb2l_upper_third
    (h : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ∀ alg : Algorithm Unit α ℝ, IsIndexPolicy alg (gaussianIndex (fun _ N ↦ ucb2lLevel T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          ∫ ω, (pullCount IT.action a T ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
            (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
                Real.log (4 * √Real.pi) + 1 / 2 + ε T) /
              (expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1) :
    ∃ C₂ : ℝ, ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Algorithm Unit α ℝ, IsIndexPolicy alg (gaussianIndex (fun _ N ↦ ucb2lLevel T N)) →
      ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (pullCount IT.action a T ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
          (Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) /
            (expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1 := by
  obtain ⟨ε, hε, hthird⟩ := h
  have hL : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hL.eventually P009.eventually_log_conditions).and
    (hε.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨1, fun α _ _ _ _ _ ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := hthird α
  refine ⟨max T₀ T₁, fun T hT alg halg θ a ha ↦ ?_⟩
  refine (hT₀ T ((le_max_left _ _).trans hT) alg halg θ a ha).trans ?_
  obtain ⟨⟨-, h1, -⟩, h2⟩ := hT₁ T ((le_max_right _ _).trans hT)
  have h3 := Real.log_nonneg P009.four_mul_sqrt_pi_mem.1
  gcongr ?_ / _ + 1
  linarith

/-- **Implication** [INC-P009, `prop:sc-empty`, first sentence ⇒ "in particular"]: if no family of
learners satisfies `E_θ[N_k(T)] ≤ C log T / Δ_k²` for every `T ≥ T₀`, then, at `T₀ = 2`, the
classes `𝒮_C(ℝ)` of the horizon-dependent and of the anytime learners are empty. -/
lemma scClass_empty_gaussian_class_of_scClass_empty_gaussian
    (h : ∀ (α : Type u) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ T₀ : ℕ, 2 ≤ T₀ →
      ∀ π : ℕ → Algorithm Unit α ℝ,
        ¬ ∀ T : ℕ, T₀ ≤ T → ∀ θ : α → ℝ, ∀ k, θ k < (⨆ j, θ j) →
          ∫ ω, (pullCount IT.action k T ω : ℝ)
              ∂(trajMeasure (π T) (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
            C * Real.log T / gap (expFamilyBandit (gaussianReal 0 1) θ) k ^ 2)
    (α : Type u) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ℝ} (hC : 0 < C) :
    (∀ π : ℕ → Algorithm Unit α ℝ, ¬ IsUniformlySuperFastConvergentFamily π
        (expFamilyClass (gaussianReal 0 1) Set.univ) C) ∧
      ∀ alg : Algorithm Unit α ℝ, ¬ IsUniformlySuperFastConvergent alg
        (expFamilyClass (gaussianReal 0 1) Set.univ) C := by
  have key : ∀ π : ℕ → Algorithm Unit α ℝ, ¬ IsUniformlySuperFastConvergentFamily π
      (expFamilyClass (gaussianReal 0 1) Set.univ) C := fun π hπ ↦
    h α C hC 2 le_rfl π fun T hT θ k hk ↦ hπ _ ⟨θ, fun _ ↦ Set.mem_univ _, rfl⟩ k
      (by rw [P009.gap_expFamilyBandit_gaussian]; linarith) T hT
  exact ⟨key, fun alg halg ↦ key (fun _ ↦ alg) halg⟩

/-- **Comparison** [INC-P009, `thm:ma3`(i), with INC-P001, `thm:bounds`]: a learner `alg` whose
regret on every Gaussian instance of unit variance is at most `∑_a Δ_a + 51.1 √(K T)` bounds the
minimax regret of [INC-P001] on the laws `𝒩(m, 1)`, `m ∈ [0, 1]`, by `K + 51.1 √(K T)`, since the
gaps are at most `1`. -/
lemma minimaxRegret_gaussian_le_of_ma3_minimax {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {T : ℕ} {alg : Algorithm Unit α ℝ}
    (h : ∀ θ : α → ℝ,
      ∫ ω, regret (expFamilyBandit (gaussianReal 0 1) θ) IT.action T ω
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
        ∑ a, gap (expFamilyBandit (gaussianReal 0 1) θ) a + 51.1 * √(Fintype.card α * T : ℝ)) :
    minimaxRegret (productClass fun _ : α ↦ {Q | ∃ m ∈ Set.Icc (0 : ℝ) 1, Q = gaussianReal m 1})
        T ≤ ENNReal.ofReal (Fintype.card α + 51.1 * √(Fintype.card α * T : ℝ)) := by
  refine iInf_le_of_le alg (iSup₂_le fun ν hν ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal ?_)
  choose θ hθ hνθ using hν
  obtain rfl : ν = expFamilyBandit (gaussianReal 0 1) θ := by
    ext k : 1
    rw [hνθ k, expFamilyBandit_gaussian]
  refine (h θ).trans ?_
  gcongr
  calc ∑ a, gap (expFamilyBandit (gaussianReal 0 1) θ) a ≤ ∑ _a : α, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [P009.gap_expFamilyBandit_gaussian]
        linarith [(hθ a).1, ciSup_le fun k ↦ (hθ k).2]
    _ = Fintype.card α := by simp

end Gaussian

end Incognita.StochasticBandits.Relations
