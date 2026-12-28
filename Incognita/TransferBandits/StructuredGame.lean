/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LMLHistory
public import Incognita.TransferBandits.SourceStrategy
public import Incognita.TransferBandits.StructuredModel

/-! # The game on a structured model, its regret, and the realised value of the prior data

The objects of [INC-P018, def:game, def:source, def:cons and def:realised] (paper
`P018-structured-prior-data`), on top of the games with prior data of [INC-P016].

## Conventions

* The prior data `Z_T` have the law `P T θ` under the parameter `θ`, on a measurable space `𝒵 T`.
  The game at horizon `T` is `priorGame (P T θ) (M.target θ) (π T) T` of [INC-P016]: the
  randomisation
  `V_0` of the paper is in the kernels of the learner `π T`, which may depend on `T`. A learner is
  **anytime** when `π` is a constant sequence.
* For source data the sizes are a sequence `ρ` of measurable size maps, and `P T θ` is
  `M.sourcePrior ρ T θ`. "The sizes form a size rule" is `IsSourceStrategy ρ` of [INC-P003].

## Main definitions

* `onlineRegret ν h`: the pseudo-regret `R_T = ∑_k Δ_k N_k(T)` of a history of `T` rounds.
* `StructuredModel.IsConsistentLearner M P π` (def:cons).
* `StructuredModel.sourcePrior`: the law of the source data; `sizeRatio T s`: the vector `c_T`.
* `StructuredModel.realisedValue` (def:realised).

## Main statements

* `onlineRegret_eq_sum_gap` (known case): the form of LML's `regret`.
* `StructuredModel.isConsistentLearner_sourcePrior_iff` (known case): for source data, the
  consistency of [INC-P016] on the class of the pairs `(ν_θ, ν'_θ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter

open scoped ENNReal NNReal Topology

namespace Incognita.TransferBandits

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]

/-! ### The regret of a history -/

/-- The **pseudo-regret** `R_T = ∑_k Δ_k N_k(T)` of an online history of `T` rounds
[INC-P018, def:game], for the target laws `ν`. -/
noncomputable def onlineRegret [Fintype α] (ν : Kernel α ℝ) {T : ℕ} (h : Fin T → α × ℝ) : ℝ :=
  ∑ k, gap ν k * onlineCount k h

/-- Known case: the pseudo-regret is the sum of the gaps of the arms pulled, the form of LML's
`regret` (`Bandits.regret_eq_sum_gap`). -/
lemma onlineRegret_eq_sum_gap [Fintype α] (ν : Kernel α ℝ) {T : ℕ} (h : Fin T → α × ℝ) :
    onlineRegret ν h = ∑ i, gap ν (h i).1 := by
  classical
  simp only [onlineRegret, onlineCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

lemma onlineRegret_nonneg [Fintype α] (ν : Kernel α ℝ) {T : ℕ} (h : Fin T → α × ℝ) :
    0 ≤ onlineRegret ν h :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg gap_nonneg (Nat.cast_nonneg _)

/-- The pull count is integrable under a finite measure on any game with prior data:
`Incognita.P002.integrable_onlineCount` is the case of source data. -/
lemma integrable_onlineCount_snd [MeasurableSingletonClass α] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {T : ℕ} (k : α) (Q : Measure (𝒵 × (Fin T → α × ℝ))) [IsFiniteMeasure Q] :
    Integrable (fun x ↦ (onlineCount k x.2 : ℝ)) Q := by
  classical
  refine Integrable.of_bound (C := T) (measurable_from_nat.comp
    ((measurable_onlineCount k).comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_natCast, onlineCount]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- The expected regret is `∑_k Δ_k E[N_k(T)]`. -/
lemma integral_onlineRegret [Fintype α] [MeasurableSingletonClass α] {𝒵 : Type*}
    [MeasurableSpace 𝒵] (ν : Kernel α ℝ) {T : ℕ} (Q : Measure (𝒵 × (Fin T → α × ℝ)))
    [IsFiniteMeasure Q] :
    ∫ x, onlineRegret ν x.2 ∂Q = ∑ k, gap ν k * ∫ x, (onlineCount k x.2 : ℝ) ∂Q := by
  simp only [onlineRegret]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_onlineCount_snd k Q).const_mul _]
  simp only [integral_const_mul]

/-! ### Source data -/

/-- The vector `c_T = N'(T) / log T` [INC-P018, def:source], in `[0, ∞]^𝒥`, read on the source data
`s`. The paper defines it for `T ≥ 2`. -/
noncomputable def sizeRatio (T : ℕ) (s : Source ι) : ι → ℝ≥0∞ :=
  fun j ↦ ENNReal.ofReal (sourceCount j s / Real.log T)

namespace StructuredModel

variable (M : StructuredModel Θ α ι)

/-- The law of the **source data** `Z_T` under `ℙ_θ` [INC-P018, def:source], for the size maps
`ρ`: that of [INC-P003, def:source-data] for the source laws of `θ`. -/
noncomputable def sourcePrior (ρ : ℕ → SourceSpace ι → ι → ℕ) (T : ℕ) (θ : Θ) :
    Measure (Source ι) :=
  sourceLaw (M.source θ) (ρ T)

instance isProbabilityMeasure_sourcePrior (ρ : ℕ → SourceSpace ι → ι → ℕ) (T : ℕ) (θ : Θ) :
    IsProbabilityMeasure (M.sourcePrior ρ T θ) := by
  unfold sourcePrior; infer_instance

/-- Known case: with source data, the law of the game is that of [INC-P016, def:model]. -/
lemma priorGame_sourcePrior (ρ : ℕ → SourceSpace ι → ι → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ) (θ : Θ) :
    priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T =
      sourceGame (M.source θ) ρ (M.target θ) π T := rfl

/-! ### Consistent learners -/

variable {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)]

/-- A **consistent learner** [INC-P018, def:cons], for prior data of law `P T ϑ` under `ϑ`:
`E_ϑ[R_T] = o(T^c)` for every parameter `ϑ` and every `c > 0`. -/
def IsConsistentLearner [Fintype α] (P : (T : ℕ) → Θ → Measure (𝒵 T))
    (π : (T : ℕ) → PriorDataAlgorithm (𝒵 T) α) : Prop :=
  ∀ ϑ, ∀ c : ℝ, 0 < c →
    Tendsto (fun T : ℕ ↦
      (∫ x, onlineRegret (M.target ϑ) x.2 ∂(priorGame (P T ϑ) (M.target ϑ) (π T) T)) / (T : ℝ) ^ c)
      atTop (𝓝 0)

/-- **Known case**: for source data, the consistent learners are those of [INC-P016, def:class] on
the class of the pairs `(ν_θ, ν'_θ)`, defined there by the numbers of pulls of the suboptimal
arms. -/
lemma isConsistentLearner_sourcePrior_iff [Fintype α] [MeasurableSingletonClass α]
    (ρ : ℕ → SourceSpace ι → ι → ℕ) (π : ℕ → PriorDataAlgorithm (Source ι) α) :
    M.IsConsistentLearner (M.sourcePrior ρ) π ↔
      IsConsistentUnder (Set.range fun θ ↦ (M.target θ, M.source θ)) ρ π := by
  have hE : ∀ ϑ T, ∫ x, onlineRegret (M.target ϑ) x.2
      ∂(priorGame (M.sourcePrior ρ T ϑ) (M.target ϑ) (π T) T) =
      ∑ k, gap (M.target ϑ) k *
        ∫ x, (onlineCount k x.2 : ℝ) ∂(sourceGame (M.source ϑ) ρ (M.target ϑ) π T) :=
    fun ϑ T ↦ integral_onlineRegret _ _
  constructor
  · rintro h _ _ ⟨ϑ, hϑ⟩ k hk c hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hϑ
    have hgap : 0 < gap (M.target ϑ) k := (M.mem_suboptimalAt_iff).2 hk
    have h0 := (h ϑ c hc).div_const (gap (M.target ϑ) k)
    rw [zero_div] at h0
    refine squeeze_zero (fun T ↦ by positivity) (fun T ↦ ?_) h0
    rw [hE, div_right_comm]
    gcongr
    rw [le_div_iff₀ hgap, mul_comm]
    exact Finset.single_le_sum (f := fun a ↦ gap (M.target ϑ) a *
      ∫ x, (onlineCount a x.2 : ℝ) ∂(sourceGame (M.source ϑ) ρ (M.target ϑ) π T))
      (fun a _ ↦ mul_nonneg gap_nonneg (by positivity)) (Finset.mem_univ k)
  · intro h ϑ c hc
    simp only [hE, Finset.sum_div, mul_div_assoc]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset α))]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    rcases (gap_nonneg (ν := M.target ϑ) (a := k)).eq_or_lt with h0 | h0
    · simp [← h0]
    · simpa using (h _ _ ⟨ϑ, rfl⟩ k ((M.mem_suboptimalAt_iff).1 h0) c hc).const_mul
        (gap (M.target ϑ) k)

/-! ### The realised value -/

variable [Fintype α] [Nonempty α]

open Classical in
/-- The **realised value** `v_T` [INC-P018, def:realised], for the log-likelihood ratios
`lam ϑ = λ_T(ϑ)` in `[-∞, ∞]`: the least cost of the allocations `x ∈ [0, ∞)^{k ≠ k⋆}` such that
`∑_{k ≠ k⋆} x_k κ_k(θ, ϑ) ≥ log T - λ_T(ϑ)` for every `ϑ ∈ 𝓐_θ`. For prior data of laws `P T ϑ` and
the value `z` of `Z_T`, `lam ϑ` is `priorLogRatio (P T θ) (P T ϑ) z` of [INC-P016]; it is a
parameter here because [INC-P018, prop:literal] fixes other versions of the densities. A constraint
with `λ_T(ϑ) = ∞` is empty, and one with `λ_T(ϑ) = -∞` has no finite solution when the divergences
are finite. The cost is that of [INC-P012] (`ofReal_allocationCost`). -/
noncomputable def realisedValue (θ : Θ) (T : ℕ) (lam : Θ → EReal) : ℝ≥0∞ :=
  ⨅ x ∈ {x : α → ℝ≥0 | ∀ ϑ ∈ M.alternatives θ, (Real.log T : EReal) - lam ϑ ≤
    ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * M.targetKL k θ ϑ : ℝ≥0∞) : EReal)},
    ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ))

/-- Known case: when the prior data say nothing (`λ_T = 0`), and `T ≥ 2`, the realised value is
`V_θ(0) log T`. -/
lemma realisedValue_zero [Fintype ι] (θ : Θ) {T : ℕ} (hT : 2 ≤ T) :
    M.realisedValue θ T 0 = M.value θ 0 * ENNReal.ofReal (Real.log T) := by
  classical
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  set l : ℝ≥0 := (Real.log T).toNNReal with hl
  have hl0 : l ≠ 0 := by simpa [hl] using hlog
  have hlE : ENNReal.ofReal (Real.log T) = l := rfl
  have hlR : ((Real.log T : ℝ) : EReal) = ((l : ℝ≥0∞) : EReal) := by
    rw [← hlE, EReal.coe_ennreal_ofReal, max_eq_left hlog.le]
  have hl' : (l : ℝ≥0∞) ≠ 0 := by simpa using hl0
  have hcost : ∀ x : α → ℝ≥0,
      ENNReal.ofReal (BatchedBandits.allocationCost (fun k ↦ l * x k) (M.target θ)) =
        l * ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ)) := fun x ↦ by
    simp only [ofReal_allocationCost, Finset.mul_sum, ENNReal.coe_mul, mul_assoc]
  rw [hlE, mul_comm, value, programme, ENNReal.mul_iInf_of_ne hl' ENNReal.coe_ne_top]
  simp_rw [ENNReal.mul_iInf_of_ne hl' ENNReal.coe_ne_top, ← hcost]
  symm
  refine Function.Surjective.iInf_congr (fun x k ↦ l * x k)
    (fun x ↦ ⟨fun k ↦ l⁻¹ * x k, funext fun k ↦ mul_inv_cancel_left₀ hl0 _⟩) fun x ↦
    iInf_congr_Prop (forall₂_congr fun ϑ _ ↦ ?_) fun _ ↦ rfl
  refine Iff.trans ?_ (ENNReal.mul_le_mul_iff_right hl' ENNReal.coe_ne_top)
  rw [Pi.zero_apply, sub_zero, hlR, EReal.coe_ennreal_le_coe_ennreal_iff, mul_one]
  simp only [information, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.mul_sum, ENNReal.coe_mul, mul_assoc]

end StructuredModel

end Incognita.TransferBandits
