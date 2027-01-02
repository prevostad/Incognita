/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-! # Runs of Robust-Transfer on the stacks, and the own profile of a learner

Three objects of the appendices of [INC-P021] (paper `P021-price-of-unknown-drift`).

## Conventions

* The empirical law of the first `n` terms of a sequence `y` is `n⁻¹ • ∑_{l < n} δ_{y l}`, as in
  [INC-P000] and [INC-P004].
* A run on the stacks is that of [INC-P016]: the arm of the round `n` is `f n (z, v, h)`, where `z`
  are the prior data, `v` the online randomisation and `h` the history (`priorStackHist`).

## Main definitions

* `lastUnderestimate P x η y`: the variable `τ` of [INC-P021, lem:typical], the last sample size at
  which the empirical divergence is below the true one by more than `η`, at some level of `[0, x]`.
* `IsRobustTransferRule β f`: the choice functions `f` are those of Robust-Transfer.
* `ownProfile ρ π`: the profile `β^π` of a learner [INC-P021, eq:own].

## Main statements

* `dInf_le_add_of_lastUnderestimate_lt` (the use of `τ`), `lastUnderestimate_zero` (limit case).
* `isRobustTransferRule_iff` (known case: with the randomisation fixed, `f` is a learner with the
  property `IsRobustTransfer`), `exists_isRobustTransferRule` (witness).
* `isRobustnessProfile_ownProfile`, `isRobustUnder_ownProfile` and `ownProfile_le`: the own profile
  is a profile, the learner is robust for it, and it is the least such profile.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.TransferBandits

/-! ### The last underestimate of a divergence -/

/-- The variable `τ` of [INC-P021, lem:typical]: the supremum of the `n ≥ 1` for which there is
`s ∈ [0, x]` with `𝒦_inf(P̂_n, s) < 𝒦_inf(P, s) - η`, where `P̂_n` is the empirical law of the first
`n` terms of `y`; it is `0` if there is none, and `∞` if there are infinitely many. -/
noncomputable def lastUnderestimate (P : Measure ℝ) (x η : ℝ) (y : ℕ → ℝ) : ℕ∞ :=
  ⨆ n ∈ {n : ℕ | 1 ≤ n ∧ ∃ s ∈ Set.Icc 0 x,
    dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s +
      ENNReal.ofReal η < dInf unitLaws P s}, (n : ℕ∞)

/-- After `τ` samples, the empirical divergence is at least the true one minus `η`, at every level
of `[0, x]`. -/
lemma dInf_le_add_of_lastUnderestimate_lt {P : Measure ℝ} {x η : ℝ} {y : ℕ → ℝ} {n : ℕ}
    (h : lastUnderestimate P x η y < n) {s : ℝ} (hs : s ∈ Set.Icc 0 x) :
    dInf unitLaws P s ≤ dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s + ENNReal.ofReal η := by
  by_contra! hlt
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by simp [h0] at h
  exact h.not_ge (le_iSup₂ (f := fun (n : ℕ) _ ↦ (n : ℕ∞)) n ⟨hn, s, hs, hlt⟩)

/-- Limit case: at the level `0`, where the divergences are `0`, nothing is underestimated. -/
lemma lastUnderestimate_zero {P : Measure ℝ} (hP : P ∈ unitLaws) (η : ℝ) (y : ℕ → ℝ) :
    lastUnderestimate P 0 η y = 0 := by
  refine le_antisymm (iSup₂_le ?_) zero_le
  rintro n ⟨-, s, hs, h⟩
  rw [le_antisymm hs.2 hs.1, dInf_unitLaws_zero hP] at h
  exact absurd h not_lt_zero

/-! ### Robust-Transfer as choice functions -/

section Rule

variable {α σ 𝒱 : Type*} [Fintype σ] [Fintype α]

/-- **Robust-Transfer as choice functions** [INC-P021, def:robust]: the arm `f n (s, v, h)` of the
round `n`, given the source data `s`, the randomisation `v` and the history `h` of `n` rounds, has
not been pulled yet if `n < K`, and has the largest index `U_a(n)` if `n ≥ K`. The order of the
first pulls and the rule for the ties are free, and may use `v`. It is `IsRobustTransfer` for a
learner written on the stacks (`isRobustTransferRule_iff`). -/
def IsRobustTransferRule (β : α → (σ → ℝ) → ℝ)
    (f : (n : ℕ) → Source (α × σ) × 𝒱 × (Fin n → α × ℝ) → α) : Prop :=
  ∀ (n : ℕ) (s : Source (α × σ)) (v : 𝒱) (h : Fin n → α × ℝ),
    (n < Fintype.card α → onlineCount (f n (s, v, h)) h = 0) ∧
    (Fintype.card α ≤ n → ∀ b, robustIndex β n (s, h) b ≤ robustIndex β n (s, h) (f n (s, v, h)))

variable [MeasurableSpace α] [MeasurableSingletonClass α] {β : α → (σ → ℝ) → ℝ}

/-- Known case: measurable choice functions are those of Robust-Transfer if and only if, for every
value `v` of the randomisation, the learner that plays `f n (s, v, h)` is Robust-Transfer. -/
lemma isRobustTransferRule_iff [MeasurableSpace 𝒱]
    {f : (n : ℕ) → Source (α × σ) × 𝒱 × (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n)) :
    IsRobustTransferRule β f ↔ ∀ v, IsRobustTransfer β
      { policy := fun n ↦ Kernel.deterministic (fun x ↦ f n (x.1, v, x.2))
          ((hf n).comp (by fun_prop)) } := by
  have key : ∀ (c : α) (S : Set α), Measure.dirac c S = 1 ↔ c ∈ S := fun c S ↦ by
    rw [Measure.dirac_apply]
    by_cases h : c ∈ S <;> simp [h]
  simp only [IsRobustTransfer, IsRobustTransferRule, Kernel.deterministic_apply, key,
    Set.mem_ofPred_eq, Prod.forall]
  exact ⟨fun h v n s s' x ↦ h n s s' v x, fun h n s s' v x ↦ h v n s s' x⟩

open Classical in
/-- Witness: for every profile, there are measurable choice functions of Robust-Transfer, which do
not use the randomisation. -/
lemma exists_isRobustTransferRule [Nonempty α] [MeasurableSpace 𝒱] (hβ : IsRobustnessProfile β) :
    ∃ f : (n : ℕ) → Source (α × σ) × 𝒱 × (Fin n → α × ℝ) → α, (∀ n, Measurable (f n)) ∧
      IsRobustTransferRule β f := by
  -- the arms not pulled yet, then the indices, as the values to maximise
  let W : (n : ℕ) → Source (α × σ) × (Fin n → α × ℝ) → α → ℝ := fun n x a ↦
    if n < Fintype.card α then if onlineCount a x.2 = 0 then 1 else 0 else robustIndex β n x a
  have hW : ∀ n, Measurable (W n) := fun n ↦ measurable_pi_iff.2 fun a ↦ by
    by_cases hn : n < Fintype.card α
    · simp only [W, ite_eq_left hn]
      exact Measurable.ite (((measurable_onlineCount a).comp measurable_snd)
        (measurableSet_singleton 0)) measurable_const measurable_const
    · simp only [W, ite_eq_right hn]
      exact measurable_robustIndex hβ n a
  refine ⟨fun n x ↦ argmax (W n (x.1, x.2.2)), fun n ↦ measurable_argmax.comp
    ((hW n).comp (by fun_prop)), fun n s v h ↦ ?_⟩
  have hmax := isMaxOn_univ_iff.1 (isMaxOn_argmax (W n (s, h)))
  refine ⟨fun hn ↦ ?_, fun hn b ↦ by simpa only [W, ite_eq_right hn.not_gt] using hmax b⟩
  obtain ⟨j, hj⟩ : ∃ j, onlineCount j h = 0 := by
    by_contra! h0
    have h1 : Fintype.card α ≤ ∑ j, onlineCount j h := by
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun j ↦ onlineCount j h) 1
        fun j _ ↦ Nat.one_le_iff_ne_zero.2 (h0 j)
    rw [P002.sum_onlineCount] at h1
    omega
  by_contra hk
  have h2 := hmax j
  simp only [W, ite_eq_left hn, ite_eq_left hj] at h2 hk
  rw [ite_eq_right hk] at h2
  exact absurd h2 (by norm_num)

end Rule

/-! ### The own profile of a learner -/

section OwnProfile

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ] [Fintype α]

/-- The **own profile** `β^π_k(z)` of a learner `π` [INC-P021, eq:own]: its largest regret exponent
over the instances of `Θ` with the single best arm `k` and a drift `δ_k ≤ z`. -/
noncomputable def ownProfile (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) (k : α) (z : σ → ℝ) : ℝ :=
  sSup {e | ∃ ν ν', (ν, ν') ∈ unitSourceInstances α σ ∧
    (∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) ∧ meanDrift ν ν' k ≤ z ∧ e = regretExponent ν' ρ ν π}

/-- The own profile is the least profile for which the learner is robust. -/
lemma ownProfile_le {β : α → (σ → ℝ) → ℝ} (hβ : IsRobustnessProfile β)
    {ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ} {π : ℕ → PriorDataAlgorithm (Source (α × σ)) α}
    (hπ : IsRobustUnder β ρ π) (k : α) {z : σ → ℝ} (hz : z ∈ Set.Icc 0 1) :
    ownProfile ρ π k z ≤ β k z := by
  refine Real.sSup_le ?_ (hβ.mem_Icc k z hz).1
  rintro _ ⟨ν, ν', hI, hk, hd, rfl⟩
  exact (hπ ν ν' hI k hk).trans (hβ.monotoneOn k (meanDrift_mem_Icc hI.1 hI.2.1 k) hz hd)

variable [MeasurableSingletonClass α] (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ)
  (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α)

private lemma mem_Icc_of_mem_ownProfile {k : α} {z : σ → ℝ} {e : ℝ}
    (he : e ∈ {e | ∃ ν ν', (ν, ν') ∈ unitSourceInstances α σ ∧
      (∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) ∧ meanDrift ν ν' k ≤ z ∧
        e = regretExponent ν' ρ ν π}) : e ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ν, ν', hI, -, -, rfl⟩ := he
  exact regretExponent_mem_Icc hI.1 hI.2.1

/-- The own profile of a learner is a profile [INC-P021, proof of cor:complete]. -/
lemma isRobustnessProfile_ownProfile : IsRobustnessProfile (ownProfile ρ π) := by
  refine ⟨fun k z _ ↦ ⟨Real.sSup_nonneg fun e he ↦ (mem_Icc_of_mem_ownProfile ρ π he).1,
    Real.sSup_le (fun e he ↦ (mem_Icc_of_mem_ownProfile ρ π he).2) zero_le_one⟩,
    fun k z _ z' _ hzz' ↦ ?_⟩
  refine Real.sSup_le (fun e he ↦ ?_)
    (Real.sSup_nonneg fun e he ↦ (mem_Icc_of_mem_ownProfile ρ π he).1)
  refine le_csSup ⟨1, fun e he ↦ (mem_Icc_of_mem_ownProfile ρ π he).2⟩ ?_
  obtain ⟨ν, ν', hI, hk, hd, rfl⟩ := he
  exact ⟨ν, ν', hI, hk, hd.trans hzz', rfl⟩

/-- Every learner is robust for its own profile [INC-P021, proof of cor:complete]. -/
lemma isRobustUnder_ownProfile : IsRobustUnder (ownProfile ρ π) ρ π :=
  fun ν ν' hI _ hk ↦ le_csSup ⟨1, fun _ he ↦ (mem_Icc_of_mem_ownProfile ρ π he).2⟩
    ⟨ν, ν', hI, hk, le_rfl, rfl⟩

end OwnProfile

end Incognita.TransferBandits
