/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf.Shift
public import Incognita.P002.Lower
public import Incognita.P008.Alternative
public import Incognita.TransferBandits.Means
public import Incognita.TransferBandits.StructuredGame

/-! # Robustness profiles, robust learners and the robust constant

The objects of [INC-P021, def:model, def:drift, def:profile, def:constant and ass:regular] (paper
`P021-price-of-unknown-drift`), on top of the game with source data of [INC-P016]. The arms are a
type `α`, the sources a type `σ` (the paper's `[M]`), and the source stacks are indexed by `α × σ`.

## Conventions

* A source strategy is a sequence `ρ` of size maps, and a learner a sequence `π` that may depend on
  the horizon, as in [INC-P016]; the game is `sourceGame ν' ρ ν π T`.
* `𝒦_inf(P, μ)` is LMLExplore's `dInf unitLaws P μ`, over the laws of mean `> μ`. It is the paper's
  infimum over the laws of mean `≥ μ` for `μ < 1` (`Incognita.P016.dInf_unitLaws_eq_kInfUpper`), and
  only such levels occur. It is then finite (`dInf_unitLaws_ne_top`), and read in `ℝ`.
* The profile is a family `β : α → (σ → ℝ) → ℝ`, of which only the values on the box `[0, 1]^σ`
  matter.

## Main definitions

* `unitSourceInstances α σ` (`Θ`), `meanDrift ν ν' k` (`δ_k`).
* `sourceRegret ν' ρ ν π T` (`R_T`), `regretExponent ν' ρ ν π`.
* `IsRobustnessProfile β`, `IsRobustUnder β ρ π` (the class `𝒞(β, N')`).
* `robustConstant β ν ν' a c` (`D_a(c)`).
* `NoJumpAt f i x` (case (B) of ass:regular), `IsTightOrNoJump` (ass:regular).

## Main statements

* `regretExponent_mem_Icc`, `regretExponent_nonpos_iff` (known case: exponent `0` is the usual
  consistency), `isRobustUnder_zero_iff` (known case: the class of the profile `0`).
* `isRobustUnder_one` (limit case: every learner), `not_isRobustUnder_of_lt` (exclusion).
* `robustConstant_zero` (known case: no source data), `le_robustConstant`, `robustConstant_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Bandits LMLExplore LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.TransferBandits

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ]

/-! ### Instances and drift -/

/-- The instances `Θ` [INC-P021, def:model]: the pairs `(ν, ν')` of target laws `ν k` and of source
laws `ν' (k, i)`, all on `[0, 1]`, with `μ⋆ < 1`. -/
def unitSourceInstances (α σ : Type*) [MeasurableSpace α] [MeasurableSpace σ] :
    Set (Kernel α ℝ × Kernel (α × σ) ℝ) :=
  {p | p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits (α × σ) ∧ bestMean p.1 < 1}

/-- The **drift** `δ_k = ((μ_k - μ'_{k,i})_+)_i` of the arm `k` [INC-P021, def:drift]. -/
noncomputable def meanDrift (ν : Kernel α ℝ) (ν' : Kernel (α × σ) ℝ) (k : α) : σ → ℝ :=
  fun i ↦ max ((ν k)[id] - (ν' (k, i))[id]) 0

/-- The drift is in the box `[0, 1]^σ`. -/
lemma meanDrift_mem_Icc {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits (α × σ)) (k : α) : meanDrift ν ν' k ∈ Set.Icc 0 1 := by
  refine ⟨fun i ↦ le_max_right _ _, fun i ↦ max_le ?_ zero_le_one⟩
  have h1 := (mean_mem_Icc hν k).2
  have h2 := (mean_mem_Icc hν' (k, i)).1
  simp only [Pi.one_apply]
  linarith

/-- Limit case: a source that overestimates the arm has no drift. -/
lemma meanDrift_eq_zero_of_le {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} {k : α}
    (h : ∀ i, (ν k)[id] ≤ (ν' (k, i))[id]) : meanDrift ν ν' k = 0 :=
  funext fun i ↦ max_eq_right (sub_nonpos.2 (h i))

/-! ### The regret and its exponent -/

section Regret

variable [Fintype α]

/-- The **regret** `R_T = ∑_k (μ⋆ - μ_k) E[N_k(T)]` [INC-P021, def:model] of the learner `π` with
the source strategy `ρ` at the instance `(ν, ν')`: the expectation of the pseudo-regret
`onlineRegret` (`sourceRegret_eq_sum`). -/
noncomputable def sourceRegret (ν' : Kernel (α × σ) ℝ)
    (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ) (ν : Kernel α ℝ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) (T : ℕ) : ℝ :=
  ∫ x, onlineRegret ν x.2 ∂(sourceGame ν' ρ ν π T)

/-- The **regret exponent** `limsup_T log(1 ∨ R_T) / log T` [INC-P021, def:drift]. The sequence is
in `[0, 1]` (`log_sourceRegret_div_mem_Icc`), so the real `limsup` is not a junk value. -/
noncomputable def regretExponent (ν' : Kernel (α × σ) ℝ)
    (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ) (ν : Kernel α ℝ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) : ℝ :=
  limsup (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T) atTop

variable {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} {ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ}
  {π : ℕ → PriorDataAlgorithm (Source (α × σ)) α}

variable [MeasurableSingletonClass α]

/-- The form of the paper: `R_T = ∑_k (μ⋆ - μ_k) E[N_k(T)]`. -/
lemma sourceRegret_eq_sum (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) (T : ℕ) :
    sourceRegret ν' ρ ν π T =
      ∑ k, gap ν k * ∫ x, (onlineCount k x.2 : ℝ) ∂(sourceGame ν' ρ ν π T) := by
  have := hν.1
  have := hν'.1
  exact integral_onlineRegret ν (priorGame (sourceLaw ν' (ρ T)) ν (π T) T)

/-- The regret is at most `T`. -/
lemma sourceRegret_le (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) (T : ℕ) :
    sourceRegret ν' ρ ν π T ≤ T := by
  have := hν.1
  have := hν'.1
  rcases isEmpty_or_nonempty α with h | h
  · rw [sourceRegret_eq_sum hν hν']
    simp
  have hP : IsProbabilityMeasure (sourceGame ν' ρ ν π T) := by unfold sourceGame; infer_instance
  have hle : ∀ x : Source (α × σ) × (Fin T → α × ℝ), onlineRegret ν x.2 ≤ T := fun x ↦ by
    rw [onlineRegret_eq_sum_gap]
    refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun i _ ↦ ?_).trans (by simp)
    have h1 := P008.bestMean_le_one hν
    have h2 := (mean_mem_Icc hν (x.2 i).1).1
    rw [gap]
    rw [bestMean] at h1
    linarith
  calc sourceRegret ν' ρ ν π T ≤ ∫ _, (T : ℝ) ∂(sourceGame ν' ρ ν π T) :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ onlineRegret_nonneg ν x.2)
          (integrable_const _) (ae_of_all _ hle)
    _ = T := by rw [integral_const, probReal_univ, one_smul]

/-- The sequence of def:drift is in `[0, 1]`. -/
lemma log_sourceRegret_div_mem_Icc (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ))
    (T : ℕ) :
    Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg hT1),
    div_le_one_of_le₀ (Real.log_le_log (by positivity) (max_le hT1 (sourceRegret_le hν hν' T)))
      (Real.log_nonneg hT1)⟩

private lemma isBoundedUnder_le (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) :
    IsBoundedUnder (· ≤ ·) atTop
      fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T :=
  isBoundedUnder_of ⟨1, fun T ↦ (log_sourceRegret_div_mem_Icc hν hν' T).2⟩

private lemma isCoboundedUnder_le (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) :
    IsCoboundedUnder (· ≤ ·) atTop
      fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T :=
  (isBoundedUnder_of ⟨0, fun T ↦ (log_sourceRegret_div_mem_Icc hν hν' T).1⟩ :
    IsBoundedUnder (· ≥ ·) _ _).isCoboundedUnder_le

/-- The regret exponent is in `[0, 1]` [INC-P021, def:drift]. -/
lemma regretExponent_mem_Icc (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) :
    regretExponent ν' ρ ν π ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_limsup_of_frequently_le (Frequently.of_forall fun T ↦
      (log_sourceRegret_div_mem_Icc hν hν' T).1) (isBoundedUnder_le hν hν'),
    limsup_le_of_le (isCoboundedUnder_le hν hν') (Eventually.of_forall fun T ↦
      (log_sourceRegret_div_mem_Icc hν hν' T).2)⟩

/-- The exponent is at most `b ≥ 0` if and only if `R_T ≤ T^c` for all large `T`, for every
`c > b`. -/
lemma regretExponent_le_iff (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) {b : ℝ}
    (hb : 0 ≤ b) : regretExponent ν' ρ ν π ≤ b ↔
      ∀ c, b < c → ∀ᶠ T : ℕ in atTop, sourceRegret ν' ρ ν π T ≤ (T : ℝ) ^ c := by
  have key : ∀ (c : ℝ), 0 ≤ c → ∀ T : ℕ, 2 ≤ T →
      (Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T ≤ c ↔
        sourceRegret ν' ρ ν π T ≤ (T : ℝ) ^ c) := fun c hc T hT ↦ by
    have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
    rw [div_le_iff₀ (Real.log_pos hT1), ← Real.log_rpow (by linarith),
      Real.log_le_log_iff (by positivity) (by positivity), max_le_iff]
    exact and_iff_right (Real.one_le_rpow hT1.le hc)
  constructor
  · intro h c hc
    filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hc) (isBoundedUnder_le hν hν'),
      eventually_ge_atTop 2] with T h1 h2
    exact (key c (hb.trans hc.le) T h2).1 h1.le
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    refine limsup_le_of_le (isCoboundedUnder_le hν hν') ?_
    filter_upwards [h c hc, eventually_ge_atTop 2] with T h1 h2
    exact (key c (hb.trans hc.le) T h2).2 h1

/-- Known case [INC-P021, def:drift]: the exponent is `0` if and only if the learner is consistent
at this instance in the usual sense, that of `IsConsistentUnder` [INC-P016, def:class]. -/
lemma regretExponent_nonpos_iff (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) :
    regretExponent ν' ρ ν π ≤ 0 ↔ IsConsistentUnder {(ν, ν')} ρ π := by
  rw [regretExponent_le_iff hν hν' le_rfl]
  constructor
  · intro h ν₁ ν₁' hp k hk c hc
    obtain rfl : ν = ν₁ := (congrArg Prod.fst hp).symm
    obtain rfl : ν' = ν₁' := (congrArg Prod.snd hp).symm
    have hgap : 0 < gap ν k := by rw [gap]; exact sub_pos.2 hk
    have hlim : Tendsto (fun T : ℕ ↦ (gap ν k)⁻¹ * (T : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (half_pos hc)).comp
        tendsto_natCast_atTop_atTop).const_mul (gap ν k)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun T ↦ by positivity) ?_ hlim
    filter_upwards [h (c / 2) (half_pos hc), eventually_ge_atTop 1] with T hT hT1
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    have h1 : gap ν k * ∫ x, (onlineCount k x.2 : ℝ) ∂(sourceGame ν' ρ ν π T) ≤
        (T : ℝ) ^ (c / 2) := by
      refine le_trans ?_ hT
      rw [sourceRegret_eq_sum hν hν']
      exact Finset.single_le_sum (f := fun k ↦ gap ν k *
        ∫ x, (onlineCount k x.2 : ℝ) ∂(sourceGame ν' ρ ν π T))
        (fun j _ ↦ mul_nonneg gap_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
        (Finset.mem_univ k)
    rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hT0,
      show -(c / 2) + c = c / 2 by ring, ← div_eq_inv_mul, le_div_iff₀ hgap, mul_comm]
    exact h1
  · intro h c hc
    have hlim : Tendsto (fun T : ℕ ↦ sourceRegret ν' ρ ν π T / (T : ℝ) ^ c) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℕ ↦ ∑ k, gap ν k *
          ((∫ x, (onlineCount k x.2 : ℝ) ∂(sourceGame ν' ρ ν π T)) / (T : ℝ) ^ c)) atTop
          (𝓝 (∑ _k : α, 0)) := by
        refine tendsto_finsetSum _ fun k _ ↦ ?_
        rcases (gap_nonneg (ν := ν) (a := k)).eq_or_lt with h0 | h0
        · simp [← h0]
        · simpa using (h ν ν' rfl k (sub_pos.1 h0) c hc).const_mul (gap ν k)
      simp only [Finset.sum_const_zero] at h0
      refine h0.congr fun T ↦ ?_
      rw [sourceRegret_eq_sum hν hν', Finset.sum_div]
      simp only [mul_div_assoc]
    filter_upwards [hlim.eventually_le_const one_pos, eventually_ge_atTop 1] with T hT hT1
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    simpa using (div_le_iff₀ (by positivity)).1 hT

end Regret

/-! ### Profiles and robust learners -/

/-- A **profile** [INC-P021, def:profile]: functions `β_k : [0, 1]^σ → [0, 1]` that are
nondecreasing in each coordinate, that is, monotone for the order of the product. -/
structure IsRobustnessProfile {α σ : Type*} (β : α → (σ → ℝ) → ℝ) : Prop where
  /-- The values on the box are in `[0, 1]`. -/
  mem_Icc : ∀ k, ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, β k z ∈ Set.Icc (0 : ℝ) 1
  /-- `β_k` is nondecreasing on the box. -/
  monotoneOn : ∀ k, MonotoneOn (β k) (Set.Icc 0 1)

/-- The class `𝒞(β, N')` of the **robust learners** [INC-P021, def:profile]: at every instance of
`Θ` with a single best arm `k`, the regret exponent is at most `β_k(δ_k)`. -/
def IsRobustUnder [Fintype α] (β : α → (σ → ℝ) → ℝ) (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) : Prop :=
  ∀ ν ν', (ν, ν') ∈ unitSourceInstances α σ → ∀ k, (∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) →
    regretExponent ν' ρ ν π ≤ β k (meanDrift ν ν' k)

section Checks

variable [Fintype α] {β : α → (σ → ℝ) → ℝ}
  {ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ} {π : ℕ → PriorDataAlgorithm (Source (α × σ)) α}

/-- A larger profile is a weaker requirement. -/
lemma IsRobustUnder.mono {β' : α → (σ → ℝ) → ℝ} (h : IsRobustUnder β ρ π)
    (hβ : ∀ k, ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, β k z ≤ β' k z) : IsRobustUnder β' ρ π :=
  fun ν ν' hI k hk ↦ (h ν ν' hI k hk).trans (hβ k _ (meanDrift_mem_Icc hI.1 hI.2.1 k))

/-- Exclusion: a learner whose exponent exceeds `β_k(δ_k)` at one instance with the single best arm
`k` is not in the class. -/
lemma not_isRobustUnder_of_lt {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ}
    (hI : (ν, ν') ∈ unitSourceInstances α σ) {k : α} (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id])
    (h : β k (meanDrift ν ν' k) < regretExponent ν' ρ ν π) : ¬ IsRobustUnder β ρ π :=
  fun hr ↦ (hr ν ν' hI k hk).not_gt h

variable [MeasurableSingletonClass α]

/-- Limit case: the profile `1` requires nothing. -/
lemma isRobustUnder_one (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) : IsRobustUnder (fun _ _ ↦ 1) ρ π :=
  fun _ _ hI _ _ ↦ (regretExponent_mem_Icc hI.1 hI.2.1).2

/-- Known case [INC-P021, def:profile]: the class of the profile `0` is that of the consistent
learners for all drifts, on the instances with a single best arm. -/
lemma isRobustUnder_zero_iff : IsRobustUnder (fun _ _ ↦ 0) ρ π ↔
    IsConsistentUnder {p ∈ unitSourceInstances α σ |
      ∃ k, ∀ j, j ≠ k → (p.1 j)[id] < (p.1 k)[id]} ρ π := by
  constructor
  · rintro h ν ν' ⟨hI, k, hk⟩
    exact (regretExponent_nonpos_iff hI.1 hI.2.1).1 (h ν ν' hI k hk) ν ν' rfl
  · intro h ν ν' hI k hk
    refine (regretExponent_nonpos_iff hI.1 hI.2.1).2 ?_
    rintro _ _ hp
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    exact h _ _ ⟨hI, k, hk⟩

end Checks

/-- Witness: a constant profile. -/
lemma isRobustnessProfile_const {α σ : Type*} {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsRobustnessProfile fun (_ : α) (_ : σ → ℝ) ↦ b :=
  ⟨fun _ _ _ ↦ hb, fun _ ↦ monotoneOn_const⟩

/-- Exclusion: a requirement that decreases with the drift is not a profile. -/
lemma not_isRobustnessProfile_one_sub {α σ : Type*} [Nonempty α] (i : σ) :
    ¬ IsRobustnessProfile fun (_ : α) (z : σ → ℝ) ↦ 1 - z i := fun h ↦ by
  have := h.monotoneOn (Classical.arbitrary α) (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  norm_num at this

/-! ### The constant -/

/-- The **robust constant** `D_a(c) = (1/𝒦_a) sup_{s ∈ [0, μ⋆]^σ} {1 - β_a(μ⋆ - s) -
∑_i c_i 𝒦_inf(ν'_{a,i}, s_i)}`, `𝒦_a = 𝒦_inf(ν_a, μ⋆)` [INC-P021, def:constant]. On `Θ`, for a
suboptimal arm `a` and `c ≥ 0`, the supremum is over a nonempty bounded set and `0 < 𝒦_a < ∞`
(`le_one_of_mem_robustConstant`, `toReal_dInf_bestMean_pos`). -/
noncomputable def robustConstant [Fintype σ] (β : α → (σ → ℝ) → ℝ) (ν : Kernel α ℝ)
    (ν' : Kernel (α × σ) ℝ) (a : α) (c : σ → ℝ) : ℝ :=
  (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
    sSup ((fun s : σ → ℝ ↦ 1 - β a (fun i ↦ bestMean ν - s i) -
      ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal) '' Set.Icc 0 fun _ ↦ bestMean ν)

section Constant

/-- An explanation `s ∈ [0, μ]^σ` of a level `μ ≤ 1` gives a drift `μ - s` in the box. -/
lemma sub_mem_Icc_of_mem_Icc {σ : Type*} {μ : ℝ} (hμ : μ ≤ 1) {s : σ → ℝ}
    (hs : s ∈ Set.Icc 0 fun _ ↦ μ) : (fun i ↦ μ - s i) ∈ Set.Icc (0 : σ → ℝ) 1 :=
  ⟨fun i ↦ sub_nonneg.2 (hs.2 i), fun i ↦ by
    have := hs.1 i
    simp only [Pi.zero_apply, Pi.one_apply] at this ⊢
    linarith⟩

/-- On `Θ`, `0 < 𝒦_a < ∞` for a suboptimal arm [INC-P021, def:constant]. -/
lemma toReal_dInf_bestMean_pos {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hμ : bestMean ν < 1)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    0 < (dInf unitLaws (ν a) (bestMean ν)).toReal := by
  have := hν.1
  have hP : ν a ∈ unitLaws := ⟨inferInstance, hν.2 a⟩
  refine ENNReal.toReal_pos (ne_of_gt ?_) (BatchedBandits.dInf_unitLaws_ne_top hP hμ)
  have hkl : klBer (ν a)[id] (bestMean ν) ≠ 0 := fun h ↦ ha.ne
    ((klBer_eq_zero_iff (mean_mem_Icc hν a) ⟨(mean_mem_Icc hν a).1.trans ha.le, hμ.le⟩).1 h)
  exact (pos_iff_ne_zero.2 hkl).trans_le (BatchedBandits.klBer_le_dInf_unitLaws hP ha.le)

variable [Fintype σ] {β : α → (σ → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ}

/-- The values in the supremum of `robustConstant` are at most `1`. -/
lemma le_one_of_mem_robustConstant (hβ : IsRobustnessProfile β) (hμ : bestMean ν ≤ 1) (a : α)
    {c : σ → ℝ} (hc : 0 ≤ c) {x : ℝ} (hx : x ∈ (fun s : σ → ℝ ↦
      1 - β a (fun i ↦ bestMean ν - s i) - ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal) ''
        Set.Icc 0 fun _ ↦ bestMean ν) : x ≤ 1 := by
  obtain ⟨s, hs, rfl⟩ := hx
  have h1 := (hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc hμ hs)).1
  have h2 : 0 ≤ ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
  dsimp only
  linarith

/-- Known case [INC-P021, def:constant]: without source data, `D_a(0) = (1 - β_a(0)) / 𝒦_a`. -/
lemma robustConstant_zero (hβ : IsRobustnessProfile β) (h0 : 0 ≤ bestMean ν)
    (hμ : bestMean ν ≤ 1) (a : α) : robustConstant β ν ν' a 0 =
      (1 - β a 0) / (dInf unitLaws (ν a) (bestMean ν)).toReal := by
  rw [robustConstant, div_eq_inv_mul]
  congr 1
  refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ bestMean ν, ⟨fun _ ↦ h0, le_rfl⟩, ?_⟩, ?_⟩
  · simp [Pi.zero_def]
  · rintro _ ⟨s, hs, rfl⟩
    have hz := sub_mem_Icc_of_mem_Icc hμ hs
    have := hβ.monotoneOn a (Set.left_mem_Icc.2 zero_le_one) hz hz.1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    linarith

/-- The constant is at least the value of any explanation `s` of the level `μ⋆`. -/
lemma le_robustConstant (hβ : IsRobustnessProfile β) (hμ : bestMean ν ≤ 1) (a : α) {c : σ → ℝ}
    (hc : 0 ≤ c) {s : σ → ℝ} (hs : s ∈ Set.Icc 0 fun _ ↦ bestMean ν) :
    (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ * (1 - β a (fun i ↦ bestMean ν - s i) -
      ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal) ≤ robustConstant β ν ν' a c :=
  mul_le_mul_of_nonneg_left
    (le_csSup ⟨1, fun _ hx ↦ le_one_of_mem_robustConstant hβ hμ a hc hx⟩ ⟨s, hs, rfl⟩)
    (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- The constant is at most `1/𝒦_a`, that of KL-UCB [INC-P021, sec:main]. -/
lemma robustConstant_le (hβ : IsRobustnessProfile β) (h0 : 0 ≤ bestMean ν) (hμ : bestMean ν ≤ 1)
    (a : α) {c : σ → ℝ} (hc : 0 ≤ c) :
    robustConstant β ν ν' a c ≤ (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ := by
  refine mul_le_of_le_one_right (inv_nonneg.2 ENNReal.toReal_nonneg) (csSup_le ?_ fun x hx ↦
    le_one_of_mem_robustConstant hβ hμ a hc hx)
  exact ⟨_, 0, ⟨le_rfl, fun _ ↦ h0⟩, rfl⟩

end Constant

/-! ### Tight sizes or no jump -/

/-- Case (B) of [INC-P021, ass:regular]: `f` has **no jump at `x` in the coordinate `i`**, that is
`lim_{h → 0} sup |f z - f z'| = 0`, the supremum being over the `z, z'` of the box `[0, 1]^σ` that
differ only in the coordinate `i`, with `z i = x` and `|z' i - z i| ≤ h`. -/
def NoJumpAt {σ : Type*} (f : (σ → ℝ) → ℝ) (i : σ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, ∀ z' ∈ Set.Icc (0 : σ → ℝ) 1,
    (∀ j, j ≠ i → z' j = z j) → z i = x → |z' i - z i| ≤ h → |f z - f z'| ≤ ε

/-- **Tight sizes or no jump** [INC-P021, ass:regular], for the instance `(ν, ν')`, the arm `a`, the
profile `β` and the source strategy `ρ`: for every source `i`, the ratios `N'_{a,i}(T)/log T`,
`T ≥ 2`, are tight (A), or `β_a` has no jump at `(μ⋆ - μ'_{a,i})_+` in the coordinate `i` (B). -/
def IsTightOrNoJump (β : α → (σ → ℝ) → ℝ) (ν : Kernel α ℝ) (ν' : Kernel (α × σ) ℝ)
    (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ) (a : α) : Prop :=
  ∀ i, HasTightRatio ν' ρ (a, i) ∨ NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)

/-- Known case [INC-P021, ass:regular]: a continuous function on the box has no jump. -/
lemma noJumpAt_of_continuousOn {σ : Type*} [Finite σ] {f : (σ → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (i : σ) (x : ℝ) : NoJumpAt f i x := by
  have := Fintype.ofFinite σ
  intro ε hε
  obtain ⟨h, hh, H⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨h, hh, fun z hz z' hz' hne _ hi ↦ ?_⟩
  refine H z hz z' hz' ((dist_pi_le_iff hh.le).2 fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hj
  · rwa [dist_comm]
  · rw [hne j hj, dist_self]
    exact hh.le

/-- Exclusion: a step function of one variable jumps at its step `L ∈ [0, 1)`. -/
lemma not_noJumpAt_step {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    ¬ NoJumpAt (fun z : Fin 1 → ℝ ↦ if z 0 ≤ L then 0 else 1) 0 L := fun H ↦ by
  obtain ⟨h, hh, H⟩ := H (1 / 2) (by norm_num)
  have h0 : 0 < min h (1 - L) := lt_min hh (by linarith [hL.2])
  have h3 := min_le_right h (1 - L)
  have h1 := H (fun _ ↦ L) ⟨fun _ ↦ hL.1, fun _ ↦ hL.2.le⟩ (fun _ ↦ L + min h (1 - L))
    ⟨fun _ ↦ add_nonneg hL.1 h0.le, fun _ ↦ by
      simp only [Pi.one_apply]; linarith⟩ (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)
    rfl (by rw [add_sub_cancel_left, abs_of_pos h0]; exact min_le_left h (1 - L))
  have h2 : ¬ L + min h (1 - L) ≤ L := by linarith
  simp only [le_refl, ite_true, ite_eq_right h2] at h1
  norm_num at h1

end Incognita.TransferBandits
