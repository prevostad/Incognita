/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LaplaceEvidence
public import Incognita.TransferBandits.StructuredModel

/-! # Prior evidence and schedules

The parameters of `Plan-Test-Commit` [INC-P018, def:evidence, def:sched, def:good, def:slow and
def:fixed] (paper `P018-structured-prior-data`): the evidence that the prior data give against each
parameter, and the schedules `T ↦ (w_T, h_T, ρ_T)`.

## Conventions

* The functions of a schedule are defined for every real `T`; only `T ≥ T_0` is constrained.
* The good event is a condition on two sets of stacks, those of the sources and those of the arms,
  so that the condition on the sources can be dropped. The stacks are indexed from `0`.

## Main definitions

* `StructuredModel.sourceEvidence` (the evidence `𝔾_T` of the source data), `IsPriorEvidence`
  ((G1)–(G3), at one horizon).
* `initialPulls` (`n_0`), `cappedPulls`, `Schedule α`, with `Schedule.maxPulls` (`m_T`) and
  `Schedule.slack` (`ξ_T`); `Schedule.constant` (the constant parameters of def:fixed).
* `StructuredModel.IsCellPrecision` (the conclusions of lem:quant), `goodStacks` (`Ω_T`),
  `StructuredModel.IsSlowSchedule`.

## Main statements

* `isPriorEvidence_zero` (witness), `StructuredModel.sourceEvidence_of_sizes_zero` (known case).
* `StructuredModel.IsSlowSchedule.maxPulls_eq` (known case): the consequence stated in (S1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter

open scoped ENNReal Topology

namespace Incognita.TransferBandits

variable {Θ α ι 𝒵 : Type*} [MeasurableSpace α] [MeasurableSpace ι] [MeasurableSpace 𝒵]

/-! ### Prior evidence -/

/-- A **prior evidence** at one horizon [INC-P018, def:evidence], for prior data of law `P ϑ` under
`ϑ`: a function `G z ϑ` in `(-∞, ∞]` with the properties (G1)–(G3). -/
structure IsPriorEvidence (P : Θ → Measure 𝒵) (G : 𝒵 → Θ → EReal) : Prop where
  /-- The evidence is measurable in the prior data. -/
  measurable : ∀ ϑ, Measurable fun z ↦ G z ϑ
  /-- (G1): `E_ϑ[exp (G(ϑ))] ≤ 1`. -/
  lintegral_exp_le : ∀ ϑ, ∫⁻ z, EReal.exp (G z ϑ) ∂(P ϑ) ≤ 1
  /-- (G2): the evidence is bounded below, for each value of the prior data. -/
  iInf_ne_bot : ∀ z, ⨅ ϑ, G z ϑ ≠ ⊥
  /-- (G3): `Θ` is finite, or the evidence reads the prior data through a variable with countably
  many values. -/
  finite_or_countable :
    Finite Θ ∨ ∃ (f : 𝒵 → ℕ) (g : ℕ → Θ → EReal), Measurable f ∧ ∀ z, G z = g (f z)

/-- Witness: no evidence at all is a prior evidence. -/
lemma isPriorEvidence_zero (P : Θ → Measure 𝒵) [∀ ϑ, IsProbabilityMeasure (P ϑ)] :
    IsPriorEvidence P 0 where
  measurable _ := measurable_const
  lintegral_exp_le ϑ := by simp
  iInf_ne_bot z := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (le_iInf fun ϑ ↦ by simp)
  finite_or_countable := Or.inr ⟨fun _ ↦ 0, 0, measurable_const, fun _ ↦ rfl⟩

/-- The **evidence of the source data** `∑_j ℓ'_{j, N'_j ∧ m}(ϑ)` [INC-P018, def:evidence], with the
cells of level `h` and at most `m` observations of each source. -/
noncomputable def StructuredModel.sourceEvidence [Fintype ι] (M : StructuredModel Θ α ι) (h m : ℕ)
    (s : Source ι) (ϑ : Θ) : EReal :=
  ∑ j, laplaceEvidence h (min (sourceCount j s) m) (s.2 j) (M.source ϑ j)

/-- Known case: without source samples, the source data give no evidence. -/
lemma StructuredModel.sourceEvidence_of_sizes_zero [Fintype ι] (M : StructuredModel Θ α ι)
    (h m : ℕ) {s : Source ι} (hs : ∀ j, sourceCount j s = 0) (ϑ : Θ) :
    M.sourceEvidence h m s ϑ = 0 := by
  simp [sourceEvidence, hs]

/-! ### Schedules -/

/-- The number `n_0 = ⌈√(log T)⌉` of the initial pulls of each arm [INC-P018, def:sched]. -/
noncomputable def initialPulls (T : ℝ) : ℕ := ⌈√(Real.log T)⌉₊

/-- The largest number of pulls `min (⌈w log T⌉, ⌊T / K⌋)` of an arm in a plan, for `K` arms and
the factor `w` [INC-P018, def:sched]. -/
noncomputable def cappedPulls (K : ℕ) (w T : ℝ) : ℕ := min ⌈w * Real.log T⌉₊ ⌊T / K⌋₊

/-- A **schedule** [INC-P018, def:sched] for the arms `α`: an integer `T_0 ≥ 3` and, for `T ≥ T_0`,
a real `w_T ≥ 1`, a level `h_T ≥ 1` of the cells and a radius `ρ_T > 0`, with `n_0 ≤ m_T`. -/
structure Schedule (α : Type*) [Fintype α] where
  /-- The first horizon `T_0`. -/
  start : ℕ
  /-- The factor `w_T`. -/
  width : ℝ → ℝ
  /-- The level `h_T` of the cells. -/
  level : ℝ → ℕ
  /-- The radius `ρ_T`. -/
  radius : ℝ → ℝ
  three_le_start : 3 ≤ start
  one_le_width : ∀ T : ℝ, start ≤ T → 1 ≤ width T
  one_le_level : ∀ T : ℝ, start ≤ T → 1 ≤ level T
  radius_pos : ∀ T : ℝ, start ≤ T → 0 < radius T
  initialPulls_le : ∀ T : ℝ, start ≤ T →
    initialPulls T ≤ cappedPulls (Fintype.card α) (width T) T

namespace Schedule

omit [MeasurableSpace α]

variable [Fintype α]

/-- The number `m_T = min (⌈w_T log T⌉, ⌊T / K⌋)` of a schedule [INC-P018, def:sched]. -/
noncomputable def maxPulls (S : Schedule α) (T : ℝ) : ℕ :=
  cappedPulls (Fintype.card α) (S.width T) T

/-- The number `ξ_T = w_T^{-1/2}` of a schedule [INC-P018, def:sched]. -/
noncomputable def slack (S : Schedule α) (T : ℝ) : ℝ := S.width T ^ (-(1 / 2) : ℝ)

/-- For `w ≥ 1`, `n_0 ≤ min (⌈w log T⌉, ⌊T / K⌋)` at every large horizon. -/
lemma exists_initialPulls_le [Nonempty α] {w : ℝ} (hw : 1 ≤ w) :
    {N : ℕ | 3 ≤ N ∧ ∀ T : ℝ, N ≤ T →
      initialPulls T ≤ cappedPulls (Fintype.card α) w T}.Nonempty := by
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / (2 * Fintype.card α)) (by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h1.and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
    ((eventually_ge_atTop (2 * Fintype.card α : ℝ)).and (eventually_ge_atTop 0))))
  refine ⟨max 3 ⌈A⌉₊, le_max_left _ _, fun T hT ↦ ?_⟩
  obtain ⟨ha, hb, hc, hd⟩ := hA T ((Nat.le_ceil A).trans
    ((by exact_mod_cast le_max_right 3 ⌈A⌉₊ : (⌈A⌉₊ : ℝ) ≤ (max 3 ⌈A⌉₊ : ℕ)).trans hT))
  have hs : √(Real.log T) ≤ Real.log T := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  refine le_min (Nat.ceil_mono (hs.trans (le_mul_of_one_le_left (by linarith) hw)))
    (Nat.le_floor ?_)
  rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg hd] at ha
  have h2 : 1 / (2 * (Fintype.card α : ℝ)) * T = T / Fintype.card α / 2 := by field_simp
  have h3 : 2 ≤ T / Fintype.card α := (le_div_iff₀ hK).2 hc
  have := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log T))).le
  rw [initialPulls]
  linarith

/-- The **constant parameters** `w` and `ρ` [INC-P018, def:fixed]: `h_T = 1`, `w_T = w`, `ρ_T = ρ`
and the least integer `T_0 ≥ 3` such that `n_0 ≤ m_T` for every `T ≥ T_0`. This is also the witness
that schedules exist. -/
noncomputable def constant (α : Type*) [Fintype α] [Nonempty α] (w ρ : ℝ) (hw : 1 ≤ w)
    (hρ : 0 < ρ) : Schedule α where
  start := sInf {N : ℕ | 3 ≤ N ∧ ∀ T : ℝ, N ≤ T →
    initialPulls T ≤ cappedPulls (Fintype.card α) w T}
  width _ := w
  level _ := 1
  radius _ := ρ
  three_le_start := (Nat.sInf_mem (exists_initialPulls_le hw)).1
  one_le_width _ _ := hw
  one_le_level _ _ := le_rfl
  radius_pos _ _ := hρ
  initialPulls_le := (Nat.sInf_mem (exists_initialPulls_le hw)).2

end Schedule

/-! ### The good event and the slow schedules -/

/-- The stacks whose frequencies of the cells of level `h`, for every number `n` of observations in
`{n_0, …, m}` and every arm `k`, are at `ℓ₁` distance at most `r` from the law `ν_k^{(h)}`. The
**good event** `Ω_T` [INC-P018, def:good] is this condition for the stacks of the arms and for those
of the sources. -/
def goodStacks (ν : Kernel α ℝ) (h : ℕ) (r : ℝ) (n₀ m : ℕ) : Set (α → ℕ → ℝ) :=
  {X | ∀ n ∈ Set.Icc n₀ m, ∀ k, cellDist (ν k) h (X k) n ≤ r}

/-- A larger radius gives a larger good event. -/
lemma goodStacks_mono (ν : Kernel α ℝ) (h n₀ m : ℕ) {r r' : ℝ} (hr : r ≤ r') :
    goodStacks ν h r n₀ m ⊆ goodStacks ν h r' n₀ m :=
  fun _ hX n hn k ↦ (hX n hn k).trans hr

namespace StructuredModel

variable (M : StructuredModel Θ α ι)

/-- The conclusions (a) and (b) of [INC-P018, lem:quant] for the precision `η`, the level `h` and
the radius `ρ`: laws on the cells that are `ρ`-close to that of `θ'` have almost the divergences of
`θ'`, and parameters with `2ρ`-close laws on the cells have almost the same means and divergences.
The bounds `|x - y| ≤ η` on divergences are written `x ≤ y + η` for all pairs of parameters. -/
structure IsCellPrecision (η : ℝ) (h : ℕ) (ρ : ℝ) : Prop where
  /-- (a) for the arms. -/
  targetKL_le_klDiv : ∀ (k : α) (θ' ϑ : Θ) (p : Measure (Fin (2 ^ h))), IsProbabilityMeasure p →
    ∑ i, |p.real {i} - (cellLaw (M.target θ' k) h).real {i}| ≤ ρ →
      M.targetKL k θ' ϑ ≤ klDiv p (cellLaw (M.target ϑ k) h) + ENNReal.ofReal η
  /-- (a) for the sources. -/
  sourceKL_le_klDiv : ∀ (j : ι) (θ' ϑ : Θ) (p : Measure (Fin (2 ^ h))), IsProbabilityMeasure p →
    ∑ i, |p.real {i} - (cellLaw (M.source θ' j) h).real {i}| ≤ ρ →
      M.sourceKL j θ' ϑ ≤ klDiv p (cellLaw (M.source ϑ j) h) + ENNReal.ofReal η
  /-- (b) for the arms. -/
  target_close : ∀ (k : α) (θ' θ'' : Θ),
    ∑ i, |(cellLaw (M.target θ' k) h).real {i} - (cellLaw (M.target θ'' k) h).real {i}| ≤ 2 * ρ →
      |(M.target θ' k)[id] - (M.target θ'' k)[id]| ≤ η ∧
        ∀ ϑ, M.targetKL k θ' ϑ ≤ M.targetKL k θ'' ϑ + ENNReal.ofReal η
  /-- (b) for the sources. -/
  source_close : ∀ (j : ι) (θ' θ'' : Θ),
    ∑ i, |(cellLaw (M.source θ' j) h).real {i} - (cellLaw (M.source θ'' j) h).real {i}| ≤ 2 * ρ →
      ∀ ϑ, M.sourceKL j θ' ϑ ≤ M.sourceKL j θ'' ϑ + ENNReal.ofReal η

/-- A **slow schedule** [INC-P018, def:slow]: `T_0 ≥ 16`, `w_T → ∞`, and the properties (S1)–(S6)
at all the real horizons `T' ≥ T ≥ T_0`, with `M_T = 2^{h_T}` and `η_T = w_T^{-3}`. -/
structure IsSlowSchedule [Fintype α] (S : Schedule α) : Prop where
  sixteen_le_start : 16 ≤ S.start
  tendsto_width : Tendsto S.width atTop atTop
  /-- (S1), the factor is nondecreasing. -/
  width_mono : ∀ T T' : ℝ, S.start ≤ T → T ≤ T' → S.width T ≤ S.width T'
  /-- (S1), the largest number of pulls is nondecreasing. -/
  maxPulls_mono : ∀ T T' : ℝ, S.start ≤ T → T ≤ T' → S.maxPulls T ≤ S.maxPulls T'
  /-- (S1), first bound on the factor. -/
  width_le_rpow : ∀ T : ℝ, S.start ≤ T → S.width T ≤ Real.log T ^ (1 / 8 : ℝ)
  /-- (S1), second bound on the factor. -/
  width_le_log_log : ∀ T : ℝ, S.start ≤ T → S.width T ≤ Real.log (Real.log T)
  /-- (S1), the pulls are few with respect to the horizon. -/
  card_mul_le_sqrt : ∀ T : ℝ, S.start ≤ T →
    (Fintype.card α : ℝ) * (3 * ⌈S.width T * Real.log T⌉₊ + 1) ≤ √T
  /-- (S2) -/
  isCellPrecision : ∀ T : ℝ, S.start ≤ T →
    M.IsCellPrecision (S.width T ^ 3)⁻¹ (S.level T) (S.radius T)
  /-- (S3) -/
  cells_mul_log_le : ∀ T : ℝ, S.start ≤ T →
    (2 : ℝ) ^ S.level T * Real.log (S.maxPulls T + 1) ≤ Real.log T / S.width T ^ 2
  /-- (S4): the good event has probability at least `1 - (log T)^{-2}` under every parameter. -/
  measure_compl_good_le : ∀ T : ℝ, S.start ≤ T → ∀ θ,
    ((sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
      {x | x.1.2 ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T)
          (S.maxPulls T) ∧
        x.2 ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T)
          (S.maxPulls T)}ᶜ ≤ ENNReal.ofReal (Real.log T ^ 2)⁻¹
  /-- (S5) -/
  maxPulls_le : ∀ T : ℝ, S.start ≤ T → (S.maxPulls T : ℝ) ≤ 2 * S.width T * Real.log T
  /-- (S6) -/
  width_le_add : ∀ T T' : ℝ, S.start ≤ T → T ≤ T' → Real.log T' ≤ Real.log T ^ 2 →
    S.width T' ≤ S.width T + (S.width T ^ 2)⁻¹

/-- Known case, the consequence stated in (S1): `m_T = ⌈w_T log T⌉` for a slow schedule. -/
lemma IsSlowSchedule.maxPulls_eq [Fintype α] [Nonempty α] {M : StructuredModel Θ α ι}
    {S : Schedule α} (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T) :
    S.maxPulls T = ⌈S.width T * Real.log T⌉₊ := by
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hT1 : (16 : ℝ) ≤ T := le_trans (by exact_mod_cast hS.sixteen_le_start) hT
  have h1 := hS.card_mul_le_sqrt T hT
  have h2 : √T ≤ T := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  refine min_eq_left (Nat.le_floor ((le_div_iff₀ hK).2 ?_))
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌈S.width T * Real.log T⌉₊]

end StructuredModel

end Incognita.TransferBandits
