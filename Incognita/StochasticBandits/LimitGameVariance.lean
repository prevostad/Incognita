/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrongChecks

/-! # Batched policies with path-continuous rules, and their risk with variances

The objects of [INC-P001, Definition `def:u-batched`]. The paper's batched policy
`π = (m, (t_j), (F_j))` of Appendix `sec:app-upper`, with Borel rules
`F_j : [0, 1] × C([0, t_{j-1}], ℝ^K) → 𝒮_K` fed with `U` and the observed path on `[0, t_{j-1}]`,
is a discrete policy of [INC-P001, Definition `def:g-pol`(a)], `LimitGame.DiscretePolicy α`
(0-based: the rule of the cell `[t_i, t_{i+1}]` is `rule i`, fed with the observed path stopped at
`t_i`).

## Main definitions

* `DiscretePolicy.IsPathContinuous`: the policy is *continuous* in the sense of `def:u-batched`:
  for every `u ∈ [0, 1]`, each rule is continuous in the observed path for the uniform norm.
* `varDrift α h v y`: the paths `Y_k(s) = h_k s + √v_k y_k(s)`.
* `DiscretePolicy.riskVar π P U Y h v`: the risk with variances
  `r(π, h; v) = 𝔼[∑_k (max_i h_i - h_k) τ_k(1)]`, the policy run on `varDrift α h v Y`.

## Main statements (checks)

* `varDrift_one`, `DiscretePolicy.riskVar_one` (known case: `r(π, h; 𝟙) = r(π, h)`, the risk of
  `def:g-pol`, as the paper defines `r(π, h) := r(π, h; 𝟙)`); `DiscretePolicy.riskVar_zero`
  (known case: `r(π, 0; v) = 0`).
* `DiscretePolicy.isPathContinuous_constant` (witness).
* `DiscretePolicy.IsBatchedContinuous.isPathContinuous` (relation: a batched policy with
  continuous rules in the grid values is continuous in the path); `scaledDriftPath_eq_varDrift`
  (relation: the paths of `lem:g-disc` are `varDrift` with drifts `b_k h_k` and variances `b_k`).
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

namespace DiscretePolicy

variable (π : DiscretePolicy α)

/-- A **continuous** batched policy [INC-P001, Definition `def:u-batched`]: for every cell `i` and
every `u ∈ [0, 1]`, the rule `F_i(u, ·)` is continuous in the observed path on `[0, t_i]` for the
uniform norm. The rule `π.rule i` is fed the observed path stopped at `t_i`, `x ∘ min(·, t_i)`, so
the paper's `x ↦ F_i(u, x)` on `C([0, t_i], ℝ^α)` is `x ↦ π.rule i (u, x ∘ min(·, t_i))` on
`C([0, 1], ℝ^α)` (restricting to `[0, t_i]` and extending by the constant `x(t_i)` are continuous
for the uniform norms). `C([0, 1], ℝ^α)` has the compact-open topology, the topology of the uniform
norm on the compact `[0, 1]`. -/
def IsPathContinuous : Prop :=
  ∀ i : Fin π.grid.m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    Continuous fun x : C(I, α → ℝ) ↦
      π.rule i (u, x.comp ⟨fun s ↦ min s (π.grid.t i.castSucc), by fun_prop⟩)

/-- **Witness**: the constant policy of `DiscretePolicy.constant` is continuous. -/
lemma isPathContinuous_constant [Nonempty α] : (constant : DiscretePolicy α).IsPathContinuous :=
  fun _ _ _ ↦ continuous_const

/-- **Relation** with `IsBatchedContinuous` [INC-P001, Definition `def:u-batched`: "a rule that
reads only the values `x(t_1), …, x(t_{j-1})` … is continuous as soon as it is continuous in these
values"]: a batched policy with continuous rules `f_i` is continuous in the observed path, since
the stopped path `x ∘ min(·, t_i)` takes the value `x(t_{j+1})` at `t_{j+1}` for `j < i`. -/
lemma IsBatchedContinuous.isPathContinuous {π : DiscretePolicy α} (hπ : π.IsBatchedContinuous) :
    π.IsPathContinuous := by
  intro i u _
  obtain ⟨f, hf, hrule⟩ := hπ i
  simp_rw [hrule]
  have hmin : ∀ j : Fin i, min (π.grid.t ⟨j + 1, by omega⟩) (π.grid.t i.castSucc) =
      π.grid.t ⟨j + 1, by omega⟩ := fun j ↦
    min_eq_left (π.grid.strictMono.monotone (Fin.mk_le_mk.mpr (by simp)))
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hmin]
  exact hf.comp (continuous_const.prodMk
    (continuous_pi fun j ↦ continuous_eval_const _))

end DiscretePolicy

variable (α) in
/-- The paths `Y_k(s) = h_k s + √v_k y_k(s)` of [INC-P001, Definition `def:u-batched`], from paths
`y_k`. If the `y_k` are independent standard Brownian motions, `Y_k` is a Brownian motion with
drift `h_k` and variance `v_k`. Defined for every `v`; the statements take `v ≥ 0`. -/
noncomputable def varDrift (h v : α → ℝ) (y : α → C(ℝ≥0, ℝ)) : α → C(ℝ≥0, ℝ) :=
  fun k ↦ ⟨fun s ↦ h k * s + √(v k) * y k s, by fun_prop⟩

omit [Fintype α] in
/-- **Known case**: with unit variances, `varDrift` is the drift of `def:g-pol`. -/
lemma varDrift_one (h : α → ℝ) (y : α → C(ℝ≥0, ℝ)) : varDrift α h 1 y = drift α h y := by
  ext k s
  simp [varDrift, drift]

omit [Fintype α] in
/-- **Relation** with `scaledDriftPath`: on `[0, 1]`, the path `b_k h_k s + √b_k y_k(s)` of
`lem:g-disc` is `varDrift` with drifts `b_k h_k` and variances `b_k`. -/
lemma scaledDriftPath_eq_varDrift (h b : α → ℝ) (y : α → C(ℝ≥0, ℝ)) (s : I) (k : α) :
    scaledDriftPath h b y s k = varDrift α (b * h) b y k ⟨s, s.property.1⟩ :=
  rfl

namespace DiscretePolicy

variable (π : DiscretePolicy α)

/-- The **risk with variances** `r(π, h; v) = 𝔼[∑_k (max_i h_i - h_k) τ_k(1)]` [INC-P001, Definition
`def:u-batched`], on a strong model `(P, U, Y)`: the policy is run with the randomization `U` on the
paths `Y_k(s) = h_k s + √v_k W_k(s)` (`varDrift α h v Y`, with the model's independent standard
Brownian motions `W_k = Y_k`), and `τ` is its allocation. In `ℝ≥0∞` (the integrand is
nonnegative). -/
noncomputable def riskVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (h v : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (loss α h (π.run (U ω) (varDrift α h v (Y ω)))) ∂P

/-- **Known case**: `r(π, h; 𝟙)` is the risk `r(π, h)` of `def:g-pol`, as in the paper
(`r(π, h) := r(π, h; 𝟙)`). -/
lemma riskVar_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (h : α → ℝ) : π.riskVar P U Y h 1 = π.risk P U Y h := by
  simp [riskVar, risk, varDrift_one]

/-- **Known case**: the risk in the instance `h = 0`, where every arm is optimal, is `0`. -/
lemma riskVar_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (v : α → ℝ) : π.riskVar P U Y 0 v = 0 := by
  simp [riskVar, loss]

end DiscretePolicy

end Incognita.StochasticBandits.LimitGame
