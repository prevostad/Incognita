/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import LMLExplore.Analysis.Convex.Simplex
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The strong model of the limit game: discrete and batched policies

The objects of [INC-P001, Definition `def:g-pol`] and the batched value `V^♭(H)` of [INC-P001,
Definition `def:batched`].

The paper's strong model is the space `[0,1] × C([0,∞), ℝ)^K` with the measures
`ℙ_h = Leb ⊗ ⨂_k 𝕎_{h_k}`, where `𝕎_c` is the law of a Brownian motion with drift `c`. Mathlib does
not construct the Wiener measure, so the strong model is any probability space `(Ω, P)` carrying a
uniform variable `U` on `[0, 1]` and independent standard Brownian motions `Y_k`, `k ∈ α`,
independent of `U` (`IsStrongModel`): the law of `(U, Y)` is then `ℙ_0`, and the law of
`(U, (h_k s + Y_k(s))_{s,k})` is `ℙ_h` (`drift`). Every quantity of the paper is a function of the
law of `(U, Y)`, so it is the same on every strong model.

## Main definitions

* `TimeGrid`: a grid `0 = t_0 < t_1 < ⋯ < t_m = 1` of decision times.
* `DiscretePolicy α`: a discrete policy, a grid and Borel rules `F_i` with values in the simplex.
  The rule `F_i` reads `U` and the observed path on `[0, t_i]`; here it is a Borel map on
  `ℝ × C([0,1], ℝ^α)`, fed with the observed path stopped at `t_i`.
* `DiscretePolicy.run π u y`: the pair `(X, τ)` that the policy produces from the randomization `u`
  and the paths `y` of the arms, by the paper's recursion.
* `DiscretePolicy.law π P U Y`: `Q^π`, the law of `(X, τ)` under `ℙ_0`.
* `DiscretePolicy.risk π P U Y h`: `r(π, h) = 𝔼_h[∑_k (max_i h_i - h_k) τ_k(1)]`, in `ℝ≥0∞`.
* `DiscretePolicy.IsBatched`, `DiscretePolicy.IsBatchedContinuous`: batched policies, and those
  with continuous rules (the discrete policies with continuous rules of `def:g-pol`(c) appear in
  no statement of the paper).
* `batchedValueOn α P U Y H`: `V^♭(H)`.
* `restartPath`, `TimeGrid.cellPath`, `scaledDriftPath`: the restarted arm paths `Y^{(i)}_k`,
  the cell path `c_i`, and the scaled paths whose law is `γ_h(b, ·)` [INC-P001, Lemma
  `lem:g-disc`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

/-- A **grid of decision times** `0 = t_0 < t_1 < ⋯ < t_m = 1` in `[0, 1]` [INC-P001, Definition
`def:g-pol`]. Since `t_0 = 0 < t_m = 1`, a grid has `m ≥ 1` cells. -/
structure TimeGrid where
  /-- The number `m` of cells. -/
  m : ℕ
  /-- The decision times `t_0, …, t_m`. -/
  t : Fin (m + 1) → I
  t_zero : t 0 = 0
  t_last : t (Fin.last m) = 1
  strictMono : StrictMono t

namespace TimeGrid

variable (g : TimeGrid)

/-- The decision time `t_j` as a real number, extended by `t_j = 1` for `j > m`. -/
def time (j : ℕ) : ℝ := g.t ⟨min j g.m, by omega⟩

/-- The time spent in the cell `[t_j, t_{j+1}]` up to time `s`:
`max t_j (min s t_{j+1}) - t_j`, which is `0` before the cell, `s - t_j` in it, and
`t_{j+1} - t_j` after it. -/
def cellTime (j : ℕ) (s : ℝ) : ℝ := max (g.time j) (min s (g.time (j + 1))) - g.time j

/-- The uniform grid `(j / n)_{j ≤ n}`, for `n ≥ 1`. -/
noncomputable def uniform (n : ℕ) (hn : 0 < n) : TimeGrid where
  m := n
  t j := ⟨(j : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) (Nat.cast_nonneg _)⟩
  t_zero := by ext; simp
  t_last := by ext; simp [(Nat.cast_pos.mpr hn).ne']
  strictMono i j hij := by
    change (i : ℝ) / n < (j : ℝ) / n
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (Nat.cast_pos.mpr hn)

/-- The **cell path** `c_i = (x(t_i + s (t_{i+1} - t_i)) - x(t_i))_{s ∈ [0, 1]}` of a path `x` on
the cell `[t_i, t_{i+1}]` of a grid [INC-P001, Lemma `lem:g-disc`]. The argument lies in `[0, 1]`
since it is a convex combination of `t_i` and `t_{i+1}`; `Set.projIcc` only makes it typecheck. -/
noncomputable def cellPath {α : Type*} (i : Fin g.m) (x : C(I, α → ℝ)) : C(I, α → ℝ) :=
  ⟨fun s ↦ x (Set.projIcc 0 1 zero_le_one
      ((g.t i.castSucc : ℝ) + s * ((g.t i.succ : ℝ) - g.t i.castSucc))) - x (g.t i.castSucc),
    by fun_prop⟩

end TimeGrid

variable (α : Type*) [Fintype α]

/-- A **discrete policy** [INC-P001, Definition `def:g-pol`(a)]: a grid `0 = t_0 < ⋯ < t_m = 1` and,
for each cell `i < m`, a Borel rule `F_i` with values in the simplex `Δ = {p ∈ [0,1]^α : ∑ p = 1}`
(LMLExplore's `simplex`).

The paper's `F_i` is a Borel map on `[0, 1] × C([0, t_i], ℝ^K)`; here `rule i` is a Borel map on
`ℝ × C([0, 1], ℝ^α)`, and the policy feeds it the observed path stopped at `t_i`
(`DiscretePolicy.run`). The two give the same policies: a paper's rule is
`rule i (u, x) = F_i(u, x|_{[0, t_i]})` (restriction is continuous), and a `rule i` gives
`F_i(u, x) = rule i (u, x̄)` with `x̄` the extension of `x` by the constant `x(t_i)` (continuous);
the values of `u` outside `[0, 1]` are never used. -/
structure DiscretePolicy where
  /-- The grid of decision times. -/
  grid : TimeGrid
  /-- The rule `F_i` of the cell `[t_i, t_{i+1}]`, applied to `(U, X stopped at t_i)`. -/
  rule : Fin grid.m → ℝ × C(I, α → ℝ) → α → ℝ
  measurable_rule : ∀ i, Measurable (rule i)
  rule_mem : ∀ i z, rule i z ∈ LMLExplore.simplex α

/-- The paths `s ↦ h_k s + y_k(s)` of Brownian motions with drifts `h_k`, from paths `y_k`. If the
`y_k` are independent standard Brownian motions, these have the law `⨂_k 𝕎_{h_k}` of the paper
[INC-P001, Definition `def:g-pol`]. -/
def drift (h : α → ℝ) (y : α → C(ℝ≥0, ℝ)) : α → C(ℝ≥0, ℝ) :=
  fun k ↦ ⟨fun s ↦ h k * s + y k s, by fun_prop⟩

/-- A **strong model** [INC-P001, Definition `def:g-pol`]: a probability `P` on a space `Ω`, a
variable `U` uniform on `[0, 1]`, and paths `Y_k ∈ C([0, ∞), ℝ)`, `k ∈ α`, that are independent
standard Brownian motions (Mathlib's `IsPreBrownianReal`, with continuous paths), independent of
`U`. The law of `(U, Y)` under `P` is the paper's `ℙ_0 = Leb ⊗ 𝕎_0^{⊗α}`, and the law of
`(U, drift α h Y)` is `ℙ_h`. -/
structure IsStrongModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_U : Measurable U
  measurable_Y : Measurable Y
  uniform : pdf.IsUniform U (Set.Icc 0 1) P
  brownian : ∀ k, IsPreBrownianReal (fun s ω ↦ Y ω k s) P
  iIndep : iIndepFun (fun k ω ↦ Y ω k) P
  indep : IndepFun U Y P

namespace DiscretePolicy

variable {α} (π : DiscretePolicy α)

/-- The allocation `∑_{j < n} (time spent in cell j up to s) • q_j` produced by the proportions
`q_0, …, q_{n-1}` of the first `n` cells. With all `m` proportions it is the paper's
`τ(t) = τ(t_i) + (t - t_i) p_i` on `[t_i, t_{i+1}]`; with the first `n` only, it is `τ` stopped at
`t_n`. -/
def allocFrom (q : ℕ → α → ℝ) (n : ℕ) (s : ℝ) : α → ℝ :=
  ∑ j ∈ Finset.range n, π.grid.cellTime j s • q j

lemma continuous_allocFrom (q : ℕ → α → ℝ) (n : ℕ) : Continuous (π.allocFrom q n) := by
  unfold allocFrom TimeGrid.cellTime
  fun_prop

/-- The observed path `X_k(s) = y_k(τ_k(s))`, `s ∈ [0, 1]`, for the allocation `allocFrom q n`
(the own time `τ_k(s)` is nonnegative for proportions in the simplex; `Real.toNNReal` only makes
the composition typecheck). -/
def obsFrom (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ) (n : ℕ) : C(I, α → ℝ) :=
  ⟨fun s k ↦ y k (Real.toNNReal (π.allocFrom q n s k)), by
    have h := π.continuous_allocFrom q n
    refine continuous_pi fun k ↦ (y k).continuous.comp ?_
    exact continuous_real_toNNReal.comp
      ((continuous_apply k).comp (h.comp continuous_subtype_val))⟩

/-- The proportions `p_0, …, p_{n-1}` of the first `n` cells (and `0` after them), by the paper's
recursion: `p_i = F_i(u, X stopped at t_i)`, where `X` stopped at `t_i` is the observed path of
the proportions `p_0, …, p_{i-1}`. -/
def propsUpTo (u : ℝ) (y : α → C(ℝ≥0, ℝ)) : ℕ → ℕ → α → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun j ↦
    if j = n then
      (if h : n < π.grid.m then π.rule ⟨n, h⟩ (u, π.obsFrom y (propsUpTo u y n) n) else 0)
    else propsUpTo u y n j

/-- The proportions `p_i` of the policy, `i < m` (and `0` for `i ≥ m`). -/
def props (u : ℝ) (y : α → C(ℝ≥0, ℝ)) : ℕ → α → ℝ := π.propsUpTo u y π.grid.m

/-- The **allocation** `τ` of the policy run with the randomization `u` on the paths `y` [INC-P001,
Definition `def:g-pol`(a)]: `τ(0) = 0` and `τ(t) = τ(t_i) + (t - t_i) p_i` on `[t_i, t_{i+1}]`. -/
def alloc (u : ℝ) (y : α → C(ℝ≥0, ℝ)) : C(I, α → ℝ) :=
  ⟨fun s ↦ π.allocFrom (π.props u y) π.grid.m s,
    (π.continuous_allocFrom _ _).comp continuous_subtype_val⟩

/-- The **observed path** `X_k(t) = y_k(τ_k(t))` of the policy [INC-P001, Definition
`def:g-pol`(a)]. -/
def obs (u : ℝ) (y : α → C(ℝ≥0, ℝ)) : C(I, α → ℝ) := π.obsFrom y (π.props u y) π.grid.m

/-- The pair `(X, τ) ∈ Ω` produced by the policy from the randomization `u` and the paths `y`. -/
def run (u : ℝ) (y : α → C(ℝ≥0, ℝ)) : Omega α := (π.obs u y, π.alloc u y)

/-- The **law** `Q^π` of `(X, τ)` under `ℙ_0` [INC-P001, Definition `def:g-pol`(a)], on a strong
model `(P, U, Y)`. -/
noncomputable def law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) : Measure (Omega α) :=
  P.map fun ω ↦ π.run (U ω) (Y ω)

variable [DecidableEq α]

/-- The **risk** `r(π, h) = 𝔼_h[∑_k (max_i h_i - h_k) τ_k(1)]` of the policy in the instance `h`
[INC-P001, Definition `def:g-pol`(a)], on a strong model `(P, U, Y)`: the policy is run on the
drifted paths `drift α h Y`, whose law is `ℙ_h`. In `ℝ≥0∞` (the integrand is nonnegative). -/
noncomputable def risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (h : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (loss α h (π.run (U ω) (drift α h (Y ω)))) ∂P

omit [DecidableEq α]

/-- A **batched policy** [INC-P001, Definition `def:g-pol`(b)]: each rule reads only `u` and the
values `x(t_1), …, x(t_i)` of the observed path, through a Borel map
`f_i : ℝ × (ℝ^α)^i → ℝ^α`. -/
def IsBatched : Prop :=
  ∀ i : Fin π.grid.m, ∃ f : ℝ × (Fin i → α → ℝ) → α → ℝ, Measurable f ∧
    ∀ u x, π.rule i (u, x) = f (u, fun j ↦ x (π.grid.t ⟨j + 1, by omega⟩))

/-- A **batched policy with continuous rules** [INC-P001, Definition `def:g-pol`(b), (c)]: each
rule is `F_i(u, x) = f_i(u, x(t_1), …, x(t_i))` for a continuous `f_i`. -/
def IsBatchedContinuous : Prop :=
  ∀ i : Fin π.grid.m, ∃ f : ℝ × (Fin i → α → ℝ) → α → ℝ, Continuous f ∧
    ∀ u x, π.rule i (u, x) = f (u, fun j ↦ x (π.grid.t ⟨j + 1, by omega⟩))

end DiscretePolicy

variable [DecidableEq α]

/-- The **batched value** `V^♭(H) = inf {sup_{h ∈ H} r(π, h) : π batched}` [INC-P001, Definition
`def:batched`], on a strong model `(P, U, Y)`, in `ℝ≥0∞`. -/
noncomputable def batchedValueOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (H : Set (α → ℝ)) : ℝ≥0∞ :=
  ⨅ (π : DiscretePolicy α) (_ : π.IsBatched), ⨆ h ∈ H, π.risk P U Y h

omit [Fintype α] [DecidableEq α] in
/-- The path `s ↦ y(a + s) - y(a)`, `y` restarted at the time `a` (the paper's `Y^{(i)}_k` for
`a = τ_k(t_i)`) [INC-P001, Lemma `lem:g-disc`]. -/
def restartPath (a : ℝ≥0) (y : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun s ↦ y (a + s) - y a, by fun_prop⟩

omit [Fintype α] [DecidableEq α] in
/-- The path `(b_k h_k s + √b_k y_k(s))_{s ∈ [0, 1], k ∈ α}`: when the `y_k` are independent
standard Brownian motions, its law is the paper's `γ_h(b, ·)` [INC-P001, Lemma `lem:g-disc`]. -/
noncomputable def scaledDriftPath {α : Type*} (h b : α → ℝ) (y : α → C(ℝ≥0, ℝ)) : C(I, α → ℝ) :=
  ⟨fun s k ↦ b k * h k * s + √(b k) * y k ⟨s, s.property.1⟩, by
    refine continuous_pi fun k ↦ ?_
    have : Continuous fun s : I ↦ (⟨s, s.property.1⟩ : ℝ≥0) := by fun_prop
    exact (continuous_const.mul continuous_subtype_val).add
      (continuous_const.mul ((y k).continuous.comp this))⟩

end Incognita.StochasticBandits.LimitGame
