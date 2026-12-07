/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The block-revealing recursion of the two-armed limit game and its minorant scheme

The objects of [INC-P001, Appendix `sec:app-K2`, `sec:K2-lower`] that bound the value `V_2` of the
two-armed limit game from below in exact real arithmetic: the information clock `I^λ`, the Bayes
cost rates `g_1, g_2` of the two-point prior `v = ±d`, the block-revealing recursion `Ψ_{ab}` and
its value `L_ε(d, λ)` (Definition `def:K2-W`), the hat functions `χ_j` of a grid and their Gaussian
smoothings `Γ_s`, the step map `𝒮_{ab}` of the minorant scheme (Definition `def:K2-step`) and the
output of the scheme in exact arithmetic (Definition `def:K2-inf`).

## Conventions

* `ε = 1/n` with `n : ℕ`; lattice indices `a b : ℕ` (the paper's `a, b ≥ 1`); the recursion is
  defined by the number `n + 1 - (a + b)` of diagonals left, so that `Ψ_{ab} = 0` on the diagonal
  `a + b = n + 1` (and, as a junk value, beyond it).
* A Gaussian expectation `E[f(u + sZ)]` is `∫ y, f y ∂gaussianReal u s²`: only the variance
  `s² = I_{a+1,b} - I_{ab}` (or `I_{a,b+1} - I_{ab}`) enters, as a real number made nonnegative by
  `Real.toNNReal` (it lies in `(0, ε]` for `λ > 0`, by the information clock of the paper).
* The grid has step `h > 0`, half-width `u_max`, `N = 2u_max/h` cells and nodes
  `u_j = -u_max + j h`, `j = 0, …, N`; vectors of `ℝ^{N+1}` are `Fin (N + 1) → ℝ`.

## Main definitions

* `TwoArm.infoClock`, `TwoArm.costRate1`, `TwoArm.costRate2`, `TwoArm.latticeClock`,
  `TwoArm.timeLeft`, `TwoArm.revealRec`, `TwoArm.revealValue` (Definition `def:K2-W`).
* `TwoArm.node`, `TwoArm.hat`, `TwoArm.hatKernel` (the hat functions and `Γ_s`),
  `TwoArm.nodeError`, `TwoArm.nodeMin`, `TwoArm.stepMap` (Definition `def:K2-step`).
* `TwoArm.minorantVec`, `TwoArm.minorantOutput` (Definition `def:K2-inf`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal

namespace Incognita.StochasticBandits.TwoArm

/-- The information `I^λ(o) = (o_1 o_2 + λ t(o)/4) / (t(o) + λ)`, `t(o) = o_1 + o_2`, at the
observation point `o = (o_1, o_2)` with prior precision `λ` [INC-P001, Appendix `sec:K2-red`,
Statistics]. -/
noncomputable def infoClock (lam o₁ o₂ : ℝ) : ℝ :=
  (o₁ * o₂ + lam * (o₁ + o₂) / 4) / (o₁ + o₂ + lam)

/-- The Bayes cost rate of arm `1`, `g_1(u, I) = d e^{-2du - 2d²I}` [INC-P001, Appendix
`sec:K2-red`, Bayes cost rates]. -/
noncomputable def costRate1 (d u I : ℝ) : ℝ := d * exp (-2 * d * u - 2 * d ^ 2 * I)

/-- The Bayes cost rate of arm `2`, `g_2(u, I) = d e^{2du - 2d²I}` [INC-P001, Appendix
`sec:K2-red`, Bayes cost rates]. -/
noncomputable def costRate2 (d u I : ℝ) : ℝ := d * exp (2 * d * u - 2 * d ^ 2 * I)

/-- The information `I_{ab} = I^λ(o_{ab})` at the lattice point `o_{ab} = (aε, bε)`, `ε = 1/n`
[INC-P001, Definition `def:K2-W`]. -/
noncomputable def latticeClock (lam : ℝ) (n a b : ℕ) : ℝ :=
  infoClock lam ((a : ℝ) / n) ((b : ℝ) / n)

/-- The time left in the recursion, `T^rem_{ab} = (n + 1 - a - b) ε`, `ε = 1/n` [INC-P001,
Definition `def:K2-W`]. -/
noncomputable def timeLeft (n a b : ℕ) : ℝ := ((n : ℝ) + 1 - a - b) / n

/-- The block-revealing recursion, indexed by the number `r` of diagonals left: `0` when `r = 0`,
and otherwise the minimum over the two arms of the cost of a block of length `ε = 1/n` plus the
Gaussian expectation of the next function, `ε g_l(u, I_{ab}) + E[Ψ_{(a,b)+e_l}(u + s^{(l)}_{ab} Z)]`
with `(s^{(1)}_{ab})² = I_{a+1,b} - I_{ab}` and `(s^{(2)}_{ab})² = I_{a,b+1} - I_{ab}`. -/
noncomputable def revealAux (d lam : ℝ) (n : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _ => 0
  | r + 1, a, b, u =>
    min ((1 / n : ℝ) * costRate1 d u (latticeClock lam n a b) +
        ∫ y, revealAux d lam n r (a + 1) b y ∂gaussianReal u
          (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal)
      ((1 / n : ℝ) * costRate2 d u (latticeClock lam n a b) +
        ∫ y, revealAux d lam n r a (b + 1) y ∂gaussianReal u
          (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal)

/-- The block-revealing recursion `Ψ_{ab} : ℝ → [0, ∞)` of [INC-P001, Definition `def:K2-W`], for
`a, b ≥ 1` with `a + b ≤ n + 1`: `Ψ_{ab} = 0` if `a + b = n + 1`, and otherwise
`Ψ_{ab}(u) = min_{l ∈ {1, 2}} {ε g_l(u, I_{ab}) + E[Ψ_{(a,b)+e_l}(u + s^{(l)}_{ab} Z)]}`, with
`ε = 1/n` and `Z` a standard Gaussian variable. Beyond the diagonal `a + b = n + 1` it is `0` (a
junk value; the paper does not define it there). -/
noncomputable def revealRec (d lam : ℝ) (n a b : ℕ) : ℝ → ℝ :=
  revealAux d lam n (n + 1 - (a + b)) a b

/-- The value `L_ε(d, λ) = E[Ψ_{11}(√I_{11} Z)]` of the block-revealing recursion, `ε = 1/n`
[INC-P001, Definition `def:K2-W`]. -/
noncomputable def revealValue (d lam : ℝ) (n : ℕ) : ℝ :=
  ∫ y, revealRec d lam n 1 1 y ∂gaussianReal 0 (latticeClock lam n 1 1).toNNReal

/-- The node `u_j = -u_max + j h` of the grid of step `h` and half-width `u_max` [INC-P001,
Appendix `sec:K2-scheme`, Hat functions]. -/
noncomputable def node (umax h : ℝ) (j : ℕ) : ℝ := -umax + j * h

/-- The hat function `χ(x) = max(0, 1 - |x|/h)` of half-width `h`; the hat function of the node
`j` is `χ_j(x) = χ(x - u_j)` [INC-P001, Appendix `sec:K2-scheme`, Hat functions]. -/
noncomputable def hat (h x : ℝ) : ℝ := max 0 (1 - |x| / h)

/-- The Gaussian smoothing `Γ_s(x) = E[χ(x + sZ)]` of the hat function, written with the variance
`v = s²`: the integral of `χ` against the Gaussian law of mean `x` and variance `v` [INC-P001,
Appendix `sec:K2-scheme`, Hat functions]. -/
noncomputable def hatKernel (h : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ := ∫ y, hat h y ∂gaussianReal x v

/-- The interpolation error at the node `i`,
`e^{ab}_i = (d³h²/2) T^rem_{ab} e^{-2d² I_{ab}} max_{C ∋ u_i} e^{-2d dist(0, C)}`, where `C` ranges
over the grid cells `[u_j, u_{j+1}]`, `j < N`, that contain `u_i` [INC-P001, Definition
`def:K2-step`]. -/
noncomputable def nodeError (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N a b : ℕ) (i : Fin (N + 1)) : ℝ :=
  d ^ 3 * h ^ 2 / 2 * timeLeft n a b * exp (-2 * d ^ 2 * latticeClock lam n a b) *
    ⨆ j : {j : Fin N // node umax h i ∈ Set.Icc (node umax h j) (node umax h ((j : ℕ) + 1))},
      exp (-2 * d * Metric.infDist 0 (Set.Icc (node umax h j) (node umax h ((j : ℕ) + 1))))

/-- The nodal value `y_i(c', c'')` of the scheme [INC-P001, Definition `def:K2-step`]: the minimum
over the two arms of `ε g_l(u_i, I_{ab}) + ∑_j c_j Γ_{s^{(l)}_{ab}}(u_i - u_j)`, with `c = c'` for
arm `1` and `c = c''` for arm `2`, `ε = 1/n`. -/
noncomputable def nodeMin (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N a b : ℕ)
    (c' c'' : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  min ((1 / n : ℝ) * costRate1 d (node umax h i) (latticeClock lam n a b) +
      ∑ j, c' j * hatKernel h (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal
        (node umax h i - node umax h j))
    ((1 / n : ℝ) * costRate2 d (node umax h i) (latticeClock lam n a b) +
      ∑ j, c'' j * hatKernel h (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal
        (node umax h i - node umax h j))

/-- The step map `𝒮_{ab}(c', c'')` of the minorant scheme [INC-P001, Definition `def:K2-step`]:
`y_i(c', c'') - e^{ab}_i` at an interior node `0 < i < N`, and `min(0, y_i(c', c'') - e^{ab}_i)`
at the two boundary nodes `i ∈ {0, N}`. -/
noncomputable def stepMap (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N a b : ℕ)
    (c' c'' : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ := fun i ↦
  if (i : ℕ) = 0 ∨ (i : ℕ) = N then
    min 0 (nodeMin d lam n umax h N a b c' c'' i - nodeError d lam n umax h N a b i)
  else nodeMin d lam n umax h N a b c' c'' i - nodeError d lam n umax h N a b i

/-- The vectors of the minorant scheme with margin `δ`, indexed by the number `r` of diagonals
left: `0` when `r = 0`, and otherwise, with `y_i = y_i(c^{(a+1,b)}, c^{(a,b+1)}) - δ`, the vector
`y_i - e^{ab}_i` at the interior nodes and `min(0, y_i - e^{ab}_i)` at the boundary nodes. -/
noncomputable def minorantAux (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N : ℕ) (δ : ℝ) :
    ℕ → ℕ → ℕ → Fin (N + 1) → ℝ
  | 0, _, _ => 0
  | r + 1, a, b => fun i ↦
    if (i : ℕ) = 0 ∨ (i : ℕ) = N then
      min 0 (nodeMin d lam n umax h N a b (minorantAux d lam n umax h N δ r (a + 1) b)
        (minorantAux d lam n umax h N δ r a (b + 1)) i - δ - nodeError d lam n umax h N a b i)
    else nodeMin d lam n umax h N a b (minorantAux d lam n umax h N δ r (a + 1) b)
        (minorantAux d lam n umax h N δ r a (b + 1)) i - δ - nodeError d lam n umax h N a b i

/-- The vector `c^{(ab)}` computed by the minorant scheme of [INC-P001, Definition `def:K2-inf`]
in exact arithmetic, with margin `δ`: `c^{(ab)} = 0` if `a + b = n + 1`, and, for
`k = n, n - 1, …, 2` and `a + b = k`, `y_i = y_i(c^{(a+1,b)}, c^{(a,b+1)}) - δ`, then
`c^{(ab)}_i = y_i - e^{ab}_i` for `0 < i < N` and `c^{(ab)}_i = min(0, y_i - e^{ab}_i)` for
`i ∈ {0, N}`. -/
noncomputable def minorantVec (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N : ℕ) (δ : ℝ) (a b : ℕ) :
    Fin (N + 1) → ℝ :=
  minorantAux d lam n umax h N δ (n + 1 - (a + b)) a b

/-- The output `∑_j c^{(11)}_j Γ_{√I_{11}}(u_j) - δ` of the minorant scheme of [INC-P001,
Definition `def:K2-inf`], computed in exact real arithmetic, with margin `δ`. -/
noncomputable def minorantOutput (d lam : ℝ) (n : ℕ) (umax h : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ j, minorantVec d lam n umax h N δ 1 1 j *
    hatKernel h (latticeClock lam n 1 1).toNNReal (node umax h j) - δ

/-! ### Checks (AGENTS.md §6.4) -/

/-- **Known case**: for the flat prior `λ = 0` the information is `I^0(o) = o_1 o_2 / t(o)`, the
statistic `Ī` of [INC-P001, Section `sec:two`]. -/
lemma infoClock_zero (o₁ o₂ : ℝ) : infoClock 0 o₁ o₂ = o₁ * o₂ / (o₁ + o₂) := by
  simp [infoClock]

/-- **Known case**: the recursion vanishes on the last diagonal `a + b = n + 1`. -/
lemma revealRec_of_add_eq (d lam : ℝ) {n a b : ℕ} (hab : a + b = n + 1) :
    revealRec d lam n a b = 0 := by
  funext u
  simp [revealRec, hab, revealAux]

/-- **Known case**: the hat function is `1` at its node. -/
lemma hat_zero (h : ℝ) : hat h 0 = 1 := by
  simp [hat]

/-- **Witness**: the hat function vanishes one step away from its node, for `h > 0`. -/
lemma hat_self {h : ℝ} (hh : 0 < h) : hat h h = 0 := by
  simp [hat, abs_of_pos hh, div_self hh.ne']

/-- **Known case**: the vectors of the scheme with margin `δ = 0` vanish on the last diagonal. -/
lemma minorantVec_of_add_eq (d lam : ℝ) (umax h : ℝ) {n N a b : ℕ} (δ : ℝ)
    (hab : a + b = n + 1) : minorantVec d lam n umax h N δ a b = 0 := by
  simp [minorantVec, hab, minorantAux]

/-- **Known case**: with margin `δ = 0`, the vectors computed by the scheme of Definition
`def:K2-inf` are the images of the next ones by the step map of Definition `def:K2-step`; so they
form a certificate in the sense of Lemma `lem:K2-step`(b). -/
lemma minorantVec_zero_eq_stepMap (d lam : ℝ) (umax h : ℝ) {n N a b : ℕ} (hab : a + b ≤ n) :
    minorantVec d lam n umax h N 0 a b =
      stepMap d lam n umax h N a b (minorantVec d lam n umax h N 0 (a + 1) b)
        (minorantVec d lam n umax h N 0 a (b + 1)) := by
  have h1 : n + 1 - (a + b) = n + 1 - (a + 1 + b) + 1 := by omega
  have h2 : n + 1 - (a + (b + 1)) = n + 1 - (a + 1 + b) := by omega
  funext i
  simp only [minorantVec, h1, h2, minorantAux, stepMap, sub_zero]

end Incognita.StochasticBandits.TwoArm
