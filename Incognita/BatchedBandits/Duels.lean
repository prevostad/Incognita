/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # Chains of duels

A sequential learner for two arms (a box) is run many times, for `T` rounds each, on the unread
rewards of two arms: these runs are the duels of [INC-P019, Definitions `def:params` and
`def:duel`], and a sequence of duels on disjoint samples is a chain.

## Conventions

* The stack of an arm is a sequence `x : ℕ → ℝ`: `x i` is the reward of its `(i + 1)`-th pull (the
  paper's `X_{c,i+1}`), as in `Incognita.BatchedBandits.StackEvents`.
* A duel is a run of the box in LML's array model (`Bandits.ArrayModel`): its seeds are a sequence
  `ℕ → [0, 1]` (the "independent uniform variables" that the paper's `U_{j,c,d,κ}` contains), and
  the arm `0` (the paper's arm `1`) reads the first stack, the arm `1` the second one.
* Duels are numbered from `0`: the duel `κ` is the paper's duel `κ + 1`.

## Main definitions

* `Lift.beta`, `Lift.duelLength`, `Lift.eta`, `Lift.numDuels`, `Lift.numMeanDuels`,
  `Lift.maxSamples`: the parameters `β_j, T_j, η_j, m_j, J_j, V_j`.
* `duelArray`, `duelCost`: the rewards read by a duel, and the number of pulls of the first arm.
* `chainRead`, `chainCost`, `chainVerdict`: the numbers of rewards read by the first duels of a
  chain, the variables `Ξ_κ` and `Z_κ`.

## Main statements

* `chainRead_fst`, `chainRead_fst_add_snd`: `n` duels read `∑ Ξ_κ` rewards of the first stack, and
  `n T` rewards in all [INC-P019, Lemma `lem:chain`(ii)].
* `measurable_chainCost`, `measurable_chainVerdict`: the chains are measurable functions of the
  seeds and of the stacks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset

namespace Incognita.BatchedBandits

/-! ### The parameters -/

namespace Lift

/-- The parameter `β_j = β₀ + log j / 16` [INC-P019, Definition `def:params`]; the paper takes
`β₀ ≥ 1` and `j ≥ 1`. -/
noncomputable def beta (β₀ : ℝ) (j : ℕ) : ℝ := β₀ + Real.log j / 16

/-- The length `T_j = ⌈e^{β_j}⌉` of a duel of level `j` [INC-P019, Definition `def:params`]. -/
noncomputable def duelLength (β₀ : ℝ) (j : ℕ) : ℕ := ⌈Real.exp (beta β₀ j)⌉₊

/-- The margin `η_j = β_j^{-1/2}` [INC-P019, Definition `def:params`]. -/
noncomputable def eta (β₀ : ℝ) (j : ℕ) : ℝ := beta β₀ j ^ (-(1 / 2 : ℝ))

/-- The number `m_j = ⌈(1 + 2 η_j) j / β_j⌉` of duels of a test of level `j`
[INC-P019, Definition `def:params`]. -/
noncomputable def numDuels (β₀ : ℝ) (j : ℕ) : ℕ := ⌈(1 + 2 * eta β₀ j) * (j / beta β₀ j)⌉₊

/-- The number `J_j = ⌈√j⌉` of duels used to estimate the mean cost of a duel
[INC-P019, Definition `def:params`]. -/
noncomputable def numMeanDuels (j : ℕ) : ℕ := ⌈√(j : ℝ)⌉₊

/-- The number `V_j = 4 m_j T_j` of samples that suffices for every test of level `j`
[INC-P019, Definition `def:params`]. -/
noncomputable def maxSamples (β₀ : ℝ) (j : ℕ) : ℕ := 4 * numDuels β₀ j * duelLength β₀ j

/-- **Known case** ("`T_j ≥ 3`", [INC-P019, Lemma `lem:params`]). -/
lemma three_le_duelLength {β₀ : ℝ} (hβ : 1 ≤ β₀) (j : ℕ) : 3 ≤ duelLength β₀ j := by
  have h1 : 1 ≤ beta β₀ j := by
    have := Real.log_natCast_nonneg j
    unfold beta
    linarith
  have h2 : (2 : ℝ) < Real.exp (beta β₀ j) := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    have := Real.exp_le_exp.mpr h1
    linarith
  exact Nat.lt_ceil.mpr (by exact_mod_cast h2)

/-- **Known case**: at the level `1`, `β_1 = β₀`, `T_1 = ⌈e^{β₀}⌉` and `J_1 = 1`. -/
lemma parameters_one (β₀ : ℝ) :
    beta β₀ 1 = β₀ ∧ duelLength β₀ 1 = ⌈Real.exp β₀⌉₊ ∧ numMeanDuels 1 = 1 := by
  simp [beta, duelLength, numMeanDuels]

end Lift

/-! ### Duels and chains -/

/-- The rewards that a duel reads when `p = (p₁, p₂)` rewards of the stacks `x` and `y` are already
read: the `(i + 1)`-th pull of the arm `0` returns `x (p₁ + i)`, that of the arm `1` returns
`y (p₂ + i)`. -/
def duelArray (x y : ℕ → ℝ) (p : ℕ × ℕ) : ℕ → Fin 2 → ℝ := fun i ↦ ![x (p.1 + i), y (p.2 + i)]

/-- The **cost of a duel**: the number of pulls of the arm `0` (the paper's arm `1`) when `box`
plays `T` rounds with the seeds `v` on the unread rewards `duelArray x y p` [INC-P019, Definition
`def:duel`]. -/
noncomputable def duelCost (box : Algorithm Unit (Fin 2) ℝ) (T : ℕ) (v : ℕ → unitInterval)
    (x y : ℕ → ℝ) (p : ℕ × ℕ) : ℕ :=
  pullCount' T (ArrayModel.hist box (v, duelArray x y p) T) 0

section Chain

variable (box : Algorithm Unit (Fin 2) ℝ) (T : ℕ) (w : ℕ → ℕ → unitInterval) (x y : ℕ → ℝ)

/-- The numbers of rewards of the stacks `x` and `y` read by the duels `0, …, n - 1` of a **chain**
of duels of length `T`, with the seeds `w κ` for the duel `κ` [INC-P019, Definition `def:duel`]:
each duel starts at the first unread reward of each stack. -/
noncomputable def chainRead : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | κ + 1 =>
    ((chainRead κ).1 + duelCost box T (w κ) x y (chainRead κ),
      (chainRead κ).2 + (T - duelCost box T (w κ) x y (chainRead κ)))

/-- The variable `Ξ_{κ+1}` of a chain [INC-P019, Definition `def:duel`]: the number of pulls of the
first arm in the duel `κ`. -/
noncomputable def chainCost (κ : ℕ) : ℕ := duelCost box T (w κ) x y (chainRead box T w x y κ)

/-- The verdict `Z_{κ+1} = 𝟙(Ξ_{κ+1} ≤ T / 2)`, "the first arm is worse than the second one", of the
duel `κ` of a chain [INC-P019, Definition `def:duel`]. -/
noncomputable def chainVerdict (κ : ℕ) : ℕ :=
  if (chainCost box T w x y κ : ℝ) ≤ T / 2 then 1 else 0

lemma duelCost_le (v : ℕ → unitInterval) (p : ℕ × ℕ) : duelCost box T v x y p ≤ T := by
  simpa [duelCost, pullCount'] using
    card_filter_le (univ : Finset (Fin T)) fun s ↦
      ((ArrayModel.hist box (v, duelArray x y p) T) s).action = 0

/-- **Known case** [INC-P019, Lemma `lem:chain`(ii)]: `n` duels read `∑_{κ < n} Ξ_{κ+1}` rewards of
the first stack. -/
lemma chainRead_fst (n : ℕ) :
    (chainRead box T w x y n).1 = ∑ κ ∈ range n, chainCost box T w x y κ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- **Known case** [INC-P019, Lemma `lem:chain`(ii)]: `n` duels read `n T` rewards in all. -/
lemma chainRead_fst_add_snd (n : ℕ) :
    (chainRead box T w x y n).1 + (chainRead box T w x y n).2 = n * T := by
  induction n with
  | zero => simp [chainRead]
  | succ n ih =>
    have := duelCost_le box T x y (w n) (chainRead box T w x y n)
    rw [add_one_mul, ← ih]
    simp only [chainRead]
    omega

end Chain

/-! ### Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {box : Algorithm Unit (Fin 2) ℝ} {T : ℕ}
  {w : Ω → ℕ → ℕ → unitInterval} {x y : Ω → ℕ → ℝ}

lemma measurable_duelCost {v : Ω → ℕ → unitInterval} (hv : Measurable v) (hx : Measurable x)
    (hy : Measurable y) (p : ℕ × ℕ) :
    Measurable fun ω ↦ duelCost box T (v ω) (x ω) (y ω) p := by
  refine (measurable_pullCount' T 0).comp ((ArrayModel.measurable_hist box T).comp
    (hv.prodMk (Measurable.of_eval fun i ↦ Measurable.of_eval fun a ↦ ?_)))
  fin_cases a
  · exact (measurable_pi_apply (p.1 + i)).comp hx
  · exact (measurable_pi_apply (p.2 + i)).comp hy

lemma measurable_chainRead (hw : ∀ κ, Measurable fun ω ↦ w ω κ) (hx : Measurable x)
    (hy : Measurable y) (n : ℕ) :
    Measurable fun ω ↦ chainRead box T (w ω) (x ω) (y ω) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun ω ↦ duelCost box T (w ω n) (x ω) (y ω)
        (chainRead box T (w ω) (x ω) (y ω) n) :=
      HY.measurable_comp_arm (fun p ↦ measurable_duelCost (hw n) hx hy p) ih
    simp only [chainRead]
    exact (ih.fst.add h).prodMk (ih.snd.add (measurable_const.sub h))

lemma measurable_chainCost (hw : ∀ κ, Measurable fun ω ↦ w ω κ) (hx : Measurable x)
    (hy : Measurable y) (κ : ℕ) :
    Measurable fun ω ↦ chainCost box T (w ω) (x ω) (y ω) κ :=
  HY.measurable_comp_arm (fun p ↦ measurable_duelCost (hw κ) hx hy p)
    (measurable_chainRead hw hx hy κ)

lemma measurable_chainVerdict (hw : ∀ κ, Measurable fun ω ↦ w ω κ) (hx : Measurable x)
    (hy : Measurable y) (κ : ℕ) :
    Measurable fun ω ↦ chainVerdict box T (w ω) (x ω) (y ω) κ :=
  Measurable.ite (measurableSet_le (measurable_from_nat.comp (measurable_chainCost hw hx hy κ))
    measurable_const) measurable_const measurable_const

end Measurability

end Incognita.BatchedBandits
