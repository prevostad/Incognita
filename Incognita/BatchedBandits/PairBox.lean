/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackLearner
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Dirac

/-! # A box for one pair of laws

The box of [INC-P019, Definition `def:pairbox`]. It modifies a logarithmic box `ϖ`: when the samples
look like samples of `P` and `Q`, and only then, it uses a test made for this pair, which costs
about `log T / ζ` samples of `P`, with `ζ` close to `𝒦(P, m(Q))`.

## Conventions

* The paper's arm `1` is the arm `0`, its arm `2` is the arm `1`, as in `pairBandit`.
* Rounds are numbered from `0`: the phase `k` is the set of the rounds `E k ≤ n < E (k + 1)`.
* The sets `𝒯_n(P)` of the samples that look like samples of `P` come from a cited result
  ([Ram26, proof of Theorem 6, (11)], the node `cite:Ram26-thm6` of the paper): here they are a
  variable, `SampleSets`, and their properties are the predicate `SampleSets.IsTypical`.

## Main definitions

* `SampleSets`, `SampleSets.IsTypical`: the sets `𝒯_n(P)` and their properties.
* `PairBox.level`, `PairBox.phaseEnd`, `PairBox.confirmSize`: the numbers `j_k`, `⌈e^{j_k}⌉` and
  `⌈(1 + δ) j / ζ⌉`.
* `PairBox.Passes`, `PairBox.vote`, `PairBox.play`, `PairBox.next`: the decisions.
* `pairBox`: the box `ϖ_{P,Q}`.

## Main statements (checks)

* `SampleSets.isTypical_dirac`: a witness of `SampleSets.IsTypical`, for a Dirac mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Finset Filter

open scoped ENNReal NNReal Topology

namespace Incognita.BatchedBandits

/-! ### Sets of typical samples -/

/-- A **measurable set of samples of each size**: `L n ⊆ ℝⁿ`. -/
structure SampleSets where
  /-- The set of the samples of size `n`. -/
  toFun : (n : ℕ) → Set (Fin n → ℝ)
  /-- It is measurable. -/
  measurableSet : ∀ n, MeasurableSet (toFun n)

namespace SampleSets

instance : CoeFun SampleSets fun _ ↦ (n : ℕ) → Set (Fin n → ℝ) := ⟨toFun⟩

/-- The sets `L n` are **typical** for the law `P` [INC-P019, Lemma `cite:Ram26-thm6`]:
`P^{⊗n}(L n) → 1` and, for every law `R` on `ℝ`, `liminf_n -(1/n) log R^{⊗n}(L n) ≥ KL(P, R)`. The
second condition is written without logarithm: for every `c < KL(P, R)`,
`R^{⊗n}(L n) ≤ e^{-c n}` for `n` large. -/
structure IsTypical (L : SampleSets) (P : Measure ℝ) : Prop where
  /-- A sample of `P` is in the set with probability tending to `1`. -/
  tendsto_one : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P) (L n)) atTop (𝓝 1)
  /-- A sample of `R` is in the set with probability at most `e^{-(KL(P, R) - o(1)) n}`. -/
  eventually_le : ∀ R : Measure ℝ, IsProbabilityMeasure R → ∀ c : ℝ≥0, (c : ℝ≥0∞) < klDiv P R →
    ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ R) (L n) ≤ ENNReal.ofReal (Real.exp (-(c * n)))

end SampleSets

/-! ### The box -/

namespace PairBox

/-- The level `j_k = ⌈(1 + δ)^k⌉` [INC-P019, Definition `def:pairbox`]. -/
noncomputable def level (δ : ℝ) (k : ℕ) : ℕ := ⌈(1 + δ) ^ k⌉₊

/-- The round `⌈e^{j_k}⌉` at which the phase `k` begins [INC-P019, Definition `def:pairbox`]. -/
noncomputable def phaseEnd (δ : ℝ) (k : ℕ) : ℕ := ⌈Real.exp (level δ k)⌉₊

/-- The number `⌈(1 + δ) j / ζ⌉` of samples of the first arm in the confirmation at the level `j`
[INC-P019, Definition `def:pairbox`, 2]. -/
noncomputable def confirmSize (ζ δ : ℝ) (j : ℕ) : ℕ := ⌈(1 + δ) * j / ζ⌉₊

/-- The first `a` elements of the stack of the first arm are in `LP a`, and the first `b` elements
of the stack of the second arm are in `LQ b`: the condition of the screening and of the confirmation
[INC-P019, Definition `def:pairbox`, 1 and 2]. -/
def Passes (LP LQ : SampleSets) (X : Fin 2 → ℕ → ℝ) (a b : ℕ) : Prop :=
  (fun i : Fin a ↦ X 0 i) ∈ LP a ∧ (fun i : Fin b ↦ X 1 i) ∈ LQ b

variable (box : Algorithm Unit (Fin 2) ℝ) (LP LQ : SampleSets) (β₀ ζ δ : ℝ)

/-- "To read the first `a` elements of the stack of the first arm and the first `b` of the second
one", then to play `c`: the first arm if its count is smaller than `a`, otherwise the second one if
its count is smaller than `b`, otherwise `c` [INC-P019, Definition `def:pairbox`]. The paper does
not fix the order of the two arms. -/
def readThen (N : Fin 2 → ℕ) (a b : ℕ) (c : Fin 2) : Fin 2 :=
  if N 0 < a then 0 else if N 1 < b then 1 else c

/-- The arm pulled in the **vote** of level `j` [INC-P019, Definition `def:pairbox`, 3 and 4]: the
arm of the first element that the first `4 m_j` duels of the chain `(1, 2)` of level `j` need and
that is not known, if there is one; otherwise the leader, which is the second arm if more than
`2 m_j` verdicts are "the first arm is worse", and the first arm otherwise. -/
noncomputable def vote (j : ℕ) (u : Lift.Seed (Fin 2)) (X : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ) :
    Fin 2 :=
  nextRequest
    (chainArm box (Lift.duelLength β₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1)) N
    (4 * Lift.numDuels β₀ j * Lift.duelLength β₀ j)
    (if 2 * Lift.numDuels β₀ j < Lift.worseVotes box β₀ u X j 0 1 (4 * Lift.numDuels β₀ j)
      then 1 else 0)

open Classical in
/-- The arm pulled in a phase of level `j` [INC-P019, Definition `def:pairbox`], for the seeds `u`,
the observed stacks `X` and the counts `N`:
1. *screening*: read `⌈√j⌉` elements of both stacks;
2. *confirmation*, if the screening is passed: read `⌈(1 + δ) j / ζ⌉` elements of the first stack
   and `j²` of the second one; if the pair is confirmed, the leader is the second arm;
3. *vote*, if the pair is not confirmed;
4. pull the leader. -/
noncomputable def play (j : ℕ) (u : Lift.Seed (Fin 2)) (X : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ) :
    Fin 2 :=
  readThen N ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊
    (if Passes LP LQ X ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊ then
      readThen N (confirmSize ζ δ j) (j ^ 2)
        (if Passes LP LQ X (confirmSize ζ δ j) (j ^ 2) then 1 else vote box β₀ j u X N)
    else vote box β₀ j u X N)

/-- The arm pulled at the round `n` (the paper's `t = n + 1`) [INC-P019, Definition `def:pairbox`]:
the first arm up to the round `⌈e^{j_{k₀}}⌉`, then `play` at the level `j_{k+1}` in the phase `k`,
that is for `⌈e^{j_k}⌉ < t ≤ ⌈e^{j_{k+1}}⌉`. -/
noncomputable def next (k₀ n : ℕ) (p : Lift.Seed (Fin 2) × (Fin 2 → ℕ → ℝ) × (Fin 2 → ℕ)) :
    Fin 2 :=
  if n < phaseEnd δ k₀ then 0
  else play box LP LQ β₀ ζ δ (level δ (phaseIndex (phaseEnd δ) n + 1)) p.1 p.2.1 p.2.2

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Lift.Seed (Fin 2)} {X : Ω → Fin 2 → ℕ → ℝ}
  {N : Ω → Fin 2 → ℕ}

lemma measurableSet_passes (hX : Measurable X) (a b : ℕ) :
    MeasurableSet {ω | Passes LP LQ (X ω) a b} := by
  have h (c : Fin 2) (m : ℕ) : Measurable fun ω ↦ fun i : Fin m ↦ X ω c i :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp ((measurable_pi_apply c).comp hX)
  exact (h 0 a (LP.measurableSet a)).inter (h 1 b (LQ.measurableSet b))

lemma measurable_readThen (hN : Measurable N) (a b : ℕ) {c : Ω → Fin 2} (hc : Measurable c) :
    Measurable fun ω ↦ readThen (N ω) a b (c ω) :=
  Measurable.ite (measurableSet_lt ((measurable_pi_apply 0).comp hN) measurable_const)
    measurable_const (Measurable.ite
      (measurableSet_lt ((measurable_pi_apply 1).comp hN) measurable_const) measurable_const hc)

lemma measurable_vote (hu : Measurable u) (hX : Measurable X) (hN : Measurable N) (j : ℕ) :
    Measurable fun ω ↦ vote box β₀ j (u ω) (X ω) (N ω) :=
  measurable_nextRequest (A := fun ω ↦ chainArm box (Lift.duelLength β₀ j)
      (fun κ ↦ u ω (j, 0, 1, κ)) (X ω 0) (X ω 1))
    (measurable_chainArm (w := fun ω κ ↦ u ω (j, 0, 1, κ))
      (fun κ ↦ (measurable_pi_apply (j, (0 : Fin 2), (1 : Fin 2), κ)).comp hu)
      ((measurable_pi_apply 0).comp hX) ((measurable_pi_apply 1).comp hX)) hN
    (Measurable.ite (measurableSet_lt measurable_const
      (Lift.measurable_worseVotes box β₀ hu hX j 0 1 _)) measurable_const measurable_const) _

lemma measurable_play (hu : Measurable u) (hX : Measurable X) (hN : Measurable N) (j : ℕ) :
    Measurable fun ω ↦ play box LP LQ β₀ ζ δ j (u ω) (X ω) (N ω) := by
  classical
  have hv := measurable_vote box β₀ hu hX hN j
  exact measurable_readThen hN _ _ (Measurable.ite (measurableSet_passes LP LQ hX _ _)
    (measurable_readThen hN _ _ (Measurable.ite (measurableSet_passes LP LQ hX _ _)
      measurable_const hv)) hv)

lemma measurable_next (k₀ n : ℕ) : Measurable (next box LP LQ β₀ ζ δ k₀ n) := by
  unfold next
  exact Measurable.ite (MeasurableSet.const _) measurable_const
    (measurable_play box LP LQ β₀ ζ δ measurable_fst measurable_snd.fst measurable_snd.snd _)

end Measurability

end PairBox

/-- The **box for one pair** `ϖ_{P,Q}` [INC-P019, Definition `def:pairbox`], made from the box `box`
(the paper's `ϖ`), the sets `LP = 𝒯(P)` and `LQ = 𝒯(Q)`, the parameter `β₀ ≥ 1` of the duels, the
constants `ζ ∈ (0, 𝒦(P, m(Q)))` and `δ ∈ (0, 1)`, and the first phase `k₀`. The seeds of the duels
have the law of those of `Lift`; only the chains `(1, 2)` are used. -/
noncomputable def pairBox (box : Algorithm Unit (Fin 2) ℝ) (LP LQ : SampleSets) (β₀ ζ δ : ℝ)
    (k₀ : ℕ) : Algorithm Unit (Fin 2) ℝ :=
  stackLearner (Lift.seedLaw (Fin 2)) (PairBox.next box LP LQ β₀ ζ δ k₀)
    (PairBox.measurable_next box LP LQ β₀ ζ δ k₀)

/-! ### Typical sets of a Dirac mass -/

namespace SampleSets

/-- The sets of the constant samples `(y, …, y)`. -/
def const (y : ℝ) : SampleSets where
  toFun _ := {fun _ ↦ y}
  measurableSet _ := measurableSet_singleton _

/-- **Witness** of `IsTypical`: the constant samples `(y, …, y)` are typical for `δ_y`. Here
`R^{⊗n}(y, …, y) = R{y}^n` and `KL(δ_y, R) = -log R{y}`. -/
lemma isTypical_dirac (y : ℝ) : (const y).IsTypical (Measure.dirac y) where
  tendsto_one := by
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    change 1 = (Measure.pi fun _ ↦ Measure.dirac y) {fun _ ↦ y}
    rw [Measure.pi_singleton]
    simp
  eventually_le R _ c hc := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (Measure.pi fun _ : Fin n ↦ R) {fun _ ↦ y} ≤ _
    rw [Measure.pi_singleton, prod_const, card_univ, Fintype.card_fin]
    rcases eq_or_ne (R {y}) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]
      exact zero_le
    have hr : 0 < R.real {y} := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    rw [klDiv_dirac_left h0, ← ENNReal.ofReal_coe_nnreal] at hc
    have h1 : (c : ℝ) < -Real.log (R.real {y}) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.coe_nonneg).1 hc
    have h2 : R.real {y} ≤ Real.exp (-c) := by
      rw [← Real.exp_log hr]
      exact Real.exp_le_exp.2 (by linarith)
    rw [← ofReal_measureReal, ← ENNReal.ofReal_pow hr.le]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hr.le h2 n).trans_eq ?_)
    rw [← Real.exp_natCast_mul]
    ring_nf

end SampleSets

end Incognita.BatchedBandits
