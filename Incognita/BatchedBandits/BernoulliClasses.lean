/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Classes of Bernoulli instances

The Bernoulli classes of [INC-P012, Sections 3 and 4]: the Bernoulli class `Θ_B`, its linear,
unimodal and Lipschitz subclasses, the tents of a Lipschitz instance, the regular instances of a
Bernoulli class, and the two-armed instances `(Ber(1/2), Ber(q))` from which the two-instance
classes `Θ_p` (Definition `def:two`) and `Θ_{q,r}` (Definition `def:qr`) are made. A Bernoulli
instance is LMLExplore's `bernoulliBandit p` (arm `b` has the law `Ber(p b)` on `{0, 1} ⊆ ℝ`,
`p : α → [0, 1]`); an instance of a Bernoulli class is identified with its vector of means
`meanVec θ = (m_b(θ))_b`.

## Main definitions

* `meanVec θ`: the vector of means `μ(θ) = (m_b(θ))_b`.
* `bernoulliClass α`: `Θ_B` [Definition `def:bernoulli`].
* `linearClass φ D`: `Θ_lin` [Definition `def:linear`].
* `unimodalClass G`: `Θ_U(G)` [Definition `def:unimodal`].
* `lipschitzClass d L`, `tent d L θ c`: `Θ_Lip(d, L)` and the tent `τ^c`
  [Definition `def:lipschitz`].
* `IsRegularIn Θ θ`: the regular instances [Definition `def:regular`].
* `twoArmInstance q`: the instance `(Ber(1/2), Ber(q))` on the arms `Bool` (arm `1` of the paper is
  `true`, arm `2` is `false`); `Θ_p = {twoArmInstance 0, twoArmInstance p}` and
  `Θ_{q,r} = {twoArmInstance q, twoArmInstance r}` [Definitions `def:two`, `def:qr`].

The checks of these definitions (AGENTS.md §6.4) are in `Incognita/P012/Checks.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

open scoped unitInterval

namespace Incognita.BatchedBandits

variable {α : Type*} [MeasurableSpace α]

/-- The **vector of means** `μ(θ) = (m_b(θ))_{b ∈ α}` of an instance [INC-P012, Definition
`def:bernoulli`], `m_b(θ) = ∫ y, y ∂(θ b)`. -/
noncomputable def meanVec (θ : Kernel α ℝ) : α → ℝ := fun b ↦ (θ b)[id]

variable (α) [Countable α] [MeasurableSingletonClass α]

/-- The **Bernoulli class** `Θ_B` [INC-P012, Definition `def:bernoulli`]: the instances
`(Ber(m_b))_{b ∈ α}` whose vector of means `m ∈ (0, 1)^α` has a unique maximiser. -/
def bernoulliClass : Set (Kernel α ℝ) :=
  {θ | ∃ p : α → I, (∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) ∧ (∃ a, ∀ b ≠ a, (p b : ℝ) < p a) ∧
    θ = LMLExplore.Bandits.bernoulliBandit p}

variable {α}

/-- The class of **linear Bernoulli bandits** `Θ_lin` [INC-P012, Definition `def:linear`], for
features `φ_b ∈ ℝ^d` and a set `D ⊆ ℝ^d` of parameters: the instances `(Ber(⟨φ_b, β⟩))_b`,
`β ∈ D`, whose vector of means has a unique maximiser. Written as the instances of `Θ_B` whose
vector of means is `(⟨φ_b, β⟩)_b` for some `β ∈ D`; under the paper's hypothesis
`⟨φ_b, β⟩ ∈ (0, 1)` for every `b` and `β ∈ D` (a hypothesis of the statements, with `D` non-empty,
open and convex), this is the paper's set. -/
def linearClass {d : ℕ} (φ : α → EuclideanSpace ℝ (Fin d)) (D : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Kernel α ℝ) :=
  {θ | θ ∈ bernoulliClass α ∧ ∃ β ∈ D, ∀ b, meanVec θ b = inner ℝ (φ b) β}

variable [Fintype α] [Nonempty α]

/-- In an instance of `Θ_B`, every arm other than `bestArm θ` has a smaller mean: `bestArm θ` is
the unique maximiser of the means. -/
lemma meanVec_lt_bestArm_of_mem_bernoulliClass {θ : Kernel α ℝ} (hθ : θ ∈ bernoulliClass α)
    {c : α} (hc : c ≠ bestArm θ) : meanVec θ c < meanVec θ (bestArm θ) := by
  obtain ⟨p, -, ⟨a, ha⟩, rfl⟩ := hθ
  have hm (b : α) : meanVec (LMLExplore.Bandits.bernoulliBandit p) b = p b :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  have hle := le_bestArm (ν := LMLExplore.Bandits.bernoulliBandit p) c
  have hle' := le_bestArm (ν := LMLExplore.Bandits.bernoulliBandit p) a
  change meanVec _ c ≤ meanVec _ _ at hle
  change meanVec _ a ≤ meanVec _ _ at hle'
  simp only [hm] at hle hle' ⊢
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  by_cases hca : c = a
  · subst hca
    have := ha _ (Ne.symm hc)
    linarith
  · have := ha c hca
    by_cases hba : bestArm (LMLExplore.Bandits.bernoulliBandit p) = a
    · rw [hba] at heq
      linarith
    · have := ha _ hba
      linarith

/-- The class of **unimodal Bernoulli bandits** `Θ_U(G)` [INC-P012, Definition `def:unimodal`],
for a graph `G` without loops on the arms (a `SimpleGraph α`): the instances of `Θ_B` (means in
`(0, 1)` with a unique maximiser `c⋆`) such that every arm `c ≠ c⋆` is joined to `c⋆` by a path
`c = c_0, c_1, …, c_k = c⋆` of `G` along which the means increase strictly. Such a path is a chain
of the relation "`b` and `c` are adjacent and `m_b < m_c`", written `Relation.TransGen`; the
maximiser `c⋆` is `bestArm θ`. -/
def unimodalClass (G : SimpleGraph α) : Set (Kernel α ℝ) :=
  {θ | θ ∈ bernoulliClass α ∧ ∀ c, c ≠ bestArm θ →
    Relation.TransGen (fun b c ↦ G.Adj b c ∧ meanVec θ b < meanVec θ c) c (bestArm θ)}

omit [Fintype α] [Nonempty α] in
/-- The class of **Lipschitz Bernoulli bandits** `Θ_Lip(d, L)` [INC-P012, Definition
`def:lipschitz`], for a distance `d` on the arms and `L > 0` (hypotheses of the statements): the
instances of `Θ_B` with `|m_b - m_c| ≤ L d(b, c)` for all arms `b, c`. -/
def lipschitzClass (d : α → α → ℝ) (L : ℝ) : Set (Kernel α ℝ) :=
  {θ | θ ∈ bernoulliClass α ∧ ∀ b c, |meanVec θ b - meanVec θ c| ≤ L * d b c}

omit [Countable α] [MeasurableSingletonClass α] [Nonempty α] in
/-- The **tent** at the arm `c` of an instance `θ` [INC-P012, Definition `def:lipschitz`]: the
vector `τ^c_b = max(m_b(θ), m⋆(θ) - L d(b, c))`. -/
noncomputable def tent (d : α → α → ℝ) (L : ℝ) (θ : Kernel α ℝ) (c : α) : α → ℝ :=
  fun b ↦ max (meanVec θ b) ((⨆ a, meanVec θ a) - L * d b c)

omit [Countable α] [MeasurableSingletonClass α] in
/-- A **regular instance** `θ` of a class `Θ ⊆ Θ_B` [INC-P012, Definition `def:regular`]: with
`a = a⋆(θ)` and `m⋆ = m⋆(θ)`, the closure of the mean vectors of the instances of `Θ` with another
optimal arm, intersected with the hyperplane `{v : v_a = m⋆}`, is included in the closure of the
mean vectors of the confusing instances `Λ(θ)`. The closures are taken in `ℝ^α` (product
topology) instead of `[0, 1]^α`: both sets lie in the closed set `[0, 1]^α`, so the closures are
the same. -/
def IsRegularIn (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) : Prop :=
  closure (meanVec '' {l | l ∈ Θ ∧ bestArm l ≠ bestArm θ}) ∩
      {v | v (bestArm θ) = ⨆ a, meanVec θ a} ⊆
    closure (meanVec '' confusing Θ θ)

/-- The two-armed Bernoulli instance `(Ber(1/2), Ber(q))` [INC-P012, Definitions `def:two` and
`def:qr`]: arm `true` (arm `1` of the paper) has the law `Ber(1/2)`, arm `false` (arm `2`) the law
`Ber(q)`. The class `Θ_p` of Definition `def:two` is `{twoArmInstance 0, twoArmInstance p}`
(`θ° = twoArmInstance 0`, `θ^p = twoArmInstance p`) and the class `Θ_{q,r}` of Definition `def:qr`
is `{twoArmInstance q, twoArmInstance r}`. -/
noncomputable def twoArmInstance (q : I) : Kernel Bool ℝ :=
  LMLExplore.Bandits.bernoulliBandit (fun b : Bool ↦ if b then ⟨1 / 2, by norm_num, by norm_num⟩
    else q)

instance (q : I) : IsMarkovKernel (twoArmInstance q) := by
  unfold twoArmInstance
  infer_instance

end Incognita.BatchedBandits
