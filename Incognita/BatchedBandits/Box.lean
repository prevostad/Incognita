/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Batched
public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.KInf
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.Models

/-! # Classes of laws, boxes, regular pairs, guards and fragile classes

The objects of [INC-P019] that do not depend on its algorithm: the classes `𝓕` of reward laws, the
sequential learners for two arms used as black boxes, and the conditions on `𝓕` under which the
first-order constants are exact.

## Conventions

* A class is a set `F : Set (Measure ℝ)` with `IsLawClass F`. The instances `ν` of elements of `F`
  are the kernels of `productClass fun _ ↦ F`, and `𝒦_𝓕(P, u)` is LMLExplore's `dInf F P u`.
* A box is an LML algorithm on the arms `Fin 2`: the paper's arm `1` is `0`, its arm `2` is `1`. It
  plays the pair `(P, Q)` on `pairBandit P Q`.
* The rates are `limsup`s in `[0, ∞]`, without junk value: `ENNReal.ofReal` of a nonnegative
  quotient of real numbers. The conventions `1 / 0 = ∞` and `1 / ∞ = 0` are those of `ℝ≥0∞`.

## Main definitions

* `IsLawClass`, `pairBandit`, `IsLogarithmicBox`, `boxRate`, `IsOptimalBox`, `boxConstant`.
* `IsRegularPair`: the regular pairs.
* `sequentialConstant`, `IsLogarithmicOnGrid`, `gridConstant`: the best constants of a pair.
* `TwoSampleStatistic`, `TwoSampleStatistic.Detects`, `IsGuard`, `IsStrongGuard`: the guards.
* `IsFragile`: the fragile classes.

## Main statements (checks)

* `boxConstant_le_of_isOptimalBox`: `C_a ≤ 1 / 𝒦_a` for an optimal box.
* `isLawClass_gaussianLaws`, `isLogarithmicBox_of_forall_integral_eq` (witnesses),
  `not_isLawClass_of_zero_mem`, `not_isLogarithmicBox_const` (exclusions).
* `not_isRegularPair_singleton`, `not_isGuard_zero`, `not_isFragile_singleton` (exclusions).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter LMLExplore.Bandits
  Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.BatchedBandits

/-! ### Classes of laws and boxes -/

/-- A **class** of reward laws [INC-P019, Definition `def:instance`]: a non-empty set of probability
measures on `ℝ` with a finite mean. -/
structure IsLawClass (F : Set (Measure ℝ)) : Prop where
  /-- A class is not empty. -/
  nonempty : F.Nonempty
  /-- Its elements are probability measures. -/
  isProbabilityMeasure : ∀ P ∈ F, IsProbabilityMeasure P
  /-- They have a finite mean. -/
  integrable : ∀ P ∈ F, Integrable id P

/-- **Witness**: the Gaussian laws of positive variance form a class. -/
lemma isLawClass_gaussianLaws : IsLawClass gaussianLaws where
  nonempty := ⟨_, gaussianReal_mem_gaussianLaws 0 one_pos⟩
  isProbabilityMeasure := by
    rintro _ ⟨μ, v, -, rfl⟩
    infer_instance
  integrable _ h := integrable_id_of_mem_gaussianLaws h

/-- **Exclusion**: a set of measures that contains the measure `0` is not a class. -/
lemma not_isLawClass_of_zero_mem {F : Set (Measure ℝ)} (h : (0 : Measure ℝ) ∈ F) :
    ¬ IsLawClass F := fun hF ↦ by
  have := (hF.isProbabilityMeasure 0 h).measure_univ
  simp at this

/-- The two-armed instance `(P, Q)`: the arm `0` (the paper's arm `1`) has the law `P` and the arm
`1` (the paper's arm `2`) has the law `Q` [INC-P019, Definition `def:box`]. -/
noncomputable def pairBandit (P Q : Measure ℝ) : Kernel (Fin 2) ℝ :=
  Kernel.ofFunOfCountable ![P, Q]

@[simp] lemma pairBandit_zero (P Q : Measure ℝ) : pairBandit P Q 0 = P := rfl

@[simp] lemma pairBandit_one (P Q : Measure ℝ) : pairBandit P Q 1 = Q := rfl

instance (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsMarkovKernel (pairBandit P Q) :=
  ⟨Fin.forall_fin_two.mpr ⟨‹IsProbabilityMeasure P›, ‹IsProbabilityMeasure Q›⟩⟩

/-- **Known case**: the instance `(P, Q)` is an instance of the class if and only if both laws are
in the class. -/
lemma pairBandit_mem_productClass {F : Set (Measure ℝ)} {P Q : Measure ℝ} :
    pairBandit P Q ∈ productClass (fun _ ↦ F) ↔ P ∈ F ∧ Q ∈ F := by
  simp [productClass, Fin.forall_fin_two]

/-- The box `box` (a learner for two arms) is **logarithmic** on the class `F`
[INC-P019, Definition `def:box`]: for all `P, Q ∈ F` with `m(P) < m(Q)`, the expected number of
pulls of the arm of law `P` in `T ≥ 2` rounds is at most `C log T`, both for the instance `(P, Q)`,
where it is the first arm, and for `(Q, P)`, where it is the second one. The constant `C` depends on
`P` and `Q`. -/
def IsLogarithmicBox (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) : Prop :=
  ∀ P ∈ F, ∀ Q ∈ F, ∀ [IsProbabilityMeasure P] [IsProbabilityMeasure Q], P[id] < Q[id] →
    (∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∫ ω, (pullCount IT.action 0 T ω : ℝ)
      ∂(trajMeasure box (Environment.bandit (pairBandit P Q))) ≤ C * Real.log T) ∧
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∫ ω, (pullCount IT.action 1 T ω : ℝ)
      ∂(trajMeasure box (Environment.bandit (pairBandit Q P))) ≤ C * Real.log T

/-- The **rate** `C_ϖ(P, Q) = limsup_T E_{P,Q}[N_1(T)] / log T` of a box, in `[0, ∞]`
[INC-P019, Definition `def:box`]; the paper takes `m(P) < m(Q)`. -/
noncomputable def boxRate (box : Algorithm Unit (Fin 2) ℝ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ≥0∞ :=
  limsup (fun T : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 T ω : ℝ)
    ∂(trajMeasure box (Environment.bandit (pairBandit P Q)))) / Real.log T)) atTop

/-- The box is **optimal** on the class `F` [INC-P019, Definition `def:box`]: it is logarithmic and
`C_ϖ(P, Q) ≤ 1 / 𝒦_𝓕(P, m(Q))` for all `P, Q ∈ F` with `m(P) < m(Q)`. -/
structure IsOptimalBox (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) : Prop where
  /-- An optimal box is logarithmic. -/
  isLogarithmicBox : IsLogarithmicBox F box
  /-- Its rate is at most the inverse of the information constant. -/
  boxRate_le : ∀ P ∈ F, ∀ Q ∈ F, ∀ [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    P[id] < Q[id] → boxRate box P Q ≤ (dInf F P Q[id])⁻¹

/-- The constant `C_a = max {C_ϖ(ν_a, ν_o) : o optimal}` of the arm `a` of the instance `ν`
[INC-P019, Definition `def:box`]; the paper takes `a` sub-optimal. For finitely many arms the
supremum is a maximum. -/
noncomputable def boxConstant {α : Type*} [MeasurableSpace α] (box : Algorithm Unit (Fin 2) ℝ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) : ℝ≥0∞ :=
  ⨆ o ∈ {o | gap ν o = 0}, boxRate box (ν a) (ν o)

/-- **Known case** ("So `C_a ≤ 1/𝒦_a` if `ϖ` is optimal", after Definition `def:box`). -/
lemma boxConstant_le_of_isOptimalBox {α : Type*} [MeasurableSpace α]
    {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ productClass fun _ ↦ F) {a : α}
    (ha : 0 < gap ν a) : boxConstant box ν a ≤ (dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ := by
  refine iSup₂_le fun o ho ↦ ?_
  have h1 : (⨆ b, (ν b)[id]) = (ν o)[id] := sub_eq_zero.mp ho
  rw [h1]
  exact hbox.boxRate_le _ (hν a) _ (hν o) (by rw [← h1]; exact sub_pos.mp ha)

/-- **Witness**: on a class of laws with the same mean, there is no worse arm and every box is
logarithmic. -/
lemma isLogarithmicBox_of_forall_integral_eq {F : Set (Measure ℝ)} {m : ℝ}
    (hF : ∀ P ∈ F, P[id] = m) (box : Algorithm Unit (Fin 2) ℝ) : IsLogarithmicBox F box :=
  fun P hP Q hQ _ _ h ↦ absurd h (by rw [hF P hP, hF Q hQ]; exact lt_irrefl _)

/-- **Exclusion**: the box that always pulls the arm `0` is not logarithmic on a class that has two
laws with different means. -/
lemma not_isLogarithmicBox_const {F : Set (Measure ℝ)} {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F) (h : P[id] < Q[id]) :
    ¬ IsLogarithmicBox F (Algorithm.const (Measure.dirac 0)) := by
  intro hbox
  obtain ⟨C, hC⟩ := (hbox P hP Q hQ h).1
  have hN (T : ℕ) : ∫ ω, (pullCount IT.action 0 T ω : ℝ)
      ∂(trajMeasure (Algorithm.const (Measure.dirac 0))
        (Environment.bandit (pairBandit P Q))) = T := by
    rw [integral_congr_ae (g := fun _ ↦ (T : ℝ))]
    · simp
    · filter_upwards [ae_forall_action_eq_const 0 (pairBandit P Q)] with ω hω
      simp [pullCount, hω]
  have hlim := (Real.isLittleO_log_id_atTop.const_mul_left C).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := hlim.def (c := 1 / 2) (by norm_num)
  obtain ⟨T, hT1, hT2⟩ := (h1.and (eventually_ge_atTop 2)).exists
  have h2 := hC T hT2
  rw [hN] at h2
  simp only [Function.comp_apply, id_eq, Real.norm_natCast] at hT1
  have h3 := (le_abs_self _).trans hT1
  have h4 : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  linarith

/-! ### Regular pairs -/

/-- The pair `(P, u)` is **regular** in the class `F` [INC-P019, Definition `def:regular`]:
`P ∈ F`, `u > m(P)`, `𝒦_𝓕(P, u) < ∞` and, for every `ε > 0`, there are `P⁻, P⁺ ∈ F` with
`m(P⁻) < u < m(P⁺)` and a probability measure `G` such that `KL(P, P^±) ≤ 𝒦_𝓕(P, u) + ε` and
`KL(G, P^±) ≤ ε`. -/
structure IsRegularPair (F : Set (Measure ℝ)) (P : Measure ℝ) (u : ℝ) : Prop where
  /-- The law is in the class. -/
  mem : P ∈ F
  /-- The level is above its mean. -/
  integral_lt : P[id] < u
  /-- The information constant is finite. -/
  dInf_ne_top : dInf F P u ≠ ∞
  /-- The two close laws `P⁻` and `P⁺`, on both sides of `u`, and the law `G`. -/
  exists_close : ∀ ε : ℝ≥0, 0 < ε → ∃ Pm ∈ F, ∃ Pp ∈ F, ∃ G : Measure ℝ, IsProbabilityMeasure G ∧
    Pm[id] < u ∧ u < Pp[id] ∧ klDiv P Pm ≤ dInf F P u + ε ∧ klDiv P Pp ≤ dInf F P u + ε ∧
    klDiv G Pm ≤ ε ∧ klDiv G Pp ≤ ε

/-- **Exclusion** (the simplest case of "In a finite class, no pair is regular", after Theorem
`thm:lower`): a class with one law has no regular pair. -/
lemma not_isRegularPair_singleton (P₀ P : Measure ℝ) (u : ℝ) : ¬ IsRegularPair {P₀} P u := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨Pm, rfl, Pp, rfl, -, -, h1, h2, -⟩ := h 1 one_pos
  exact lt_irrefl _ (h1.trans h2)

/-! ### The best sequential and batched constants of a pair -/

/-- The **best sequential constant** `𝔠(P, Q)` of the class `F` [INC-P019, Definition
`def:between`]: the infimum of the rates `C_ϖ(P, Q)` of the logarithmic boxes `ϖ`, `∞` if there is
none. -/
noncomputable def sequentialConstant (F : Set (Measure ℝ)) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ≥0∞ :=
  ⨅ box ∈ {box | IsLogarithmicBox F box}, boxRate box P Q

/-- A learner for two arms is **logarithmic on the grid `g`** for the class `F` [INC-P019,
Definition `def:between`]: it is batched on `g` and, for every instance of two laws of `F`, the
expected number of pulls of a sub-optimal arm up to `t_ℓ` is `O(log t_ℓ)`. If the two means are
equal, no arm is sub-optimal. -/
structure IsLogarithmicOnGrid (F : Set (Measure ℝ)) (g : Grid 2) (π : Algorithm Unit (Fin 2) ℝ) :
    Prop where
  /-- The learner is batched on the grid. -/
  isBatched : IsBatched π g
  /-- The expected counts of the worse arm are logarithmic. -/
  isBigO : ∀ ν ∈ productClass (fun _ : Fin 2 ↦ F), ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a →
    (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure π (Environment.bandit ν)))
      =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)

/-- The **best batched constant** `𝔠_g(P, Q)` of the class `F` on the grid `g` [INC-P019, Definition
`def:between`]: the infimum of `limsup_ℓ E_{(P,Q),π}[N_1(t_ℓ)] / log t_ℓ` over the learners `π` that
are logarithmic on `g`, `∞` if there is none. -/
noncomputable def gridConstant (F : Set (Measure ℝ)) (g : Grid 2) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ≥0∞ :=
  ⨅ π ∈ {π | IsLogarithmicOnGrid F g π},
    limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 (g.t ℓ) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit (pairBandit P Q)))) / Real.log (g.t ℓ))) atTop

/-- **Known case** ("`inf ∅ := ∞`"): without a logarithmic box, `𝔠(P, Q) = ∞`. -/
lemma sequentialConstant_eq_top {F : Set (Measure ℝ)} (h : ∀ box, ¬ IsLogarithmicBox F box)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sequentialConstant F P Q = ∞ := by
  simp [sequentialConstant, h]

/-- **Known case** ("`inf ∅ := ∞`"): without a learner logarithmic on `g`, `𝔠_g(P, Q) = ∞`. -/
lemma gridConstant_eq_top {F : Set (Measure ℝ)} {g : Grid 2}
    (h : ∀ π, ¬ IsLogarithmicOnGrid F g π) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : gridConstant F g P Q = ∞ := by
  simp [gridConstant, h]

/-! ### Guards -/

/-- A **measurable function of two finite samples** with values in `[0, ∞)`
[INC-P019, Definition `def:guard`]: `Ψ n n' y z` is its value at the samples `y ∈ ℝⁿ` and
`z ∈ ℝ^{n'}`. -/
structure TwoSampleStatistic where
  /-- The function, for each pair of sample sizes. -/
  toFun : (n n' : ℕ) → (Fin n → ℝ) → (Fin n' → ℝ) → ℝ≥0
  /-- It is measurable for each pair of sample sizes. -/
  measurable : ∀ n n', Measurable fun x : (Fin n → ℝ) × (Fin n' → ℝ) ↦ toFun n n' x.1 x.2

namespace TwoSampleStatistic

instance : CoeFun TwoSampleStatistic
    fun _ ↦ (n n' : ℕ) → (Fin n → ℝ) → (Fin n' → ℝ) → ℝ≥0 := ⟨toFun⟩

/-- The zero statistic: the value given to a learner that has no guard. -/
instance : Zero TwoSampleStatistic := ⟨⟨fun _ _ _ _ ↦ 0, fun _ _ ↦ measurable_const⟩⟩

@[simp] lemma zero_apply (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ) :
    (0 : TwoSampleStatistic) n n' y z = 0 := rfl

/-- The inequality of the condition **(G1)** [INC-P019, Definition `def:guard`] for the laws `P, Q`
and the constant `c > 0`: there is `C < ∞` such that, for independent samples of sizes `n` and
`n' ≥ n ≥ 1` of laws `P` and `Q`, `ℙ(Ψ(Y; Z) < c n) ≤ C exp(-n^{1/C})`. The exponent `1 / C` needs
`C ≠ 0`, and no `C < 0` satisfies the inequality, so `C` is taken positive. -/
def Detects (Ψ : TwoSampleStatistic) (P Q : Measure ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n n' : ℕ, 1 ≤ n → n ≤ n' →
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n' ↦ Q)).real
      {x | (Ψ n n' x.1 x.2 : ℝ) < c * n} ≤ C * Real.exp (-(n : ℝ) ^ (1 / C))

end TwoSampleStatistic

/-- The statistic `Ψ` is a **guard** for the class `F` [INC-P019, Definition `def:guard`]. The
condition on `F` ("Let `𝓕` be a class such that `𝒦_𝓕(P, m(Q)) < ∞`…") is the first field.
In (G2), the positive version of the density `dR'/dR` is a measurable function `f > 0` with
`R' = f R`, and the event that depends on `Z_1, …, Z_{n'}` only is a measurable set of samples. -/
structure IsGuard (F : Set (Measure ℝ)) (Ψ : TwoSampleStatistic) : Prop where
  /-- The information constants of the class are finite. -/
  dInf_ne_top : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] → dInf F P Q[id] ≠ ∞
  /-- **(G1)**: a worse arm passes the guard. -/
  detects : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] → ∃ c, Ψ.Detects P Q c
  /-- **(G2)**: if a better arm passes the guard, its sample is much more likely under another law
  `R'`, also better than `Q`. -/
  reserve : ∀ R ∈ F, ∀ Q ∈ F, Q[id] < R[id] → ∃ R' ∈ F, Q[id] < R'[id] ∧
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y, 0 < f y) ∧ R' = R.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ n' : ℕ, 1 ≤ n' → ∃ A : Set (Fin n' → ℝ), MeasurableSet A ∧
      1 - η⁻¹ * Real.exp (-(η * n')) ≤ (Measure.pi fun _ : Fin n' ↦ Q).real A ∧
      ∀ z ∈ A, ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → ℝ,
        η * Real.exp (η * Ψ n n' y z) ≤ ∏ i, f (y i) ∨ Ψ n n' y z = 0

/-- The guard `Ψ` is **strong** [INC-P019, Definition `def:guard`]: the constant `c` of (G1) can be
chosen larger than `𝒦_𝓕(P, m(Q))`. -/
structure IsStrongGuard (F : Set (Measure ℝ)) (Ψ : TwoSampleStatistic) : Prop
    extends IsGuard F Ψ where
  /-- (G1) with a constant larger than the information constant. -/
  detects_gt : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] →
    ∃ c, dInf F P Q[id] < ENNReal.ofReal c ∧ Ψ.Detects P Q c

/-- **Exclusion**: the zero statistic is not a guard for a class that has two laws with different
means: it never lets an arm be rejected, against (G1). -/
lemma not_isGuard_zero {F : Set (Measure ℝ)} {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F) (h : P[id] < Q[id]) : ¬ IsGuard F 0 := by
  intro hG
  obtain ⟨c, hc, C, hC, hle⟩ := hG.detects P hP Q hQ h
  have h1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)) := by
    have hpos : 0 < c * n := mul_pos hc (by exact_mod_cast hn)
    simpa [hpos] using hle n n hn le_rfl
  have h2 : Tendsto (fun n : ℕ ↦ C * Real.exp (-(n : ℝ) ^ (1 / C))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (one_div_pos.mpr hC)).comp
      tendsto_natCast_atTop_atTop)).const_mul C
  have h3 := ge_of_tendsto h2 ((eventually_ge_atTop 1).mono h1)
  norm_num at h3

/-! ### Fragile classes -/

/-- The class `F` is **fragile** [INC-P019, Definition `def:fragile`]: there are laws
`Q, P⁻, P⁺ ∈ F` with `m(P⁻) < m(Q) < m(P⁺)`, a probability measure `G` with `KL(G, P^±) < ∞`, and
laws `P_i ∈ F`, `i ∈ ℕ`, with `m(P_i) < m(Q)` and `𝒦_𝓕(P_i, m(Q)) < ∞`, such that
`𝒦_𝓕(P_i, m(Q)) → ∞` and `limsup_i KL(P_i, P^±) / 𝒦_𝓕(P_i, m(Q)) ≤ 1`. The quotients are in
`[0, ∞]`; their denominator is positive and finite for `i` large. -/
def IsFragile (F : Set (Measure ℝ)) : Prop :=
  ∃ Q ∈ F, ∃ Pm ∈ F, ∃ Pp ∈ F, Pm[id] < Q[id] ∧ Q[id] < Pp[id] ∧
    (∃ G : Measure ℝ, IsProbabilityMeasure G ∧ klDiv G Pm ≠ ∞ ∧ klDiv G Pp ≠ ∞) ∧
    ∃ P : ℕ → Measure ℝ, (∀ i, P i ∈ F ∧ (P i)[id] < Q[id] ∧ dInf F (P i) Q[id] ≠ ∞) ∧
      Tendsto (fun i ↦ dInf F (P i) Q[id]) atTop (𝓝 ∞) ∧
      limsup (fun i ↦ klDiv (P i) Pm / dInf F (P i) Q[id]) atTop ≤ 1 ∧
      limsup (fun i ↦ klDiv (P i) Pp / dInf F (P i) Q[id]) atTop ≤ 1

/-- **Exclusion**: a class with one law is not fragile. -/
lemma not_isFragile_singleton (P₀ : Measure ℝ) : ¬ IsFragile {P₀} := by
  rintro ⟨Q, rfl, Pm, rfl, -, -, h, -⟩
  exact lt_irrefl _ h

end Incognita.BatchedBandits
