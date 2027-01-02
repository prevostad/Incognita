/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FutureEnds
public import Incognita.P019.ExactFragile
public import Incognita.P019.GuardExpFamily
public import Incognita.P019.KlucbExpFamily
public import Incognita.P019.OptimalBox

/-! # P019, `cor:ends`: the future ends needed for the exact constant

With an optimal box on a class whose pairs are all regular, the upper bound `x² C_a` of a learner is
the limit `x² / 𝒦_a` of `exactFutureEnds`: the counts are logarithmic, so the learner is consistent
at the batch ends and the lower bound applies to it.

* `mem_exactFutureEnds_of_le_boxConstant`: this argument.
* `isLeast_exactFutureEnds_zero`: a strong guard gives `k⋆ = 0`, by `Lift_0^Ψ`.
* `isLeast_exactFutureEnds_two`: a guard and a fragile class give `k⋆ = 2`, by `Lift_2^Ψ` and
  `exact_fragile`.
* `ends_exp_family`: the frozen statement of [INC-P019, Corollary `cor:ends`(iii)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

section General

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ}

/-- [INC-P019, proof of Corollary `cor:ends`, upper bounds] Let `box` be an optimal box on a class
whose pairs are all regular. If a learner of `𝓜_k` pulls a sub-optimal arm at most
`(x² C_a + o(1)) log t_ℓ` times on the grids with limit `x` and long batches, for all the instances,
then `k` future ends suffice for the exact constant. -/
lemma mem_exactFutureEnds_of_le_boxConstant (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (hbox : IsOptimalBox F box)
    (hreg : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] → IsRegularPair F P Q[id]) {k : ℕ}
    {π : Grid (Fintype.card α) → Algorithm Unit α ℝ} (hπ : InfoModel (k : ℕ∞) π)
    (hup : ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (𝓝 x) →
      g.HasLongBatches → ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
        ∀ a : α, 0 < gap ν a →
          limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop ≤
              ENNReal.ofReal (x ^ 2) * boxConstant box ν a) :
    k ∈ exactFutureEnds α F := by
  refine ⟨π, hπ, fun x hx g hg hlong ν _ hν a ha ↦ ?_⟩
  have hX : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X :=
    ⟨x + 1, hg.eventually_le_const (lt_add_one x)⟩
  have hlogb := hbox.isLogarithmicBox
  have h1 (ν' : Kernel α ℝ) (hν' : ν' ∈ productClass (fun _ ↦ F)) [IsMarkovKernel ν'] (c : α)
      (hc : 0 < gap ν' c) :=
    ((limsup_div_log_t_add_two_le (g := g)
      fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _).trans
        (hup x hx g hg hlong ν' hν' c hc)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (boxConstant_lt_top hlogb hν' hc))
  have : Nonempty α := ⟨a⟩
  obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ (ν b)[id])
  have hlow := le_liminf_div_log_t hF hK hg (hπ.isBatched g)
    (isConsistentAtBatchEnds_of_limsup_lt_top hX h1) hν ha
    (ho ▸ hreg _ (hν a) _ (hν o) (by rw [ho]; exact sub_pos.1 ha))
    (isBigO_log_t_of_limsup_lt_top hX (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (h1 ν hν a ha))
  exact tendsto_of_le_liminf_of_limsup_le hlow ((hup x hx g hg hlong ν hν a ha).trans
    (mul_le_mul_right (boxConstant_le_of_isOptimalBox hbox hν ha) _))

/-- [INC-P019, proof of Corollary `cor:ends`] With an optimal box, regular pairs and a strong guard,
no future end is needed: `k⋆(F) = 0`. -/
lemma isLeast_exactFutureEnds_zero (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (hbox : IsOptimalBox F box)
    (hreg : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] → IsRegularPair F P Q[id])
    {Ψ : TwoSampleStatistic} (hΨ : IsStrongGuard F Ψ) : IsLeast (exactFutureEnds α F) 0 := by
  refine ⟨?_, fun _ _ ↦ Nat.zero_le _⟩
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hinfo, hup⟩ := exact_strong_guard hF hK (Fintype.equivFin α).symm hbox.isLogarithmicBox
    le_rfl hΨ
  exact mem_exactFutureEnds_of_le_boxConstant hF hK hbox hreg (by exact_mod_cast hinfo)
    fun x hx g hg _ ν _ hν a ha ↦
      (limsup_le_limsup_of_le (f := map g.t atTop) g.strictMono.tendsto_atTop).trans
        (hup x hx g hg ν hν a ha)

/-- [INC-P019, proof of Corollary `cor:ends`] With an optimal box, regular pairs and a guard, two
future ends suffice; one does not if the class is fragile: `k⋆(F) = 2`. -/
lemma isLeast_exactFutureEnds_two (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (hbox : IsOptimalBox F box)
    (hreg : ∀ P ∈ F, ∀ Q ∈ F, P[id] < Q[id] → IsRegularPair F P Q[id])
    {Ψ : TwoSampleStatistic} (hΨ : IsGuard F Ψ) (hfr : IsFragile F) :
    IsLeast (exactFutureEnds α F) 2 := by
  constructor
  · have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨hinfo, hup⟩ := exact_guard hF hK (Fintype.equivFin α).symm hbox.isLogarithmicBox
      le_rfl hΨ
    exact mem_exactFutureEnds_of_le_boxConstant hF hK hbox hreg (by exact_mod_cast hinfo) hup
  · intro k hk
    by_contra! hlt
    obtain ⟨π, hπ, hlim⟩ := exactFutureEnds_mono (Nat.le_of_lt_succ hlt) hk
    exact exact_fragile hF hK hbox.isLogarithmicBox hfr le_rfl
      ⟨π, by exact_mod_cast hπ, fun g hg hlong ν _ hν a ha ↦
        (hlim 1 le_rfl g hg hlong ν hν a ha).limsup_eq.le⟩

end General

/-- A nonzero measure for which the identity is almost everywhere equal to `c` has the least element
`c` of its support as an atom. -/
lemma isLeast_support_of_ae_eq_const {ρ : Measure ℝ} [NeZero ρ] {c : ℝ}
    (h : id =ᵐ[ρ] fun _ ↦ c) : IsLeast ρ.support c ∧ 0 < ρ {c} := by
  have h0 : ρ {c}ᶜ = 0 := h
  have hc : 0 < ρ {c} := by
    refine pos_iff_ne_zero.2 fun h1 ↦ NeZero.ne ρ (Measure.measure_univ_eq_zero.1 ?_)
    rw [← Set.union_compl_self {c}]
    exact measure_union_null h1 h0
  refine ⟨⟨?_, fun y hy ↦ ?_⟩, hc⟩
  · rw [Measure.mem_support_iff_forall]
    exact fun U hU ↦ hc.trans_le (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))
  · by_contra! hlt
    rw [Measure.mem_support_iff_forall] at hy
    exact (hy _ (Iio_mem_nhds hlt)).ne' (measure_mono_null (fun z hz ↦ ne_of_lt hz) h0)

/-- **Corollary `cor:ends`(iii)** [INC-P019]: for an exponential family, or its restriction to an
open interval `Θ` of parameters, `k⋆ = 0` if `inf Θ > -∞` or if the support of `ρ` has a least
element which is an atom, and `k⋆ = 2` otherwise. If `ρ` is a point mass, no arm is sub-optimal. -/
theorem ends_exp_family {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {ρ : Measure ℝ} [NeZero ρ] (_hreg : IsOpen (integrableExpSet id ρ)) {Θ : Set ℝ} (hΘ : IsOpen Θ)
    (hΘ' : Θ.OrdConnected) (hΘ₀ : Θ.Nonempty) (hsub : Θ ⊆ integrableExpSet id ρ) :
    ((BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
      IsLeast (exactFutureEnds α (ρ.expFamily id '' Θ)) 0) ∧
    (¬ (BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀}) →
      IsLeast (exactFutureEnds α (ρ.expFamily id '' Θ)) 2) := by
  obtain ⟨box, hbox⟩ := families_exp_family_satisfiable.2 ρ
  have hopt := isOptimalBox_expFamilyIndex hΘ hΘ' hsub hbox
  have hF := isLawClass_expFamily hΘ hΘ₀ hsub
  have hreg (P : Measure ℝ) (hP : P ∈ ρ.expFamily id '' Θ) (Q : Measure ℝ)
      (hQ : Q ∈ ρ.expFamily id '' Θ) (hPQ : P[id] < Q[id]) :=
    (isRegularPair_expFamily hΘ hΘ' hsub hP hQ hPQ).1
  by_cases hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c
  · obtain ⟨⟨Ψ, hΨ⟩, hstrong, hfr⟩ := guard_exp_family hρ hΘ hΘ' hΘ₀ hsub
    refine ⟨fun h ↦ ?_, fun h ↦ isLeast_exactFutureEnds_two hF hK hopt hreg hΨ (hfr h)⟩
    obtain ⟨Ψ', hΨ'⟩ := hstrong h
    exact isLeast_exactFutureEnds_zero hF hK hopt hreg hΨ'
  -- a point mass: the laws of the family have the same mean
  push Not at hρ
  obtain ⟨c, hc⟩ := hρ
  refine ⟨fun _ ↦ ⟨?_, fun _ _ ↦ Nat.zero_le _⟩,
    fun h ↦ absurd (Or.inr ⟨c, isLeast_support_of_ae_eq_const hc⟩) h⟩
  have hmean (P : Measure ℝ) (hP : P ∈ ρ.expFamily id '' Θ) : P[id] = c := by
    obtain ⟨θ, hθ, rfl⟩ := hP
    have := Measure.isProbabilityMeasure_expFamily (hsub hθ)
    rw [integral_congr_ae ((Measure.expFamily_absolutelyContinuous ρ id θ).ae_le hc)]
    simp
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  refine ⟨_, by exact_mod_cast (levels_zero hK (Fintype.equivFin α).symm box le_rfl one_pos).1,
    fun x _ g _ _ ν _ hν a ha ↦ absurd ha (not_lt.2 ?_)⟩
  rw [gap, hmean _ (hν a), sub_nonpos]
  exact ciSup_le fun b ↦ (hmean _ (hν b)).le

end Incognita.P019
