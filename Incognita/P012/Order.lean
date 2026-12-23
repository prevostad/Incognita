/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BoundaryInfo
public import Incognita.P012.Linear
public import Incognita.P012.Lipschitz
public import Incognita.P012.TwoLevel
public import Incognita.P012.Unimodal

/-! # P012, Corollary `cor:order`: the order `x²` is exact when `C_∂(θ) > 0`

Proofs of the frozen statements of [INC-P012, Corollary `cor:order`], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `order_hy`: `0 < C_𝒫(θ) < ∞`, and HY of [INC-P000] attains `x² C_𝒫(θ)` on every structured class;
* `order_batchEndConstant`: `x² C_∂(θ) ≤ C_x(θ) ≤ κ(θ) ≤ x² C_𝒫(θ)`;
* `order_classes`: `C_∂(θ) = C(θ) > 0` on `Θ_B`, `Θ_U`, `Θ_Lip`, and on `Θ_lin` when `Λ(θ) ≠ ∅`.

For the four classes, the paper bounds `C(θ)` from below with a confusing instance; here
`C(θ) = C_∂(θ) > 0` follows from `lem:twolevel`(iv), an alternative at the boundary being given by
the proofs of the four corollaries. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

/-- [INC-P012, Corollary `cor:order`, the constant `C_𝒫` and the learner HY] Let `Θ` satisfy
Assumption `ass:class`. Then `0 < C_𝒫(θ) < ∞` for `θ ∈ Θ`; HY of [INC-P000] with its default
parameters belongs to `𝓜_0`, and on every grid with ratio limit `x ≥ 1` it is consistent at the
batch ends on `Θ`, with `lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² C_𝒫(θ)`: [INC-P000, Theorem `thm:main`]. -/
theorem order_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) :
    (∀ θ ∈ Θ, 0 < Incognita.BatchedBandits.allLawsConstant θ ∧
        Incognita.BatchedBandits.allLawsConstant θ < ⊤) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 ≤ x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ →
            Filter.Tendsto (fun ℓ : ℕ ↦
                ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                    ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                      ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy 1 2 g)
                        (Learning.Environment.bandit θ))) /
                    Real.log (g.t ℓ)))
              Filter.atTop (nhds (ENNReal.ofReal (x ^ 2) *
                Incognita.BatchedBandits.allLawsConstant θ)) := by
  have hK : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hdInf {θ : Kernel α ℝ} (hθ : θ ∈ Θ) {b : α} (hb : 0 < gap θ b) :=
    ENNReal.toReal_pos_iff.1 (Incognita.P000.toReal_dInf_pos (hΘ.1 hθ) hb)
  refine ⟨fun θ hθ ↦ ⟨?_, ?_⟩, Incognita.P000.hy_infoModel_zero hK zero_le_one le_rfl,
    fun g x hx hg ↦ ⟨(Incognita.P000.hy_isConsistent hK g hx hg zero_le_one le_rfl).mono hΘ.1,
      fun θ _ hθ ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := hΘ.2 θ hθ
    obtain ⟨b, hb⟩ := exists_ne a
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.2 (ha b hb)).ne' (hdInf hθ (ha b hb)).2.ne).trans_le
      (Finset.single_le_sum (f := fun b ↦ ENNReal.ofReal (gap θ b) /
        LMLExplore.Bandits.dInf unitLaws (θ b) (⨆ c, (θ c)[id])) (fun _ _ ↦ zero_le)
        (Finset.mem_filter.2 ⟨Finset.mem_univ b, ha b hb⟩))
  · exact ENNReal.sum_lt_top.2 fun b hb ↦ ENNReal.div_lt_top ENNReal.ofReal_ne_top
      (hdInf hθ (Finset.mem_filter.1 hb).2).1.ne'
  · have h := ENNReal.tendsto_ofReal
      (Incognita.P000.hy_tendsto_regret hK g hx hg zero_le_one le_rfl θ (hΘ.1 hθ))
    convert h using 2
    rw [ENNReal.ofReal_mul (sq_nonneg x), allLawsConstant,
      ENNReal.ofReal_sum_of_nonneg fun b _ ↦ div_nonneg gap_nonneg ENNReal.toReal_nonneg]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := hdInf hθ (Finset.mem_filter.1 hb).2
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hb'.1.ne' hb'.2.ne),
      ENNReal.ofReal_toReal hb'.2.ne]

/-- [INC-P012, Corollary `cor:order`, the bounds on `κ`] Let `Θ` satisfy Assumption `ass:class`,
`x ∈ [1, ∞)`, a grid with ratio limit `x`, and `θ ∈ Θ`. Then
`x² C_∂(θ) ≤ C_x(θ) ≤ κ(θ) ≤ x² C_𝒫(θ)`, and `C_∂(θ) ≤ κ(θ) / x² ≤ C_𝒫(θ)`: `lem:twolevel`(i),
`thm:twolevel`(ii) and the learner HY (`order_hy`). -/
theorem order_batchEndConstant {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    (ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ ≤
        Incognita.BatchedBandits.twoLevelConstant Θ x θ ∧
      Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
        Incognita.BatchedBandits.batchEndConstant Θ g θ ∧
      Incognita.BatchedBandits.batchEndConstant Θ g θ ≤
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.allLawsConstant θ) ∧
    (0 < Incognita.BatchedBandits.boundaryConstant Θ θ →
      Incognita.BatchedBandits.boundaryConstant Θ θ ≤
          Incognita.BatchedBandits.batchEndConstant Θ g θ / ENNReal.ofReal (x ^ 2) ∧
        Incognita.BatchedBandits.batchEndConstant Θ g θ / ENNReal.ofReal (x ^ 2) ≤
          Incognita.BatchedBandits.allLawsConstant θ) := by
  obtain ⟨-, hM, h⟩ := order_hy hΘ
  have h1 := mul_boundaryConstant_le_twoLevelConstant (Θ := Θ) (θ := θ) (x := x) (by linarith)
  have h2 : twoLevelConstant Θ x θ ≤ batchEndConstant Θ g θ :=
    le_iInf₂ fun alg halg ↦ regret_limsup_twoLevel hΘ g hx hg alg halg.1 halg.2 θ hθ
  have h3 : batchEndConstant Θ g θ ≤ ENNReal.ofReal (x ^ 2) * allLawsConstant θ :=
    (iInf₂_le _ ⟨hM.isBatched g, (h g x hx hg).1⟩).trans_eq ((h g x hx hg).2 θ hθ).limsup_eq
  have hx0 : ENNReal.ofReal (x ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨⟨h1, h2, h3⟩, fun _ ↦ ⟨?_, ENNReal.div_le_of_le_mul' h3⟩⟩
  rw [ENNReal.le_div_iff_mul_le (.inl hx0) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1.trans h2

/-- [INC-P012, Corollary `cor:order`, the condition on the four classes] `C_∂(θ) = C(θ) > 0` at
every instance of `Θ_B`, `Θ_U` and `Θ_Lip`, and at every instance of `Θ_lin` (distinct features)
with a confusing instance: an alternative at the boundary exists, and `lem:twolevel`(iv) applies. -/
theorem order_classes {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (∀ θ ∈ Incognita.BatchedBandits.bernoulliClass α,
      Incognita.BatchedBandits.boundaryConstant (Incognita.BatchedBandits.bernoulliClass α) θ =
          Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.bernoulliClass α) θ ∧
        0 < Incognita.BatchedBandits.structuredConstant
          (Incognita.BatchedBandits.bernoulliClass α) θ) ∧
    (∀ G : SimpleGraph α, ∀ θ ∈ Incognita.BatchedBandits.unimodalClass G,
      Incognita.BatchedBandits.boundaryConstant (Incognita.BatchedBandits.unimodalClass G) θ =
          Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.unimodalClass G) θ ∧
        0 < Incognita.BatchedBandits.structuredConstant
          (Incognita.BatchedBandits.unimodalClass G) θ) ∧
    (∀ (d : α → α → ℝ) (L : ℝ), (∀ b c, d b c = 0 ↔ b = c) → (∀ b c, d b c = d c b) →
      (∀ b c c', d b c' ≤ d b c + d c c') → 0 < L →
      ∀ θ ∈ Incognita.BatchedBandits.lipschitzClass d L,
        Incognita.BatchedBandits.boundaryConstant
              (Incognita.BatchedBandits.lipschitzClass d L) θ =
            Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.lipschitzClass d L) θ ∧
          0 < Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.lipschitzClass d L) θ) ∧
    (∀ (d : ℕ) (φ : α → EuclideanSpace ℝ (Fin d)) (D : Set (EuclideanSpace ℝ (Fin d))),
      Function.Injective φ → D.Nonempty → IsOpen D → Convex ℝ D →
      (∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ θ ∈ Incognita.BatchedBandits.linearClass φ D,
        (Incognita.BatchedBandits.confusing
          (Incognita.BatchedBandits.linearClass φ D) θ).Nonempty →
        Incognita.BatchedBandits.boundaryConstant
              (Incognita.BatchedBandits.linearClass φ D) θ =
            Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.linearClass φ D) θ ∧
          0 < Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.linearClass φ D) θ) := by
  classical
  have key {Θ : Set (Kernel α ℝ)} (hΘ : IsStructuredClass Θ) {θ : Kernel α ℝ} (hθ : θ ∈ Θ)
      (h : boundaryConstant Θ θ = structuredConstant Θ θ)
      (hne : (boundaryAlternatives Θ θ).Nonempty) :
      boundaryConstant Θ θ = structuredConstant Θ θ ∧ 0 < structuredConstant Θ θ :=
    ⟨h, h ▸ boundaryConstant_pos hΘ hθ hne⟩
  refine ⟨fun θ hθ ↦ ?_, fun G θ hθ ↦ ?_, fun d L hd0 hds hdt hL θ hθ ↦ ?_,
    fun d φ D hφ hDn hDo hDc hD θ hθ ⟨l, hl⟩ ↦ ?_⟩
  · obtain ⟨hS, hC⟩ := bernoulli_constants (α := α)
    refine key hS hθ (hC θ hθ).1 ?_
    obtain ⟨p, hp, ⟨a, ha⟩, rfl⟩ := hθ
    obtain ⟨b, hb⟩ := exists_ne a
    exact ⟨_, update_mem_boundaryAlternatives hp ha hb⟩
  · obtain ⟨-, hS, hC⟩ := unimodal_constants G rfl
    refine key hS hθ (hC θ hθ).2.1 ?_
    -- the last edge of an increasing path ends at `a⋆(θ)`
    obtain ⟨c, hc⟩ := exists_ne (bestArm θ)
    obtain ⟨b, -, hadj, -⟩ := Relation.TransGen.tail'_iff.1 (hθ.2 c hc)
    obtain ⟨p, hp, ⟨a, ha⟩, rfl⟩ := id hθ.1
    rw [(mem_bernoulliClass_and_bestArm_eq hp ha).2] at hadj
    exact ⟨_, update_mem_boundaryAlternatives_unimodalClass hp ha hθ hadj.symm⟩
  · obtain ⟨-, hS, hC⟩ := lipschitz_constants hd0 hds hdt hL rfl
    obtain ⟨c, hc⟩ := exists_ne (bestArm θ)
    obtain ⟨l0, hl0, -⟩ := exists_boundary_tent hd0 hds hdt hL hθ hc
    exact key hS hθ (hC θ hθ).2.1 ⟨l0, hl0⟩
  · obtain ⟨-, hS, hC⟩ := linear_constants hφ hDn hDo hDc hD rfl
    obtain ⟨l0, hl0, -⟩ := exists_boundary_klDiv_le hφ hDo hDc hD hθ hl
    exact key hS hθ (hC θ hθ) ⟨l0, hl0⟩

end Incognita.P012
