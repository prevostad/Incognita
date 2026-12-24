/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Bernoulli
public import Incognita.P012.BSP.Allocation

/-! # P012: alternatives at the boundary of a class of Bernoulli instances

For a class `Θ ⊆ Θ_B`, Definition `def:boundary` read on the vectors of means: a vector of
`(0, 1)^α` that is a limit of means of instances of `Θ` on both sides (`a⋆(θ)` optimal with the law
of `θ`, and confusing instances) is an alternative at the boundary
(`mem_boundaryAlternatives_of_mem_closure`). This is the part common to the proofs of
[INC-P012, Corollary `cor:linear`, Step 4] and [INC-P012, Corollary `cor:unimodal`, Step 3]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits
open LMLExplore (klBer)
open LMLExplore.Bandits (bernoulliBandit)

open scoped ENNReal Topology unitInterval

namespace Incognita.P012

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Θ : Set (Kernel α ℝ)} {θ : Kernel α ℝ}

omit [Fintype α] in
/-- A class included in `Θ_B` satisfies Assumption `ass:class`. -/
lemma isStructuredClass_of_subset_bernoulliClass [Finite α] (hΘ : Θ ⊆ bernoulliClass α) :
    IsStructuredClass Θ := by
  cases nonempty_fintype α
  exact ⟨hΘ.trans isStructuredClass_bernoulliClass.1,
    fun θ h ↦ isStructuredClass_bernoulliClass.2 θ (hΘ h)⟩

omit [Fintype α] [Nonempty α] in
/-- The divergence at an arm from an instance of `Θ_B` to a Bernoulli instance (where several arms
may have the largest mean) is `kl` of the means. -/
lemma klDiv_bernoulliBandit_eq_klBer [Countable α] (hθ : θ ∈ bernoulliClass α) (p : α → I)
    (b : α) :
    klDiv (θ b) (bernoulliBandit p b) = klBer (meanVec θ b) (p b) := by
  obtain ⟨q, -, -, rfl⟩ := hθ
  simp [meanVec]

/-- In a class `Θ ⊆ Θ_B`, the confusing instances of `θ ∈ Θ` are the instances with the mean `m⋆` at
`a = a⋆(θ)` and another optimal arm. -/
lemma mem_confusing_iff_meanVec (hΘ : Θ ⊆ bernoulliClass α) (hθ : θ ∈ Θ) {l : Kernel α ℝ} :
    l ∈ confusing Θ θ ↔
      l ∈ Θ ∧ bestArm l ≠ bestArm θ ∧ meanVec l (bestArm θ) = meanVec θ (bestArm θ) := by
  rw [← localAlternatives_zero_eq_confusing hΘ hθ]
  simp only [BSP.localAlternatives, Set.mem_ofPred_eq, abs_nonpos_iff, sub_eq_zero]

/-- **Alternatives at the boundary by their means** [INC-P012, Definition `def:boundary`]: let
`θ ∈ Θ ⊆ Θ_B` and `p ∈ (0, 1)^α`. If `p` is a limit of means of instances of `Θ` that give
`a = a⋆(θ)` the mean `m⋆` and have the optimal arm `a`, and a limit of means of confusing instances,
then `(Ber(p_b))_b ∈ ∂Λ(θ)`: `kl(p_b, ·)` and `kl(m_b, ·)` are continuous on `(0, 1)`. -/
lemma mem_boundaryAlternatives_of_mem_closure (hΘ : Θ ⊆ bernoulliClass α) (hθ : θ ∈ Θ) {p : α → I}
    (hp : ∀ b, (p b : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : (fun b ↦ (p b : ℝ)) ∈ closure (meanVec '' {l | l ∈ Θ ∧ bestArm l = bestArm θ ∧
      meanVec l (bestArm θ) = meanVec θ (bestArm θ)}))
    (h2 : (fun b ↦ (p b : ℝ)) ∈ closure (meanVec '' confusing Θ θ)) :
    bernoulliBandit p ∈ boundaryAlternatives Θ θ := by
  have hpa : (p (bestArm θ) : ℝ) = meanVec θ (bestArm θ) := by
    refine closure_minimal (t := {v : α → ℝ | v (bestArm θ) = meanVec θ (bestArm θ)}) ?_
      (isClosed_eq (continuous_apply _) continuous_const) h1
    rintro _ ⟨l, hl, rfl⟩
    exact hl.2.2
  have hθB := hΘ hθ
  have hm := meanVec_mem_Ioo hθB
  obtain ⟨q, -, -, hq⟩ := id hθB
  have hmq (b : α) : meanVec θ b = q b := by
    rw [hq]
    exact LMLExplore.Bandits.integral_id_bernoulliBandit q b
  have hkl := klDiv_bernoulliBandit_eq_klBer hθB p
  have hfin (b : α) : klBer (meanVec θ b) (p b) ≠ ∞ := LMLExplore.klBer_ne_top (hp b)
  refine ⟨fun b ↦ ?_, ?_, fun b ↦ hkl b ▸ hfin b, fun δ hδ ↦ ?_⟩
  · rw [LMLExplore.Bandits.bernoulliBandit_apply]
    exact bernoulliMeasure_mem_unitLaws _
  · rw [hmq] at hpa
    rw [hq, LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply,
      ← hq, Subtype.ext hpa]
  have hcont {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (b : α) :
      ContinuousAt (fun v : α → ℝ ↦ klBer r (v b)) fun b ↦ (p b : ℝ) :=
    ContinuousAt.comp (f := fun v : α → ℝ ↦ v b) (g := klBer r)
      ((klBer_continuousOn_monotone hr).1.continuousAt (Ioo_mem_nhds (hp b).1 (hp b).2))
      (continuous_apply b).continuousAt
  have hev : ∀ᶠ v in 𝓝 fun b ↦ (p b : ℝ), ∀ b, klBer (p b) (v b) ≤ ENNReal.ofReal δ ∧
      klBer (meanVec θ b) (v b) ≤ klBer (meanVec θ b) (p b) + ENNReal.ofReal δ := by
    refine eventually_all.2 fun b ↦ ?_
    refine (((hcont (hp b) b).eventually_lt continuousAt_const ?_).and
      ((hcont (hm b) b).eventually_lt continuousAt_const
        (ENNReal.lt_add_right (hfin b) (ENNReal.ofReal_pos.2 hδ).ne'))).mono
        fun v hv ↦ ⟨hv.1.le, hv.2.le⟩
    simpa [LMLExplore.klBer_self] using hδ
  obtain ⟨_, hv1, lm, ⟨hlm, hlma, hlmθ⟩, rfl⟩ := mem_closure_iff_nhds.1 h1 _ hev
  obtain ⟨_, hv2, lp, hlp, rfl⟩ := mem_closure_iff_nhds.1 h2 _ hev
  obtain ⟨hlp, hlpa, hlpθ⟩ := (mem_confusing_iff_meanVec hΘ hθ).1 hlp
  refine ⟨lm, hlm, lp, hlp, apply_eq_of_meanVec_eq hθB (hΘ hlm) hlmθ,
    apply_eq_of_meanVec_eq hθB (hΘ hlp) hlpθ, hlma, hlpa, ?_⟩
  have key {l : Kernel α ℝ} (hl : l ∈ Θ) (b : α)
      (h : klBer (p b) (meanVec l b) ≤ ENNReal.ofReal δ ∧ klBer (meanVec θ b) (meanVec l b) ≤
        klBer (meanVec θ b) (p b) + ENNReal.ofReal δ) :
      klDiv (bernoulliBandit p b) (l b) ≤ ENNReal.ofReal δ ∧
        klDiv (θ b) (l b) ≤ klDiv (θ b) (bernoulliBandit p b) + ENNReal.ofReal δ := by
    rw [klDiv_eq_klBer_meanVec hθB (hΘ hl), hkl]
    refine ⟨?_, h.2⟩
    obtain ⟨r, -, -, rfl⟩ := hΘ hl
    have hr : meanVec (bernoulliBandit r) b = r b :=
      LMLExplore.Bandits.integral_id_bernoulliBandit r b
    simpa [hr] using h.1
  rintro ρ (rfl | rfl) b
  exacts [key hlm b (hv1 b), key hlp b (hv2 b)]

end Incognita.P012
