/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.AffineRegular
public import Incognita.P012.BernoulliBoundary
public import Incognita.P012.BSP.Upper
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # P012, Corollary `cor:unimodal`: unimodal Bernoulli bandits

Proofs of the frozen statements of [INC-P012, Corollary `cor:unimodal`], each with exactly the type
of `Incognita.Statements.P012.<name>`:

* `unimodal_constants`: `Θ_U ⊆ Θ_B`, every instance is regular, and
  `C_∂(θ) = C(θ) = ∑_{b ∈ N(a)} Δ_b / kl(m_b, m⋆)`;
* `unimodal_regret_lower` (i), `unimodal_hy` (ii), `unimodal_bsp` (iii).

As in the paper, a confusing instance raises a neighbour of `a⋆(θ)` above `m⋆`
(`exists_adj_klBer_le_klDiv`), and moving the mean of a neighbour to `q` near `m⋆` keeps it
unimodal, the increasing paths being rerouted through the edge between that neighbour and `a⋆(θ)`
(`update_mem_unimodalClass`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits
open LMLExplore (klBer)
open LMLExplore.Bandits (bernoulliBandit)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

section Unimodal

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {G : SimpleGraph α}

/-- `Θ_U ⊆ Θ_B` [INC-P012, proof of Corollary `cor:unimodal`, Step 1]. -/
lemma unimodalClass_subset (G : SimpleGraph α) : unimodalClass G ⊆ bernoulliClass α :=
  fun _ h ↦ h.1

/-- [INC-P012, proof of Corollary `cor:unimodal`, Step 2] A confusing instance `λ` of `θ ∈ Θ_U` has
a neighbour `b` of `a = a⋆(θ)` with `KL(θ_b, λ_b) ≥ kl(m_b, m⋆)`: the second vertex of the
increasing path of `λ` from `a`. -/
lemma exists_adj_klBer_le_klDiv {θ l : Kernel α ℝ} (hθ : θ ∈ unimodalClass G)
    (hl : l ∈ confusing (unimodalClass G) θ) :
    ∃ b, G.Adj (bestArm θ) b ∧
      klBer (meanVec θ b) (meanVec θ (bestArm θ)) ≤ klDiv (θ b) (l b) := by
  obtain ⟨hlU, hne, hla⟩ := (mem_confusing_iff_meanVec (unimodalClass_subset G) hθ).1 hl
  obtain ⟨b, ⟨hadj, hlt⟩, -⟩ := Relation.TransGen.head'_iff.1 (hlU.2 _ hne.symm)
  refine ⟨b, hadj, ?_⟩
  rw [klDiv_eq_klBer_meanVec hθ.1 hlU.1]
  rw [hla] at hlt
  have h := meanVec_lt_bestArm_of_mem_bernoulliClass hθ.1 hadj.ne'
  exact LMLExplore.monotoneOn_klBer _ h.le (h.trans hlt).le hlt.le

variable [DecidableEq α]

/-- [INC-P012, proof of Corollary `cor:unimodal`, Step 3] For `θ ∈ Θ_U` with means `p` and optimal
arm `a`, moving the mean of a neighbour `b` of `a` to `q ∈ (m_b, 1)`, `q ≠ m⋆`, gives an instance of
`Θ_U`: an edge of an increasing path of `θ` that does not start from `b` is still increasing, and
the paths are rerouted through the edge `{a, b}`. -/
lemma update_mem_unimodalClass {p : α → I} (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) {a : α}
    (ha : ∀ b ≠ a, (p b : ℝ) < p a) (hU : bernoulliBandit p ∈ unimodalClass G) {b : α}
    (hab : G.Adj a b) {q : I} (hbq : (p b : ℝ) < q) (hq1 : (q : ℝ) < 1) (hqa : (q : ℝ) ≠ p a) :
    bernoulliBandit (Function.update p b q) ∈ unimodalClass G := by
  have hba : b ≠ a := hab.ne'
  obtain ⟨hmem, hbest⟩ := update_mem_bernoulliClass hp ha hba ((hp b).1.trans hbq) hq1 hqa
  have hpath := hU.2
  rw [(mem_bernoulliClass_and_bestArm_eq hp ha).2] at hpath
  have hm (r : α → I) (c : α) : meanVec (bernoulliBandit r) c = r c :=
    LMLExplore.Bandits.integral_id_bernoulliBandit r c
  refine ⟨hmem, fun c hc ↦ ?_⟩
  rw [hbest] at hc ⊢
  simp only [hm] at hpath ⊢
  -- the edges that do not start from `b`
  have hedge {c c' : α} (hcb : c ≠ b) (h : G.Adj c c' ∧ (p c : ℝ) < p c') :
      G.Adj c c' ∧ (Function.update p b q c : ℝ) < Function.update p b q c' := by
    refine ⟨h.1, ?_⟩
    rw [Function.update_of_ne hcb]
    rcases eq_or_ne c' b with rfl | hc'
    · simpa using h.2.trans hbq
    · simpa [Function.update_of_ne hc'] using h.2
  split_ifs at hc ⊢ with hlt
  · -- `q < m⋆`: the paths end at `a`
    have hlast : G.Adj b a ∧ (Function.update p b q b : ℝ) < Function.update p b q a := by
      simpa [Function.update_of_ne hba.symm] using ⟨hab.symm, hlt⟩
    induction hpath c hc using Relation.TransGen.head_induction_on with
    | @single c h =>
      rcases eq_or_ne c b with rfl | hcb
      exacts [.single hlast, .single (hedge hcb h)]
    | @head c c' h _ ih =>
      rcases eq_or_ne c b with rfl | hcb
      · exact .single hlast
      rcases eq_or_ne c' a with rfl | hc'
      exacts [.single (hedge hcb h), .head (hedge hcb h) (ih hc')]
  · -- `q > m⋆`: the paths end at `b`
    have hlast : G.Adj a b ∧ (Function.update p b q a : ℝ) < Function.update p b q b := by
      simpa [Function.update_of_ne hba.symm] using
        (⟨hab, lt_of_le_of_ne (not_lt.1 hlt) hqa.symm⟩ : G.Adj a b ∧ (p a : ℝ) < q)
    rcases eq_or_ne c a with rfl | hca
    · exact .single hlast
    induction hpath c hca using Relation.TransGen.head_induction_on with
    | @single c h => exact .tail (.single (hedge hc h)) hlast
    | @head c c' h _ ih =>
      rcases eq_or_ne c' b with rfl | hcb'
      · exact .single (hedge hc h)
      rcases eq_or_ne c' a with rfl | hca'
      exacts [.tail (.single (hedge hc h)) hlast, .head (hedge hc h) (ih hcb' hca')]

/-- [INC-P012, proof of Corollary `cor:unimodal`, Step 3] For `θ ∈ Θ_U` with means `p` and optimal
arm `a`, the instance `θ` with the mean of a neighbour `b` of `a` moved to `m⋆` is in `∂Λ(θ)`. -/
lemma update_mem_boundaryAlternatives_unimodalClass {p : α → I}
    (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) {a : α} (ha : ∀ b ≠ a, (p b : ℝ) < p a)
    (hU : bernoulliBandit p ∈ unimodalClass G) {b : α} (hab : G.Adj a b) :
    bernoulliBandit (Function.update p b (p a)) ∈
      boundaryAlternatives (unimodalClass G) (bernoulliBandit p) := by
  have hba : b ≠ a := hab.ne'
  have hbest := (mem_bernoulliClass_and_bestArm_eq hp ha).2
  have hm (r : α → I) (c : α) : meanVec (bernoulliBandit r) c = r c :=
    LMLExplore.Bandits.integral_id_bernoulliBandit r c
  have hsub := unimodalClass_subset G
  let f : ℝ → α → ℝ := fun q ↦ Function.update (fun c ↦ (p c : ℝ)) b q
  have hf : Tendsto f (𝓝 (p a)) (𝓝 fun c ↦ (Function.update p b (p a) c : ℝ)) := by
    have h : f (p a) = fun c ↦ (Function.update p b (p a) c : ℝ) :=
      funext fun c ↦ (Function.apply_update (fun _ (x : I) ↦ (x : ℝ)) p b (p a) c).symm
    exact h ▸ (continuous_const.update b continuous_id).tendsto _
  have hfq (q : I) : meanVec (bernoulliBandit (Function.update p b q)) = f q := funext fun c ↦ by
    rw [hm]
    exact Function.apply_update (fun _ (x : I) ↦ (x : ℝ)) p b q c
  have hfa (q : I) : meanVec (bernoulliBandit (Function.update p b q)) a =
      meanVec (bernoulliBandit p) a := by
    rw [hm, hm, Function.update_of_ne hba.symm]
  refine mem_boundaryAlternatives_of_mem_closure hsub hU (fun c ↦ ?_)
    (mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Iio (p a : ℝ)))) ?_)
    (mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (p a : ℝ)))) ?_)
  · rcases eq_or_ne c b with rfl | hcb
    · simpa using hp a
    · simpa [Function.update_of_ne hcb] using hp c
  · filter_upwards [Ioo_mem_nhdsLT (ha b hba)] with q hq
    have hq1 : q < 1 := hq.2.trans (hp a).2
    obtain ⟨q, rfl⟩ : ∃ q' : I, (q' : ℝ) = q := ⟨⟨q, ((hp b).1.trans hq.1).le, hq1.le⟩, rfl⟩
    refine ⟨_, ⟨update_mem_unimodalClass hp ha hU hab hq.1 hq1 hq.2.ne, ?_, ?_⟩, hfq q⟩
    · rw [(update_mem_bernoulliClass hp ha hba ((hp b).1.trans hq.1) hq1 hq.2.ne).2, hbest,
        ite_eq_left hq.2]
    · rw [hbest, hfa]
  · filter_upwards [Ioo_mem_nhdsGT (hp a).2] with q hq
    have hq0 : 0 < q := (hp a).1.trans hq.1
    obtain ⟨q, rfl⟩ : ∃ q' : I, (q' : ℝ) = q := ⟨⟨q, hq0.le, hq.2.le⟩, rfl⟩
    refine ⟨_, (mem_confusing_iff_meanVec hsub hU).2
      ⟨update_mem_unimodalClass hp ha hU hab ((ha b hba).trans hq.1) hq.2 hq.1.ne', ?_, ?_⟩, hfq q⟩
    · rw [(update_mem_bernoulliClass hp ha hba hq0 hq.2 hq.1.ne').2, hbest,
        ite_eq_right (not_lt.2 hq.1.le)]
      exact hba
    · rw [hbest, hfa]

omit [DecidableEq α] in
/-- [INC-P012, proof of Corollary `cor:unimodal`, Step 4] Every `θ ∈ Θ_U` is regular in `Θ_U`: the
rescaling of `lem:affine-regular` preserves the strict inequalities between the means, hence the
optimal arm and the increasing paths. -/
lemma isRegularIn_unimodalClass [Nontrivial α] {θ : Kernel α ℝ} (hθ : θ ∈ unimodalClass G) :
    IsRegularIn (unimodalClass G) θ := by
  obtain ⟨-, h, hreg⟩ := isRegularIn_of_affine_rescaling (unimodalClass_subset G) hθ rfl rfl rfl rfl
  refine hreg fun l hl _ p hp ↦ ?_
  obtain ⟨-, h01, -, hlt, -⟩ := h (meanVec l) (meanVec_mem_Ioo hl.1)
  simp only [← hp] at h01 hlt
  obtain ⟨hmem, hbest⟩ := mem_bernoulliClass_and_bestArm_eq h01 (a := bestArm l) fun b hb ↦
    hlt _ _ (meanVec_lt_bestArm_of_mem_bernoulliClass hl.1 hb)
  refine ⟨hmem, fun c hc ↦ ?_⟩
  rw [hbest] at hc ⊢
  refine Relation.TransGen.mono (fun b c hbc ↦ ⟨hbc.1, ?_⟩) _ _ (hl.2 c hc)
  simp only [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit]
  exact hlt _ _ hbc.2

end Unimodal

/-- [INC-P012, Corollary `cor:unimodal`, the class and the constants] `Θ_U ⊆ Θ_B` satisfies
Assumption `ass:class`, every `θ ∈ Θ_U` is regular in `Θ_U`, and
`C_∂(θ) = C(θ) = ∑_{b ∈ N(a)} Δ_b(θ) / kl(m_b(θ), m⋆)`, `N(a)` the neighbours of `a = a⋆(θ)`. -/
theorem unimodal_constants {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G) :
    Θ ⊆ Incognita.BatchedBandits.bernoulliClass α ∧
      Incognita.BatchedBandits.IsStructuredClass Θ ∧
      ∀ θ ∈ Θ,
        Incognita.BatchedBandits.IsRegularIn Θ θ ∧
          Incognita.BatchedBandits.boundaryConstant Θ θ =
            Incognita.BatchedBandits.structuredConstant Θ θ ∧
          Incognita.BatchedBandits.structuredConstant Θ θ =
            ∑ b ∈ G.neighborFinset (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
              LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                (⨆ c, Incognita.BatchedBandits.meanVec θ c) := by
  classical
  subst hΘ
  have hsub := unimodalClass_subset G
  have hS := isStructuredClass_of_subset_bernoulliClass hsub
  refine ⟨hsub, hS, fun θ hθ ↦ ⟨isRegularIn_unimodalClass hθ, ?_⟩⟩
  rw [show ⨆ c, meanVec θ c = meanVec θ (bestArm θ) from
    LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ]
  set a := bestArm θ with ha
  set S := ∑ b ∈ G.neighborFinset a, ENNReal.ofReal (gap θ b) / klBer (meanVec θ b) (meanVec θ a)
  have hkl (b : α) : klBer (meanVec θ b) (meanVec θ a) ≠ ∞ :=
    LMLExplore.klBer_ne_top (meanVec_mem_Ioo hθ.1 a)
  have hkl0 {b : α} (hb : G.Adj a b) : klBer (meanVec θ b) (meanVec θ a) ≠ 0 := fun h ↦
    (meanVec_lt_bestArm_of_mem_bernoulliClass hθ.1 hb.ne').ne ((LMLExplore.klBer_eq_zero_iff
      (Set.Ioo_subset_Icc_self (meanVec_mem_Ioo hθ.1 b))
      (Set.Ioo_subset_Icc_self (meanVec_mem_Ioo hθ.1 a))).1 h)
  -- Step 2: the weights `1 / kl(m_b, m⋆)` on the neighbours satisfy the constraints of `C(θ)`
  have hle : structuredConstant (unimodalClass G) θ ≤ S := by
    let W : α → ℝ≥0∞ := fun b ↦ if G.Adj a b then (klBer (meanVec θ b) (meanVec θ a))⁻¹ else 0
    refine (iInf₂_le W fun l hl ↦ ?_).trans_eq ?_
    · obtain ⟨b, hb, hbl⟩ := exists_adj_klBer_le_klDiv hθ hl
      calc (1 : ℝ≥0∞) = W b * klBer (meanVec θ b) (meanVec θ a) := by
            rw [show W b = _ from ite_eq_left hb]
            exact (ENNReal.inv_mul_cancel (hkl0 hb) (hkl b)).symm
        _ ≤ W b * klDiv (θ b) (l b) := by gcongr
        _ ≤ _ := Finset.single_le_sum (f := fun b ↦ W b * klDiv (θ b) (l b))
              (fun _ _ ↦ zero_le) (Finset.mem_univ b)
    · simp only [S, W, ite_mul, zero_mul, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
        div_eq_mul_inv, mul_comm (ENNReal.ofReal _)]
  -- Step 3: the alternatives at the boundary bound the weights of `C_∂(θ)` from below
  have hge : S ≤ boundaryConstant (unimodalClass G) θ := by
    refine le_iInf₂ fun η hη ↦ ?_
    refine (Finset.sum_le_sum fun b hb ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨p, hp, ⟨a', ha'⟩, rfl⟩ := id hθ.1
    obtain rfl : a = a' := (mem_bernoulliClass_and_bestArm_eq hp ha').2
    have h1 := hη _ (update_mem_boundaryAlternatives_unimodalClass hp ha' hθ hb)
    simp only [klDiv_bernoulliBandit_update, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    simp only [meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit]
    refine ENNReal.div_le_of_le_mul ?_
    calc ENNReal.ofReal (gap (bernoulliBandit p) b)
        = 1 * ENNReal.ofReal (gap (bernoulliBandit p) b) := (one_mul _).symm
      _ ≤ (η b * klBer (p b) (p a)) * ENNReal.ofReal (gap (bernoulliBandit p) b) := by gcongr
      _ = _ := by ring
  -- Step 4
  have hmid := boundary_le_structured hS hθ
  exact ⟨le_antisymm hmid (hle.trans hge), le_antisymm hle (hge.trans hmid)⟩

/-- [INC-P012, Corollary `cor:unimodal`(i)] On a grid with ratio limit `x > 1`, every learner
batched on it and consistent at its batch ends on `Θ_U` satisfies
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C(θ)` for `θ ∈ Θ_U`, with a `liminf` if its counts are
logarithmic: `thm:boundary`, as `C_∂(θ) = C(θ)`. -/
theorem unimodal_regret_lower {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (alg : Learning.Algorithm Unit α ℝ) (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ≤
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    ((∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) →
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ≤
        Filter.liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
            Real.log (g.t ℓ))) Filter.atTop) := by
  classical
  obtain ⟨-, hS, hC⟩ := unimodal_constants G hΘ
  rw [← (hC θ hθ).2.1]
  exact ⟨regret_limsup_boundary hS g hx hg alg hb hc θ hθ,
    regret_liminf_boundary hS g hx hg alg hb hc θ hθ⟩

/-- [INC-P012, Corollary `cor:unimodal`(ii)] HY of [INC-P000] with its default parameters belongs to
`𝓜_0`, and on every grid with ratio limit `x > 1` it is consistent at the batch ends on `Θ_U`, with
`lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² ∑_{b ≠ a} Δ_b(θ) / kl(m_b(θ), m⋆)` for `θ ∈ Θ_U`: the case of `Θ_B`,
`bernoulli_hy`. -/
theorem unimodal_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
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
                ∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
                  LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                    (⨆ c, Incognita.BatchedBandits.meanVec θ c))) := by
  subst hΘ
  have hsub := unimodalClass_subset G
  obtain ⟨hM, h⟩ := bernoulli_hy (α := α)
  refine ⟨hM, fun g x hx hg ↦ ⟨(h g x hx.le hg).1.mono hsub, fun θ _ hθ ↦ ?_⟩⟩
  rw [← (bernoulli_constants.2 θ (hsub hθ)).2]
  exact (h g x hx.le hg).2 θ (hsub hθ)

/-- [INC-P012, Corollary `cor:unimodal`(iii)] For `ε ∈ (0, 1)`, `BSP(ε)` belongs to `𝓜_0`, and on
every grid with ratio limit `x ∈ (1, ∞)` it is consistent at the batch ends on `Θ_U`, with
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)` for `θ ∈ Θ_U`; hence `κ(θ) = x² C(θ)`:
`thm:struct-upper`, every instance being regular. -/
theorem unimodal_bsp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.bsp Θ e ε g) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ →
            Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
                    (Learning.Environment.bandit θ))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
              ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ∧
            Incognita.BatchedBandits.batchEndConstant Θ g θ =
              ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  classical
  obtain ⟨hsub, -, hC⟩ := unimodal_constants G hΘ
  exact ⟨(bsp_infoModel_zero hsub e hε).2, fun g x hx hg ↦ ⟨bsp_isConsistent hsub e hε g hx hg,
    fun θ _ hθ ↦ ⟨bsp_limsup_regret hsub e hε g hx hg θ hθ (hC θ hθ).1,
      batchEndConstant_eq_of_regular hsub g hx hg θ hθ (hC θ hθ).1 (hC θ hθ).2.1⟩⟩⟩

end Incognita.P012
