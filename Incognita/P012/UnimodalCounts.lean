/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.TwoLevel
public import Incognita.P012.Unimodal

/-! # P012, after `cor:unimodal`: `BSP(ε)` pulls the non-neighbours `o(log t_ℓ)` times

Proof of the frozen statement `Incognita.Statements.P012.unimodal_bsp_nonneighbour_count`, the end
of the text after [INC-P012, Corollary `cor:unimodal`].

* `BSP.tendsto_integral_pullCount_div_log`: at a regular instance, `BSP(ε)` pulls an arm `b` with
  `η⋆_b = 0` only `o(log t_ℓ)` times, by `BSP.exists_integral_pullCount_le` with `δ_1 → 0`;
* `one_le_mul_klBer_of_adj`: a feasible allocation at `(μ(θ), 0)` has `η_c kl(m_c, m⋆) ≥ 1` at every
  neighbour `c` of `a⋆(θ)`;
* `allocation_eq_zero_of_not_adj`: hence `η⋆_b = 0` at the non-neighbours `b`: removing the weight
  of `b` keeps the allocation feasible, and lowers the objective. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Finset Filter
open Incognita.BatchedBandits
open LMLExplore (klBer)
open LMLExplore.Bandits (bernoulliBandit)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

section NonNeighbours

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- At a regular instance `θ`, an arm `b ≠ a⋆(θ)` to which the allocation `η⋆ = η_σ(μ(θ), a⋆(θ), 0)`
gives no weight has `E_θ[N_b(t_ℓ)] / log t_ℓ → 0` under `BSP(ε)`: `BSP.exists_integral_pullCount_le`
for every small `δ_1`. -/
lemma BSP.tendsto_integral_pullCount_div_log [Nontrivial α] {Θ : Set (Kernel α ℝ)}
    (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : IsRegularIn Θ θ) {b : α} (hb : b ≠ bestArm θ)
    (hη : BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0 b = 0) :
    Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (bsp Θ e ε g) (Environment.bandit θ))) / Real.log (g.t ℓ)) atTop (𝓝 0) := by
  have hε0 := hε.1
  set η := BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0
  set A := (1 + 3 * ε / 4) * (x + 1) ^ 2
  have hA : 0 < A := by positivity
  refine tendsto_order.2 ⟨fun r hr0 ↦ Eventually.of_forall fun ℓ ↦ hr0.trans_le
    (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Real.log_natCast_nonneg _)),
    fun r hr0 ↦ ?_⟩
  -- the choice of `δ_1`
  obtain ⟨δ₁, hδ0, hδr, hδ, hδ'⟩ : ∃ δ₁ : ℝ, 0 ≤ δ₁ ∧ A * δ₁ < r ∧
      ((confusing Θ θ).Nonempty → 0 < δ₁ ∧ ∀ b, b ≠ bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b) ∧
      (confusing Θ θ = ∅ → δ₁ = 0) := by
    rcases (confusing Θ θ).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, by simpa using hr0, fun h' ↦ absurd h h'.ne_empty, fun _ ↦ rfl⟩
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b, 0 < η b → δ ≤ ε / 20 * η b := by
      refine eventually_all.2 fun b ↦ ?_
      by_cases hb : 0 < η b
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 20 * η b by positivity)] with δ hδ _
        exact hδ.2.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hb
    obtain ⟨δ, h1, h2⟩ := (h1.and (Ioo_mem_nhdsGT (show 0 < r / A by positivity))).exists
    exact ⟨δ, h2.1.le, by linarith [(lt_div_iff₀ hA).1 h2.2], fun _ ↦ ⟨h2.1, fun b _ ↦ h1 b⟩,
      fun h' ↦ absurd h' h.ne_empty⟩
  obtain ⟨c, hc⟩ := BSP.exists_integral_pullCount_le hΘ e hε g hx hg θ hθ hr rfl hδ0 hδ hδ'
    (lt_add_one x)
  have hlim : Tendsto (fun ℓ ↦ A * δ₁ + (g.logEnd ℓ ^ (-(1 / 4 : ℝ)) + c / g.logEnd ℓ)) atTop
      (𝓝 (A * δ₁)) := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      g.tendsto_logEnd_atTop).add (tendsto_const_nhds (x := c).div_atTop g.tendsto_logEnd_atTop)
    simpa using h.const_add (A * δ₁)
  filter_upwards [hc, eventually_ge_atTop 1, hlim.eventually_lt_const hδr] with ℓ hℓ hℓ1 hℓr
  have hL : 0 < g.logEnd ℓ := g.logEnd_pos hℓ1
  refine lt_of_le_of_lt ((div_le_iff₀ hL).2 ((hℓ b hb).trans_eq ?_)) hℓr
  have hpow : g.logEnd ℓ ^ (-(1 / 4 : ℝ)) * g.logEnd ℓ = g.logEnd ℓ ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add_one hL.ne']
    norm_num
  change A * (η b + δ₁) * g.logEnd ℓ + g.logEnd ℓ ^ (3 / 4 : ℝ) + c = _
  rw [hη, ← hpow]
  field_simp
  ring

variable [Nonempty α] {G : SimpleGraph α}

/-- A feasible allocation at `(μ(θ), 0)` in `Θ_U` has `η_c kl(m_c, m⋆) ≥ 1` at every neighbour `c`
of `a = a⋆(θ)`: this is its constraint at the alternative at the boundary that moves `m_c` to
`m⋆`. -/
lemma one_le_mul_klBer_of_adj {θ : Kernel α ℝ} (hθ : θ ∈ unimodalClass G) {η : α → ℝ}
    (hη : η ∈ BSP.feasible (unimodalClass G) (meanVec θ) (bestArm θ) 0) {c : α}
    (hc : G.Adj (bestArm θ) c) :
    1 ≤ ENNReal.ofReal (η c) * klBer (meanVec θ c) (meanVec θ (bestArm θ)) := by
  have hsub := unimodalClass_subset G
  have h1 (l : Kernel α ℝ) (hl : l ∈ confusing (unimodalClass G) θ) :
      1 ≤ ∑ b, ((η b).toNNReal : ℝ≥0∞) * klDiv (θ b) (l b) := by
    refine ((hη.2.2 l (BSP.confusing_subset_localAlternatives _ θ hl)).trans_eq
      (sum_congr rfl fun b _ ↦ ?_)).trans (sum_le_sum_of_subset (subset_univ (univ.erase _)))
    rw [klDiv_eq_klBer_meanVec hθ.1 hl.1.1.1, ENNReal.ofReal]
  obtain ⟨p, hp, ⟨a, ha⟩, rfl⟩ := id hθ.1
  have hbest := (mem_bernoulliClass_and_bestArm_eq hp ha).2
  rw [hbest] at hc ⊢
  have h2 := le_sum_mul_klDiv_of_mem_boundaryAlternatives
    (isStructuredClass_of_subset_bernoulliClass hsub) hθ h1
    (update_mem_boundaryAlternatives_unimodalClass hp ha hθ hc)
  simp only [klDiv_bernoulliBandit_update, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true] at h2
  simpa only [ENNReal.ofReal, meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit] using h2

/-- At `θ ∈ Θ_U`, the allocation `η⋆ = η_s(μ(θ), a, 0)`, `a = a⋆(θ)`, gives no weight to the arms
that are not neighbours of `a`. The constraint of a confusing instance holds with one neighbour of
`a` alone, so `η⋆` with `η⋆_b` replaced by `0` is feasible, with a smaller objective if
`η⋆_b > 0`. -/
lemma allocation_eq_zero_of_not_adj {s : ℝ} (hs : 0 < s) {θ : Kernel α ℝ}
    (hθ : θ ∈ unimodalClass G) {b : α} (hb : b ≠ bestArm θ) (hbG : ¬ G.Adj (bestArm θ) b) :
    BSP.allocation (unimodalClass G) s (meanVec θ) (bestArm θ) 0 b = 0 := by
  have hsub := unimodalClass_subset G
  have : Nontrivial α := ⟨⟨b, bestArm θ, hb⟩⟩
  have hlt (c : α) (hc : c ≠ bestArm θ) : meanVec θ c < meanVec θ (bestArm θ) :=
    meanVec_lt_bestArm_of_mem_bernoulliClass hθ.1 hc
  obtain ⟨hmem, hmin, -⟩ := allocation_spec hsub hs hlt (feasible_meanVec_nonempty hsub hθ)
  set η := BSP.allocation (unimodalClass G) s (meanVec θ) (bestArm θ) 0
  by_contra h0
  have hpos : 0 < η b := (hmem.1 b).lt_of_ne' h0
  have hη' : Function.update η b 0 ∈
      BSP.feasible (unimodalClass G) (meanVec θ) (bestArm θ) 0 := by
    refine ⟨fun c ↦ ?_, by rw [Function.update_of_ne hb.symm, hmem.2.1], fun l hl ↦ ?_⟩
    · rcases eq_or_ne c b with rfl | hc
      · simp
      · simpa [Function.update_of_ne hc] using hmem.1 c
    · rw [localAlternatives_zero_eq_confusing hsub hθ] at hl
      obtain ⟨c, hc, hcl⟩ := exists_adj_klBer_le_klDiv hθ hl
      have hcb : c ≠ b := fun h ↦ hbG (h ▸ hc)
      rw [klDiv_eq_klBer_meanVec hθ.1 hl.1.1.1] at hcl
      calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (η c) * klBer (meanVec θ c) (meanVec θ (bestArm θ)) :=
            one_le_mul_klBer_of_adj hθ hmem hc
        _ ≤ ENNReal.ofReal (Function.update η b 0 c) * klBer (meanVec θ c) (meanVec l c) := by
            rw [Function.update_of_ne hcb]
            gcongr
        _ ≤ _ := single_le_sum (f := fun c ↦ ENNReal.ofReal (Function.update η b 0 c) *
            klBer (meanVec θ c) (meanVec l c)) (fun _ _ ↦ zero_le)
            (mem_erase.2 ⟨hc.ne', mem_univ c⟩)
  refine (hmin hη').not_gt (sum_lt_sum (fun c hc ↦ ?_) ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩, ?_⟩)
  · rcases eq_or_ne c b with rfl | hcb
    · rw [Function.update_self, zero_mul, Real.zero_rpow (by linarith)]
      exact Real.rpow_nonneg (mul_nonneg hpos.le (sub_pos.2 (hlt c hb)).le) _
    · rw [Function.update_of_ne hcb]
  · rw [Function.update_self, zero_mul, Real.zero_rpow (by linarith)]
    exact Real.rpow_pos_of_pos (mul_pos hpos (sub_pos.2 (hlt b hb))) _

end NonNeighbours

/-- [INC-P012, Corollary `cor:unimodal`, the exploration of the non-neighbours in the text after it]
For `ε ∈ (0, 1)`, on every grid with ratio limit `x ∈ (1, ∞)`, under `BSP(ε)` on `Θ_U`, for every
`θ ∈ Θ_U` and every arm `b ≠ a⋆(θ)` that is not a neighbour of `a⋆(θ)`,
`E_θ[N_b(t_ℓ)] / log t_ℓ → 0`: the allocation gives no weight to `b`. -/
theorem unimodal_bsp_nonneighbour_count {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {b : α} (hb : b ≠ Bandits.bestArm θ) (hbG : ¬ G.Adj (Bandits.bestArm θ) b) :
    Filter.Tendsto (fun ℓ : ℕ ↦
        (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
            (Learning.Environment.bandit θ))) / Real.log (g.t ℓ))
      Filter.atTop (nhds 0) := by
  subst hΘ
  exact BSP.tendsto_integral_pullCount_div_log (unimodalClass_subset G) e hε g hx hg θ hθ
    (isRegularIn_unimodalClass hθ) hb
    (allocation_eq_zero_of_not_adj (exponent_pos hε.1) hθ hb hbG)

end Incognita.P012
