/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.RelationsP012
public import Incognita.P012.TwoInstance

/-! # P012, after `cor:two` and `cor:twofull`: the optimal batch-end constant on two instances

Proofs of the frozen statements on `κ` [INC-P012, Definition `def:kappa`] in the text after
[INC-P012, Corollaries `cor:two` and `cor:twofull`], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `twoInstance_batchEndConstant`: `κ(θ°) = x C(θ°)` on `Θ_p`, approached by learners of `𝓜_0` that
  do not know `x`;
* `twoFull_batchEndConstant`: the bounds on `κ(θ^q)` on `Θ_{q,r}`, which are
  `BatchedBandits.Relations.batchEndConstant_twoFull_bounds`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

/-- [INC-P012, Corollary `cor:two`, the infimum in the text after it] For `p ∈ (1/2, 1)`, on every
grid with ratio limit `x ≥ 1`, `κ(θ°) = x C(θ°) = x / (2 k_p)` on the class `Θ_p`; and for every
`δ > 0` one learner of `𝓜_0`, chosen before `x` and the grid, is consistent at the batch ends with
`limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ ≤ (1 + δ) x C(θ°)`. The learner is `FEML(w^p, δ)`
(`twoInstance_feml`), and the lower bound is `twoInstance_regret_lower`. -/
theorem twoInstance_batchEndConstant {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ)))) :
    (∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 ≤ x →
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
      Incognita.BatchedBandits.batchEndConstant Θ g (Incognita.BatchedBandits.twoArmInstance 0) =
          ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ
            (Incognita.BatchedBandits.twoArmInstance 0) ∧
        Incognita.BatchedBandits.batchEndConstant Θ g
          (Incognita.BatchedBandits.twoArmInstance 0) = ENNReal.ofReal (x / (2 * k))) ∧
    ∀ δ : ℝ, 0 < δ → ∃ alg : Incognita.BatchedBandits.Grid (Fintype.card Bool) →
        Learning.Algorithm Unit Bool ℝ,
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞) alg ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 ≤ x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (alg g) g Θ ∧
        Filter.limsup (fun ℓ : ℕ ↦
            ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (alg g)
                    (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
          ENNReal.ofReal ((1 + δ) * x) * Incognita.BatchedBandits.structuredConstant Θ
            (Incognita.BatchedBandits.twoArmInstance 0) := by
  have hne : Nonempty Θ := ⟨⟨twoArmInstance 0, by simp [hΘ]⟩⟩
  have hfin : Finite Θ := by
    rw [hΘ]
    exact Set.toFinite _
  have hC := (twoInstance_constants hp hp1 hΘ hk rfl).2.1
  have hfeml (ε : ℝ) (hε : 0 < ε) := twoInstance_feml hp hp1 hΘ hk rfl
    (Finite.equivFin Θ).symm (Fintype.equivFin Bool).symm hε
  refine ⟨fun g x hx hg ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hκ : batchEndConstant Θ g (twoArmInstance 0) = ENNReal.ofReal (x / (2 * k)) := by
      refine le_antisymm ?_ (le_iInf₂ fun alg h ↦
        (twoInstance_regret_lower hp hp1 hΘ hk g hx hg alg h.1 h.2).trans liminf_le_limsup)
      have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * (x / (2 * k)))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal ((1 + 0) * (x / (2 * k))))) :=
        ENNReal.tendsto_ofReal
          (Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds)
      rw [add_zero, one_mul] at hlim
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨hinfo, h⟩ := hfeml ε hε
      exact (batchEndConstant_le _ (hinfo.isBatched g) (h g x hx hg).1).trans (h g x hx hg).2.1
    refine ⟨?_, hκ⟩
    rw [hκ, hC, ← ENNReal.ofReal_mul (by linarith), mul_one_div]
  · obtain ⟨hinfo, h⟩ := hfeml δ hδ
    refine ⟨_, hinfo, fun g x hx hg ↦ ⟨(h g x hx hg).1, (h g x hx hg).2.1.trans_eq ?_⟩⟩
    rw [hC, ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1
    ring

/-- [INC-P012, Corollary `cor:twofull`, the bounds on `κ` in the text after it] For
`0 < q < 1/2 < r < 1`, on every grid with ratio limit `x > 1`,
`x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh_{q,r}) ≤ κ(θ^q) ≤ x (1/2 - q) / Ch⋆_{q,r}` and
`x C(θ^q) < κ(θ^q)` on the class `Θ_{q,r}`: this is
`BatchedBandits.Relations.batchEndConstant_twoFull_bounds`. -/
theorem twoFull_batchEndConstant {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Bh Chs : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false))
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
      Incognita.BatchedBandits.batchEndConstant Θ g (Incognita.BatchedBandits.twoArmInstance q) ∧
    Incognita.BatchedBandits.batchEndConstant Θ g (Incognita.BatchedBandits.twoArmInstance q) ≤
      ENNReal.ofReal (x * (1 / 2 - q)) / Chs ∧
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) <
      Incognita.BatchedBandits.batchEndConstant Θ g
        (Incognita.BatchedBandits.twoArmInstance q) :=
  Relations.batchEndConstant_twoFull_bounds hq hq2 hr2 hr hΘ hBh hChs g hx hg

end Incognita.P012
