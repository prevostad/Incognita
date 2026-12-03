/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

/-! # P006, `lem:kl`: monotonicity, continuity and Pinsker's inequality for `kl`

Proof of the frozen statement `Incognita.Statements.P006.klBer_monotone_pinsker`
[INC-P006, Lemma `lem:kl`], assembled from LMLExplore's API of `klBer`: `monotoneOn_klBer`,
`continuousOn_klBer` (joint continuity on `[0, 1] × (0, 1)`), `tendsto_klBer_nhdsGT`
(right-continuity, needed at `q = p = 0`), `klBer_self` and `ofReal_two_mul_sq_le_klBer`.
-/

@[expose] public section

open Filter Topology

namespace Incognita.P006

/-- [INC-P006, Lemma `lem:kl`] For `p ∈ [0, 1)`, `q ↦ kl(p, q)` is nondecreasing on `[p, 1]` and
continuous on `[p, 1)`, `kl(p, p) = 0`, and `kl(p, q) ≥ 2 (q - p)²` on `[p, 1]`. -/
theorem klBer_monotone_pinsker {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    MonotoneOn (LMLExplore.klBer p) (Set.Icc p 1) ∧
      ContinuousOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
      LMLExplore.klBer p p = 0 ∧
      ∀ q ∈ Set.Icc p 1, ENNReal.ofReal (2 * (q - p) ^ 2) ≤ LMLExplore.klBer p q := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  refine ⟨(LMLExplore.monotoneOn_klBer p).mono Set.Icc_subset_Ici_self, fun q hq ↦ ?_,
    LMLExplore.klBer_self p, fun q hq ↦ ?_⟩
  · rcases hq.1.eq_or_lt with rfl | hpq
    · -- at `q = p` the set `[p, 1)` lies to the right of `p`: right-continuity suffices
      have h : ContinuousWithinAt (LMLExplore.klBer p) (Set.Ioi p) p :=
        LMLExplore.tendsto_klBer_nhdsGT hp le_rfl hp1
      rw [continuousWithinAt_Ioi_iff_Ici] at h
      exact h.mono Set.Ico_subset_Ici_self
    · -- for `q ∈ (0, 1)`, the joint continuity of `klBer` gives continuity at `q`
      have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0.trans_lt hpq, hq.2⟩
      have hcont : ContinuousOn (LMLExplore.klBer p) (Set.Ioo 0 1) :=
        LMLExplore.continuousOn_klBer.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨hp, hx⟩
      exact (hcont.continuousAt (isOpen_Ioo.mem_nhds hq01)).continuousWithinAt
  · rw [show (q - p) ^ 2 = (p - q) ^ 2 by ring]
    exact LMLExplore.ofReal_two_mul_sq_le_klBer hp ⟨hp0.trans hq.1, hq.2⟩

end Incognita.P006
