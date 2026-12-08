/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftCompact
public import Incognita.TransferBandits.LawTransferAlgorithm

/-! # P002, lem:index: the index set is compact and the index is attained

Proof of [INC-P002, Lemma (lem:index)] (`index_attained`).

## Implementation notes

The data `x : Source α × (Fin t → α × ℝ)` of `index_attained` is arbitrary, so the empirical
vectors `empVec (z.2.2.2 k) (z.2.2.1 k)` and `empVec (z.2.1 k) (z.1 k)` are nonnegative vectors on
`S` whose total mass can be less than `1` (when a reward lies outside `S`, or a count is `0`).
We prove `continuousOn_vecKL_of_nonneg`: for every nonnegative `r : S → ℝ`, `q ↦ vecKL r q` is
continuous on `probVecs S` into `ℝ≥0∞` (by rescaling `r` to a probability vector when `∑ r > 0`,
reducing to `continuousOn_vecKL`). The index set is then a closed subset of the compact set
`probVecs S ×ˢ probVecs S`, hence compact, and the continuous function `p ↦ vecMean p.1` attains
its maximum on it when it is nonempty.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- For every nonnegative `r : S → ℝ` (not necessarily summing to `1`), `q ↦ vecKL r q` is
continuous on `probVecs S` into `ℝ≥0∞`. -/
private lemma continuousOn_vecKL_of_nonneg {S : Finset ℝ} {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) :
    ContinuousOn (vecKL r) (probVecs S) := by
  set s := ∑ y, r y
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun y _ ↦ hr y
  rcases hs0.eq_or_lt with hsz | hspos
  · have hr0 : ∀ y, r y = 0 := fun y ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hr z).1 hsz.symm y (Finset.mem_univ y)
    have hconst : ∀ q, vecKL r q = 0 := fun q ↦ by
      unfold vecKL
      have hnot : ∀ y, ¬ 0 < r y := fun y ↦ by rw [hr0 y]; exact lt_irrefl 0
      simp [hnot]
    exact continuousOn_const.congr fun q _ ↦ hconst q
  set r' : S → ℝ := s⁻¹ • r
  have hr' : r' ∈ probVecs S := by
    refine ⟨fun y ↦ mul_nonneg (inv_nonneg.2 hspos.le) (hr y), ?_⟩
    simp only [r', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hspos.ne'
  have hpos_iff : ∀ y, 0 < r y ↔ 0 < r' y := fun y ↦ by
    simp only [r', Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ mul_pos (inv_pos.2 hspos) h,
      fun h ↦ pos_of_mul_pos_right h (inv_nonneg.2 hspos.le)⟩
  have hK_nonneg : ∀ q ∈ probVecs S, (∀ y, 0 < r' y → 0 < q y) →
      0 ≤ ∑ y, if 0 < r' y then r' y * Real.log (r' y / q y) else 0 := by
    intro q hq hc
    have hle : ∑ y, (r' y - q y) ≤ ∑ y, if 0 < r' y then r' y * Real.log (r' y / q y) else 0 := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs with hry
      · have hqy := hc y hry
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqy hry)
        rw [Real.log_div hqy.ne' hry.ne'] at hlog
        rw [Real.log_div hry.ne' hqy.ne']
        have := mul_le_mul_of_nonneg_left hlog hry.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hry.ne', mul_one] at this
        linarith
      · rw [le_antisymm (not_lt.1 hry) (hr'.1 y)]; linarith [hq.1 y]
    rw [Finset.sum_sub_distrib, hr'.2, hq.2, sub_self] at hle
    exact hle
  have hsum_eq : ∀ q : S → ℝ, (∀ y, 0 < r' y → 0 < q y) →
      (∑ y, if 0 < r y then r y * Real.log (r y / q y) else 0) =
        s * (∑ y, if 0 < r' y then r' y * Real.log (r' y / q y) else 0) + s * Real.log s := by
    intro q hc
    have h1 : (∑ y, if 0 < r' y then r' y else 0) = 1 := by
      rw [← hr'.2]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.1 h) (hr'.1 y)).symm
    calc ∑ y, (if 0 < r y then r y * Real.log (r y / q y) else 0)
        = ∑ y, (s * (if 0 < r' y then r' y * Real.log (r' y / q y) else 0) +
            s * Real.log s * (if 0 < r' y then r' y else 0)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [hpos_iff y]
          split_ifs with hry
          · have hqy := hc y hry
            have hr_eq : r y = s * r' y := by
              simp [r', mul_inv_cancel_left₀ hspos.ne']
            rw [hr_eq, mul_div_assoc, Real.log_mul hspos.ne' (div_pos hry hqy).ne']
            ring
          · ring
      _ = s * (∑ y, if 0 < r' y then r' y * Real.log (r' y / q y) else 0) + s * Real.log s := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]
  have hcont_mul : ContinuousOn (fun q ↦ ENNReal.ofReal s * vecKL r' q) (probVecs S) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousOn.comp
      (continuousOn_vecKL hr') (fun _ _ ↦ Set.mem_univ _)
  rcases le_or_gt 0 (Real.log s) with hlog | hlog
  · refine (hcont_mul.add
      (continuousOn_const (c := ENNReal.ofReal (s * Real.log s)))).congr fun q hq ↦ ?_
    simp only [Pi.add_apply]
    unfold vecKL
    have hcond_iff : (∀ y, 0 < r y → 0 < q y) ↔ (∀ y, 0 < r' y → 0 < q y) :=
      forall_congr' fun y ↦ imp_congr_left (hpos_iff y)
    by_cases hc : ∀ y, 0 < r' y → 0 < q y
    · rw [ite_eq_left (hcond_iff.2 hc), ite_eq_left hc, hsum_eq q hc,
        ENNReal.ofReal_add (mul_nonneg hspos.le (hK_nonneg q hq hc)) (mul_nonneg hspos.le hlog),
        ENNReal.ofReal_mul hspos.le]
    · rw [ite_eq_right (hcond_iff.not.2 hc), ite_eq_right hc,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hspos).ne', top_add]
  · refine ((ENNReal.continuous_sub_right (ENNReal.ofReal (s * -Real.log s))).continuousOn.comp
      hcont_mul (fun _ _ ↦ Set.mem_univ _)).congr fun q hq ↦ ?_
    simp only [Function.comp_apply]
    unfold vecKL
    have hcond_iff : (∀ y, 0 < r y → 0 < q y) ↔ (∀ y, 0 < r' y → 0 < q y) :=
      forall_congr' fun y ↦ imp_congr_left (hpos_iff y)
    by_cases hc : ∀ y, 0 < r' y → 0 < q y
    · rw [ite_eq_left (hcond_iff.2 hc), ite_eq_left hc, hsum_eq q hc]
      have hsub : s * (∑ y, if 0 < r' y then r' y * Real.log (r' y / q y) else 0) + s * Real.log s =
          s * (∑ y, if 0 < r' y then r' y * Real.log (r' y / q y) else 0) - s * -Real.log s := by
        ring
      rw [hsub, ENNReal.ofReal_sub _ (mul_nonneg hspos.le (neg_nonneg.2 hlog.le)),
        ENNReal.ofReal_mul hspos.le]
    · rw [ite_eq_right (hcond_iff.not.2 hc), ite_eq_right hc,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hspos).ne', ENNReal.top_sub ENNReal.ofReal_ne_top]

/-- [INC-P002, Lemma `lem:index`] For `t ≥ K`, the set defining the index `U_k(t)` is compact, and
the maximum of the mean on it is attained when it is nonempty. `[MeasurableSpace α]`, `K ≥ 2`,
`S ⊆ [0,1]`, `|S| ≥ 2`, `L > 0` and `t ≥ K` are not used (`nolint unusedArguments`: the signature
is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem index_attained
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (_hL : ∀ k, 0 < L k)
    {t : ℕ} (_ht : Fintype.card α ≤ t) (x : Source α × (Fin t → α × ℝ)) (k : α) :
    let z := lawStat S t x
    let I : Set ((S → ℝ) × (S → ℝ)) := {p | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
      ipm 𝓕 p.1 p.2 ≤ L k ∧
      (z.2.2.1 k : ℝ≥0∞) * vecKL (empVec (z.2.2.2 k) (z.2.2.1 k)) p.1 +
        (z.1 k : ℝ≥0∞) * vecKL (empVec (z.2.1 k) (z.1 k)) p.2 ≤
          ENNReal.ofReal (explorationRate t)}
    IsCompact I ∧ (I.Nonempty → ∃ p ∈ I, ∀ p' ∈ I, vecMean p'.1 ≤ vecMean p.1) := by
  intro z I
  set f : (S → ℝ) × (S → ℝ) → ℝ≥0∞ := fun p ↦
    (z.2.2.1 k : ℝ≥0∞) * vecKL (empVec (z.2.2.2 k) (z.2.2.1 k)) p.1 +
      (z.1 k : ℝ≥0∞) * vecKL (empVec (z.2.1 k) (z.1 k)) p.2
  have h1 : ContinuousOn (vecKL (empVec (z.2.2.2 k) (z.2.2.1 k))) (probVecs S) :=
    continuousOn_vecKL_of_nonneg fun y ↦ by unfold empVec; positivity
  have h2 : ContinuousOn (vecKL (empVec (z.2.1 k) (z.1 k))) (probVecs S) :=
    continuousOn_vecKL_of_nonneg fun y ↦ by unfold empVec; positivity
  have hf : ContinuousOn f (probVecs S ×ˢ probVecs S) :=
    ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top _)).continuousOn.comp
      (h1.comp continuousOn_fst fun _ (hp : _ ∈ probVecs S ×ˢ probVecs S) ↦ hp.1)
      fun _ _ ↦ Set.mem_univ _).add
      ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top _)).continuousOn.comp
        (h2.comp continuousOn_snd fun _ (hp : _ ∈ probVecs S ×ˢ probVecs S) ↦ hp.2)
        fun _ _ ↦ Set.mem_univ _)
  have hI_eq : I = (probVecs S ×ˢ probVecs S) ∩
      ({p | ipm 𝓕 p.1 p.2 ≤ L k} ∩ {p | f p ≤ ENNReal.ofReal (explorationRate t)}) := by
    ext p; simp [I, f, and_assoc]
  have hcomp_prod : IsCompact (probVecs S ×ˢ probVecs S) :=
    isCompact_probVecs.prod isCompact_probVecs
  have hI_comp : IsCompact I := by
    have hI_eq' : I = ((probVecs S ×ˢ probVecs S) ∩ {p | ipm 𝓕 p.1 p.2 ≤ L k}) ∩
        {p | f p ≤ ENNReal.ofReal (explorationRate t)} := by
      rw [hI_eq, Set.inter_assoc]
    rw [hI_eq']
    have hcomp1 : IsCompact ((probVecs S ×ˢ probVecs S) ∩ {p | ipm 𝓕 p.1 p.2 ≤ L k}) :=
      hcomp_prod.inter_right (isClosed_le (continuous_ipm h𝓕) continuous_const)
    have hclosed : IsClosed ((probVecs S ×ˢ probVecs S) ∩
        {p | f p ≤ ENNReal.ofReal (explorationRate t)}) :=
      hf.preimage_isClosed_of_isClosed hcomp_prod.isClosed isClosed_Iic
    have hsub : ((probVecs S ×ˢ probVecs S) ∩ {p | ipm 𝓕 p.1 p.2 ≤ L k}) ∩
        {p | f p ≤ ENNReal.ofReal (explorationRate t)} =
        ((probVecs S ×ˢ probVecs S) ∩ {p | ipm 𝓕 p.1 p.2 ≤ L k}) ∩
        ((probVecs S ×ˢ probVecs S) ∩ {p | f p ≤ ENNReal.ofReal (explorationRate t)}) := by
      ext p; simp [and_assoc, and_left_comm]
    rw [hsub]
    exact hcomp1.inter_right hclosed
  refine ⟨hI_comp, fun hne ↦ ?_⟩
  obtain ⟨p, hp, hmax⟩ := hI_comp.exists_isMaxOn hne
    (continuous_vecMean.comp continuous_fst).continuousOn
  exact ⟨p, hp, fun p' hp' ↦ hmax hp'⟩

end Incognita.P002
