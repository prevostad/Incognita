/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Types

/-! # P002, lem:deviation: deviation of the empirical law under a `d`-constraint

Proof of [INC-P002, Lemma (lem:deviation)] (`deviation`), following the paper's proof with the
total-variation rate `tvRate` (`κ_p(θ)`).

## Implementation notes

The constraint set `C = {q ∈ 𝒫_S : m(q) ≥ m(p) - ε, d(q, p) ≤ ϱ}` is compact and contains `p`, so
`H_ϱ(r)` is attained by continuity of `vecKL r ·` on `𝒫_S` (`continuousOn_vecKL`). For any
`r ∈ 𝒫_S` with `n H_ϱ(r) > u`, `r ∉ C` implies `TV(r, p) ≥ θ = min (ε, ϱ)`, hence
`KL(r, p) ≥ κ_p(θ)`; mixing `p` and `r` gives `H_ϱ(r) ≤ (1 - θ) KL(r, p)`, so
`KL(r, p) = (1 - θ) KL(r, p) + θ KL(r, p) ≥ u / n + θ κ_p(θ)` directly in `ℝ≥0∞`. The union bound
`measure_empVec_mem_le_ereal_exp` then gives the result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:deviation`] `H_ϱ(r)` is attained, and for `n ≥ 1` i.i.d. draws from `p`
and `u ≥ 0`, `P(n H_ϱ(p̂_n) > u) ≤ (n + 1)^|S| exp (-u - n θ κ_p(θ))`, `θ = min (ε, ϱ)`.
`|S| ≥ 2` and `ϱ ≤ 1` are not used. -/
theorem deviation
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {ε ϱ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ) (_hϱ1 : ϱ ≤ 1) :
    (∀ r ∈ probVecs S, ∃ q ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
        ipm 𝓕 q (lawVec S P) ≤ ϱ},
      vecKL r q = ⨅ q' ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
        ipm 𝓕 q (lawVec S P) ≤ ϱ}, vecKL r q') ∧
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 0 ≤ u →
      μ {ω | ENNReal.ofReal u < (n : ℝ≥0∞) *
          ⨅ q ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
            ipm 𝓕 q (lawVec S P) ≤ ϱ},
            vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
              if X j ω = (y : ℝ) then 1 else 0) n) q} ≤
        ((n : ℝ≥0∞) + 1) ^ S.card * (ENNReal.ofReal (Real.exp (-u)) *
          EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (min ε ϱ) *
            tvRate (lawVec S P) (min ε ϱ) : ℝ≥0∞) : EReal))) := by
  set p := lawVec S P
  have hp : p ∈ probVecs S := lawVec_mem_probVecs hP
  set C : Set (S → ℝ) := {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ}
  refine ⟨fun r hr ↦ ?_, fun n hn u hu ↦ ?_⟩
  · have hC_comp : IsCompact C := isCompact_probVecs.inter_right <|
      (isClosed_le continuous_const continuous_vecMean).inter
        (isClosed_le ((continuous_ipm h𝓕).comp (continuous_id.prodMk continuous_const))
          continuous_const)
    have hC_ne : C.Nonempty := ⟨p, hp, by linarith, by rw [ipm_self]; exact hϱ.le⟩
    obtain ⟨q, hq, hmin⟩ := hC_comp.exists_isMinOn hC_ne
      ((continuousOn_vecKL hr).mono fun _ hq ↦ hq.1)
    exact ⟨q, hq, le_antisymm (le_iInf₂ fun q' hq' ↦ hmin hq') (biInf_le _ hq)⟩
  · set θ := min ε ϱ
    have hθ0 : 0 < θ := lt_min hε hϱ
    have hθ1 : θ ≤ 1 := (min_le_left _ _).trans hε1
    have hnr : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hK_bound : ∀ r ∈ {r | ENNReal.ofReal u < (n : ℝ≥0∞) * ⨅ q ∈ C, vecKL r q},
        r ∈ probVecs S →
        ENNReal.ofReal (u / n) + ENNReal.ofReal θ * tvRate p θ ≤ vecKL r p := by
      intro r hrA hr
      set H := ⨅ q ∈ C, vecKL r q
      have hlt : ENNReal.ofReal u < (n : ℝ≥0∞) * H := hrA
      have hsub : 𝓕 ⊆ tvClass S := fun f hf ↦ h𝓕.2 f hf
      have hipm : ∀ q, ipm 𝓕 q p ≤ ipm (tvClass S) q p := fun q ↦
        ipm_mono hsub h𝓕.1 (fun _ hf ↦ hf) q p
      -- Step 1: `r` is infeasible, so `TV(r, p) ≥ θ` and `KL(r, p) ≥ κ_p(θ)`.
      have hr_not_mem : r ∉ C := by
        intro hmem
        have hH0 : H = 0 := le_antisymm ((biInf_le (fun q ↦ vecKL r q) hmem).trans_eq vecKL_self)
          bot_le
        rw [hH0, mul_zero] at hlt
        exact not_lt_bot hlt
      have hTV : θ ≤ ∑ y, max (r y - p y) 0 := by
        rw [← ipm_tvClass (by rw [hr.2, hp.2])]
        by_contra hlt'
        push Not at hlt'
        refine hr_not_mem ⟨hr, ?_, ?_⟩
        · have hm := hasMeanProperty_tvClass hS r hr p hp
          have h1 : vecMean p - vecMean r ≤ |vecMean r - vecMean p| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith [min_le_left ε ϱ]
        · linarith [hipm r, min_le_right ε ϱ]
      have hrate : tvRate p θ ≤ vecKL r p := biInf_le (fun r' ↦ vecKL r' p) ⟨hr, hTV⟩
      -- Step 2: `(1 - θ) p + θ r ∈ C`, so `H ≤ (1 - θ) KL(r, p)`.
      have hH2 : H ≤ ENNReal.ofReal (1 - θ) * vecKL r p := by
        refine le_trans (biInf_le _ ⟨smul_add_smul_mem_probVecs hp hr hθ0.le hθ1, ?_, ?_⟩)
          (vecKL_mix_le_mul r p hθ0.le hθ1)
        · rw [vecMean_smul_add_smul]
          have hmp : vecMean p ≤ 1 :=
            (Finset.sum_le_sum fun y _ ↦
              mul_le_of_le_one_right (hp.1 y) (hS y y.property).2).trans_eq hp.2
          nlinarith [vecMean_nonneg hS hp, vecMean_nonneg hS hr, min_le_left ε ϱ]
        · have he : (1 - θ) • p + θ • r = (1 - (1 - θ)) • r + (1 - θ) • p := by
            rw [sub_sub_cancel, add_comm]
          have hp' : p = (1 - (1 - θ)) • p + (1 - θ) • p := by
            rw [← add_smul, sub_add_cancel, one_smul]
          rw [he]
          conv_lhs => arg 3; rw [hp']
          rw [ipm_mix_eq h𝓕 r p p (by linarith), sub_sub_cancel]
          calc θ * ipm 𝓕 r p ≤ θ * 1 := mul_le_mul_of_nonneg_left (ipm_le_one h𝓕 hr hp) hθ0.le
            _ ≤ ϱ := by rw [mul_one]; exact min_le_right _ _
      -- Step 3: `u / n ≤ H`, so `u / n + θ κ_p(θ) ≤ (1 - θ) KL + θ KL = KL`.
      have hun : ENNReal.ofReal (u / n) ≤ H := by
        rw [ENNReal.ofReal_div_of_pos hnr, ENNReal.ofReal_natCast,
          ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.2 (by omega)))
            (Or.inl (ENNReal.natCast_ne_top n)), mul_comm]
        exact hlt.le
      calc ENNReal.ofReal (u / n) + ENNReal.ofReal θ * tvRate p θ
          ≤ ENNReal.ofReal (1 - θ) * vecKL r p + ENNReal.ofReal θ * vecKL r p := by
            gcongr
            exact hun.trans hH2
        _ = (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) * vecKL r p := (add_mul _ _ _).symm
        _ = vecKL r p := by
            rw [← ENNReal.ofReal_add (by linarith) hθ0.le, sub_add_cancel, ENNReal.ofReal_one,
              one_mul]
    have hbound := measure_empVec_mem_le_ereal_exp hP hX hlaw hind hn hK_bound
    refine hbound.trans_eq ?_
    congr 1
    have hmul_eq : (n : ℝ≥0∞) * (ENNReal.ofReal (u / n) + ENNReal.ofReal θ * tvRate p θ) =
        ENNReal.ofReal u + (n : ℝ≥0∞) * ENNReal.ofReal θ * tvRate p θ := by
      rw [mul_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnr.le,
        mul_div_cancel₀ _ hnr.ne', ENNReal.ofReal_natCast, mul_assoc]
    have hu_top : ((ENNReal.ofReal u : ℝ≥0∞) : EReal) ≠ ⊤ := by
      simp
    rw [hmul_eq, EReal.coe_ennreal_add,
      EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inl hu_top), sub_eq_add_neg,
      EReal.exp_add, ereal_exp_neg_coe_ennreal_eq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu]

end Incognita.P002
