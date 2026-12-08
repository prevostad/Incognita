/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Types
public import LMLExplore.Algebra.Order.BigOperators.Group.Finset
public import Incognita.TransferBandits.LawDriftCompact
public import Incognita.TransferBandits.LawTransferSubKL
public import Incognita.TransferBandits.LawTransferAlgorithm
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P002: the KL-UCB term of the suboptimal arm

Proof of [INC-P002, lem:sub-kl] (`sub_kl`) with the paper's constant
`C₃ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s κ_{ν_a}(ϱ)}`, in the stack model of LML (`arrayMeasure ν`).

The paper's argument: the sizes `m ≤ δ_T / x` (with `x = 𝒦_ε - ξ`) are at most `δ_T / x` in
number; at a size `m > δ_T / x`, `m K_S(ν̂_{a,m}, μ⋆ - ε) ≤ δ_T` forces `K_S(ν̂_{a,m}, μ⋆ - ε) < x`,
so `ν̂_{a,m}` is outside a neighbourhood of `ν_a` on which `K_S(·, μ⋆ - ε) > x` (the lower
semicontinuity of lem:lsc, `Incognita.TransferBandits.eventually_lt_vecKs`, an `ℓ¹` ball of radius
`2ϱ`), hence at total variation at least `ϱ` from `ν_a`, of probability at most
`(m + 1)^|S| e^{-m κ_{ν_a}(ϱ)}` (lem:types (c), `Incognita.P002.measure_empVec_mem_le_ereal_exp`).
The library's `Incognita.TransferBandits.exists_sum_measure_mul_vecKs_le` proves the same bound
with Pinsker's rate `ϱ² / 2` and an extra `1` (it counts the size `m = 0`); the frozen statement
has the paper's rate `κ` and sizes `m ≥ 1`, so the argument is redone here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

variable {S : Finset ℝ}

/-- For two probability vectors, the `ℓ¹` distance is at most twice the total variation
`∑_y (r(y) - p(y))_+` (LMLExplore's `Finset.sum_abs_eq_two_nsmul_sum_filter_pos`). -/
lemma sum_abs_sub_le_two_mul_sum_max {r p : S → ℝ} (hr : r ∈ probVecs S) (hp : p ∈ probVecs S) :
    ∑ y, |r y - p y| ≤ 2 * ∑ y, max (r y - p y) 0 := by
  have h0 : ∑ y, (r y - p y) = 0 := by rw [sum_sub_distrib, hr.2, hp.2, sub_self]
  rw [Finset.sum_abs_eq_two_nsmul_sum_filter_pos h0, two_nsmul, ← two_mul, sum_filter]
  gcongr with y
  split_ifs <;> simp

/-- The constant `C₃ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s κ_q(ϱ)}` is finite for `q ∈ 𝒫_S` and `ϱ > 0`:
`κ_q(ϱ) ≥ ϱ² / 2` (Pinsker, `ofReal_sq_div_two_le_tvRate`). -/
lemma tsum_add_one_pow_mul_ereal_exp_tvRate_lt_top {q : S → ℝ} (hq : q ∈ probVecs S) {ϱ : ℝ}
    (hϱ : 0 < ϱ) :
    (∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate q ϱ : ℝ≥0∞) : EReal))) < ∞ := by
  set c : ℝ := ϱ ^ 2 / 2
  have hc : 0 < c := by positivity
  set g : ℕ → ℝ≥0∞ := fun m ↦ ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * c)))
  have hle : (∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate q ϱ : ℝ≥0∞) : EReal))) ≤ ∑' s : ℕ, g (s + 1) := by
    refine tsum_le_tsum fun s ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one]
    gcongr
    have hpin : ENNReal.ofReal (((s : ℝ) + 1) * c) ≤ ((s : ℝ≥0∞) + 1) * tvRate q ϱ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      gcongr
      exact ofReal_sq_div_two_le_tvRate hq hϱ.le
    calc EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate q ϱ : ℝ≥0∞) : EReal))
        ≤ EReal.exp (-((ENNReal.ofReal (((s : ℝ) + 1) * c) : ℝ≥0∞) : EReal)) :=
          EReal.exp_monotone (EReal.neg_le_neg_iff.2
            (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpin))
      _ = ENNReal.ofReal (Real.exp (-(((s : ℝ) + 1) * c))) := by
          rw [ereal_exp_neg_coe_ennreal_eq ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity)]
  exact hle.trans_lt ((tsum_comp_le_tsum_of_injective (add_left_injective 1) g).trans_lt
    (tsum_add_one_pow_mul_exp_neg_ne_top S.card hc).lt_top)

/-- **The KL-UCB term of the suboptimal arm** [INC-P002, lem:sub-kl]. For every admissible `ε`,
`𝒦_ε = K_S(ν_a, μ⋆ - ε) ∈ (0, ∞)`, and for every `ξ ∈ (0, 𝒦_ε)` some `ϱ > 0` gives
`C₃ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s κ_{ν_a}(ϱ)} < ∞` and `E B^0_T ≤ δ_T / (𝒦_ε - ξ) + C₃` for every
`T ≥ 3`, in the stack model. The hypotheses `K ≥ 2`, `h𝓕`, `hL`, `hν'`, `hid`, `ha` (implied by
`hεa`) and `ε ≤ 1` are not used, nor the sizes `N'` (`B^0_T` reads no source data), nor
`[Nonempty α]`, `[MeasurableSingletonClass α]` (`nolint unusedArguments`: the signature is fixed
by the frozen statement). -/
@[nolint unusedArguments]
theorem sub_kl
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (_h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (_hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (_hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (_hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (_N' : ℕ → α → ℕ) {a : α} (_ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (hεa : ε < bestMean ν - (ν a)[id]) :
    0 < vecKs S (lawVec S (ν a)) (bestMean ν - ε) ∧
      vecKs S (lawVec S (ν a)) (bestMean ν - ε) < ∞ ∧
      ∀ ξ : ℝ, 0 < ξ → ENNReal.ofReal ξ < vecKs S (lawVec S (ν a)) (bestMean ν - ε) →
        ∃ ϱ : ℝ, 0 < ϱ ∧
          (∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
            EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate (lawVec S (ν a)) ϱ : ℝ≥0∞) : EReal))) < ∞ ∧
          ∀ T : ℕ, 3 ≤ T →
            ∫⁻ ω, (((Finset.Icc 1 T).filter fun m : ℕ ↦ (m : ℝ≥0∞) * vecKs S
                (empVec (fun y : S ↦ ∑ j ∈ Finset.range m,
                  if ω.2 j a = (y : ℝ) then 1 else 0) m) (bestMean ν - ε) ≤
                ENNReal.ofReal (explorationRate T)).card : ℝ≥0∞)
              ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
            ENNReal.ofReal (explorationRate T /
                ((vecKs S (lawVec S (ν a)) (bestMean ν - ε)).toReal - ξ)) +
              ∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
                EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate (lawVec S (ν a)) ϱ : ℝ≥0∞) : EReal)) := by
  have := hν.1
  set p := lawVec S (ν a) with hp_def
  have hp : p ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  set ℓ := bestMean ν - ε with hℓ_def
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  -- `𝒦_ε > 0` and `𝒦_ε < ∞`
  have hK0 : 0 < vecKs S p ℓ := vecKs_lawVec_pos hS hν (by linarith)
  have hKtop : vecKs S p ℓ ≠ ∞ := by
    have hy₁ : ((⟨S.max' hSne, S.max'_mem hSne⟩ : S) : ℝ) = S.max' hSne := rfl
    refine vecKs_ne_top hy₁ hp ?_
    have hmi : vecMean (lawVec S (ν i)) = bestMean ν :=
      (integral_id_eq_vecMean (hν.2 i)).symm.trans hi
    have := vecMean_le_of_le (b := S.max' hSne) (fun y hy ↦ S.le_max' y hy)
      (lawVec_mem_probVecs (hν.2 i))
    linarith
  refine ⟨hK0, hKtop.lt_top, fun ξ hξ hξK ↦ ?_⟩
  -- the paper's `x = 𝒦_ε - ξ`
  set x := (vecKs S p ℓ).toReal - ξ with hx_def
  have hξK' : ξ < (vecKs S p ℓ).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hξ.le hKtop).1 hξK
  have hx : 0 < x := by linarith
  have hxK : ENNReal.ofReal x < vecKs S p ℓ :=
    (ENNReal.ofReal_lt_iff_lt_toReal hx.le hKtop).2 (by linarith)
  -- an `ℓ¹` ball around `p` on which `K_S(·, ℓ) > x` (lower semicontinuity, lem:lsc)
  obtain ⟨ϱ₁, hϱ₁, hball⟩ : ∃ ϱ > 0, ∀ r ∈ probVecs S, ∑ y, |r y - p y| < ϱ →
      ENNReal.ofReal x < vecKs S r ℓ := by
    have h := eventually_lt_vecKs hp hxK
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ϱ, hϱ, h⟩ := h
    refine ⟨ϱ, hϱ, fun r hr hsum ↦ h ?_ hr⟩
    refine lt_of_le_of_lt ((dist_pi_le_iff (sum_nonneg fun _ _ ↦ abs_nonneg _)).2
      fun y ↦ ?_) hsum
    rw [Real.dist_eq]
    exact single_le_sum (f := fun y ↦ |r y - p y|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)
  -- the radius in total variation
  set ϱ := ϱ₁ / 2 with hϱ_def
  have hϱ : 0 < ϱ := half_pos hϱ₁
  refine ⟨ϱ, hϱ, tsum_add_one_pow_mul_ereal_exp_tvRate_lt_top hp hϱ, fun T hT ↦ ?_⟩
  set u := explorationRate T with hu_def
  have hu : 0 ≤ u := by
    have hl : 1 ≤ Real.log (max (T : ℝ) 3) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9, le_max_right (T : ℝ) 3]
    rw [hu_def, explorationRate]
    linarith [Real.log_nonneg hl]
  -- the stack of `a`: independent draws of `ν_a`
  have hX : ∀ j, Measurable fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦ ω.2 j a :=
    fun j ↦ by fun_prop
  have hlaw : ∀ j, (Bandits.ArrayModel.arrayMeasure ν).map (fun ω ↦ ω.2 j a) = ν a :=
    fun j ↦ Bandits.ArrayModel.map_snd_apply_arrayMeasure j a
  have hind : iIndepFun (fun (j : ℕ) (ω : Bandits.ArrayModel.ProbSpace α ℝ) ↦ ω.2 j a)
      (Bandits.ArrayModel.arrayMeasure ν) :=
    (Bandits.iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp (g := fun j : ℕ ↦ (j, a))
      fun j j' h ↦ (Prod.mk.inj h).1
  -- the event of the size `m`
  set E : ℕ → Set (Bandits.ArrayModel.ProbSpace α ℝ) := fun m ↦ {ω | (m : ℝ≥0∞) * vecKs S
    (empVec (fun y : S ↦ ∑ j ∈ range m, if ω.2 j a = (y : ℝ) then 1 else 0) m) ℓ ≤
      ENNReal.ofReal u} with hE
  -- one size `m ≥ 1`: probability at most `1` if `m x ≤ u`, lem:types (c) otherwise
  have hm (m : ℕ) (hm1 : 1 ≤ m) : Bandits.ArrayModel.arrayMeasure ν (E m) ≤
      (if (m : ℝ) * x ≤ u then 1 else 0) +
        ((m : ℝ≥0∞) + 1) ^ S.card * EReal.exp (-(((m : ℝ≥0∞) * tvRate p ϱ : ℝ≥0∞) : EReal)) := by
    by_cases hmx : (m : ℝ) * x ≤ u
    · simp only [hmx, ite_true]
      exact prob_le_one.trans le_self_add
    simp only [hmx, ite_false, zero_add]
    push Not at hmx
    refine le_trans (measure_mono fun ω hω ↦ ?_) (measure_empVec_mem_le_ereal_exp (hν.2 a) hX
      hlaw hind hm1 (A := {r | r ∈ probVecs S → ϱ ≤ ∑ y, max (r y - p y) 0})
      (K := tvRate p ϱ) fun r hrA hr ↦ biInf_le (fun r' ↦ vecKL r' p) ⟨hr, hrA hr⟩)
    -- on the event, the empirical vector is at total variation at least `ϱ` from `p`
    intro hr
    by_contra hlt
    push Not at hlt
    have hK := hball _ hr (by linarith [sum_abs_sub_le_two_mul_sum_max hr hp])
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simp only [hE, Set.mem_ofPred_eq] at hω
    refine (not_le.2 ?_) hω
    calc ENNReal.ofReal u < ENNReal.ofReal (m * x) :=
          (ENNReal.ofReal_lt_ofReal_iff (hu.trans_lt hmx)).2 hmx
      _ = m * ENNReal.ofReal x := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < _ := by
          rw [mul_comm, mul_comm (m : ℝ≥0∞)]
          exact ENNReal.mul_lt_mul_left hm0 (ENNReal.natCast_ne_top m) hK
  -- the sizes with `m x ≤ u` are at most `u / x`
  have hcount : (#((Icc 1 T).filter fun m : ℕ ↦ (m : ℝ) * x ≤ u) : ℝ≥0∞) ≤
      ENNReal.ofReal (u / x) := by
    have hsub : (Icc 1 T).filter (fun m : ℕ ↦ (m : ℝ) * x ≤ u) ⊆ Icc 1 ⌊u / x⌋₊ := by
      intro m hmem
      rw [mem_filter, mem_Icc] at hmem
      rw [mem_Icc]
      refine ⟨hmem.1.1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hx]
      exact hmem.2
    calc (#((Icc 1 T).filter fun m : ℕ ↦ (m : ℝ) * x ≤ u) : ℝ≥0∞)
    _ ≤ ((⌊u / x⌋₊ : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (card_le_card hsub).trans (by simp)
    _ = ENNReal.ofReal (⌊u / x⌋₊ : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (u / x) := ENNReal.ofReal_le_ofReal (Nat.floor_le (div_nonneg hu hx.le))
  -- the deviation terms of the sizes `1, …, T` are terms of `C₃`
  set f : ℕ → ℝ≥0∞ := fun m ↦ ((m : ℝ≥0∞) + 1) ^ S.card *
    EReal.exp (-(((m : ℝ≥0∞) * tvRate p ϱ : ℝ≥0∞) : EReal)) with hf
  have hsumf : ∑ m ∈ Icc 1 T, f m ≤ ∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate p ϱ : ℝ≥0∞) : EReal)) := by
    have hIcc : Icc 1 T = (range T).map (addRightEmbedding 1) := by
      ext m
      simp only [mem_Icc, Finset.mem_map, mem_range, addRightEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩
        omega
    rw [hIcc, sum_map]
    refine le_trans (le_of_eq ?_) (sum_le_tsum (range T))
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [f, addRightEmbedding_apply, Nat.cast_add, Nat.cast_one]
  -- integrate the indicators of (measurable hulls of) the events
  calc ∫⁻ ω, (((Icc 1 T).filter fun m : ℕ ↦ (m : ℝ≥0∞) * vecKs S
          (empVec (fun y : S ↦ ∑ j ∈ range m, if ω.2 j a = (y : ℝ) then 1 else 0) m) ℓ ≤
          ENNReal.ofReal u).card : ℝ≥0∞) ∂(Bandits.ArrayModel.arrayMeasure ν)
  _ ≤ ∫⁻ ω, ∑ m ∈ Icc 1 T,
        (toMeasurable (Bandits.ArrayModel.arrayMeasure ν) (E m)).indicator 1 ω
        ∂(Bandits.ArrayModel.arrayMeasure ν) := by
    refine lintegral_mono fun ω ↦ ?_
    rw [card_filter]
    push_cast
    refine sum_le_sum fun m _ ↦ ?_
    split_ifs with h
    · rw [Set.indicator_of_mem (subset_toMeasurable _ _ (show ω ∈ E m from h))]
      rfl
    · exact zero_le
  _ = ∑ m ∈ Icc 1 T, Bandits.ArrayModel.arrayMeasure ν (E m) := by
    rw [lintegral_finsetSum _ fun m _ ↦ measurable_one.indicator (measurableSet_toMeasurable _ _)]
    simp only [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
  _ ≤ ∑ m ∈ Icc 1 T, ((if (m : ℝ) * x ≤ u then 1 else 0) + f m) :=
    sum_le_sum fun m hm' ↦ hm m (mem_Icc.1 hm').1
  _ = (#((Icc 1 T).filter fun m : ℕ ↦ (m : ℝ) * x ≤ u) : ℝ≥0∞) + ∑ m ∈ Icc 1 T, f m := by
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_one]
  _ ≤ _ := add_le_add hcount hsumf

end Incognita.P002
