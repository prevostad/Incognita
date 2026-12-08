/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.LowerBound
public import Incognita.P002.Programme

/-! # P002, lem:D: the constant as a supremum, the margin above it, and the degenerate case

Proofs of [INC-P002, Lemma (lem:D)]:
* `constant_sup`: items (a) and (b), for `μ⋆ < x_max`.
* `constant_degenerate`: the last sentence, for `μ⋆ = x_max`.

## Implementation notes

For `p ∈ Γ_a(μ⋆)`, `KL(ν_a, p.1) ≥ K_0 > 0`, so `1 ≤ x KL(ν_a, p.1) + c KL(ν'_a, p.2)` is
equivalent to `(1 - c KL(ν'_a, p.2)) / KL(ν_a, p.1) ≤ x` in `ℝ≥0∞` (including the case
`KL(ν_a, p.1) = ∞`). This gives the first supremum directly from the definition of `driftConstant`.
The second supremum uses `Incognita.P002.exists_strict_pair` (Step 3 of the paper's proof, already
proved for `lower_bound`). Item (b) uses `programme_concave` (continuity on `(0, ∞)` and the
increment bound) and `programme_tendsto_zero` (right-continuity at `0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

/-- For a pair `p ∈ Γ_a(μ)` with `KL(r, p.1) > 0` and `x > 0`, the programme cost at `p` is at
least `1` iff the ratio `(1 - c KL(r', p.2)) / KL(r, p.1)` is at most `x` in `ℝ≥0∞`. -/
private lemma one_le_programme_term_iff_div_le {S : Finset ℝ} {r r' q q' : S → ℝ}
    (hKL : 0 < vecKL r q) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    1 ≤ ENNReal.ofReal x * vecKL r q + ENNReal.ofReal c * vecKL r' q' ↔
      (1 - ENNReal.ofReal c * vecKL r' q') / vecKL r q ≤ ENNReal.ofReal x := by
  rw [← tsub_le_iff_right]
  rcases eq_or_ne (vecKL r q) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', ENNReal.div_top]
    exact ⟨fun _ ↦ bot_le, fun _ ↦ le_top⟩
  · rw [ENNReal.div_le_iff_le_mul (Or.inl hKL.ne') (Or.inl hfin)]

/-- [INC-P002, Lemma `lem:D`(a); Lemma `lem:D`(b)] For a suboptimal arm `a` with `μ⋆ < x_max` and
`c ≥ 0`: `D_a(c) ≤ 1/𝒦₀ < ∞`, `D_a(c)` is the supremum of the ratio `R` over `Γ_a(μ⋆)` and over
the strict pairs with finite divergences, and `J_a(D_a(c) + γ, c) ≥ 1 + γ 𝒦₀` for `γ > 0`.
`K ≥ 2`, `|S| ≥ 2` and `L k > 0` for `k ≠ a` are not used. -/
theorem constant_sup
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) ≤ (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ ∧
      (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ < ∞) ∧
    ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) =
      (⨆ p ∈ altPairs 𝓕 (L a) (bestMean ν),
        (1 - ENNReal.ofReal c * vecKL (lawVec S (ν' a)) p.2) / vecKL (lawVec S (ν a)) p.1) ∧
    ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) =
      (⨆ p ∈ {p : (S → ℝ) × (S → ℝ) | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
          bestMean ν < vecMean p.1 ∧ ipm 𝓕 p.1 p.2 < L a ∧
          vecKL (lawVec S (ν a)) p.1 < ∞ ∧ vecKL (lawVec S (ν' a)) p.2 < ∞},
        (1 - ENNReal.ofReal c * vecKL (lawVec S (ν' a)) p.2) / vecKL (lawVec S (ν a)) p.1) ∧
    ∀ γ : ℝ, 0 < γ →
      1 + ENNReal.ofReal γ * vecKs S (lawVec S (ν a)) (bestMean ν) ≤
        programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν)
          (armConstant 𝓕 L ν ν' a c + γ) c := by
  have := hν.1
  have := hν'.1
  set r := lawVec S (ν a)
  set r' := lawVec S (ν' a)
  set μ := bestMean ν
  set K₀ := vecKs S r μ
  set D := armConstant 𝓕 L ν ν' a c
  have hr : r ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  have hr' : r' ∈ probVecs S := lawVec_mem_probVecs (hν'.2 a)
  have hmr : vecMean r < μ := (integral_id_eq_vecMean (hν.2 a)) ▸ ha
  have hK0_pos : 0 < K₀ := vecKs_pos hS hr hmr
  have hK0_inv_lt_top : K₀⁻¹ < ∞ := ENNReal.inv_lt_top.2 hK0_pos
  have hne : {x : ℝ | 0 < x ∧ 1 ≤ programme 𝓕 (L a) r r' μ x c}.Nonempty :=
    exists_one_le_programme hK0_pos
  have hbdd : BddBelow {x : ℝ | 0 < x ∧ 1 ≤ programme 𝓕 (L a) r r' μ x c} :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  set R : (S → ℝ) × (S → ℝ) → ℝ≥0∞ :=
    fun p ↦ (1 - ENNReal.ofReal c * vecKL r' p.2) / vecKL r p.1
  set supAlt : ℝ≥0∞ := ⨆ p ∈ altPairs 𝓕 (L a) μ, R p
  -- Step 1 & 2: for `x > 0`, `1 ≤ J_a(x, c)` iff `supAlt ≤ x`.
  have hiff : ∀ x : ℝ, 0 < x → (1 ≤ programme 𝓕 (L a) r r' μ x c ↔ supAlt ≤ ENNReal.ofReal x) := by
    intro x hx
    simp only [programme, supAlt, le_iInf₂_iff, iSup₂_le_iff]
    refine forall₂_congr fun p hp ↦ ?_
    have hKL : 0 < vecKL r p.1 := hK0_pos.trans_le (iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩)
    exact one_le_programme_term_iff_div_le hKL hx c
  -- `supAlt ≤ K₀⁻¹ < ∞`.
  have hsupAlt_le : supAlt ≤ K₀⁻¹ := by
    refine iSup₂_le fun p hp ↦ ?_
    have hKL : K₀ ≤ vecKL r p.1 := iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩
    calc R p ≤ 1 / vecKL r p.1 := ENNReal.div_le_div_right tsub_le_self _
      _ ≤ 1 / K₀ := ENNReal.div_le_div_left hKL 1
      _ = K₀⁻¹ := one_div K₀
  have hsupAlt_fin : supAlt ≠ ∞ := (hsupAlt_le.trans_lt hK0_inv_lt_top).ne
  -- First supremum equality: `ENNReal.ofReal D = supAlt`.
  have hD_eq_supAlt : ENNReal.ofReal D = supAlt := by
    apply le_antisymm
    · rw [← ENNReal.ofReal_toReal hsupAlt_fin]
      refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have hx : 0 < supAlt.toReal + ε := by linarith [ENNReal.toReal_nonneg (a := supAlt)]
      refine csInf_le hbdd ⟨hx, (hiff _ hx).2 ?_⟩
      exact (ENNReal.ofReal_toReal hsupAlt_fin).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    · rw [← ENNReal.ofReal_toReal hsupAlt_fin]
      refine ENNReal.ofReal_le_ofReal (le_csInf hne fun x hx ↦ ?_)
      have hle := (hiff x hx.1).1 hx.2
      rw [← ENNReal.ofReal_toReal hsupAlt_fin, ENNReal.ofReal_le_ofReal_iff hx.1.le] at hle
      exact hle
  -- Second supremum equality: strict pairs with finite divergences.
  set Strict : Set ((S → ℝ) × (S → ℝ)) :=
    {p | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧ μ < vecMean p.1 ∧ ipm 𝓕 p.1 p.2 < L a ∧
      vecKL r p.1 < ∞ ∧ vecKL r' p.2 < ∞}
  set supStrict : ℝ≥0∞ := ⨆ p ∈ Strict, R p
  have hD_eq_supStrict : ENNReal.ofReal D = supStrict := by
    apply le_antisymm
    · refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨x, -, hx_gt, hx_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
      have hx0 : 0 < x := ENNReal.ofReal_pos.1 (bot_le.trans_lt hx_gt)
      have hxD : x < D := (ENNReal.ofReal_lt_ofReal_iff' |>.1 hx_lt).1
      have hJlt : programme 𝓕 (L a) r r' μ x c < 1 := by
        by_contra hge
        exact hxD.not_ge (csInf_le hbdd ⟨hx0, not_lt.1 hge⟩)
      obtain ⟨q, q', hq, hq', hμq, hd, K, K', hK0', hK'0, hKL1, hKL2, hsum⟩ :=
        exists_strict_pair hS h𝓕 (hL a) hr hr' hmr hx0 hc hJlt
      have hmem : (q, q') ∈ Strict :=
        ⟨hq, hq', hμq, hd, hKL1 ▸ ENNReal.ofReal_lt_top, hKL2 ▸ ENNReal.ofReal_lt_top⟩
      have hlt1 : ENNReal.ofReal x * vecKL r q + ENNReal.ofReal c * vecKL r' q' < 1 := by
        rw [hKL1, hKL2, ← ENNReal.ofReal_mul hx0.le, ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_one]
        exact hsum
      have hKLpos : 0 < vecKL r q := hK0_pos.trans_le (iInf₂_le q ⟨hq, hμq.le⟩)
      have hRx : ENNReal.ofReal x < R (q, q') := by
        by_contra hle
        exact hlt1.not_ge ((one_le_programme_term_iff_div_le hKLpos hx0 c).2 (not_lt.1 hle))
      exact hx_gt.not_ge (hRx.le.trans (le_iSup₂ (f := fun p _ ↦ R p) (q, q') hmem))
    · rw [hD_eq_supAlt]
      exact iSup₂_le fun p hp ↦
        le_iSup₂ (f := fun p _ ↦ R p) p ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.1.le⟩
  -- Part (b): `1 ≤ J_a(D, c)`, then the increment bound gives `J_a(D + γ, c) ≥ 1 + γ K₀`.
  have hD_nonneg : 0 ≤ D := driftConstant_nonneg 𝓕 (L a) r r' μ c
  have hJD : 1 ≤ programme 𝓕 (L a) r r' μ D c := by
    rcases hD_nonneg.eq_or_lt with hD0 | hDpos
    · rw [← hD0]
      refine ge_of_tendsto (programme_tendsto_zero hS hS2 hSne h𝓕 (hL a) hr hr' hmr hmax hc) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      refine (hiff x hx).2 ?_
      rw [← hD_eq_supAlt, ← hD0, ENNReal.ofReal_zero]
      exact bot_le
    · have hcont := (programme_concave hS hS2 hSne h𝓕 (hL a) hr hr' hmr hmax hc).2.2.1
      have hfin := programme_ne_top hS hSne 𝓕 (hL a).le hr hr' hmr hmax
      have htend : Tendsto (fun x ↦ (programme 𝓕 (L a) r r' μ x c).toReal) (𝓝[>] D)
          (𝓝 (programme 𝓕 (L a) r r' μ D c).toReal) :=
        (hcont D hDpos).mono_left (nhdsWithin_mono D fun x hx ↦ hDpos.trans hx)
      have h1 : 1 ≤ (programme 𝓕 (L a) r r' μ D c).toReal := by
        refine ge_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hJx : 1 ≤ programme 𝓕 (L a) r r' μ x c := by
          refine (hiff x (hDpos.trans hx)).2 ?_
          rw [← hD_eq_supAlt]
          exact ENNReal.ofReal_le_ofReal hx.le
        exact (ENNReal.toReal_one ▸ ENNReal.toReal_mono (hfin x c) hJx)
      rw [← ENNReal.ofReal_toReal (hfin D c), ENNReal.one_le_ofReal]
      exact h1
  refine ⟨⟨hD_eq_supAlt ▸ hsupAlt_le, hK0_inv_lt_top⟩, hD_eq_supAlt, hD_eq_supStrict, fun γ hγ ↦ ?_⟩
  calc 1 + ENNReal.ofReal γ * K₀
      ≤ programme 𝓕 (L a) r r' μ D c + ENNReal.ofReal ((D + γ) - D) * K₀ := by
        rw [add_sub_cancel_left]
        gcongr
    _ ≤ programme 𝓕 (L a) r r' μ (D + γ) c :=
        programme_add_mul_vecKs_le 𝓕 (L a) r r' μ hD_nonneg (by linarith) c

/-- [INC-P002, Lemma `lem:D`, case `μ⋆ = x_max`] If `μ⋆ = x_max`, then `D_a(c) = 0`,
`J_a(x, c) = ∞` for every `x > 0`, and no strict pair with finite divergences exists.
`K ≥ 2`, `|S| ≥ 2`, `L > 0`, `ν'`, `IsTestClass 𝓕` and `c ≥ 0` are not used. -/
theorem constant_degenerate
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (_hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν = S.max' hSne) {𝓕 : Set (S → ℝ)} (_h𝓕 : IsTestClass 𝓕)
    {c : ℝ} (_hc : 0 ≤ c) :
    armConstant 𝓕 L ν ν' a c = 0 ∧
      (∀ x : ℝ, 0 < x →
        programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x c = ∞) ∧
      {p : (S → ℝ) × (S → ℝ) | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
          bestMean ν < vecMean p.1 ∧ ipm 𝓕 p.1 p.2 < L a ∧
          vecKL (lawVec S (ν a)) p.1 < ∞ ∧ vecKL (lawVec S (ν' a)) p.2 < ∞} = ∅ := by
  have := hν.1
  set r := lawVec S (ν a)
  have hr : r ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  have hSb : ∀ y ∈ S, y ≤ S.max' hSne := fun y hy ↦ S.le_max' y hy
  have hmr : vecMean r < S.max' hSne := hmax ▸ (integral_id_eq_vecMean (hν.2 a)) ▸ ha
  have hprog : ∀ x : ℝ, 0 < x →
      programme 𝓕 (L a) r (lawVec S (ν' a)) (bestMean ν) x c = ∞ := by
    intro x hx
    refine iInf₂_eq_top.2 fun p hp ↦ ?_
    obtain ⟨y₀, hy₀, hy₀b⟩ := exists_apply_pos_lt_of_vecMean_lt hr hmr
    have hp0 : p.1 y₀ = 0 := by
      by_contra hne
      have hpos : 0 < p.1 y₀ := lt_of_le_of_ne (hp.1.1 y₀) (Ne.symm hne)
      exact (vecMean_lt_of_apply_pos hSb hp.1 hpos hy₀b).not_ge (hmax ▸ hp.2.2.1)
    rw [vecKL_eq_top hy₀ hp0, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add]
  refine ⟨?_, hprog, ?_⟩
  · change sInf {x : ℝ | 0 < x ∧ 1 ≤ programme 𝓕 (L a) r (lawVec S (ν' a)) (bestMean ν) x c} = 0
    have hset : {x : ℝ | 0 < x ∧ 1 ≤ programme 𝓕 (L a) r (lawVec S (ν' a)) (bestMean ν) x c} =
        Set.Ioi 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro hx
      rw [hprog x hx]
      exact le_top
    rw [hset, csInf_Ioi]
  · refine Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
    exact (hmax ▸ hp.2.2.1).not_ge (vecMean_le_of_le hSb hp.1)

end Incognita.P002
