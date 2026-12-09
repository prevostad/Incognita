/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftCompact
public import Incognita.TransferBandits.LawDriftTV

/-! # Existence, support, and uniqueness of KL projections, and the gain criteria

Existence, support restriction, and uniqueness of the Kullback–Leibler projection `IsKLProj`
(parts of [INC-P002, lem:projection]), proved directly from compactness, continuity of `vecKL`,
strict concavity of `Real.log`, and `vecMean_eq_of_isKLProj`, together with the two gain criteria
[INC-P002, prop:criteria (a), (b)].

## Main statements

* `vecKL_eq_zero_iff`: Gibbs' inequality equality case, `KL(r, q) = 0 ↔ r = q` on `𝒫_S`.
* `exists_isKLProj`: existence of a KL projection at any level `ℓ ≤ x_max`.
* `isKLProj_eq_zero_of_eq_zero`: a binding projection puts no mass outside `supp r ∪ {x_max}`.
* `eq_of_isKLProj`: uniqueness of `IsKLProj` for `ℓ < x_max`.
* `driftConstant_lt_meanClass_iff`: `D^d(c) < D^mean(c) ↔ l < d(Q⋆, Q'⋆)`
  [INC-P002, prop:criteria (a)].
* `ofReal_driftConstant_lt_inv_vecKs_iff`: `D^d(c) < 1/K_0 ↔ l < d(Q⋆, r')`
  [INC-P002, prop:criteria (b)].
-/

@[expose] public section

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ}

/-! ### Gibbs equality case and existence/uniqueness of `IsKLProj` -/

/-- Gibbs' inequality equality case: on `𝒫_S`, `KL(r, q) = 0` if and only if `r = q`. -/
lemma vecKL_eq_zero_iff {r q : S → ℝ} (hr : r ∈ probVecs S) (hq : q ∈ probVecs S) :
    vecKL r q = 0 ↔ r = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, vecKL_self]⟩
  have hp := ofReal_sq_sum_abs_sub_div_two_le_vecKL hr hq
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hp
  have hsq : (∑ y, |r y - q y|) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hsum : ∑ y, |r y - q y| = 0 := pow_eq_zero_iff two_ne_zero |>.1 hsq
  funext y
  exact sub_eq_zero.1 (abs_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ abs_nonneg _).1 hsum y (Finset.mem_univ y)))

/-- Existence of a KL projection on `{q ∈ 𝒫_S : m(q) ≥ ℓ}` whenever `ℓ` is at most some point of
`S` (part of [INC-P002, lem:projection]). -/
lemma exists_isKLProj {r : S → ℝ} (hr : r ∈ probVecs S) {ℓ : ℝ} {y₁ : S} (hℓ : ℓ ≤ (y₁ : ℝ)) :
    ∃ Q, IsKLProj r ℓ Q := by
  set K : Set (S → ℝ) := probVecs S ∩ {q | ℓ ≤ vecMean q}
  have hKcomp : IsCompact K :=
    isCompact_probVecs.inter_right (isClosed_le continuous_const continuous_vecMean)
  have hKne : K.Nonempty := ⟨Pi.single y₁ 1, single_mem_probVecs y₁,
    show ℓ ≤ vecMean (Pi.single y₁ 1) by rw [vecMean_single, one_mul]; exact hℓ⟩
  obtain ⟨Q, hQ, hmin⟩ :=
    hKcomp.exists_isMinOn hKne ((continuousOn_vecKL hr).mono fun _ h ↦ h.1)
  exact ⟨Q, hQ.1, hQ.2, fun q hq hm ↦ hmin ⟨hq, hm⟩⟩

/-- Increasing `q` on the support of `r` does not increase `vecKL r q`. -/
private lemma vecKL_le_of_le_on_pos {r q q' : S → ℝ} (hle : ∀ y, 0 < r y → q y ≤ q' y) :
    vecKL r q' ≤ vecKL r q := by
  by_cases hc : ∀ y, 0 < r y → 0 < q y
  · have hc' : ∀ y, 0 < r y → 0 < q' y := fun y hy ↦ (hc y hy).trans_le (hle y hy)
    unfold vecKL
    split_ifs
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun y _ ↦ ?_)
    split_ifs with hy
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hy (hc' y hy)) ?_) hy.le
      exact div_le_div_of_nonneg_left hy.le (hc y hy) (hle y hy)
    · rfl
  · unfold vecKL
    split_ifs <;> exact le_top

/-- A binding KL projection puts no mass outside `supp r ∪ {x_max}` (part of
[INC-P002, lem:projection]): shifting any mass from `y₀ ∉ supp r ∪ {x_max}` to `x_max` keeps
the divergence at most the minimum while raising the mean strictly above `ℓ`, contradicting
`vecMean_eq_of_isKLProj`. -/
lemma isKLProj_eq_zero_of_eq_zero {b : ℝ} (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S} (hy₁ : (y₁ : ℝ) = b)
    {r Q : S → ℝ} (hr : r ∈ probVecs S) {ℓ : ℝ} (hQ : IsKLProj r ℓ Q)
    (hpos : 0 < vecKs S r ℓ) (hfin : vecKs S r ℓ ≠ ∞) {y₀ : S} (hr0 : r y₀ = 0) (hne : y₀ ≠ y₁) :
    Q y₀ = 0 := by
  by_contra hQ0
  have hQpos : 0 < Q y₀ := lt_of_le_of_ne (hQ.1.1 y₀) (Ne.symm hQ0)
  set Q' : S → ℝ := Q - Q y₀ • Pi.single y₀ 1 + Q y₀ • Pi.single y₁ 1
  have hQ'mem : Q' ∈ probVecs S := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · simp only [Q', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; exact (hne h2).elim
      · subst h1; linarith
      · linarith [hQ.1.1 y]
      · linarith [hQ.1.1 y]
    · simp only [Q', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hQ.1.2,
        Fintype.sum_pi_single']
      ring
  have hy₀lt : (y₀ : ℝ) < b := lt_of_le_of_ne (hSb y₀ y₀.property) fun heq ↦
    hne (Subtype.ext (heq.trans hy₁.symm))
  have hm' : vecMean Q < vecMean Q' := by
    have heq : vecMean Q' = vecMean Q + Q y₀ * (b - y₀) := by
      simp only [Q', vecMean, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hy₁]
      ring
    rw [heq]
    linarith [mul_pos hQpos (sub_pos.2 hy₀lt)]
  have hKL : vecKL r Q' ≤ vecKL r Q := vecKL_le_of_le_on_pos fun y hy ↦ by
    have hyne : y ≠ y₀ := fun heq ↦ hy.ne' (heq ▸ hr0)
    simp only [Q', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hyne, mul_zero, sub_zero, le_add_iff_nonneg_right]
    exact mul_nonneg hQpos.le ((single_mem_probVecs y₁).1 y)
  have hQ'proj : IsKLProj r ℓ Q' :=
    ⟨hQ'mem, hQ.2.1.trans hm'.le, fun q hq hm ↦ hKL.trans (hQ.2.2 q hq hm)⟩
  have hmeq := vecMean_eq_of_isKLProj hr hQ'proj hpos hfin
  linarith [hQ.2.1]

/-- Two KL projections of `r` agree on `supp r`, by strict concavity of `Real.log`. -/
private lemma eq_on_pos_of_isKLProj {r Q₁ Q₂ : S → ℝ} (hr : r ∈ probVecs S) {ℓ : ℝ}
    (hQ₁ : IsKLProj r ℓ Q₁) (hQ₂ : IsKLProj r ℓ Q₂) (hfin : vecKs S r ℓ ≠ ∞)
    {y₀ : S} (hy₀ : 0 < r y₀) : Q₁ y₀ = Q₂ y₀ := by
  by_contra hne
  have hpos : ∀ {Q}, IsKLProj r ℓ Q → ∀ y, 0 < r y → 0 < Q y := fun hQ y hy ↦ by
    by_contra h
    exact hfin ((vecKs_eq_of_isKLProj hQ).trans
      (vecKL_eq_top hy (le_antisymm (not_lt.1 h) (hQ.1.1 y))))
  have hc1 := hpos hQ₁
  have hc2 := hpos hQ₂
  set M : S → ℝ := (1 - (1 / 2 : ℝ)) • Q₁ + (1 / 2 : ℝ) • Q₂
  have hM : M ∈ probVecs S := smul_add_smul_mem_probVecs hQ₁.1 hQ₂.1 (by norm_num) (by norm_num)
  have hmM : ℓ ≤ vecMean M := by rw [vecMean_smul_add_smul]; linarith [hQ₁.2.1, hQ₂.2.1]
  have hMy : ∀ y, M y = (1 / 2 : ℝ) * Q₁ y + (1 / 2 : ℝ) * Q₂ y := fun y ↦ by
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcM : ∀ y, 0 < r y → 0 < M y := fun y hy ↦ by linarith [hMy y, hc1 y hy, hc2 y hy]
  have hterm : ∀ y (hy : 0 < r y), r y * Real.log (r y / M y) -
      ((1 / 2 : ℝ) * (r y * Real.log (r y / Q₁ y)) + (1 / 2 : ℝ) * (r y * Real.log (r y / Q₂ y))) =
      r y * ((1 / 2 : ℝ) * Real.log (Q₁ y) + (1 / 2 : ℝ) * Real.log (Q₂ y) - Real.log (M y)) :=
    fun y hy ↦ by
      rw [Real.log_div hy.ne' (hcM y hy).ne', Real.log_div hy.ne' (hc1 y hy).ne',
        Real.log_div hy.ne' (hc2 y hy).ne']; ring
  have hle : ∀ y : S, (if 0 < r y then r y * Real.log (r y / M y) else 0) ≤
      (1 / 2 : ℝ) * (if 0 < r y then r y * Real.log (r y / Q₁ y) else 0) +
      (1 / 2 : ℝ) * (if 0 < r y then r y * Real.log (r y / Q₂ y) else 0) := fun y ↦ by
    split_ifs with hy
    · have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (hc1 y hy))
        (Set.mem_Ioi.2 (hc2 y hy)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul, ← hMy y] at hconc
      nlinarith [hterm y hy, mul_le_mul_of_nonneg_left hconc hy.le]
    · simp
  have hlt : (if 0 < r y₀ then r y₀ * Real.log (r y₀ / M y₀) else 0) <
      (1 / 2 : ℝ) * (if 0 < r y₀ then r y₀ * Real.log (r y₀ / Q₁ y₀) else 0) +
      (1 / 2 : ℝ) * (if 0 < r y₀ then r y₀ * Real.log (r y₀ / Q₂ y₀) else 0) := by
    simp only [hy₀, ↓reduceIte]
    have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (hc1 y₀ hy₀))
      (Set.mem_Ioi.2 (hc2 y₀ hy₀)) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, ← hMy y₀] at hconc
    nlinarith [hterm y₀ hy₀, mul_lt_mul_of_pos_left hconc hy₀]
  have hsum_lt : (∑ y, if 0 < r y then r y * Real.log (r y / M y) else 0) <
      (1 / 2 : ℝ) * (∑ y, if 0 < r y then r y * Real.log (r y / Q₁ y) else 0) +
      (1 / 2 : ℝ) * (∑ y, if 0 < r y then r y * Real.log (r y / Q₂ y) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun y _ ↦ hle y) ⟨y₀, Finset.mem_univ y₀, hlt⟩
  have hnn : 0 ≤ ∑ y, if 0 < r y then r y * Real.log (r y / M y) else 0 := by
    have hsum : (∑ y, if 0 < r y then r y * Real.log (r y / M y) else 0) =
        ∑ y, r y * Real.log (r y / M y) := Finset.sum_congr rfl fun y _ ↦ by
      split_ifs with hy
      · rfl
      · rw [le_antisymm (not_lt.1 hy) (hr.1 y), zero_mul]
    rw [hsum]
    exact LMLExplore.sum_mul_log_div_nonneg hr.1 hM.1
      (fun y hM0 ↦ by_contra fun hne ↦ (hcM y (lt_of_le_of_ne (hr.1 y) (Ne.symm hne))).ne' hM0)
      (hM.2.trans hr.2.symm).le
  have hge1 := hQ₁.2.2 M hM hmM
  have hge2 := hQ₂.2.2 M hM hmM
  unfold vecKL at hge1 hge2
  split_ifs at hge1 hge2
  rw [ENNReal.ofReal_le_ofReal_iff hnn] at hge1 hge2
  linarith

/-- **Uniqueness of the KL projection** (part of [INC-P002, lem:projection]): on `S ⊆ [0, 1]`
with maximum `b ∈ S`, any two KL projections of `r ∈ 𝒫_S` at a level `ℓ < b` are equal. -/
lemma eq_of_isKLProj (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ} (hSb : ∀ y ∈ S, y ≤ b)
    {y₁ : S} (hy₁ : (y₁ : ℝ) = b) {r Q₁ Q₂ : S → ℝ} (hr : r ∈ probVecs S) {ℓ : ℝ} (hℓ : ℓ < b)
    (hQ₁ : IsKLProj r ℓ Q₁) (hQ₂ : IsKLProj r ℓ Q₂) : Q₁ = Q₂ := by
  rcases le_or_gt ℓ (vecMean r) with h | h
  · have h0 : vecKs S r ℓ = 0 := vecKs_eq_zero hr h
    have h1 : r = Q₁ := (vecKL_eq_zero_iff hr hQ₁.1).1 ((vecKs_eq_of_isKLProj hQ₁).symm.trans h0)
    have h2 : r = Q₂ := (vecKL_eq_zero_iff hr hQ₂.1).1 ((vecKs_eq_of_isKLProj hQ₂).symm.trans h0)
    exact h1.symm.trans h2
  · have hpos : 0 < vecKs S r ℓ := vecKs_pos hS hr h
    have hfin : vecKs S r ℓ ≠ ∞ := vecKs_ne_top hy₁ hr hℓ
    have hne_y₁ : ∀ y : S, y ≠ y₁ → Q₁ y = Q₂ y := fun y hy ↦ by
      rcases (hr.1 y).eq_or_lt with hr0 | hrpos
      · rw [isKLProj_eq_zero_of_eq_zero hSb hy₁ hr hQ₁ hpos hfin hr0.symm hy,
          isKLProj_eq_zero_of_eq_zero hSb hy₁ hr hQ₂ hpos hfin hr0.symm hy]
      · exact eq_on_pos_of_isKLProj hr hQ₁ hQ₂ hfin hrpos
    funext y
    by_cases hy : y = y₁
    · rw [hy]
      have hs1 := Finset.add_sum_erase Finset.univ Q₁ (Finset.mem_univ y₁)
      have hs2 := Finset.add_sum_erase Finset.univ Q₂ (Finset.mem_univ y₁)
      have heq : ∑ z ∈ Finset.univ.erase y₁, Q₁ z = ∑ z ∈ Finset.univ.erase y₁, Q₂ z :=
        Finset.sum_congr rfl fun z hz ↦ hne_y₁ z (Finset.ne_of_mem_erase hz)
      linarith [hQ₁.1.2, hQ₂.1.2]
    · exact hne_y₁ y hy

/-! ### The two gain criteria -/

/-- When `a + b = a₀ + b₀` in `ℝ≥0∞` with `a₀ ≤ a`, `b₀ ≤ b` and finite `a₀, b₀`, equality holds
in both terms. -/
private lemma eq_of_add_eq_of_le {a a₀ b b₀ : ℝ≥0∞} (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (ha₀ : a₀ ≠ ∞) (hb₀ : b₀ ≠ ∞) (heq : a + b = a₀ + b₀) : a = a₀ ∧ b = b₀ := by
  have htop : a + b ≠ ∞ := heq ▸ ENNReal.add_ne_top.2 ⟨ha₀, hb₀⟩
  have hafin : a ≠ ∞ := fun h ↦ htop (by rw [h, top_add])
  have hbfin : b ≠ ∞ := fun h ↦ htop (by rw [h, add_top])
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hafin hbfin, ENNReal.toReal_add ha₀ hb₀] at hr
  have har : a₀.toReal ≤ a.toReal := ENNReal.toReal_mono hafin ha
  have hbr : b₀.toReal ≤ b.toReal := ENNReal.toReal_mono hbfin hb
  exact ⟨(ENNReal.toReal_eq_toReal_iff' hafin ha₀).1 (by linarith),
    (ENNReal.toReal_eq_toReal_iff' hbfin hb₀).1 (by linarith)⟩

/-- **Criterion for beating the mean gap** [INC-P002, prop:criteria (a)]: under `(M)`,
`m(r) < μ < b`, `m(r') ≤ μ + l`, `c > 0` and `c K'_0 < 1`,
`D^𝓕(c) < D^mean(c)` if and only if `l < d_𝓕(Q, Q')` for projections `Q` of `r` at `μ` and
`Q'` of `r'` at `μ - l`. -/
lemma driftConstant_lt_meanClass_iff (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ}
    (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S} (hy₁ : (y₁ : ℝ) = b) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    (hM : HasMeanProperty 𝓕) {l μ : ℝ} (hl : 0 < l) {r r' : S → ℝ} (hr : r ∈ probVecs S)
    (hr' : r' ∈ probVecs S) (hrμ : vecMean r < μ) (hμb : μ < b) (hr'μ : vecMean r' ≤ μ + l)
    {c : ℝ} (hc : 0 < c) (hcK : ENNReal.ofReal c * vecKs S r' (μ - l) < 1)
    {Q Q' : S → ℝ} (hQ : IsKLProj r μ Q) (hQ' : IsKLProj r' (μ - l) Q') :
    driftConstant 𝓕 l r r' μ c < driftConstant (meanClass S) l r r' μ c ↔ l < ipm 𝓕 Q Q' := by
  have hKpos : 0 < vecKs S r μ := vecKs_pos hS hr hrμ
  have hKfin : vecKs S r μ ≠ ∞ := vecKs_ne_top hy₁ hr hμb
  have hK'fin : vecKs S r' (μ - l) ≠ ∞ := vecKs_ne_top hy₁ hr' (by linarith)
  set x₀ := driftConstant (meanClass S) l r r' μ c
  have hmean := ofReal_driftConstant_meanClass hS hr hr' hl.le hrμ hr'μ hKfin hK'fin hc.le
  have hx₀pos : 0 < x₀ := by
    have hpos : 0 < ENNReal.ofReal x₀ := by
      rw [hmean]
      exact ENNReal.div_pos (tsub_pos_of_lt hcK).ne' hKfin
    exact ENNReal.ofReal_pos.1 hpos
  have hsum1 : ENNReal.ofReal x₀ * vecKs S r μ + ENNReal.ofReal c * vecKs S r' (μ - l) = 1 := by
    rw [hmean, ENNReal.div_mul_cancel hKpos.ne' hKfin, tsub_add_cancel_of_le hcK.le]
  rw [driftConstant_lt_iff_one_lt_programme hKpos hx₀pos hc.le]
  have hne : (altPairs 𝓕 l μ).Nonempty :=
    ⟨(Pi.single y₁ 1, Pi.single y₁ 1), single_mem_probVecs y₁, single_mem_probVecs y₁,
      by rw [vecMean_single, one_mul, hy₁]; exact hμb.le, by rw [ipm_self]; exact hl.le⟩
  have hJge : 1 ≤ programme 𝓕 l r r' μ x₀ c := by
    rw [← hsum1]
    refine le_iInf₂ fun p hp ↦ add_le_add ?_ ?_
    · gcongr
      exact iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩
    · have hm2 : μ - l ≤ vecMean p.2 := by
        have := (hM p.1 hp.1 p.2 hp.2.1).trans hp.2.2.2
        linarith [(abs_le.1 this).2, hp.2.2.1]
      gcongr
      exact iInf₂_le p.2 ⟨hp.2.1, hm2⟩
  constructor
  · intro hgt
    by_contra hle
    have hpair : (Q, Q') ∈ altPairs 𝓕 l μ := ⟨hQ.1, hQ'.1, hQ.2.1, not_lt.1 hle⟩
    have hle1 : programme 𝓕 l r r' μ x₀ c ≤ 1 := by
      refine (programme_le x₀ c hpair).trans ?_
      rw [← vecKs_eq_of_isKLProj hQ, ← vecKs_eq_of_isKLProj hQ', hsum1]
    exact hgt.not_ge hle1
  · intro hlt
    refine lt_of_le_of_ne hJge fun heq ↦ ?_
    obtain ⟨p, hp, hmin⟩ := exists_programme_eq h𝓕 hne hr hr' x₀ c
    have hm2 : μ - l ≤ vecMean p.2 := by
      have := (hM p.1 hp.1 p.2 hp.2.1).trans hp.2.2.2
      linarith [(abs_le.1 this).2, hp.2.2.1]
    have h1 : ENNReal.ofReal x₀ * vecKs S r μ ≤ ENNReal.ofReal x₀ * vecKL r p.1 := by
      gcongr
      exact iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩
    have h2 : ENNReal.ofReal c * vecKs S r' (μ - l) ≤ ENNReal.ofReal c * vecKL r' p.2 := by
      gcongr
      exact iInf₂_le p.2 ⟨hp.2.1, hm2⟩
    obtain ⟨heq1, heq2⟩ := eq_of_add_eq_of_le h1 h2
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK'fin)
      (hmin.symm.trans (heq.symm.trans hsum1.symm))
    have hp1K : vecKL r p.1 = vecKs S r μ :=
      (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hx₀pos).ne' ENNReal.ofReal_ne_top).1 heq1
    have hp2K : vecKL r' p.2 = vecKs S r' (μ - l) :=
      (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 heq2
    have hp1 : p.1 = Q := eq_of_isKLProj hS hSb hy₁ hr hμb
      ⟨hp.1, hp.2.2.1, fun q hq hm ↦ hp1K.le.trans (iInf₂_le q ⟨hq, hm⟩)⟩ hQ
    have hp2 : p.2 = Q' := eq_of_isKLProj hS hSb hy₁ hr' (by linarith)
      ⟨hp.2.1, hm2, fun q hq hm ↦ hp2K.le.trans (iInf₂_le q ⟨hq, hm⟩)⟩ hQ'
    exact hlt.not_ge (hp1 ▸ hp2 ▸ hp.2.2.2)

/-- **Criterion for the source to help at all** [INC-P002, prop:criteria (b), first sentence]:
for `m(r) < μ < b`, `l > 0`, `c > 0` and a projection `Q` of `r` at `μ`,
`D^𝓕(c) < 1/K_0` if and only if `l < d_𝓕(Q, r')`. -/
lemma ofReal_driftConstant_lt_inv_vecKs_iff (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ}
    (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S} (hy₁ : (y₁ : ℝ) = b) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {l μ : ℝ} (hl : 0 ≤ l) {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S)
    (hrμ : vecMean r < μ) (hμb : μ < b) {c : ℝ} (hc : 0 < c) {Q : S → ℝ} (hQ : IsKLProj r μ Q) :
    ENNReal.ofReal (driftConstant 𝓕 l r r' μ c) < (vecKs S r μ)⁻¹ ↔ l < ipm 𝓕 Q r' := by
  have hKpos : 0 < vecKs S r μ := vecKs_pos hS hr hrμ
  have hKfin : vecKs S r μ ≠ ∞ := vecKs_ne_top hy₁ hr hμb
  set k := (vecKs S r μ).toReal
  have hkpos : 0 < k := ENNReal.toReal_pos hKpos.ne' hKfin
  set x₀ := k⁻¹
  have hx₀pos : 0 < x₀ := inv_pos.2 hkpos
  have hx₀eq : (vecKs S r μ)⁻¹ = ENNReal.ofReal x₀ := by
    rw [ENNReal.ofReal_inv_of_pos hkpos, ENNReal.ofReal_toReal hKfin]
  have hx₀mul : ENNReal.ofReal x₀ * vecKs S r μ = 1 := by
    rw [← hx₀eq, ENNReal.inv_mul_cancel hKpos.ne' hKfin]
  rw [hx₀eq, ENNReal.ofReal_lt_ofReal_iff hx₀pos,
    driftConstant_lt_iff_one_lt_programme hKpos hx₀pos hc.le]
  have hne : (altPairs 𝓕 l μ).Nonempty :=
    ⟨(Pi.single y₁ 1, Pi.single y₁ 1), single_mem_probVecs y₁, single_mem_probVecs y₁,
      by rw [vecMean_single, one_mul, hy₁]; exact hμb.le, by rw [ipm_self]; exact hl⟩
  have hJge : 1 ≤ programme 𝓕 l r r' μ x₀ c := by
    rw [← hx₀mul]
    exact mul_vecKs_le_programme 𝓕 l r r' μ x₀ c
  constructor
  · intro hgt
    by_contra hle
    have hpair : (Q, r') ∈ altPairs 𝓕 l μ := ⟨hQ.1, hr', hQ.2.1, not_lt.1 hle⟩
    have hle1 : programme 𝓕 l r r' μ x₀ c ≤ 1 := by
      refine (programme_le x₀ c hpair).trans ?_
      rw [← vecKs_eq_of_isKLProj hQ, vecKL_self, mul_zero, add_zero, hx₀mul]
    exact hgt.not_ge hle1
  · intro hlt
    refine lt_of_le_of_ne hJge fun heq ↦ ?_
    obtain ⟨p, hp, hmin⟩ := exists_programme_eq h𝓕 hne hr hr' x₀ c
    have h1 : ENNReal.ofReal x₀ * vecKs S r μ ≤ ENNReal.ofReal x₀ * vecKL r p.1 := by
      gcongr
      exact iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩
    have hsum1 : ENNReal.ofReal x₀ * vecKs S r μ + 0 = 1 := by rw [add_zero, hx₀mul]
    obtain ⟨heq1, heq2⟩ := eq_of_add_eq_of_le h1 zero_le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin) ENNReal.zero_ne_top
      (hmin.symm.trans (heq.symm.trans hsum1.symm))
    have hp1K : vecKL r p.1 = vecKs S r μ :=
      (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hx₀pos).ne' ENNReal.ofReal_ne_top).1 heq1
    have hp2K : vecKL r' p.2 = 0 := by
      rcases mul_eq_zero.1 heq2 with h | h
      · exact absurd h (ENNReal.ofReal_pos.2 hc).ne'
      · exact h
    have hp1 : p.1 = Q := eq_of_isKLProj hS hSb hy₁ hr hμb
      ⟨hp.1, hp.2.2.1, fun q hq hm ↦ hp1K.le.trans (iInf₂_le q ⟨hq, hm⟩)⟩ hQ
    have hp2 : p.2 = r' := ((vecKL_eq_zero_iff hr' hp.2.1).1 hp2K).symm
    exact hlt.not_ge (hp1 ▸ hp2 ▸ hp.2.2.2)

end Incognita.TransferBandits
