/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftMean

/-! # Compactness, continuity of `vecKL`, and regularity of the programme

Topological and regularity properties of the objects of [INC-P002, def:laws, def:ipm, def:constant]:
compactness of `probVecs S` and `altPairs 𝓕 l μ`, continuity of `ipm 𝓕` and of `vecKL r` on
`probVecs S`, attainment of `programme` and `reachGain`, right-continuity of `programme` at `x = 0`
[INC-P002, lem:J-zero], and the criterion at a point [INC-P002, lem:criterion-point].

## Main statements

* `isCompact_probVecs`: `𝒫_S` is compact (from `LMLExplore.isCompact_simplex`).
* `continuous_ipm`: `d_𝓕` is jointly continuous on `(S → ℝ) × (S → ℝ)` [INC-P002, lem:ipm (d)].
* `continuousOn_vecKL`: for `r ∈ 𝒫_S`, `q ↦ KL(r, q)` is continuous on `𝒫_S` into `ℝ≥0∞`.
* `exists_programme_eq`: the infimum defining `J_a(x, c; μ)` is attained [INC-P002, lem:J (a)].
* `driftConstant_lt_iff_one_lt_programme`: `D^d(c) < x₀ ↔ 1 < J^d(x₀, c)`
  [INC-P002, lem:criterion-point].
* `tendsto_programme_nhdsGT_zero`: `J(x, c; μ) → J(0, c; μ)` as `x ↓ 0` [INC-P002, lem:J-zero].
* `driftConstant_eq_zero_iff`: `D^d(c) = 0 ↔ 1 ≤ c G^d` [INC-P002, prop:threshold (a)].
-/

@[expose] public section

open Filter

open scoped ENNReal Topology

namespace Incognita.TransferBandits

variable {S : Finset ℝ}

/-! ### Compactness of `probVecs` and properties of `ipm` -/

/-- `𝒫_S` is compact: it is `LMLExplore.simplex S`, read through `LMLExplore.mem_simplex_iff`. -/
lemma isCompact_probVecs : IsCompact (probVecs S) := by
  have heq : probVecs S = LMLExplore.simplex S := Set.ext fun _ ↦ LMLExplore.mem_simplex_iff.symm
  rw [heq]
  exact LMLExplore.isCompact_simplex S

/-- Triangle inequality for an integral probability metric [INC-P002, lem:ipm (a)]. -/
lemma ipm_triangle {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (q r q' : S → ℝ) :
    ipm 𝓕 q q' ≤ ipm 𝓕 q r + ipm 𝓕 r q' := by
  have : Nonempty 𝓕 := h𝓕.1.to_subtype
  refine ciSup_le fun f ↦ ?_
  have hsplit : ∑ y, (f : S → ℝ) y * (q y - q' y) =
      ∑ y, (f : S → ℝ) y * (q y - r y) + ∑ y, (f : S → ℝ) y * (r y - q' y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (le_ciSup (bddAbove_ipm h𝓕.2 q r) f) (le_ciSup (bddAbove_ipm h𝓕.2 r q') f))

/-- Mixing the same vector into both arguments scales `ipm` linearly [INC-P002, lem:ipm (b)]:
`d((1 - t) q + t w, (1 - t) q' + t w) = (1 - t) d(q, q')` for `t ≤ 1`. -/
lemma ipm_mix_eq {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (q q' w : S → ℝ) {t : ℝ} (ht1 : t ≤ 1) :
    ipm 𝓕 ((1 - t) • q + t • w) ((1 - t) • q' + t • w) = (1 - t) * ipm 𝓕 q q' := by
  have : Nonempty 𝓕 := h𝓕.1.to_subtype
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  simp only [ipm]
  rw [Real.mul_iSup_of_nonneg h1t]
  refine iSup_congr fun f ↦ ?_
  have hsum : ∑ y, (f : S → ℝ) y * (((1 - t) • q + t • w : S → ℝ) y -
      ((1 - t) • q' + t • w : S → ℝ) y) = (1 - t) * ∑ y, (f : S → ℝ) y * (q y - q' y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, abs_mul, abs_of_nonneg h1t]

/-- `ipm 𝓕` is `1`-Lipschitz in each argument for the `ℓ¹` distance [INC-P002, lem:ipm (d)]. -/
lemma abs_ipm_sub_ipm_le {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (q₁ q₁' q₂ q₂' : S → ℝ) :
    |ipm 𝓕 q₁ q₁' - ipm 𝓕 q₂ q₂'| ≤ ∑ y, |q₁ y - q₂ y| + ∑ y, |q₁' y - q₂' y| := by
  have : Nonempty 𝓕 := h𝓕.1.to_subtype
  have hle : ∀ a b : S → ℝ, ipm 𝓕 a b ≤ ∑ y, |a y - b y| := fun a b ↦
    ciSup_le fun f ↦ abs_sum_le_of_mem_Icc (h𝓕.2 f f.property)
  have hs1 : ∑ y, |q₂ y - q₁ y| = ∑ y, |q₁ y - q₂ y| :=
    Finset.sum_congr rfl fun y _ ↦ abs_sub_comm _ _
  have hs2 : ∑ y, |q₂' y - q₁' y| = ∑ y, |q₁' y - q₂' y| :=
    Finset.sum_congr rfl fun y _ ↦ abs_sub_comm _ _
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [ipm_triangle h𝓕 q₁ q₂ q₁', ipm_triangle h𝓕 q₂ q₂' q₁', hle q₁ q₂, hle q₂' q₁', hs2]
  · linarith [ipm_triangle h𝓕 q₂ q₁ q₂', ipm_triangle h𝓕 q₁ q₁' q₂', hle q₂ q₁, hle q₁' q₂', hs1]

/-- `ipm 𝓕` is jointly continuous on `(S → ℝ) × (S → ℝ)` [INC-P002, lem:ipm (d)]. -/
lemma continuous_ipm {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) :
    Continuous (fun p : (S → ℝ) × (S → ℝ) ↦ ipm 𝓕 p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  set M : ℝ := (Fintype.card S : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / (2 * M), by positivity, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∀ a b : S → ℝ, (∀ y, |a y - b y| < ε / (2 * M)) →
      ∑ y : S, |a y - b y| ≤ (Fintype.card S : ℝ) * (ε / (2 * M)) := fun a b h ↦
    (Finset.sum_le_sum fun y _ ↦ (h y).le).trans_eq (by simp)
  have hs1 := hsum q.1 p.1 fun y ↦
    (norm_le_pi_norm (q.1 - p.1) y).trans_lt ((le_max_left _ _).trans_lt hq)
  have hs2 := hsum q.2 p.2 fun y ↦
    (norm_le_pi_norm (q.2 - p.2) y).trans_lt ((le_max_right _ _).trans_lt hq)
  have hdiv : 2 * (M * (ε / (2 * M))) = ε := by field_simp
  have hlt : 2 * ((Fintype.card S : ℝ) * (ε / (2 * M))) < ε := by
    nlinarith [div_pos hε (mul_pos two_pos hM)]
  linarith [abs_ipm_sub_ipm_le h𝓕 q.1 q.2 p.1 p.2]

/-- `vecMean` is continuous on `S → ℝ`. -/
lemma continuous_vecMean : Continuous (vecMean (S := S)) := by
  unfold vecMean; fun_prop

/-- `altPairs 𝓕 l μ` is compact [INC-P002, lem:J (a)]. -/
lemma isCompact_altPairs {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (l μ : ℝ) :
    IsCompact (altPairs 𝓕 l μ) := by
  have hsub : altPairs 𝓕 l μ = (probVecs S ×ˢ probVecs S) ∩
      ({p : (S → ℝ) × (S → ℝ) | μ ≤ vecMean p.1} ∩ {p | ipm 𝓕 p.1 p.2 ≤ l}) := by
    ext p; simp [altPairs, and_assoc]
  rw [hsub]
  exact (isCompact_probVecs.prod isCompact_probVecs).inter_right <|
    (isClosed_le continuous_const (continuous_vecMean.comp continuous_fst)).inter
      (isClosed_le (continuous_ipm h𝓕) continuous_const)

/-! ### Continuity of `vecKL` in the second argument and attainment -/

/-- One coordinate term of `vecKL r q` adjusted by `q y - r y` is continuous on `[0, ∞)` into
`ℝ≥0∞`. -/
private lemma continuousOn_vecKL_term (u : ℝ) :
    ContinuousOn (fun v : ℝ ↦ if 0 < u then
        (if 0 < v then ENNReal.ofReal (u * Real.log (u / v) + v - u) else ∞)
      else ENNReal.ofReal v) (Set.Ici 0) := by
  by_cases hu : 0 < u
  · simp only [hu, ↓reduceIte]
    intro v₀ hv₀
    rcases (Set.mem_Ici.1 hv₀).eq_or_lt with rfl | hv₀pos
    · simp only [ContinuousWithinAt, lt_irrefl, ↓reduceIte]
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      set δ : ℝ := u * Real.exp (-((M : ℝ) + u) / u)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ)),
        self_mem_nhdsWithin] with v hv hv0
      rcases (Set.mem_Ici.1 hv0).eq_or_lt with rfl | hvpos
      · simp
      · simp only [hvpos, ↓reduceIte]
        have hvlt : v < δ := by
          rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hvpos] at hv
        have hexp : Real.exp (((M : ℝ) + u) / u) < u / v := by
          rw [lt_div_iff₀ hvpos]
          calc Real.exp (((M : ℝ) + u) / u) * v < Real.exp (((M : ℝ) + u) / u) * δ := by gcongr
            _ = u * Real.exp (((M : ℝ) + u) / u + -((M : ℝ) + u) / u) := by
                  rw [Real.exp_add]; simp only [δ]; ring
            _ = u := by
                  rw [show ((M : ℝ) + u) / u + -((M : ℝ) + u) / u = 0 by ring, Real.exp_zero,
                    mul_one]
        have hlog : ((M : ℝ) + u) / u < Real.log (u / v) :=
          (Real.lt_log_iff_exp_lt (div_pos hu hvpos)).2 hexp
        have hmul := (div_lt_iff₀ hu).1 hlog
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg])).2 (by linarith)
    · have hcont : ContinuousAt (fun v : ℝ ↦ ENNReal.ofReal (u * Real.log (u / v) + v - u)) v₀ :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (((continuousAt_const.mul ((Real.continuousAt_log (div_pos hu hv₀pos).ne').comp
            (continuousAt_const.div continuousAt_id hv₀pos.ne'))).add
            continuousAt_id).sub continuousAt_const)
      refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hv₀pos])
      filter_upwards [nhdsWithin_le_nhds (s := Set.Ici 0) (Ioi_mem_nhds hv₀pos)] with v hv
      simp [Set.mem_Ioi.1 hv]
  · simp only [hu, ↓reduceIte]
    exact ENNReal.continuous_ofReal.continuousOn

/-- On `probVecs S`, `vecKL r q` equals the sum of nonnegative shifted coordinate terms. -/
private lemma vecKL_eq_sum_term {r q : S → ℝ} (hr : r ∈ probVecs S) (hq : q ∈ probVecs S) :
    vecKL r q = ∑ y : S, if 0 < r y then
        (if 0 < q y then ENNReal.ofReal (r y * Real.log (r y / q y) + q y - r y) else ∞)
      else ENNReal.ofReal (q y) := by
  by_cases hc : ∀ y, 0 < r y → 0 < q y
  · have hnn : ∀ y : S, 0 ≤ (if 0 < r y then r y * Real.log (r y / q y) + q y - r y else q y) := by
      intro y; split_ifs with hry
      · have hqy := hc y hry
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqy hry)
        rw [Real.log_div hqy.ne' hry.ne'] at hlog
        rw [Real.log_div hry.ne' hqy.ne']
        have := mul_le_mul_of_nonneg_left hlog hry.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hry.ne', mul_one] at this
        linarith
      · exact hq.1 y
    have hsum : (∑ y : S, if 0 < r y then r y * Real.log (r y / q y) + q y - r y else q y) =
        ∑ y : S, if 0 < r y then r y * Real.log (r y / q y) else 0 := by
      have hpt : ∀ y : S, (if 0 < r y then r y * Real.log (r y / q y) + q y - r y else q y) =
          (if 0 < r y then r y * Real.log (r y / q y) else 0) + (q y - r y) := fun y ↦ by
        split_ifs with hry
        · ring
        · rw [le_antisymm (not_lt.1 hry) (hr.1 y)]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq.2, hr.2, sub_self, add_zero]
    unfold vecKL; split_ifs
    rw [← hsum, ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnn y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hry hqy
    · rfl
    · exact (hqy (hc y hry)).elim
    · rfl
  · obtain ⟨y₀, hry₀, hqy₀⟩ : ∃ y, 0 < r y ∧ ¬ 0 < q y :=
      by_contra fun hall ↦ hc fun y hry ↦ by_contra fun hqy ↦ hall ⟨y, hry, hqy⟩
    have hleft : vecKL r q = ∞ := by unfold vecKL; split_ifs; rfl
    rw [hleft, eq_comm, ENNReal.sum_eq_top]
    exact ⟨y₀, Finset.mem_univ y₀, by simp [hry₀, hqy₀]⟩

/-- For `r ∈ 𝒫_S`, `q ↦ KL(r, q)` is continuous on `𝒫_S` into `ℝ≥0∞`
(stronger than the second-argument part of [INC-P002, lem:lsc (a)]). -/
lemma continuousOn_vecKL {r : S → ℝ} (hr : r ∈ probVecs S) :
    ContinuousOn (vecKL r) (probVecs S) := by
  refine ContinuousOn.congr ?_ (fun q hq ↦ vecKL_eq_sum_term hr hq)
  classical
  have hfin : ∀ t : Finset S, ContinuousOn (fun q : S → ℝ ↦ ∑ y ∈ t,
      if 0 < r y then
        (if 0 < q y then ENNReal.ofReal (r y * Real.log (r y / q y) + q y - r y) else ∞)
      else ENNReal.ofReal (q y)) (probVecs S) := fun t ↦ by
    induction t using Finset.induction with
    | empty => simpa using continuousOn_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuousOn_vecKL_term (r a)).comp (continuous_apply a).continuousOn
        fun q (hq : q ∈ probVecs S) ↦ Set.mem_Ici.2 (hq.1 a)).add ih
  exact hfin Finset.univ

/-! ### Lower semicontinuity of `vecKL` and of `vecKs` in the law -/

/-- Away from `v = 0`, the coordinate term of `vecKL` is `u log u - u log v + v - u`, for
`u ≥ 0`. -/
private lemma vecKL_term_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    (if 0 < u then (if 0 < v then ENNReal.ofReal (u * Real.log (u / v) + v - u) else ∞)
      else ENNReal.ofReal v) = ENNReal.ofReal (u * Real.log u - u * Real.log v + v - u) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  · simp only [hu, hv, ↓reduceIte, Real.log_div hu.ne' hv.ne']
    ring_nf

/-- The coordinate term of `vecKL r q` adjusted by `q y - r y` is jointly lower semicontinuous on
`[0, ∞)²` into `ℝ≥0∞`. -/
private lemma lowerSemicontinuousOn_vecKL_term :
    LowerSemicontinuousOn (fun p : ℝ × ℝ ↦ if 0 < p.1 then
        (if 0 < p.2 then ENNReal.ofReal (p.1 * Real.log (p.1 / p.2) + p.2 - p.1) else ∞)
      else ENNReal.ofReal p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  rintro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩
  simp only [Set.mem_Ici] at hu₀ hv₀
  rcases hv₀.eq_or_lt with rfl | hv₀pos
  · rcases hu₀.eq_or_lt with rfl | hu₀pos
    · intro y hy
      simp at hy
    -- at `(u₀, 0)` with `u₀ > 0` the term is `∞`, and it tends to `∞`
    intro y hy
    obtain ⟨M, hM⟩ : ∃ M : ℝ, y < ENNReal.ofReal M :=
      ⟨y.toReal + 1, (ENNReal.lt_ofReal_iff_toReal_lt (hy.trans_le le_top).ne).2 (by linarith)⟩
    set δ : ℝ := u₀ / 2 * Real.exp (-(2 * (|M| + 2 * u₀) / u₀)) with hδ
    have hδpos : 0 < δ := by positivity
    have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, 0), u₀ / 2 < p.1 ∧ p.1 < 2 * u₀ ∧ p.2 < δ := by
      refine ((continuous_fst.tendsto _).eventually (Ioo_mem_nhds
        (show u₀ / 2 < u₀ by linarith) (show u₀ < 2 * u₀ by linarith))).and
        ((continuous_snd.tendsto _).eventually (Iio_mem_nhds hδpos)) |>.mono ?_
      exact fun p hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with p hp hpmem
    obtain ⟨hu1, hu2, hv1⟩ := hp
    have hupos : 0 < p.1 := by linarith
    rcases (Set.mem_Ici.1 hpmem.2).eq_or_lt with hv0 | hvpos
    · simpa [hupos, ← hv0] using hM.trans ENNReal.ofReal_lt_top
    simp only [hupos, hvpos, ↓reduceIte]
    refine (hM.trans_le (ENNReal.ofReal_le_ofReal (le_abs_self M))).trans
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg M)).2 ?_)
    -- `log (p.1 / p.2) ≥ log (u₀ / (2 δ)) = 2 (|M| + 2 u₀) / u₀`
    have hratio : u₀ / (2 * δ) ≤ p.1 / p.2 := by
      rw [div_le_div_iff₀ (by positivity) hvpos]
      nlinarith
    have hlog : 2 * (|M| + 2 * u₀) / u₀ ≤ Real.log (p.1 / p.2) := by
      have he : u₀ / (2 * δ) = Real.exp (2 * (|M| + 2 * u₀) / u₀) := by
        rw [hδ, Real.exp_neg]
        field_simp
      rw [← Real.log_exp (2 * (|M| + 2 * u₀) / u₀), ← he]
      exact Real.log_le_log (by positivity) hratio
    have hpos : 0 ≤ 2 * (|M| + 2 * u₀) / u₀ := by positivity
    have hmul : u₀ / 2 * (2 * (|M| + 2 * u₀) / u₀) ≤ p.1 * Real.log (p.1 / p.2) :=
      mul_le_mul hu1.le hlog hpos hupos.le
    have heq : u₀ / 2 * (2 * (|M| + 2 * u₀) / u₀) = |M| + 2 * u₀ := by
      field_simp
    linarith
  · -- at `v₀ > 0` the term is continuous
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 * Real.log p.1 - p.1 * Real.log p.2 + p.2 - p.1)) (u₀, v₀) := by
      have hl : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log p.2) (u₀, v₀) :=
        continuousAt_snd.log hv₀pos.ne'
      have hm : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 * Real.log p.1) (u₀, v₀) :=
        Real.continuous_mul_log.continuousAt.comp continuousAt_fst
      exact ENNReal.continuous_ofReal.continuousAt.comp
        (((hm.sub (continuousAt_fst.mul hl)).add continuousAt_snd).sub continuousAt_fst)
    refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq
      hcont.continuousWithinAt.lowerSemicontinuousWithinAt ⟨hu₀, hv₀⟩ ?_
    filter_upwards [nhdsWithin_le_nhds ((continuous_snd.tendsto _).eventually
      (Ioi_mem_nhds hv₀pos)), self_mem_nhdsWithin] with p hp hpmem
    exact (vecKL_term_eq hpmem.1 hp).symm

/-- **Lower semicontinuity of `KL`** [INC-P002, lem:lsc (a)]: `(r, q) ↦ KL(r, q)` is lower
semicontinuous on `𝒫_S × 𝒫_S`, into `ℝ≥0∞`. -/
lemma lowerSemicontinuousOn_vecKL :
    LowerSemicontinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ vecKL p.1 p.2)
      (probVecs S ×ˢ probVecs S) := by
  have h : LowerSemicontinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ ∑ y : S,
      if 0 < p.1 y then
        (if 0 < p.2 y then ENNReal.ofReal (p.1 y * Real.log (p.1 y / p.2 y) + p.2 y - p.1 y)
          else ∞)
      else ENNReal.ofReal (p.2 y)) (probVecs S ×ˢ probVecs S) :=
    lowerSemicontinuousOn_sum fun y _ ↦ lowerSemicontinuousOn_vecKL_term.comp
      (g := fun p : (S → ℝ) × (S → ℝ) ↦ (p.1 y, p.2 y))
      (((continuous_apply y).comp continuous_fst).prodMk
        ((continuous_apply y).comp continuous_snd)).continuousOn
      fun p (hp : p ∈ probVecs S ×ˢ probVecs S) ↦ ⟨hp.1.1 y, hp.2.1 y⟩
  intro p hp
  exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (h p hp) hp
    (eventually_nhdsWithin_of_forall fun p' hp' ↦
    (vecKL_eq_sum_term hp'.1 hp'.2).symm)

/-- **Lower semicontinuity of `K_S` in the law** [INC-P002, lem:lsc (b), for `K_S(·, ℓ)`]: if
`r₀ ∈ 𝒫_S` and `x < K_S(r₀, ℓ)`, then `x < K_S(r, ℓ)` for every `r ∈ 𝒫_S` near `r₀`. -/
lemma eventually_lt_vecKs {r₀ : S → ℝ} (hr₀ : r₀ ∈ probVecs S) {ℓ : ℝ} {x : ℝ≥0∞}
    (hx : x < vecKs S r₀ ℓ) : ∀ᶠ r in 𝓝[probVecs S] r₀, x < vecKs S r ℓ := by
  obtain ⟨x', hxx', hx'⟩ := exists_between hx
  set C := {q ∈ probVecs S | ℓ ≤ vecMean q} with hC
  have hCc : IsCompact C := isCompact_probVecs.inter_right
    (isClosed_le continuous_const continuous_vecMean)
  -- the pairs `(r, q) ∈ 𝒫_S × C` with `KL(r, q) ≤ x'` form a compact set
  set F := (probVecs S ×ˢ C) ∩ (fun p : (S → ℝ) × (S → ℝ) ↦ vecKL p.1 p.2) ⁻¹' Set.Iic x'
  have hF : IsCompact F := (lowerSemicontinuousOn_vecKL.mono
    (Set.prod_mono le_rfl fun q (hq : q ∈ C) ↦ hq.1)).isCompact_inter_preimage_Iic
      (isCompact_probVecs.prod hCc) x'
  -- `r₀` is not a first coordinate of `F`
  have hr₀F : r₀ ∉ Prod.fst '' F := by
    rintro ⟨⟨r, q⟩, ⟨⟨-, hq⟩, hKL⟩, rfl⟩
    exact (lt_irrefl _) (((biInf_le (fun q ↦ vecKL r q) hq).trans hKL).trans_lt hx')
  filter_upwards [nhdsWithin_le_nhds ((hF.image continuous_fst).isClosed.isOpen_compl.mem_nhds
    hr₀F), self_mem_nhdsWithin] with r hrF hr
  by_contra hle
  push Not at hle
  obtain ⟨q, hq, hlt⟩ : ∃ q ∈ C, vecKL r q < x' := by
    have := hle.trans_lt hxx'
    simp only [vecKs, iInf_lt_iff] at this
    obtain ⟨q, hq, h⟩ := this
    exact ⟨q, hq, h⟩
  exact hrF ⟨(r, q), ⟨⟨hr, hq⟩, hlt.le⟩, rfl⟩

/-- **Lower semicontinuity of `K_S` in the level, from the left** [INC-P002, proof of thm:main (i),
`ε → 0`]: if `r ∈ 𝒫_S` and `x < K_S(r, ℓ)`, then `x < K_S(r, ℓ')` for every `ℓ' < ℓ` close
enough to `ℓ`. The laws `q` with `KL(r, q) ≤ x'` (for some `x < x' < K_S(r, ℓ)`) form a compact
set on which the mean stays below `ℓ`, hence below some `M < ℓ`. -/
lemma eventually_lt_vecKs_nhdsLT {r : S → ℝ} (hr : r ∈ probVecs S) {ℓ : ℝ} {x : ℝ≥0∞}
    (hx : x < vecKs S r ℓ) : ∀ᶠ ℓ' in 𝓝[<] ℓ, x < vecKs S r ℓ' := by
  obtain ⟨x', hxx', hx'⟩ := exists_between hx
  set F := probVecs S ∩ vecKL r ⁻¹' Set.Iic x'
  have hF : IsCompact F :=
    (continuousOn_vecKL hr).lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_probVecs x'
  -- the means on `F` stay below some `M < ℓ`
  obtain ⟨M, hMℓ, hM⟩ : ∃ M < ℓ, ∀ q ∈ F, vecMean q ≤ M := by
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · exact ⟨ℓ - 1, by linarith, fun q hq ↦ by simp [hFe] at hq⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hF.exists_isMaxOn hFne continuous_vecMean.continuousOn
    refine ⟨vecMean q₀, not_le.1 fun hle ↦ ?_, fun q hq ↦ hmax hq⟩
    have hmem : q₀ ∈ {q ∈ probVecs S | ℓ ≤ vecMean q} := ⟨hq₀.1, hle⟩
    exact (lt_irrefl _) (((biInf_le (fun q ↦ vecKL r q) hmem).trans hq₀.2).trans_lt hx')
  filter_upwards [Ioo_mem_nhdsLT hMℓ] with ℓ' hℓ'
  refine hxx'.trans_le (le_iInf₂ fun q hq ↦ not_lt.1 fun hlt ↦ ?_)
  exact (lt_irrefl _) ((hM q ⟨hq.1, hlt.le⟩).trans_lt (hℓ'.1.trans_le hq.2))

/-- The infimum defining `J_a(x, c; μ)` is attained on `altPairs 𝓕 l μ` [INC-P002, lem:J (a)]. -/
lemma exists_programme_eq {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ}
    (hne : (altPairs 𝓕 l μ).Nonempty) {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S)
    (x c : ℝ) :
    ∃ p ∈ altPairs 𝓕 l μ,
      programme 𝓕 l r r' μ x c =
        ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 := by
  have hmul : ∀ a : ℝ≥0∞, a ≠ ∞ → Continuous (fun z : ℝ≥0∞ ↦ a * z) := fun a ha ↦ by
    rcases eq_or_ne a 0 with rfl | _
    · simp [continuous_const]
    · exact ENNReal.continuous_const_mul ha
  have hcont : ContinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦
      ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2) (altPairs 𝓕 l μ) :=
    ((hmul _ ENNReal.ofReal_ne_top).comp_continuousOn
        ((continuousOn_vecKL hr).comp continuous_fst.continuousOn
          fun _ (hp : _ ∈ altPairs 𝓕 l μ) ↦ hp.1)).add
      ((hmul _ ENNReal.ofReal_ne_top).comp_continuousOn
        ((continuousOn_vecKL hr').comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ altPairs 𝓕 l μ) ↦ hp.2.1))
  obtain ⟨p, hp, hmin⟩ := (isCompact_altPairs h𝓕 l μ).exists_isMinOn hne hcont
  exact ⟨p, hp, le_antisymm (programme_le x c hp) (le_iInf₂ fun _ hq ↦ hmin hq)⟩

/-! ### Increment bound and criterion at a point -/

/-- Increment bound for the programme [INC-P002, lem:J (c)]: for `0 ≤ x ≤ x'`,
`J(x, c; μ) + (x' - x) K_S(r, μ) ≤ J(x', c; μ)`. -/
lemma programme_add_mul_vecKs_le (𝓕 : Set (S → ℝ)) (l : ℝ) (r r' : S → ℝ) (μ : ℝ)
    {x x' : ℝ} (hx : 0 ≤ x) (hxx' : x ≤ x') (c : ℝ) :
    programme 𝓕 l r r' μ x c + ENNReal.ofReal (x' - x) * vecKs S r μ ≤
      programme 𝓕 l r r' μ x' c := by
  refine le_iInf₂ fun p hp ↦ ?_
  have hK : vecKs S r μ ≤ vecKL r p.1 := iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩
  have h1 := programme_le (𝓕 := 𝓕) (l := l) (r := r) (r' := r') (μ := μ) x c hp
  calc programme 𝓕 l r r' μ x c + ENNReal.ofReal (x' - x) * vecKs S r μ
      ≤ (ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2) +
          ENNReal.ofReal (x' - x) * vecKL r p.1 := by gcongr
    _ = (ENNReal.ofReal x + ENNReal.ofReal (x' - x)) * vecKL r p.1 +
          ENNReal.ofReal c * vecKL r' p.2 := by ring
    _ = ENNReal.ofReal x' * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 := by
        rw [← ENNReal.ofReal_add hx (sub_nonneg.2 hxx'), add_sub_cancel]

/-- **Criterion at a point** [INC-P002, lem:criterion-point]: for `K_S(r, μ) > 0`, `x₀ > 0` and
`c ≥ 0`, `D(c) < x₀` if and only if `J(x₀, c; μ) > 1`. -/
lemma driftConstant_lt_iff_one_lt_programme {𝓕 : Set (S → ℝ)} {l : ℝ} {r r' : S → ℝ} {μ : ℝ}
    (hK : 0 < vecKs S r μ) {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 ≤ c) :
    driftConstant 𝓕 l r r' μ c < x₀ ↔ 1 < programme 𝓕 l r r' μ x₀ c := by
  constructor
  · intro hlt
    have hbdd : BddBelow {x : ℝ | 0 < x ∧ 1 ≤ programme 𝓕 l r r' μ x c} := ⟨0, fun _ hy ↦ hy.1.le⟩
    obtain ⟨x, ⟨hx0, hJx⟩, hxx₀⟩ := (csInf_lt_iff hbdd (exists_one_le_programme hK)).1 hlt
    have hpos : 0 < ENNReal.ofReal (x₀ - x) * vecKs S r μ :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hxx₀)).ne' hK.ne'
    calc (1 : ℝ≥0∞) < 1 + ENNReal.ofReal (x₀ - x) * vecKs S r μ :=
          ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne'
      _ ≤ programme 𝓕 l r r' μ x c + ENNReal.ofReal (x₀ - x) * vecKs S r μ := by gcongr
      _ ≤ programme 𝓕 l r r' μ x₀ c := programme_add_mul_vecKs_le _ _ _ _ _ hx0.le hxx₀.le c
  · intro hgt
    obtain ⟨t, ht0, ht1, htJ⟩ :
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 ≤ ENNReal.ofReal t * programme 𝓕 l r r' μ x₀ c := by
      rcases eq_or_ne (programme 𝓕 l r r' μ x₀ c) ∞ with htop | hfin
      · exact ⟨1 / 2, by norm_num, by norm_num, by
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne']; exact le_top⟩
      · set v := (programme 𝓕 l r r' μ x₀ c).toReal
        have hv1 : 1 < v := by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin).2 hgt
        refine ⟨1 / v, by positivity, (div_lt_one (by linarith)).2 hv1, ?_⟩
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel (by linarith), ENNReal.ofReal_one]
    have hJt : 1 ≤ programme 𝓕 l r r' μ (t * x₀) c := by
      refine htJ.trans (le_iInf₂ fun p hp ↦ ?_)
      calc ENNReal.ofReal t * programme 𝓕 l r r' μ x₀ c
          ≤ ENNReal.ofReal t *
              (ENNReal.ofReal x₀ * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2) := by
            gcongr; exact programme_le x₀ c hp
        _ = ENNReal.ofReal (t * x₀) * vecKL r p.1 + ENNReal.ofReal (t * c) * vecKL r' p.2 := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ht0.le,
              ← ENNReal.ofReal_mul ht0.le]
        _ ≤ ENNReal.ofReal (t * x₀) * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 := by
            gcongr; nlinarith
    have hD : driftConstant 𝓕 l r r' μ c ≤ t * x₀ :=
      csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨mul_pos ht0 hx₀, hJt⟩
    exact hD.trans_lt (by nlinarith)

/-! ### Right-continuity at `x = 0` and the threshold of `D(c) = 0` -/

/-- Attainment of `reachGain`: for `q' ∈ 𝒫_S` and `l ≥ 0`, the supremum `ω_d(q')` is attained by
some `q ∈ 𝒫_S` with `d(q, q') ≤ l` [INC-P002, prop:threshold (a), proof]. -/
lemma exists_reachGain_eq {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 ≤ l)
    {q' : S → ℝ} (hq' : q' ∈ probVecs S) :
    ∃ q ∈ probVecs S, ipm 𝓕 q q' ≤ l ∧ vecMean q - vecMean q' = reachGain 𝓕 l q' ∧
      ∀ q₁ ∈ probVecs S, ipm 𝓕 q₁ q' ≤ l → vecMean q₁ - vecMean q' ≤ reachGain 𝓕 l q' := by
  set K : Set (S → ℝ) := probVecs S ∩ {q | ipm 𝓕 q q' ≤ l}
  have hKcomp : IsCompact K := isCompact_probVecs.inter_right <| isClosed_le
    ((continuous_ipm h𝓕).comp (continuous_id.prodMk continuous_const)) continuous_const
  have hKne : K.Nonempty := ⟨q', hq', show ipm 𝓕 q' q' ≤ l by rw [ipm_self]; exact hl⟩
  obtain ⟨q, hq, hmax⟩ :=
    hKcomp.exists_isMaxOn hKne (continuous_vecMean.sub continuous_const).continuousOn
  have heq : vecMean q - vecMean q' = reachGain 𝓕 l q' := le_antisymm
    (le_csSup ⟨vecMean q - vecMean q', by rintro _ ⟨q₁, hq₁, hd₁, rfl⟩; exact hmax ⟨hq₁, hd₁⟩⟩
      ⟨q, hq.1, hq.2, rfl⟩)
    (csSup_le ⟨vecMean q - vecMean q', q, hq.1, hq.2, rfl⟩
      (by rintro _ ⟨q₁, hq₁, hd₁, rfl⟩; exact hmax ⟨hq₁, hd₁⟩))
  exact ⟨q, hq.1, hq.2, heq, fun q₁ hq₁ hd₁ ↦ heq ▸ hmax ⟨hq₁, hd₁⟩⟩

/-- At `x = 0`, `J(0, c; μ) = c G^d` when `altPairs 𝓕 l μ` is nonempty
[INC-P002, prop:threshold (a), proof]. -/
lemma programme_zero_eq_mul_thresholdKL {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ}
    (hl : 0 ≤ l) (hne : (altPairs 𝓕 l μ).Nonempty) {r r' : S → ℝ} (c : ℝ) :
    programme 𝓕 l r r' μ 0 c = ENNReal.ofReal c * thresholdKL 𝓕 l r' μ := by
  have hiff : ∀ q' ∈ probVecs S,
      (∃ q ∈ probVecs S, μ ≤ vecMean q ∧ ipm 𝓕 q q' ≤ l) ↔
        μ ≤ vecMean q' + reachGain 𝓕 l q' := fun q' hq' ↦ by
    obtain ⟨q₀, hq₀, hd₀, hmax, hle⟩ := exists_reachGain_eq h𝓕 hl hq'
    exact ⟨fun ⟨q, hq, hμ, hd⟩ ↦ by linarith [hle q hq hd], fun hμ ↦ ⟨q₀, hq₀, by linarith, hd₀⟩⟩
  have hne' : {q' ∈ probVecs S | μ ≤ vecMean q' + reachGain 𝓕 l q'}.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p.2, hp.2.1, (hiff p.2 hp.2.1).1 ⟨p.1, hp.1, hp.2.2.1, hp.2.2.2⟩⟩
  rw [thresholdKL, mul_biInf_of_nonempty hne' ENNReal.ofReal_ne_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun q' hq' ↦ ?_
    obtain ⟨q, hq, hμ, hd⟩ := (hiff q' hq'.1).2 hq'.2
    have hle := programme_le (𝓕 := 𝓕) (l := l) (r := r) (r' := r') (μ := μ) (p := (q, q')) 0 c
      ⟨hq, hq'.1, hμ, hd⟩
    rwa [ENNReal.ofReal_zero, zero_mul, zero_add] at hle
  · refine le_iInf₂ fun p hp ↦ ?_
    rw [ENNReal.ofReal_zero, zero_mul, zero_add]
    exact iInf₂_le p.2 ⟨hp.2.1, (hiff p.2 hp.2.1).1 ⟨p.1, hp.1, hp.2.2.1, hp.2.2.2⟩⟩

/-- Scaling bound on `vecKL`: if `α > 0` and `α * q y ≤ q' y` for every `y`, then
`KL(r, q') ≤ KL(r, q) + log (1 / α)` for `r ∈ 𝒫_S`. -/
lemma vecKL_le_add_of_mul_le {r q q' : S → ℝ} (hr : r ∈ probVecs S) {α : ℝ} (hα : 0 < α)
    (hle : ∀ y, α * q y ≤ q' y) :
    vecKL r q' ≤ vecKL r q + ENNReal.ofReal (Real.log (1 / α)) := by
  by_cases hc : ∀ y, 0 < r y → 0 < q y
  · have hc' : ∀ y, 0 < r y → 0 < q' y := fun y hy ↦ (mul_pos hα (hc y hy)).trans_le (hle y)
    unfold vecKL; split_ifs
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have hsumr : ∑ y : S, (if 0 < r y then r y else 0) = 1 := by
      rw [← hr.2]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · rfl
      · exact (le_antisymm (not_lt.1 hy) (hr.1 y)).symm
    have hmul : (∑ y : S, if 0 < r y then r y else 0) * Real.log (1 / α) = Real.log (1 / α) := by
      rw [hsumr, one_mul]
    rw [← hmul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hy
    · have hlog : Real.log (r y / q' y) ≤ Real.log (r y / q y) + Real.log (1 / α) := by
        calc Real.log (r y / q' y) ≤ Real.log (r y / (α * q y)) :=
              Real.log_le_log (div_pos hy (hc' y hy))
                (div_le_div_of_nonneg_left hy.le (mul_pos hα (hc y hy)) (hle y))
          _ = Real.log ((r y / q y) * (1 / α)) := by congr 1; field_simp
          _ = Real.log (r y / q y) + Real.log (1 / α) :=
              Real.log_mul (div_pos hy (hc y hy)).ne' (one_div_pos.2 hα).ne'
      nlinarith
    · simp
  · have htop : vecKL r q = ∞ := by unfold vecKL; split_ifs; rfl
    rw [htop, top_add]; exact le_top

/-- Perturbation of a pair in `altPairs 𝓕 l μ` towards `δ_{y₁}` and `r` [INC-P002, lem:J-zero,
proof]. -/
private lemma exists_altPairs_perturbation {b : ℝ} {y₁ : S} (hy₁ : (y₁ : ℝ) = b)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ} {r r' : S → ℝ}
    (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) (hrμ : vecMean r < μ) (hμb : μ < b)
    {p : (S → ℝ) × (S → ℝ)} (hp : p ∈ altPairs 𝓕 l μ) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    let τ := (lam * (b - μ)) / (lam * (b - μ) + (μ - vecMean r))
    0 < τ ∧ τ < 1 ∧ ∃ p₂ ∈ altPairs 𝓕 l μ,
      vecKL r p₂.1 ≤ ENNReal.ofReal (Real.log (1 / τ)) ∧
      vecKL r' p₂.2 ≤ vecKL r' p.2 + ENNReal.ofReal (Real.log (1 / ((1 - τ) * (1 - lam)))) := by
  set τ : ℝ := (lam * (b - μ)) / (lam * (b - μ) + (μ - vecMean r))
  have hdenom : 0 < lam * (b - μ) + (μ - vecMean r) := by nlinarith
  have hτ0 : 0 < τ := div_pos (mul_pos hlam0 (sub_pos.2 hμb)) hdenom
  have hτ1 : τ < 1 := (div_lt_one hdenom).2 (by linarith)
  set q₁ : S → ℝ := (1 - lam) • p.1 + lam • Pi.single y₁ 1
  set q₁' : S → ℝ := (1 - lam) • p.2 + lam • Pi.single y₁ 1
  set q₂ : S → ℝ := (1 - τ) • q₁ + τ • r
  set q₂' : S → ℝ := (1 - τ) • q₁' + τ • r
  have hq₁ := mix_single_mem_probVecs hp.1 y₁ hlam0.le hlam1.le
  have hq₁' := mix_single_mem_probVecs hp.2.1 y₁ hlam0.le hlam1.le
  have hm₂ : μ ≤ vecMean q₂ := by
    have hm₁ : μ + lam * (b - μ) ≤ vecMean q₁ := by
      rw [vecMean_smul_add_smul, vecMean_single, hy₁]; nlinarith [hp.2.2.1]
    have heq : (1 - τ) * (μ + lam * (b - μ)) + τ * vecMean r = μ := by
      have hd : lam * (b - μ) + (μ - vecMean r) ≠ 0 := hdenom.ne'
      simp only [τ]; field_simp; ring
    rw [vecMean_smul_add_smul]; nlinarith
  have hd₂ : ipm 𝓕 q₂ q₂' ≤ l := by
    rw [ipm_mix_eq h𝓕 _ _ _ hτ1.le, ipm_mix_eq h𝓕 _ _ _ hlam1.le]
    have hprod : (1 - τ) * (1 - lam) ≤ 1 := by nlinarith
    nlinarith [ipm_nonneg 𝓕 p.1 p.2, hp.2.2.2]
  have hKL2 : vecKL r q₂ ≤ ENNReal.ofReal (Real.log (1 / τ)) := by
    simpa [vecKL_self] using vecKL_le_add_of_mul_le hr hτ0 (q := r) (q' := q₂) fun y ↦ by
      simp only [q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hq₁.1 y]
  have hKL2' : vecKL r' q₂' ≤
      vecKL r' p.2 + ENNReal.ofReal (Real.log (1 / ((1 - τ) * (1 - lam)))) := by
    refine vecKL_le_add_of_mul_le hr' (mul_pos (sub_pos.2 hτ1) (sub_pos.2 hlam1)) fun y ↦ ?_
    simp only [q₂', q₁', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : 0 ≤ (1 - τ) * (lam * (Pi.single y₁ (1 : ℝ) : S → ℝ) y) :=
      mul_nonneg (sub_nonneg.2 hτ1.le) (mul_nonneg hlam0.le ((single_mem_probVecs y₁).1 y))
    nlinarith [hr.1 y]
  exact ⟨hτ0, hτ1, (q₂, q₂'), ⟨smul_add_smul_mem_probVecs hq₁ hr hτ0.le hτ1.le,
    smul_add_smul_mem_probVecs hq₁' hr hτ0.le hτ1.le, hm₂, hd₂⟩, hKL2, hKL2'⟩

/-- The cost of the perturbation of `exists_altPairs_perturbation` in the source term vanishes
as `λ ↓ 0`: for `m < μ`, `ε > 0`, some `λ ∈ (0, 1)` has
`c log (1 / ((1 - τ(λ)) (1 - λ))) < ε`, with `τ(λ) = λ(b - μ) / (λ(b - μ) + μ - m)`. -/
private lemma exists_mul_log_perturbation_lt {b μ m c ε : ℝ} (hmμ : m < μ) (hε : 0 < ε) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      c * Real.log (1 / ((1 - (lam * (b - μ)) / (lam * (b - μ) + (μ - m))) * (1 - lam))) < ε := by
  let τ : ℝ → ℝ := fun lam ↦ (lam * (b - μ)) / (lam * (b - μ) + (μ - m))
  let α : ℝ → ℝ := fun lam ↦ (1 - τ lam) * (1 - lam)
  have hτ : ContinuousAt τ 0 := (continuousAt_id.mul continuousAt_const).div
    ((continuousAt_id.mul continuousAt_const).add continuousAt_const) (by simp; linarith)
  have hα : ContinuousAt α 0 :=
    (continuousAt_const.sub hτ).mul (continuousAt_const.sub continuousAt_id)
  have hα0 : α 0 = 1 := by simp [α, τ]
  have hcont : ContinuousAt (fun lam : ℝ ↦ c * Real.log (1 / α lam)) 0 :=
    continuousAt_const.mul ((Real.continuousAt_log (by rw [hα0]; norm_num)).comp
      (continuousAt_const.div hα (by rw [hα0]; exact one_ne_zero)))
  have hval : c * Real.log (1 / α 0) = 0 := by simp [α, τ]
  have htend : Tendsto (fun lam : ℝ ↦ c * Real.log (1 / α lam)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hval] at h0
  obtain ⟨lam, hlt, hlam0, hlam1⟩ :=
    ((htend.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨lam, hlam0, hlam1, hlt⟩

/-- **Right-continuity of the programme at `0`** [INC-P002, lem:J-zero]: if `m(r) < μ < b` with
`b ∈ S`, `c ≥ 0` and `1 ≤ J(x, c; μ)` for every `x > 0`, then `1 ≤ J(0, c; μ)`. -/
lemma one_le_programme_zero_of_forall_pos {b : ℝ} {y₁ : S} (hy₁ : (y₁ : ℝ) = b)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ} {r r' : S → ℝ}
    (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) (hrμ : vecMean r < μ) (hμb : μ < b)
    {c : ℝ} (hc : 0 ≤ c) (hpos : ∀ x : ℝ, 0 < x → 1 ≤ programme 𝓕 l r r' μ x c) :
    1 ≤ programme 𝓕 l r r' μ 0 c := by
  let τ : ℝ → ℝ := fun lam ↦ (lam * (b - μ)) / (lam * (b - μ) + (μ - vecMean r))
  let α : ℝ → ℝ := fun lam ↦ (1 - τ lam) * (1 - lam)
  refine le_iInf₂ fun p hp ↦ ?_
  rw [ENNReal.ofReal_zero, zero_mul, zero_add]
  have hpert : ∀ lam : ℝ, 0 < lam → lam < 1 →
      1 ≤ ENNReal.ofReal c * (vecKL r' p.2 + ENNReal.ofReal (Real.log (1 / α lam))) := by
    intro lam hlam0 hlam1
    obtain ⟨hτ0, hτ1, p₂, hp₂, hKL1, hKL2⟩ :=
      exists_altPairs_perturbation hy₁ h𝓕 hr hr' hrμ hμb hp hlam0 hlam1
    set B : ℝ := Real.log (1 / τ lam)
    have hB : 0 ≤ B := Real.log_nonneg ((one_le_div hτ0).2 hτ1.le)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set x : ℝ := (ε : ℝ) / (B + 1)
    have hx : 0 < x := div_pos (NNReal.coe_pos.2 hε) (by linarith)
    have h2 : ENNReal.ofReal x * vecKL r p₂.1 ≤ (ε : ℝ≥0∞) := by
      calc ENNReal.ofReal x * vecKL r p₂.1 ≤ ENNReal.ofReal x * ENNReal.ofReal B := by gcongr
        _ = ENNReal.ofReal (x * B) := (ENNReal.ofReal_mul hx.le).symm
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by
            rw [show x * B = (ε : ℝ) * (B / (B + 1)) by simp only [x]; ring]
            exact mul_le_of_le_one_right (NNReal.coe_nonneg ε)
              ((div_le_one (by linarith)).2 (by linarith)))
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have h3 : ENNReal.ofReal c * vecKL r' p₂.2 ≤
        ENNReal.ofReal c * (vecKL r' p.2 + ENNReal.ofReal (Real.log (1 / α lam))) := by gcongr
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal x * vecKL r p₂.1 + ENNReal.ofReal c * vecKL r' p₂.2 :=
          (hpos x hx).trans (programme_le x c hp₂)
      _ ≤ (ε : ℝ≥0∞) + _ := add_le_add h2 h3
      _ = _ + (ε : ℝ≥0∞) := add_comm _ _
  rcases eq_or_ne (vecKL r' p.2) ∞ with htop | hfin
  · rcases hc.eq_or_lt with rfl | hcpos
    · have h0 := hpert (1 / 2) (by norm_num) (by norm_num)
      rw [ENNReal.ofReal_zero, zero_mul] at h0; exact absurd h0 (by norm_num)
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcpos).ne']; exact le_top
  · rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hc, ENNReal.one_le_ofReal]
    by_contra hlt
    obtain ⟨lam, hlam0, hlam1, hlt_eps⟩ := exists_mul_log_perturbation_lt (b := b) (c := c) hrμ
      (by linarith : 0 < 1 - c * (vecKL r' p.2).toReal)
    have h1 := hpert lam hlam0 hlam1
    have hdenom : 0 < lam * (b - μ) + (μ - vecMean r) := by nlinarith
    have hτ1 : τ lam < 1 := (div_lt_one hdenom).2 (by linarith)
    have hτ0 : 0 ≤ τ lam := div_nonneg (mul_nonneg hlam0.le (sub_nonneg.2 hμb.le)) hdenom.le
    have hlognn : 0 ≤ Real.log (1 / α lam) :=
      Real.log_nonneg ((one_le_div (mul_pos (sub_pos.2 hτ1) (sub_pos.2 hlam1))).2 (by
        change (1 - τ lam) * (1 - lam) ≤ 1; nlinarith))
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hlognn,
      ← ENNReal.ofReal_mul hc, ENNReal.one_le_ofReal] at h1
    linarith

/-- **Right-continuity of the programme at `0`** [INC-P002, lem:J-zero]: for `m(r) < μ < b` with
`b ∈ S`, `l ≥ 0` and `c ≥ 0`, `J(x, c; μ) → J(0, c; μ)` as `x ↓ 0`. Below, `J(x) ≥ J(0)` by the
increment bound; above, a minimiser of `J(0, c; μ)` pushed towards `δ_b` and `r`
(`exists_altPairs_perturbation`) costs `x log (1/τ) + c log (1/((1 - τ)(1 - λ)))` more. -/
lemma tendsto_programme_nhdsGT_zero {b : ℝ} {y₁ : S} (hy₁ : (y₁ : ℝ) = b)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ} (hl : 0 ≤ l) {r r' : S → ℝ}
    (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) (hrμ : vecMean r < μ) (hμb : μ < b)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x ↦ programme 𝓕 l r r' μ x c) (𝓝[>] 0) (𝓝 (programme 𝓕 l r r' μ 0 c)) := by
  set J0 := programme 𝓕 l r r' μ 0 c with hJ0
  have hmono : ∀ x : ℝ, 0 ≤ x → J0 ≤ programme 𝓕 l r r' μ x c := fun x hx ↦
    le_self_add.trans (programme_add_mul_vecKs_le 𝓕 l r r' μ le_rfl (by simpa using hx) c)
  have hne : (altPairs 𝓕 l μ).Nonempty :=
    ⟨(Pi.single y₁ 1, Pi.single y₁ 1), single_mem_probVecs y₁, single_mem_probVecs y₁,
      by rw [vecMean_single, one_mul, hy₁]; exact hμb.le, by rw [ipm_self]; exact hl⟩
  obtain ⟨p, hp, hpeq⟩ := exists_programme_eq h𝓕 hne hr hr' 0 c
  rw [ENNReal.ofReal_zero, zero_mul, zero_add] at hpeq
  refine tendsto_order.2 ⟨fun a ha ↦ eventually_nhdsWithin_of_forall fun x hx ↦
    ha.trans_le (hmono x (le_of_lt hx)), fun a ha ↦ ?_⟩
  obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 ha
  set e : ℝ := (ε : ℝ) / 2 with he_def
  have he : 0 < e := by positivity
  obtain ⟨lam, hlam0, hlam1, hlog⟩ :=
    exists_mul_log_perturbation_lt (b := b) (c := c) hrμ he
  obtain ⟨hτ0, hτ1, p₂, hp₂, hKL1, hKL2⟩ :=
    exists_altPairs_perturbation hy₁ h𝓕 hr hr' hrμ hμb hp hlam0 hlam1
  set B : ℝ := Real.log (1 / ((lam * (b - μ)) / (lam * (b - μ) + (μ - vecMean r))))
  have hB : 0 ≤ B := Real.log_nonneg ((one_le_div hτ0).2 hτ1.le)
  filter_upwards [Ioo_mem_nhdsGT (div_pos he (by linarith : (0 : ℝ) < B + 1))] with x hx
  have hxB : x * B ≤ e := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < B + 1)).1 hx.2
    nlinarith [hx.1]
  calc programme 𝓕 l r r' μ x c
      ≤ ENNReal.ofReal x * vecKL r p₂.1 + ENNReal.ofReal c * vecKL r' p₂.2 := programme_le x c hp₂
    _ ≤ ENNReal.ofReal x * ENNReal.ofReal B + ENNReal.ofReal c * (vecKL r' p.2 +
          ENNReal.ofReal (Real.log (1 / ((1 - (lam * (b - μ)) /
            (lam * (b - μ) + (μ - vecMean r))) * (1 - lam))))) := by gcongr
    _ = ENNReal.ofReal (x * B) + J0 + ENNReal.ofReal (c * Real.log (1 / ((1 - (lam * (b - μ)) /
            (lam * (b - μ) + (μ - vecMean r))) * (1 - lam)))) := by
        rw [hJ0, hpeq, mul_add, ← ENNReal.ofReal_mul hx.1.le, ← ENNReal.ofReal_mul hc]; ring
    _ ≤ ENNReal.ofReal e + J0 + ENNReal.ofReal e := by gcongr
    _ = J0 + ε := by
        rw [add_right_comm, add_comm, ← ENNReal.ofReal_add he.le he.le, he_def, add_halves,
          ENNReal.ofReal_coe_nnreal]
    _ < a := hlt

/-- **Threshold of `o(log T)`** [INC-P002, prop:threshold (a)]: for `m(r) < μ < b` with `b ∈ S`,
`l ≥ 0`, `c ≥ 0` and `IsTestClass 𝓕`, `D^d(c) = 0` if and only if `1 ≤ c G^d`. -/
lemma driftConstant_eq_zero_iff (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ} {y₁ : S}
    (hy₁ : (y₁ : ℝ) = b) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ} (hl : 0 ≤ l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) (hrμ : vecMean r < μ)
    (hμb : μ < b) {c : ℝ} (hc : 0 ≤ c) :
    driftConstant 𝓕 l r r' μ c = 0 ↔ 1 ≤ ENNReal.ofReal c * thresholdKL 𝓕 l r' μ := by
  have hne : (altPairs 𝓕 l μ).Nonempty :=
    ⟨(Pi.single y₁ 1, Pi.single y₁ 1), single_mem_probVecs y₁, single_mem_probVecs y₁,
      by rw [vecMean_single, one_mul, hy₁]; exact hμb.le, by rw [ipm_self]; exact hl⟩
  rw [← programme_zero_eq_mul_thresholdKL (r := r) h𝓕 hl hne c]
  have hK : 0 < vecKs S r μ := vecKs_pos hS hr hrμ
  constructor
  · intro hD0
    refine one_le_programme_zero_of_forall_pos hy₁ h𝓕 hr hr' hrμ hμb hc fun x hx ↦ ?_
    exact ((driftConstant_lt_iff_one_lt_programme hK hx hc).1 (by rwa [hD0])).le
  · intro hJ0
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (driftConstant_nonneg _ _ _ _ _ _)
    rw [zero_add]
    have hJε : 1 ≤ programme 𝓕 l r r' μ ε c :=
      hJ0.trans (le_trans le_self_add (programme_add_mul_vecKs_le _ _ _ _ _ le_rfl hε.le c))
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hε, hJε⟩

end Incognita.TransferBandits
