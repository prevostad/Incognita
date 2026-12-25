/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Prefix
public import Incognita.P014.LowerBounds
public import Incognita.P014.StageGrid

/-! # P014: the lower bounds on the price of information

Proofs of the frozen statements, with exactly their types:

* `Incognita.P014.price_lower` [INC-P014, Theorem `thm:price`(i)];
* `Incognita.P014.adapt_lower` [INC-P014, Theorem `thm:adapt`(i)-(ii)];
* `Incognita.P014.three_ends_necessary` [INC-P014, Corollary `cor:three`(i)-(ii)].

The paper proves the first two by two similar constructions. Here both follow from one statement,
`ofReal_pow_le_worstFactor_one`: a learner of `𝓜_k`, `k ≤ r + 1`, `r ≤ 1`, whose factor over `𝒢_X`
is finite (or any learner of `𝓜_1`, if `r = 1`) has a factor at least `X^{2-r}` over the smaller
class `𝒢_1`. The grid is that of `exists_gridClass_frequently`, on which `dichotomy_lower` gives the
contradiction. The statement is about a weighted sum of the counts, so that it also gives the bounds
for the regret (`Incognita.P014.price_regret_lower`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

section Aux

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]

omit [Fintype α] in
/-- [INC-P014, proof of Theorem `thm:price`, Step 2] A learner of `𝓜_k` has the same expected counts
at `t_ℓ` on two grids that have the same ends up to the rank `ℓ`, and up to the rank `ℓ - 1 + k`:
the rounds before `t_ℓ` are in the batches of rank at most `ℓ`. -/
lemma integral_pullCount_eq_of_infoModel [MeasurableSingletonClass α] {K k : ℕ}
    {π : Grid K → Algorithm Unit α ℝ}
    (hπ : InfoModel (k : ℕ∞) π) (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) {g g' : Grid K} {ℓ : ℕ}
    (h : ∀ j, j ≤ ℓ ∨ j + 1 ≤ ℓ + k → g.t j = g'.t j) :
    ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)) =
      ∫ ω, (pullCount IT.action a (g'.t ℓ) ω : ℝ)
        ∂(trajMeasure (π g') (Environment.bandit ν)) := by
  rw [← h ℓ (Or.inl le_rfl)]
  refine P011.integral_pullCount_eq_of_policy_eq _ (fun n hn ↦ ?_) a
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (g.one_le_batchOf n)
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hm
  have hmℓ : m < ℓ := g.strictMono.lt_iff_lt.1 (h1.trans_lt hn)
  refine hπ.policy_eq g g' m n hm (g'.batchOf_eq_iff.2 ?_) fun j _ hj ↦ h j (Or.inr ?_)
  · rw [← h m (Or.inl hmℓ.le), ← h (m + 1) (Or.inl hmℓ)]
    exact ⟨h1, h2⟩
  · have : j ≤ m + k := by exact_mod_cast hj
    omega

/-- If `sup_{g ∈ 𝒢} limsup_ℓ u_g(ℓ) / log t_{ℓ+2} < q`, then on every grid of `𝒢`,
`u_g(ℓ) ≤ q log t_{ℓ+2}` for every large `ℓ`. -/
lemma eventually_le_of_worstFactor_lt {K : ℕ} {𝒢 : Set (Grid K)} {u : Grid K → ℕ → ℝ} {q : ℝ}
    (h : worstFactor 𝒢 (fun g ℓ ↦ u g ℓ / Real.log (g.t (ℓ + 2))) < ENNReal.ofReal q) {g : Grid K}
    (hg : g ∈ 𝒢) : ∀ᶠ ℓ in atTop, u g ℓ ≤ q * g.logEnd (ℓ + 2) := by
  have h1 := eventually_lt_of_limsup_lt ((le_iSup₂ (f := fun (g : Grid K) (_ : g ∈ 𝒢) ↦
    limsup (fun ℓ ↦ ENNReal.ofReal (u g ℓ / Real.log (g.t (ℓ + 2)))) atTop) g hg).trans_lt h)
  filter_upwards [h1] with ℓ hℓ
  exact ((div_lt_iff₀ (g.logEnd_pos (by omega))).1 (ENNReal.ofReal_lt_ofReal_iff'.1 hℓ).1).le

/-- If the factor over `𝒢_X` is less than `q`, then on every grid of `𝒢_X`,
`𝒦_a E[N_a(t_ℓ)] ≤ q log t_{ℓ+2}` for every large `ℓ`. -/
lemma eventually_count_le_of_priceFactor_lt {π : Grid (Fintype.card α) → Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {a : α} {X q : ℝ}
    (h : priceFactor π ν a X < ENNReal.ofReal q) {g : Grid (Fintype.card α)}
    (hg : g ∈ gridClass (Fintype.card α) X) :
    ∀ᶠ ℓ in atTop, (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)) ≤
        q * g.logEnd (ℓ + 2) :=
  eventually_le_of_worstFactor_lt h hg

/-- On a grid of `𝒢_X`, `log t_{ℓ+1} ≤ (X + 1) log t_ℓ` for every large `ℓ`. -/
lemma eventually_logEnd_succ_le {K : ℕ} {X : ℝ} {g : Grid K} (hg : g ∈ gridClass K X) :
    ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 1) ≤ (X + 1) * g.logEnd ℓ := by
  have h1 := eventually_lt_of_limsup_lt
    (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one X)))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h1, eventually_ge_atTop 1] with ℓ h2 h3
  rw [g.logEnd_succ_eq h3]
  exact mul_le_mul_of_nonneg_right (EReal.coe_lt_coe_iff.1 h2).le (g.logEnd_nonneg ℓ)

/-! ### Weighted counts

`w` gives nonnegative weights to the arms, and the factor is that of the weighted count
`∑_c w_c E[N_c(t_ℓ)]`: the count of one arm `a` for `w_a = 𝒦_a`, the regret over `S(ν)` for
`w_c = Δ_c / S(ν)`. In both cases `∑_c w_c / 𝒦_c = 1`. -/

/-- If the factor of the weighted count over `𝒢_X` is finite, the counts of an arm of positive
weight are `O(log t_ℓ)` on every grid of `𝒢_X`. -/
lemma exists_count_le_of_worstFactor_lt_top {π : Grid (Fintype.card α) → Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {w : α → ℝ} (hw0 : ∀ c, 0 ≤ w c) {X : ℝ} (hX : 1 ≤ X)
    (h : worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
      (∑ c, w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) < ⊤)
    {g : Grid (Fintype.card α)} (hg : g ∈ gridClass (Fintype.card α) X) {a : α} (ha : 0 < w a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (π g) (Environment.bandit ν)) ≤ C * g.logEnd ℓ := by
  obtain ⟨q, hq0, hq, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  refine ⟨q * ((X + 1) * (X + 1)) / w a, by positivity, ?_⟩
  have hratio := eventually_logEnd_succ_le hg
  filter_upwards [eventually_le_of_worstFactor_lt hq hg, hratio,
    (tendsto_add_atTop_nat 1).eventually hratio] with ℓ h1 h2 h3
  rw [div_mul_eq_mul_div, le_div_iff₀' ha]
  refine (Finset.single_le_sum (f := fun c ↦ w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
    ∂(trajMeasure (π g) (Environment.bandit ν))) (fun c _ ↦ mul_nonneg (hw0 c)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)) (Finset.mem_univ a)).trans (h1.trans ?_)
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  calc q * g.logEnd (ℓ + 2) ≤ q * ((X + 1) * ((X + 1) * g.logEnd ℓ)) :=
        mul_le_mul_of_nonneg_left h4 hq0
    _ = q * ((X + 1) * (X + 1)) * g.logEnd ℓ := by ring

omit [DecidableEq α] [MeasurableSpace α] in
/-- If `(b / d_c) L < v_c` for every arm `c` of positive weight and `∑_c w_c / d_c = 1`, then
`b L ≤ ∑_c w_c v_c`. -/
lemma mul_le_sum_of_forall_lt {w d v : α → ℝ} (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c / d c = 1)
    {b L : ℝ} (h : ∀ c, 0 < w c → b / d c * L < v c) : b * L ≤ ∑ c, w c * v c := by
  calc b * L = ∑ c, w c * (b / d c * L) := by
        rw [← one_mul (b * L), ← hw1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ _ := Finset.sum_le_sum fun c _ ↦ by
        rcases (hw0 c).eq_or_lt with h0 | h0
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (h c h0).le h0.le

/-- **The price paid on `𝒢_1`** [INC-P014, proofs of Theorems `thm:price`(i), (iii) and
`thm:adapt`(i)-(ii)]. Let `X ≥ 1`, `r ≤ 1`, and let `π ∈ 𝓜_k`, `k ≤ r + 1`, be consistent at the
batch ends of every grid of `𝒢_X`. If the factor of the weighted count over `𝒢_X` is finite, or if
`r = 1` and `k ≤ 1`, its factor over `𝒢_1` is at least `X^{2-r}`. Otherwise, on the grid `g` of
`exists_gridClass_frequently`, at infinitely many `ℓ` the weighted count at `t_ℓ` is that of a grid
of `𝒢_1`, at most `q log (4 t_ℓ)` with `q < X^{2-r}`, although `log t_{ℓ+2} ≥ X^{2-r} log t_ℓ`: this
contradicts `dichotomy_lower`. -/
lemma ofReal_pow_le_worstFactor_one [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) {k r : ℕ} (hr : r ≤ 1) (hkr : k ≤ r + 1)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {w : α → ℝ} (hw0 : ∀ c, 0 ≤ w c) (hw : ∀ c, 0 < w c → 0 < gap ν c)
    (hw1 : ∑ c, w c /
      (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal = 1)
    (hfin : (r = 1 ∧ k ≤ 1) ∨ worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
      (∑ c, w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) < ⊤) :
    ENNReal.ofReal (X ^ (2 - r)) ≤ worstFactor (gridClass (Fintype.card α) 1) (fun g ℓ ↦
      (∑ c, w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) := by
  by_contra hne
  obtain ⟨q, hq0, hq, hqX⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
  replace hqX := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0).1 hqX
  set p := X ^ (2 - r)
  have hp : 0 < p := by positivity
  set v : Grid (Fintype.card α) → α → ℕ → ℝ := fun g c ℓ ↦
    ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν))
  have hv0 (g : Grid (Fintype.card α)) (c : α) (ℓ : ℕ) : 0 ≤ v g c ℓ :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  set u : Grid (Fintype.card α) → ℕ → ℝ := fun g ℓ ↦ ∑ c, w c * v g c ℓ
  have hP : ∀ g ∈ gridClass (Fintype.card α) 1, ∀ᶠ ℓ in atTop,
      u g ℓ ≤ q * g.logEnd (ℓ + 2) ∧ u g (ℓ + 1) ≤ q * g.logEnd (ℓ + 3) := fun g hg ↦
    (eventually_le_of_worstFactor_lt (u := u) hq hg).and
      ((tendsto_add_atTop_nat 1).eventually (eventually_le_of_worstFactor_lt (u := u) hq hg))
  obtain ⟨g, hg, hfreq⟩ := exists_gridClass_frequently hX hr hP
  set I : Set ℕ := {ℓ | 1 ≤ ℓ ∧ p * g.logEnd ℓ ≤ g.logEnd (ℓ + 2) ∧
    ∃ g' ∈ gridClass (Fintype.card α) 1, (u g' ℓ ≤ q * g'.logEnd (ℓ + 2) ∧
      u g' (ℓ + 1) ≤ q * g'.logEnd (ℓ + 3)) ∧ (∀ j ≤ ℓ + r, g.t j = g'.t j) ∧
        ∀ j, ℓ ≤ j → g'.t (j + 1) = 2 * g'.t j}
  have hI : I.Infinite := Nat.frequently_atTop_iff_infinite.1
    ((hfreq.and_eventually (eventually_ge_atTop 1)).mono fun ℓ h ↦ ⟨h.2, h.1⟩)
  -- two doublings add `2 log 2` to the logarithm
  have hdbl (g' : Grid (Fintype.card α)) (ℓ j : ℕ) (hj1 : 1 ≤ j) (hj : ℓ ≤ j)
      (h : ∀ j, ℓ ≤ j → g'.t (j + 1) = 2 * g'.t j) :
      g'.logEnd (j + 2) = 2 * Real.log 2 + g'.logEnd j := by
    have h0 := (g'.t_pos hj1).ne'
    rw [Grid.logEnd, h (j + 1) (by omega), h j hj, Nat.cast_mul, Nat.cast_mul, Nat.cast_two,
      Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero h0, Grid.logEnd]
    ring
  -- the counts at the next end are `O(log t_{ℓ+2})`
  have hnext (a : α) (ha : 0 < w a) :
      ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I → v g a (ℓ + 1) ≤ C * Real.log (g.t (ℓ + 2)) := by
    rcases hfin with ⟨rfl, hk⟩ | hfin
    · refine ⟨3 * q / w a, Eventually.of_forall fun ℓ ⟨h1, _, g', _, ⟨_, h2⟩, h3, h4⟩ ↦ ?_⟩
      have h5 : v g a (ℓ + 1) = v g' a (ℓ + 1) :=
        integral_pullCount_eq_of_infoModel hπ ν a fun j hj ↦ h3 j (by omega)
      have h6 : g'.logEnd (ℓ + 1) = g.logEnd (ℓ + 1) := by
        rw [Grid.logEnd, Grid.logEnd, h3 (ℓ + 1) le_rfl]
      have h7 := g.logEnd_monotone (Nat.le_succ (ℓ + 1))
      have h8 := g.log_two_le_logEnd (show 1 ≤ ℓ + 2 by omega)
      rw [div_mul_eq_mul_div, le_div_iff₀' ha, h5]
      refine (Finset.single_le_sum (f := fun c ↦ w c * v g' c (ℓ + 1))
        (fun c _ ↦ mul_nonneg (hw0 c) (hv0 g' c _)) (Finset.mem_univ a)).trans (h2.trans ?_)
      rw [hdbl g' ℓ (ℓ + 1) (by omega) (by omega) h4, h6]
      calc q * (2 * Real.log 2 + g.logEnd (ℓ + 1)) ≤ q * (3 * g.logEnd (ℓ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hq0
        _ = 3 * q * Real.log (g.t (ℓ + 2)) := by rw [Grid.logEnd]; ring
    · obtain ⟨C, hC0, hC⟩ := exists_count_le_of_worstFactor_lt_top hw0 hX hfin hg ha
      refine ⟨C, ((tendsto_add_atTop_nat 1).eventually hC).mono fun ℓ h _ ↦ h.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.le_succ (ℓ + 1))) hC0
  -- `dichotomy_lower` for each arm with a constant `b / 𝒦_c`, `q / p < b < 1`
  obtain ⟨b, hb1, hb2⟩ := exists_between ((div_lt_one hp).2 hqX)
  have hlow := eventually_all.2 fun c ↦ eventually_imp_distrib_left.2 fun hcw : 0 < w c ↦
    dichotomy_lower hK g (π g) (hπ.isBatched g) (hc g hg) ν hν (hw c hcw) hI (fun _ h ↦ h.1)
      (hnext c hcw) _ (div_lt_div_of_pos_right hb2 (P000.toReal_dInf_pos hν (hw c hcw)))
  have hlarge := ((g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop
    (sub_pos.2 hb1)).eventually_gt_atTop (q * (2 * Real.log 2))
  obtain ⟨ℓ, hℓI, h1, h2⟩ := ((Nat.frequently_atTop_iff_infinite.2 hI).and_eventually
    (hlow.and hlarge)).exists
  have h9 : b * g.logEnd (ℓ + 2) ≤ u g ℓ := mul_le_sum_of_forall_lt hw0 hw1 fun c hcw ↦
    (lt_div_iff₀ (g.logEnd_pos (by omega))).1 (h1 c hcw hℓI)
  obtain ⟨hℓ1, h3, g', -, ⟨h4, -⟩, h5, h6⟩ := hℓI
  have h7 : u g ℓ = u g' ℓ := Finset.sum_congr rfl fun c _ ↦ congrArg (w c * ·)
    (integral_pullCount_eq_of_infoModel hπ ν c fun j hj ↦ h5 j (by omega))
  have h8 : g'.logEnd ℓ = g.logEnd ℓ := by rw [Grid.logEnd, Grid.logEnd, h5 ℓ (by omega)]
  rw [h7] at h9
  rw [hdbl g' ℓ ℓ hℓ1 le_rfl h6, h8] at h4
  have h10 : q * g.logEnd ℓ ≤ q / p * g.logEnd (ℓ + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h3 hq0]
  simp only [Function.comp_apply] at h2
  nlinarith

/-- [INC-P014, Theorem `thm:price`(i), (iii), lower bounds] Let `X ≥ 1` and let `π ∈ 𝓜_k` be
consistent at the batch ends of every grid of `𝒢_X`. The factor of the weighted count over `𝒢_X` is
at least `X²` if `k ≤ 1`, `X` if `k = 2` and `1` otherwise. For `k ≤ 2` the factor over
`𝒢_1 ⊆ 𝒢_X` already is, if that over `𝒢_X` is finite (`ofReal_pow_le_worstFactor_one`); for `k ≥ 3`
this is `main_lower` on any grid of `𝒢_X`. -/
lemma ofReal_le_worstFactor [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {w : α → ℝ} (hw0 : ∀ c, 0 ≤ w c) (hw : ∀ c, 0 < w c → 0 < gap ν c)
    (hw1 : ∑ c, w c /
      (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal = 1) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤
      worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) := by
  rcases eq_top_or_lt_top (worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
    (∑ c, w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) with htop | hfin
  · exact htop ▸ le_top
  split_ifs with h1 h2
  · exact (ofReal_pow_le_worstFactor_one hK hX zero_le_one h1 π hπ hc ν hν hw0 hw hw1
      (Or.inr hfin)).trans (worstFactor_mono (gridClass_mono _ hX) _)
  · simpa using (ofReal_pow_le_worstFactor_one hK hX le_rfl (by omega) π hπ hc ν hν hw0 hw hw1
      (Or.inr hfin)).trans (worstFactor_mono (gridClass_mono _ hX) _)
  · by_contra hne
    obtain ⟨q, -, hq, hq1⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
    obtain ⟨b, hqb, hb1⟩ := exists_between ((ENNReal.ofReal_lt_ofReal_iff one_pos).1 hq1)
    obtain ⟨g, hg, -⟩ := exists_gridClass_frequently (K := Fintype.card α) hX zero_le_one
      (P := fun _ _ ↦ True) fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial
    have hratio := eventually_lt_of_limsup_lt
      (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one X)))
    have hlow := eventually_all.2 fun c ↦ eventually_imp_distrib_left.2 fun hcw : 0 < w c ↦ by
      obtain ⟨C, -, hC⟩ := exists_count_le_of_worstFactor_lt_top hw0 hX hfin hg hcw
      exact main_lower hK g ⟨X + 1, hratio.mono fun _ h ↦ (EReal.coe_lt_coe_iff.1 h).le⟩ (π g)
        (hπ.isBatched g) (hc g hg) ν hν (hw c hcw) ⟨C, hC⟩ _
        (div_lt_div_of_pos_right hb1 (P000.toReal_dInf_pos hν (hw c hcw)))
    obtain ⟨ℓ, h3, h4⟩ := (hlow.and (eventually_le_of_worstFactor_lt hq hg)).exists
    have hL := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
    have h5 := (mul_le_sum_of_forall_lt hw0 hw1 fun c hcw ↦
      (lt_div_iff₀ hL).1 (h3 c hcw)).trans h4
    exact absurd (le_of_mul_le_mul_right h5 hL) (not_le.2 hqb)

/-! ### The count of one arm -/

/-- The factor `ϱ_{ν,a}` is that of the weighted count for the weight `𝒦_a` at `a`, `0`
elsewhere. -/
lemma priceFactor_eq_worstFactor (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (a : α) (X : ℝ) :
    priceFactor π ν a X = worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
      (∑ c, Pi.single (M := fun _ ↦ ℝ) a
        (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal c *
          ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) := by
  simp [priceFactor, Pi.single_apply]

/-- The weights of `priceFactor_eq_worstFactor` are nonnegative, positive at a sub-optimal arm only,
and `∑_c w_c / 𝒦_c = 1`. -/
lemma single_weight_spec [MeasurableSingletonClass α] {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) {w : α → ℝ}
    (hw : w = Pi.single a
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal) :
    (∀ c, 0 ≤ w c) ∧ (∀ c, 0 < w c → 0 < gap ν c) ∧ ∑ c, w c /
      (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal = 1 := by
  subst hw
  refine ⟨fun c ↦ ?_, fun c h ↦ ?_, ?_⟩
  · rw [Pi.single_apply]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · by_cases hca : c = a
    · exact hca ▸ ha
    · simp [hca] at h
  · rw [Finset.sum_eq_single a (fun c _ h ↦ by simp [h]) (by simp), Pi.single_eq_same,
      div_self (P000.toReal_dInf_pos hν ha).ne']

/-- If the factor over `𝒢_X` is finite, the counts of `a` are `O(log t_ℓ)` on every grid of
`𝒢_X`. -/
lemma exists_count_le_of_priceFactor_lt_top [MeasurableSingletonClass α]
    {π : Grid (Fintype.card α) → Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) {X : ℝ}
    (hX : 1 ≤ X) (h : priceFactor π ν a X < ⊤) {g : Grid (Fintype.card α)}
    (hg : g ∈ gridClass (Fintype.card α) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (π g) (Environment.bandit ν)) ≤ C * g.logEnd ℓ := by
  rw [priceFactor_eq_worstFactor] at h
  exact exists_count_le_of_worstFactor_lt_top (single_weight_spec hν ha rfl).1 hX h hg
    (by rw [Pi.single_eq_same]; exact P000.toReal_dInf_pos hν ha)

/-- **The price paid on `𝒢_1`**, for the count of one arm: `ofReal_pow_le_worstFactor_one`. -/
lemma ofReal_pow_le_priceFactor_one [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) {k r : ℕ} (hr : r ≤ 1) (hkr : k ≤ r + 1)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (hfin : (r = 1 ∧ k ≤ 1) ∨ priceFactor π ν a X < ⊤) :
    ENNReal.ofReal (X ^ (2 - r)) ≤ priceFactor π ν a 1 := by
  obtain ⟨h0, h1, h2⟩ := single_weight_spec hν ha rfl
  rw [priceFactor_eq_worstFactor] at hfin ⊢
  exact ofReal_pow_le_worstFactor_one hK hX hr hkr π hπ hc ν hν h0 h1 h2 hfin

/-- An extended nonnegative number that is at least every `X ≥ 1` is `∞`. -/
lemma eq_top_of_forall_ofReal_le {x : ENNReal} (h : ∀ X : ℝ, 1 ≤ X → ENNReal.ofReal X ≤ x) :
    x = ⊤ := by
  by_contra hne
  obtain ⟨q, -, hq, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hne)
  exact absurd ((h _ (le_max_left 1 q)).trans_lt hq)
    (not_lt.2 (ENNReal.ofReal_le_ofReal (le_max_right 1 q)))

end Aux

/-- [INC-P014, Theorem `thm:adapt`(i)-(ii)] Let `X ≥ 1` and let `π ∈ 𝓜_k` be consistent at the batch
ends of every grid of `𝒢_X`. If `k ≤ 1`, or if `k = 2` and the factor over `𝒢_X` is finite, the
factor over `𝒢_1` is at least `X`: `ofReal_pow_le_priceFactor_one` with `r = 1`. -/
theorem adapt_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    (k ≤ 1 → ENNReal.ofReal X ≤ priceFactor π ν a 1) ∧
      (k = 2 → priceFactor π ν a X < ⊤ → ENNReal.ofReal X ≤ priceFactor π ν a 1) := by
  refine ⟨fun hk ↦ ?_, fun hk hfin ↦ ?_⟩
  · simpa using ofReal_pow_le_priceFactor_one hK hX le_rfl (by omega) π hπ hc ν hν ha
      (Or.inl ⟨rfl, hk⟩)
  · simpa using ofReal_pow_le_priceFactor_one hK hX le_rfl (by omega) π hπ hc ν hν ha
      (Or.inr hfin)

/-- [INC-P014, Theorem `thm:price`(i)] Let `X ≥ 1` and let `π ∈ 𝓜_k` be consistent at the batch ends
of every grid of `𝒢_X`. Its factor over `𝒢_X` is at least `X²` if `k ≤ 1`, `X` if `k = 2` and `1`
otherwise: `ofReal_le_worstFactor` for the count of one arm. -/
theorem price_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤ priceFactor π ν a X := by
  obtain ⟨h0, h1, h2⟩ := single_weight_spec hν ha rfl
  rw [priceFactor_eq_worstFactor]
  exact ofReal_le_worstFactor hK hX k π hπ hc ν hν h0 h1 h2

/-- [INC-P014, Corollary `cor:three`(i)-(ii)] Let `π ∈ 𝓜_k` be consistent at the batch ends of every
grid of `⋃_{X ≥ 1} 𝒢_X`. If `k ≤ 1` its factor is infinite over every `𝒢_X`, and if `k = 2` over
`𝒢_X` for every large `X`: by `adapt_lower`, the factor over `𝒢_1` is at least every `X ≥ 1` (for
`k = 2`, if all the factors were finite). -/
theorem three_ends_necessary {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∀ (k : ℕ) (π : Grid (Fintype.card α) → Algorithm Unit α ℝ), InfoModel (k : ℕ∞) π →
      (∀ X : ℝ, 1 ≤ X → ∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) →
      (k ≤ 1 → ∀ X : ℝ, 1 ≤ X → priceFactor π ν a X = ⊤) ∧
        (k = 2 → ∀ᶠ X : ℝ in atTop, priceFactor π ν a X = ⊤) := by
  intro k π hπ hc
  refine ⟨fun hk X hX ↦ top_unique ?_, fun hk ↦ ?_⟩
  · rw [← eq_top_of_forall_ofReal_le fun Y hY ↦
      (adapt_lower hK hY k π hπ (hc Y hY) ν hν ha).1 hk]
    exact priceFactor_mono π ν a hX
  · by_cases h : ∃ X : ℝ, 1 ≤ X ∧ priceFactor π ν a X = ⊤
    · obtain ⟨X, -, hX⟩ := h
      filter_upwards [eventually_ge_atTop X] with Y hY
      exact top_unique (hX ▸ priceFactor_mono π ν a hY)
    · push Not at h
      exact absurd (eq_top_of_forall_ofReal_le fun Y hY ↦
        (adapt_lower hK hY k π hπ (hc Y hY) ν hν ha).2 hk (lt_top_iff_ne_top.2 (h Y hY)))
          (h 1 le_rfl)

end Incognita.P014
