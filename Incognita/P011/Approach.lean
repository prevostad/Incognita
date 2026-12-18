/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LowerBound.Assembly
public import Incognita.BatchedBandits.UpperBoundAssembly
public import Incognita.P011.HYLevels
public import Incognita.P011.Infimum
public import Incognita.P011.Limits
public import Incognita.P011.VirtualLaw

/-! # P011, `thm:m1` and `thm:approach`: the postponements of HY

[INC-P011, Theorems `thm:approach` and `thm:m1`]. The full postponement of HY (with its default
parameters) is a deterministic learner of `𝓜_1` at both levels on every grid of `𝒢_x`, for every
`x > 1`; for `x > 1` and `η > 0`, the postponement of HY with exponent `y = x² / (x + η')`,
`η' = min(η, (x² - x) / 2)`, is a deterministic learner of `𝓜_0` with the level `x²` at the batch
ends and as `limsup`, and a `liminf` at most `x + η` (times `1 / 𝒦_inf(ν_a, m⋆)`).

The proofs are those of the paper: Lemma `lem:virtual`(i) for the membership, Proposition
`prop:postpone`(a) for the counts at the batch ends, Lemma `lem:limits` for the `limsup` and the
`liminf`, from the limit at the ends ([INC-P000, Theorem `thm:upper`]) and the `limsup`
([INC-P000, Proposition `prop:dyA`]) of HY; the regret by summing over the sub-optimal arms, along
the rounds `t*_k` of Lemma `lem:limits`(ii), which do not depend on the arm.

## Main statements

* `Incognita.P011.regret_levels`: the four claims on the regret from those on the counts of the
  sub-optimal arms.
* `Incognita.P011.m1_levels`: the frozen statement `Incognita.Statements.P011.m1_levels`.
* `Incognita.P011.approach`: the frozen statement `Incognita.Statements.P011.approach`.
* `Incognita.P011.infimum`: the frozen statement `Incognita.Statements.P011.infimum`, from
  `approach` and `infimum_of_approach_type`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped Topology

namespace Incognita.P011

open Incognita.BatchedBandits

section Regret

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- The regret divided by `l` is the sum, over the sub-optimal arms, of `Δ_c` times the count of
`c` divided by `l` (`Δ_c = 0` for the other arms). -/
lemma regret_div_eq (ν : Kernel α ℝ) (f : α → ℝ) (l : ℝ) :
    (∑ c, gap ν c * f c) / l =
      ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c * (f c / l) := by
  rw [Finset.sum_div, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ 0 < gap ν c)]
  have h0 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ 0 < gap ν c), gap ν c * f c / l = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have : gap ν c = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hc).2) gap_nonneg
    simp [this]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- `limsup` of a finite weighted sum, along a sequence of rounds `f k`: if every sub-optimal arm
`c` has `limsup_k e_c(f k) / log (f k) ≤ D / κ_c`, then
`limsup_k R(f k) / log (f k) ≤ D ∑_(c : Δ_c > 0) Δ_c / κ_c`, with `R = ∑_c Δ_c e_c`. -/
lemma eventually_regret_div_lt (ν : Kernel α ℝ) (e : α → ℕ → ℝ) (κ : α → ℝ) (f : ℕ → ℕ)
    {D : ℝ} (h : ∀ c, 0 < gap ν c → ∀ c' > D / κ c,
      ∀ᶠ k : ℕ in atTop, e c (f k) / Real.log (f k) < c') :
    ∀ c' > D * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c / κ c,
      ∀ᶠ k : ℕ in atTop, (∑ c, gap ν c * e c (f k)) / Real.log (f k) < c' := by
  intro c' hc'
  set S := Finset.univ.filter (fun c ↦ 0 < gap ν c)
  have hsum : ∑ c ∈ S, gap ν c * -(D / κ c) = -(D * ∑ c ∈ S, gap ν c / κ c) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hS := eventually_lt_sum_mul S (w := fun c ↦ gap ν c) (L := fun c ↦ -(D / κ c))
    (u := fun c k ↦ -(e c (f k) / Real.log (f k))) (fun c hc ↦ (Finset.mem_filter.mp hc).2)
    (fun c hc b hb ↦ (h c (Finset.mem_filter.mp hc).2 (-b) (by linarith)).mono
      fun k hk ↦ by linarith) (-c') (by rw [hsum]; linarith)
  filter_upwards [hS] with k hk
  rw [regret_div_eq]
  have : ∑ c ∈ S, gap ν c * -(e c (f k) / Real.log (f k)) =
      -∑ c ∈ S, gap ν c * (e c (f k) / Real.log (f k)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [this] at hk
  linarith

/-- **The regret from the counts** [INC-P011, proofs of Theorems `thm:approach`, Step 5, and
`thm:m1`, Step 6]. On a grid `g`, let `e_c` be non-negative sequences and `κ_c` reals such that,
for every sub-optimal arm `c`: `e_c(t_ℓ) / log t_ℓ → A / κ_c`, `limsup_t e_c(t) / log t ≤ A / κ_c`,
and `limsup_k e_c(t*_k) / log t*_k ≤ B / κ_c` along rounds `t*_k ≥ k` that do not depend on `c`.
Then the regret `R = ∑_c Δ_c e_c` has `R(t_ℓ) / log t_ℓ → A S`, `limsup_t R(t) / log t = A S` and
`liminf_t R(t) / log t ≤ B S`, where `S = ∑_(c : Δ_c > 0) Δ_c / κ_c`. -/
lemma regret_levels {K : ℕ} (g : Grid K) (ν : Kernel α ℝ) (e : α → ℕ → ℝ) (κ : α → ℝ)
    {A B : ℝ} (tstar : ℕ → ℕ) (htstar : ∀ k, k ≤ tstar k)
    (h1 : ∀ c, 0 < gap ν c →
      Tendsto (fun ℓ ↦ e c (g.t ℓ) / Real.log (g.t ℓ)) atTop (𝓝 (A / κ c)))
    (h2 : ∀ c, 0 < gap ν c → ∀ c' > A / κ c, ∀ᶠ t : ℕ in atTop, e c t / Real.log t < c')
    (h3 : ∀ c, 0 < gap ν c → ∀ c' > B / κ c,
      ∀ᶠ k : ℕ in atTop, e c (tstar k) / Real.log (tstar k) < c') :
    Tendsto (fun ℓ ↦ (∑ c, gap ν c * e c (g.t ℓ)) / Real.log (g.t ℓ)) atTop
        (𝓝 (A * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c / κ c)) ∧
      (∀ c' > A * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c / κ c,
        ∀ᶠ t : ℕ in atTop, (∑ c, gap ν c * e c t) / Real.log t < c') ∧
      (∀ c' < A * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c / κ c,
        ∃ᶠ t : ℕ in atTop, c' < (∑ c, gap ν c * e c t) / Real.log t) ∧
      (∀ c' > B * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c / κ c,
        ∃ᶠ t : ℕ in atTop, (∑ c, gap ν c * e c t) / Real.log t < c') := by
  set S := Finset.univ.filter (fun c ↦ 0 < gap ν c)
  have hends : Tendsto (fun ℓ ↦ (∑ c, gap ν c * e c (g.t ℓ)) / Real.log (g.t ℓ)) atTop
      (𝓝 (A * ∑ c ∈ S, gap ν c / κ c)) := by
    have hsum : A * ∑ c ∈ S, gap ν c / κ c = ∑ c ∈ S, gap ν c * (A / κ c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum]
    refine (tendsto_finsetSum S fun c hc ↦ (h1 c (Finset.mem_filter.mp hc).2).const_mul _).congr
      fun ℓ ↦ ?_
    rw [regret_div_eq]
  refine ⟨hends, eventually_regret_div_lt ν e κ id h2, frequently_lt_of_tendsto_ends g hends,
    fun c' hc' ↦ ?_⟩
  have hk := eventually_regret_div_lt ν e κ tstar h3 c' hc'
  refine frequently_atTop.2 fun N ↦ ?_
  obtain ⟨k, hk, hkN⟩ := (hk.and (eventually_ge_atTop N)).exists
  exact ⟨tstar k, hkN.trans (htstar k), hk⟩

end Regret

/-- `log t_(k+1) / log t_k → x` on a grid whose ratios tend to `x`: it is the ratio `x_(k+1)`. -/
lemma tendsto_log_t_succ_div {K : ℕ} (g : Grid K) {x : ℝ} (hg : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto (fun k : ℕ ↦ Real.log (g.t (k + 1)) / Real.log (g.t k)) atTop (𝓝 x) := by
  refine (hg.comp (tendsto_add_atTop_nat 1)).congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  rw [Function.comp_apply, g.ratio_of_two_le (show 2 ≤ k + 1 by omega)]
  simp [Grid.logEnd]

/-- HY with its default parameters is deterministic on every grid (an `Algorithm.deterministic`). -/
lemma isDeterministic_hy {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (g : Grid (Fintype.card α)) :
    (hy 1 2 g : Algorithm Unit α ℝ).IsDeterministic := by
  unfold hy hyAlg
  infer_instance

/-- [INC-P011, Theorem `thm:m1`] The frozen statement `Incognita.Statements.P011.m1_levels`: the
full postponement `Π^(∞)` of HY with its default parameters is a deterministic learner of `𝓜_1`,
which does not depend on `x`, and, for every `x > 1` and every grid `g ∈ 𝒢_x`, it is consistent at
the batch ends of `g` and has the limit at the ends and the `limsup` `x² / 𝒦_inf(ν_a, m⋆)` and the
`liminf` `x / 𝒦_inf(ν_a, m⋆)` (and `x² S(ν)`, `x S(ν)` for the regret). Step 1: Lemma
`lem:virtual`(i) (`virtual_full`); Steps 2–3: Proposition `prop:postpone`(a) (`postpone_full`) and
[INC-P000, Theorem `thm:upper`] for the consistency, Lemma `lem:limits` (`limits_full`, with
`ρ = x`: `log t_(k+1) / log t_k = x_(k+1)`) from the limit and the `limsup` of HY
(`Incognita.P000.hy_tendsto_count`, `hy_levels`); Step 4: the monotonicity of the counts
(`eventually_lt_div_log_of_monotoneOn`); Step 5: Lemma `lem:limits`(ii); Step 6: `regret_levels`. -/
theorem m1_levels {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) :
    ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      (∀ g, (π g).IsDeterministic) ∧ Incognita.BatchedBandits.InfoModel (1 : ℕ∞) π ∧
      ∀ x : ℝ, 1 < x → ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
            (Incognita.BatchedBandits.unitBandits α) ∧
          ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
            ν ∈ Incognita.BatchedBandits.unitBandits α →
            (∀ a : α, 0 < Bandits.gap ν a →
              Filter.Tendsto (fun ℓ : ℕ ↦
                  (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log (g.t ℓ))
                Filter.atTop (nhds (x ^ 2 / (LMLExplore.Bandits.dInf
                  Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
              (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) ∧
              (∀ c < x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t) ∧
              (∀ c < x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t) ∧
              (∀ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c)) ∧
            (Filter.Tendsto (fun ℓ : ℕ ↦
                (∑ c, Bandits.gap ν c *
                  ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log (g.t ℓ))
              Filter.atTop (nhds (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
            (∀ c' > x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∀ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c') ∧
            (∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t) ∧
            (∀ c' < x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∀ᶠ t : ℕ in Filter.atTop,
                c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t) ∧
            (∀ c' > x * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c')) := by
  have : Nonempty α :=Fintype.card_pos_iff.1 (by omega)
  have hdet : ∀ g : Grid (Fintype.card α), (hy 1 2 g : Algorithm Unit α ℝ).IsDeterministic :=
    isDeterministic_hy
  have hinfo := Incognita.P000.hy_infoModel_zero (α := α) hK (w₀ := 1) (β := 2) zero_le_one le_rfl
  obtain ⟨⟨-, hdet', hinfo'⟩, -⟩ := virtual_full hK _ hdet hinfo
  refine ⟨fullPostponement (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hdet, hdet', hinfo',
    fun x hx g hg ↦ ?_⟩
  have hx0 : 0 < x := one_pos.trans hx
  obtain ⟨k₁, -, -, hlim⟩ := limits_full hK _ hdet hinfo g hx hx hg (tendsto_log_t_succ_div g hg)
  refine ⟨?_, fun ν _ hν ↦ ?_⟩
  · -- consistency at the batch ends: the counts there are those of HY (`prop:postpone`(a))
    intro ν hν _ c hc p hp
    refine (Incognita.P000.hy_isConsistent hK g hx.le hg zero_le_one le_rfl ν hν c hc p
      hp).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact congrArg (· / _) (postpone_full hK _ hdet hinfo g ν c ℓ hℓ).1.symm
  -- Lemma `lem:limits` with `ρ = x`, `γ = 1 / 𝒦_inf(ν_c, m⋆)`, for every sub-optimal arm `c`
  have key := fun c (hc : 0 < gap ν c) ↦ hlim ν c _
    (inv_pos.2 (Incognita.P000.toReal_dInf_pos hν hc))
    (by rw [← div_eq_mul_inv]
        exact Incognita.P000.hy_tendsto_count hK g hx.le hg zero_le_one le_rfl ν hν hc)
    (by rw [← div_eq_mul_inv]; exact ((hy_levels hK hx ν hν hc).2 g hg).2.1)
  have hlev : ∀ κ : ℝ, x ^ 2 * κ⁻¹ / x = x / κ := fun κ ↦ by
    rw [sq, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hx0.ne', div_eq_mul_inv]
  have hlev' : ∀ κ : ℝ, x ^ 2 / κ / x = x / κ := fun κ ↦ by rw [div_eq_mul_inv (x ^ 2), hlev]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨k1, k2, k3, -, k5⟩ := key a ha
    rw [← div_eq_mul_inv] at k1 k2 k3
    rw [hlev] at k5
    refine ⟨k1, k2, k3, fun c hc ↦ ?_, k5⟩
    -- the `liminf` from below: the counts are non-decreasing (Step 4)
    exact eventually_lt_div_log_of_monotoneOn hx0
      (fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      ((monotone_integral_pullCount IT.measurable_action _ a).monotoneOn _) g hg
      (fun c hc ↦ (tendsto_order.1 k1).1 c hc) c (by rwa [hlev'])
  · -- the regret (Step 6)
    obtain ⟨r1, r2, r3, r4⟩ := regret_levels g ν (A := x ^ 2) (B := x)
      (fun c t ↦ ∫ ω, (pullCount IT.action c t ω : ℝ)
        ∂(trajMeasure (fullPostponement (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hdet g)
          (Environment.bandit ν)))
      (fun c ↦ (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
      (fun k ↦ g.t k + ⌊((g.t (k + 1) - g.t k : ℕ) : ℝ) /
        (1 + Real.log (g.t k)) ^ (2 * Fintype.card α + 4)⌋₊)
      (fun k ↦ (g.le_t k).trans (Nat.le_add_right _ _))
      (fun c hc ↦ by obtain ⟨k1, -⟩ := key c hc; rwa [← div_eq_mul_inv] at k1)
      (fun c hc ↦ by obtain ⟨-, k2, -⟩ := key c hc; rwa [← div_eq_mul_inv] at k2)
      (fun c hc ↦ by obtain ⟨-, -, -, k4, -⟩ := key c hc; rwa [hlev] at k4)
    refine ⟨r1, r2, r3, fun c' hc' ↦ ?_, r4⟩
    -- the `liminf` from below: the regret is non-decreasing
    refine eventually_lt_div_log_of_monotoneOn hx0
      (fun _ _ ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg gap_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      ((monotone_regret IT.measurable_action _ ν).monotoneOn _) g hg
      (fun c hc ↦ (tendsto_order.1 r1).1 c hc) c' ?_
    rwa [sq, mul_assoc, mul_div_cancel_left₀ _ hx0.ne']

/-- [INC-P011, proof of Theorem `thm:approach`, Step 4] The windows `T_k = ⌈t_k ^ y⌉₊` of a grid,
`y > 1`, have `log T_k / log t_k → y`: `y ≤ log T_k / log t_k ≤ y + log 2 / log t_k`
(`ceil_rpow_bounds`). -/
lemma tendsto_log_ceil_rpow_div {K : ℕ} (κ : Grid K) {y : ℝ} (hy : 1 < y) :
    Tendsto (fun k : ℕ ↦ Real.log (⌈(κ.t k : ℝ) ^ y⌉₊ : ℕ) / Real.log (κ.t k)) atTop (𝓝 y) := by
  have h0 : Tendsto (fun k ↦ y + Real.log 2 / κ.logEnd k) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop κ.tendsto_logEnd_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with k hk
  · exact (ceil_rpow_bounds (κ.two_le_t hk) hy).2.1
  · exact (ceil_rpow_bounds (κ.two_le_t hk) hy).2.2

/-- A limit along the ends of a grid `κ` whose ends are, from some rank on, those of `g` shifted by
`d` (`κ.t k = g.t (k + d)` for `k ≥ k₀`) is a limit along the ends of `g`. -/
lemma tendsto_ends_of_eq_shift {K : ℕ} {κ g : Grid K} {k₀ d : ℕ}
    (hd : ∀ k, k₀ ≤ k → κ.t k = g.t (k + d)) {F : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun k ↦ F (κ.t k)) atTop (𝓝 L)) : Tendsto (fun ℓ ↦ F (g.t ℓ)) atTop (𝓝 L) := by
  refine (h.comp (tendsto_sub_atTop_nat d)).congr' ?_
  filter_upwards [eventually_ge_atTop (k₀ + d)] with ℓ hℓ
  rw [Function.comp_apply, hd _ (by omega), Nat.sub_add_cancel (by omega)]

/-- [INC-P011, Theorem `thm:approach`] The frozen statement `Incognita.Statements.P011.approach`:
for `x > 1` and `η > 0`, the postponement `Π^y` of HY with its default parameters and the exponent
`y = x² / (x + η')`, `η' = min(η, (x² - x) / 2)` (so that `1 < y < x`), is a deterministic learner
of `𝓜_0` that, on every grid `g ∈ 𝒢_x`, is consistent at the batch ends and has the limit at the
ends and the `limsup` `x² / 𝒦_inf(ν_a, m⋆)` and a `liminf` at most `(x + η) / 𝒦_inf(ν_a, m⋆)`
(and `x² S(ν)`, `(x + η) S(ν)` for the regret). Step 1: Lemma `lem:virtual`(i) (`virtual`);
Step 2: Lemma `lem:thinned`(iii) (`thinned_eventually_eq`: `t̃_k = t_(k+d)` from some rank on, and
`g̃ ∈ 𝒢_x`) and [INC-P000, Theorem `thm:upper`, Proposition `prop:dyA`] on `g̃`; Step 3:
Proposition `prop:postpone`(a) (`postpone`), moved to the ends of `g` by `tendsto_ends_of_eq_shift`;
Step 4: Lemma `lem:limits` (`limits`, `ρ = y` by `tendsto_log_ceil_rpow_div`); Step 5:
`regret_levels`. -/
theorem approach {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x) {η : ℝ} (hη : 0 < η) :
    ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      (∀ g, (π g).IsDeterministic) ∧ Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
            (Incognita.BatchedBandits.unitBandits α) ∧
          ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
            ν ∈ Incognita.BatchedBandits.unitBandits α →
            (∀ a : α, 0 < Bandits.gap ν a →
              Filter.Tendsto (fun ℓ : ℕ ↦
                  (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log (g.t ℓ))
                Filter.atTop (nhds (x ^ 2 / (LMLExplore.Bandits.dInf
                  Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
              (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) ∧
              (∀ c < x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t) ∧
              (∀ c > (x + η) / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c)) ∧
            (Filter.Tendsto (fun ℓ : ℕ ↦
                (∑ c, Bandits.gap ν c *
                  ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log (g.t ℓ))
              Filter.atTop (nhds (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
            (∀ c' > x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∀ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c') ∧
            (∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t) ∧
            (∀ c' > (x + η) * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c')) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hx0 : 0 < x := one_pos.trans hx
  -- Step 1: the exponent `y = x² / (x + η')`, with `1 < y < x`
  set η' := min η ((x ^ 2 - x) / 2) with hη'
  have hxx : 0 < x ^ 2 - x := by nlinarith
  have hη'0 : 0 < η' := lt_min hη (by linarith)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'x : η' ≤ (x ^ 2 - x) / 2 := min_le_right _ _
  have hxη : 0 < x + η' := by linarith
  set y := x ^ 2 / (x + η') with hydef
  have hy1 : 1 < y := by rw [hydef, one_lt_div hxη]; linarith
  have hyx : y < x := by rw [hydef, div_lt_iff₀ hxη]; nlinarith
  have hdet : ∀ g : Grid (Fintype.card α), (hy 1 2 g : Algorithm Unit α ℝ).IsDeterministic :=
    isDeterministic_hy
  have hinfo := Incognita.P000.hy_infoModel_zero (α := α) hK (w₀ := 1) (β := 2) zero_le_one le_rfl
  obtain ⟨⟨-, hdet', hinfo'⟩, -⟩ := virtual hK hy1 _ hdet hinfo
  refine ⟨postponement (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hdet hy1, hdet', hinfo',
    fun g hg ↦ ?_⟩
  -- Step 2: the thinned grid
  obtain ⟨⟨k₀, -, d, hd⟩, hthin⟩ := thinned_eventually_eq hy1 hyx g hg
  obtain ⟨k₁, -, -, hlim⟩ := limits hK hy1 _ hdet hinfo g hx hy1 hthin
    (tendsto_log_ceil_rpow_div (g.thin hy1) hy1)
  refine ⟨?_, fun ν _ hν ↦ ?_⟩
  · -- Step 3: consistency at the ends of `g`, from that of HY at the ends of `g̃`
    intro ν hν _ c hc p hp
    refine tendsto_ends_of_eq_shift hd (F := fun t ↦ (∫ ω, (pullCount IT.action c t ω : ℝ)
      ∂(trajMeasure (postponement (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hdet hy1 g)
        (Environment.bandit ν))) / (t : ℝ) ^ p) ?_
    refine (Incognita.P000.hy_isConsistent hK (g.thin hy1) hx.le hthin zero_le_one le_rfl ν hν c hc
      p hp).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact congrArg (· / _) (postpone hK hy1 _ hdet hinfo g ν c k hk).1.symm
  -- Lemma `lem:limits` with `ρ = y`, `γ = 1 / 𝒦_inf(ν_c, m⋆)`, for every sub-optimal arm `c`
  have key := fun c (hc : 0 < gap ν c) ↦ hlim ν c _
    (inv_pos.2 (Incognita.P000.toReal_dInf_pos hν hc))
    (by rw [← div_eq_mul_inv]
        exact Incognita.P000.hy_tendsto_count hK (g.thin hy1) hx.le hthin zero_le_one le_rfl ν hν
          hc)
    (by rw [← div_eq_mul_inv]; exact ((hy_levels hK hx ν hν hc).2 (g.thin hy1) hthin).2.1)
  -- the level `x² γ / y = (x + η') γ ≤ (x + η) γ`
  have hlev : ∀ κ : ℝ, 0 < κ → x ^ 2 * κ⁻¹ / y ≤ (x + η) / κ := fun κ hκ ↦ by
    have hx2 : x ^ 2 ≠ 0 := by positivity
    have : x ^ 2 * κ⁻¹ / y = (x + η') / κ := by
      rw [hydef]
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hκ.le
  have hshift := fun c ↦ tendsto_ends_of_eq_shift hd (L := x ^ 2 /
    (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
    (F := fun t ↦ (∫ ω, (pullCount IT.action c t ω : ℝ)
      ∂(trajMeasure (postponement (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hdet hy1 g)
        (Environment.bandit ν))) / Real.log t)
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨k1, k2, k3, -, k5⟩ := key a ha
    rw [← div_eq_mul_inv] at k1 k2 k3
    exact ⟨hshift a k1, k2, k3, fun c hc ↦
      k5 c ((hlev _ (Incognita.P000.toReal_dInf_pos hν ha)).trans_lt hc)⟩
  · -- the regret (Step 5)
    exact regret_levels g ν (A := x ^ 2) (B := x + η)
      (fun c t ↦ ∫ ω, (pullCount IT.action c t ω : ℝ)
        ∂(trajMeasure (postponement (fun g ↦ (hy 1 2 g : Algorithm Unit α ℝ)) hdet hy1 g)
          (Environment.bandit ν)))
      (fun c ↦ (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
      (fun k ↦ (g.thin hy1).t k + ⌊((⌈((g.thin hy1).t k : ℝ) ^ y⌉₊ - (g.thin hy1).t k : ℕ) : ℝ) /
        (1 + Real.log ((g.thin hy1).t k)) ^ (2 * Fintype.card α + 4)⌋₊)
      (fun k ↦ ((g.thin hy1).le_t k).trans (Nat.le_add_right _ _))
      (fun c hc ↦ by
        obtain ⟨k1, -⟩ := key c hc
        rw [← div_eq_mul_inv] at k1
        exact hshift c k1)
      (fun c hc ↦ by obtain ⟨-, k2, -⟩ := key c hc; rwa [← div_eq_mul_inv] at k2)
      (fun c hc c' hc' ↦ by
        obtain ⟨-, -, -, k4, -⟩ := key c hc
        exact k4 c' ((hlev _ (Incognita.P000.toReal_dInf_pos hν hc)).trans_lt hc'))

/-- [INC-P011, Corollary `cor:infimum`] The frozen statement `Incognita.Statements.P011.infimum`:
`infimum_of_approach_type` (the strict inequality by Theorem `thm:main`(ii), the infima at most
`(x + η) / 𝒦_inf(ν_a, m⋆)` for every `η > 0`) with the learners of Theorem `thm:approach`
(`approach`). -/
theorem infimum {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    let kinf : ℝ := (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b))).toReal
    let u : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        Incognita.BatchedBandits.Grid (Fintype.card α) → ℕ → ℝ := fun π g t ↦
      (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
        ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t
    let lam : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        EReal := fun π ↦
      ⨆ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
        (_ : Filter.Tendsto g.ratio Filter.atTop (nhds x)),
        Filter.liminf (fun t : ℕ ↦ ((u π g t : ℝ) : EReal)) Filter.atTop
    let C : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
        ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
          Filter.Tendsto g.ratio Filter.atTop (nhds x) →
            Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
              (Incognita.BatchedBandits.unitBandits α) ∧
            ∃ C₀ : ℝ, ∀ᶠ ℓ in Filter.atTop, u π g (g.t ℓ) ≤ C₀}
    let C' : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | π ∈ C ∧ ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Filter.Tendsto (fun ℓ : ℕ ↦ u π g (g.t ℓ)) Filter.atTop (nhds (x ^ 2 / kinf)) ∧
          (∀ c > x ^ 2 / kinf, ∀ᶠ t : ℕ in Filter.atTop, u π g t < c) ∧
          (∀ c < x ^ 2 / kinf, ∃ᶠ t : ℕ in Filter.atTop, c < u π g t)}
    (∀ π ∈ C, (((x / kinf : ℝ)) : EReal) < lam π) ∧
      (⨅ π ∈ C, lam π) = ((x / kinf : ℝ) : EReal) ∧
      (⨅ π ∈ C', lam π) = ((x / kinf : ℝ) : EReal) :=
  infimum_of_approach_type hK hx ν hν ha fun hη ↦ approach hK hx hη

end Incognita.P011
