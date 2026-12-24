/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Incognita.BatchedBandits.TwoAhead
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The hypotheses and the constants of the explicit bound for TwoAhead

## Main definitions

* `minGap ν`: the smallest positive gap `Δ_min` of an instance [INC-P014, Definition
  `def:instance`].
* `TwoAhead.LevelFits g lev U Δ X i₀`: the conditions (C1)–(C4), "the level fits the grid from rank
  `i₀`" [INC-P014, Assumption `ass:level`].
* `TwoAhead.series`, `TwoAhead.kappaBar`, `TwoAhead.zetaBar`, `TwoAhead.rhoBar`,
  `TwoAhead.leaderConst`, `TwoAhead.devConst`, `TwoAhead.devRate`, `TwoAhead.remainder`: the
  constants `Σ(p, c, q)`, `κ̄`, `ζ`, `ρ̄`, `C₁`, `D_a`, `c_a` and `𝓡` [INC-P014, Definition
  `def:const`], as functions of the numbers `K`, `m⋆`, `Δ_min`, `𝒦_a` and `X`.
* `TwoAhead.instanceRemainder ν a X`: `𝓡(ν, a, X)`.

## Main statements

* `exists_gap_eq_minGap`, `minGap_le`: `Δ_min` is attained and is the smallest positive gap.
* `TwoAhead.summable_series`: the series `Σ(p, c, q)` converges for `c, q > 0` (so that Lean's
  `tsum` is its sum); `TwoAhead.series_zero_one`: the geometric case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace Incognita.BatchedBandits

/-! ### The smallest positive gap -/

section MinGap

variable {α : Type*} [MeasurableSpace α]

/-- The **smallest positive gap** `Δ_min = min {Δ_c : Δ_c > 0}` of an instance [INC-P014, Definition
`def:instance`]. The paper defines it when `ν` has a sub-optimal arm (`exists_gap_eq_minGap`);
otherwise the value is `0`. -/
noncomputable def minGap (ν : Kernel α ℝ) : ℝ :=
  ⨅ c : {c : α // 0 < Bandits.gap ν c}, Bandits.gap ν c

/-- The minimum is attained when some arm is sub-optimal; in particular it is positive. -/
lemma exists_gap_eq_minGap [Finite α] {ν : Kernel α ℝ} (h : ∃ c, 0 < Bandits.gap ν c) :
    ∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = minGap ν := by
  obtain ⟨c, hc⟩ := h
  have : Nonempty {c : α // 0 < Bandits.gap ν c} := ⟨⟨c, hc⟩⟩
  obtain ⟨d, hd⟩ := exists_eq_ciInf_of_finite (f := fun c : {c : α // 0 < Bandits.gap ν c} ↦
    Bandits.gap ν c)
  exact ⟨d, d.property, hd⟩

/-- `Δ_min` is at most every positive gap. -/
lemma minGap_le [Finite α] {ν : Kernel α ℝ} {c : α} (hc : 0 < Bandits.gap ν c) :
    minGap ν ≤ Bandits.gap ν c :=
  ciInf_le (Set.finite_range fun c : {c : α // 0 < Bandits.gap ν c} ↦ Bandits.gap ν c).bddBelow
    ⟨c, hc⟩

end MinGap

namespace TwoAhead

/-! ### The level fits the grid -/

/-- **The level fits the grid from rank `i₀`** [INC-P014, Assumption `ass:level`], for the levels
`lev`, the nets `U`, the smallest positive gap `Δ` of the instance and a number `X`;
`h_ℓ = lev (t ℓ)` and `B_{ℓ+1} = t (ℓ + 1) - t ℓ`. The paper's side conditions `X ≥ 1`, `i₀ ≥ 1` and
those of `TwoAhead.IsInput` are separate hypotheses. In (C4) `v` is a paper's round of batch
`ℓ + 1`, `t ℓ < v ≤ t (ℓ + 1)`. -/
structure LevelFits {K : ℕ} (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) (Δ X : ℝ) (i₀ : ℕ) : Prop where
  /-- (C1): `h_{ℓ+1} ≤ X h_ℓ`. -/
  level_succ_le : ∀ ℓ, i₀ ≤ ℓ → lev (g.t (ℓ + 1)) ≤ X * lev (g.t ℓ)
  /-- (C2): `h_ℓ ≥ (1 - Δ_min / 8) log t_{ℓ+2}`. -/
  le_level : ∀ ℓ, i₀ ≤ ℓ → (1 - Δ / 8) * Real.log (g.t (ℓ + 2)) ≤ lev (g.t ℓ)
  /-- (C3), first part: `U_{ℓ+1} ≥ 7 h_{ℓ+1} / Δ_min²`. -/
  le_net : ∀ ℓ, i₀ ≤ ℓ → 7 * lev (g.t (ℓ + 1)) / Δ ^ 2 ≤ U (ℓ + 1)
  /-- (C3), second part: `B_{ℓ+1} ≥ 2 K U_{ℓ+1}`. -/
  net_le_length : ∀ ℓ, i₀ ≤ ℓ → 2 * K * U (ℓ + 1) ≤ g.t (ℓ + 1) - g.t ℓ
  /-- (C4): `lev_{t_{ℓ+1}} ≤ (1 + 2 / U_{ℓ+1}) lev_v` for the rounds `v ≥ t_{ℓ+1} - K U_{ℓ+1}` of
  batch `ℓ + 1`. -/
  level_le_of_near_end : ∀ ℓ, i₀ ≤ ℓ → ∀ v, g.t ℓ < v → v ≤ g.t (ℓ + 1) →
    g.t (ℓ + 1) ≤ v + K * U (ℓ + 1) → lev (g.t (ℓ + 1)) ≤ (1 + 2 / (U (ℓ + 1) : ℝ)) * lev v

/-- **Known case**: the level fits the grid from every rank after `i₀` too. -/
lemma LevelFits.mono {K : ℕ} {g : Grid K} {lev : ℕ → ℝ} {U : ℕ → ℕ} {Δ X : ℝ} {i₀ i₁ : ℕ}
    (h : LevelFits g lev U Δ X i₀) (hi : i₀ ≤ i₁) : LevelFits g lev U Δ X i₁ :=
  ⟨fun ℓ hℓ ↦ h.level_succ_le ℓ (hi.trans hℓ), fun ℓ hℓ ↦ h.le_level ℓ (hi.trans hℓ),
    fun ℓ hℓ ↦ h.le_net ℓ (hi.trans hℓ), fun ℓ hℓ ↦ h.net_le_length ℓ (hi.trans hℓ),
    fun ℓ hℓ ↦ h.level_le_of_near_end ℓ (hi.trans hℓ)⟩

/-- **Exclusion**: a constant level fits no grid (for `Δ < 8`): (C2) asks it to follow
`log t_{ℓ+2}`. -/
lemma not_levelFits_const {K : ℕ} (g : Grid K) (b : ℝ) (U : ℕ → ℕ) {Δ : ℝ} (hΔ : Δ < 8) (X : ℝ)
    (i₀ : ℕ) : ¬ LevelFits g (fun _ ↦ b) U Δ X i₀ := by
  intro h
  have h1 : Tendsto (fun ℓ ↦ (1 - Δ / 8) * Real.log (g.t (ℓ + 2))) atTop atTop :=
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop (by linarith)
  obtain ⟨ℓ, h2, h3⟩ := ((h1.eventually_gt_atTop b).and (eventually_ge_atTop i₀)).exists
  exact absurd (h.le_level ℓ h3) (not_le.mpr h2)

/-! ### The constants -/

/-- The series `Σ(p, c, q) = ∑_{n ≥ 1} n^p exp(-c n^{1/q})` [INC-P014, Definition `def:const`]. It
converges for `c, q > 0` (`summable_series`). -/
noncomputable def series (p c q : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ (1 / q))

/-- The series `Σ(p, c, q)` converges for `c, q > 0`. -/
lemma summable_series (p : ℝ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ (1 / q)) := by
  refine (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ p *
    Real.exp (-c * (n : ℝ) ^ (1 / q))) 1).mpr ?_
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / q)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have ho := (isLittleO_exp_neg_mul_rpow_atTop hc (-(p + 2) * q)).comp_tendsto hlim
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)) ?_
  refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ p)
    atTop).mul ho.isBigO).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
  congr 1
  field_simp
  ring

/-- **Known case**: `Σ(0, c, 1) = 1 / (e^c - 1)`, a geometric series. -/
lemma series_zero_one {c : ℝ} (hc : 0 < c) : series 0 c 1 = 1 / (Real.exp c - 1) := by
  have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (0 : ℝ) *
      Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ (1 / (1 : ℝ)))) =
      fun n : ℕ ↦ Real.exp (-c) * Real.exp (-c) ^ n := by
    funext n
    rw [Real.rpow_zero, one_mul, div_one, Real.rpow_one, ← pow_succ', ← Real.exp_natCast_mul]
    ring_nf
  have h3 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp c - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hc.ne']
  have h5 : 1 - Real.exp (-c) ≠ 0 := by linarith
  rw [series, h2, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le h1]
  field_simp
  linarith

/-- `κ̄ = log (2 / (1 - m⋆))` [INC-P014, Definition `def:const`]. -/
noncomputable def kappaBar (m : ℝ) : ℝ := Real.log (2 / (1 - m))

/-- `ζ = min(𝒦_a, 1)` [INC-P014, Definition `def:const`]. -/
noncomputable def zetaBar (k : ℝ) : ℝ := min k 1

/-- `ρ̄ = (1 - m⋆) ζ / 16` [INC-P014, Definition `def:const`]. -/
noncomputable def rhoBar (m k : ℝ) : ℝ := (1 - m) * zetaBar k / 16

/-- `C₁ = 6 K / Δ_min² + 21 (4 + 2 κ̄) (27 / Δ_min)^6` [INC-P014, Definition `def:const`]. -/
noncomputable def leaderConst (K : ℕ) (m Δ : ℝ) : ℝ :=
  6 * K / Δ ^ 2 + 21 * (4 + 2 * kappaBar m) * (27 / Δ) ^ 6

/-- `D_a = 2800 κ̄^{2/3} / (ζ² (1 - m⋆))` [INC-P014, Definition `def:const`]. -/
noncomputable def devConst (m k : ℝ) : ℝ :=
  2800 * kappaBar m ^ (2 / 3 : ℝ) / (zetaBar k ^ 2 * (1 - m))

/-- `c_a = ζ² / (128 κ̄^{2/3} (2 κ̄ + log (40 / ζ) + 3)²)` [INC-P014, Definition `def:const`]. -/
noncomputable def devRate (m k : ℝ) : ℝ :=
  zetaBar k ^ 2 /
    (128 * kappaBar m ^ (2 / 3 : ℝ) * (2 * kappaBar m + Real.log (40 / zetaBar k) + 3) ^ 2)

/-- The **remainder** `𝓡` [INC-P014, Definition `def:const`], for `K` arms, a best mean `m`, a
smallest positive gap `Δ`, a divergence `k = 𝒦_a` and `X`:
`3 + 6 C₁ / Δ + 2 X² (1728 X² C₁ / Δ³ + 2 K Σ(2, 2 ρ̄², 3) + κ̄² D_a Σ(8/3, c_a, 4)
+ K X² Σ(2, (1 - m)² / 2, 1))`. -/
noncomputable def remainder (K : ℕ) (m Δ k X : ℝ) : ℝ :=
  3 + 6 * leaderConst K m Δ / Δ + 2 * X ^ 2 *
    (1728 * X ^ 2 * leaderConst K m Δ / Δ ^ 3 + 2 * K * series 2 (2 * rhoBar m k ^ 2) 3 +
      kappaBar m ^ 2 * devConst m k * series (8 / 3) (devRate m k) 4 +
      K * X ^ 2 * series 2 ((1 - m) ^ 2 / 2) 1)

/-- The remainder `𝓡(ν, a, X)` of an instance `ν` and a sub-optimal arm `a` [INC-P014, Definition
`def:const`]: `K` is the number of arms, `m⋆` the largest mean, `Δ_min = minGap ν` and
`𝒦_a = 𝒦_inf(ν_a, m⋆)`. It does not depend on the grid. -/
noncomputable def instanceRemainder {α : Type*} [Fintype α] [MeasurableSpace α] (ν : Kernel α ℝ)
    (a : α) (X : ℝ) : ℝ :=
  remainder (Fintype.card α) (⨆ b, ∫ y, id y ∂(ν b)) (minGap ν)
    (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal X

lemma kappaBar_pos {m : ℝ} (hm0 : 0 ≤ m) (hm : m < 1) : 0 < kappaBar m :=
  Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

/-- The rates of the three series of the remainder are positive for `0 ≤ m < 1` and `k > 0`, so
these series converge (`summable_series`). -/
lemma rates_pos {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < 1) (hk : 0 < k) :
    0 < 2 * rhoBar m k ^ 2 ∧ 0 < devRate m k ∧ 0 < (1 - m) ^ 2 / 2 := by
  have h1 : 0 < zetaBar k := lt_min hk one_pos
  have h2 := kappaBar_pos hm0 hm
  have h3 : 0 < 1 - m := by linarith
  have h4 : 0 < Real.log (40 / zetaBar k) :=
    Real.log_pos ((one_lt_div h1).mpr ((min_le_right k 1).trans_lt (by norm_num)))
  refine ⟨?_, ?_, by positivity⟩
  · unfold rhoBar; positivity
  · unfold devRate; positivity

end TwoAhead

end Incognita.BatchedBandits
