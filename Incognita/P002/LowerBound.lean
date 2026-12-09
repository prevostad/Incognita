/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Lower
public import Incognita.TransferBandits.LawDriftMeasure
public import Incognita.TransferBandits.LawDriftCompact
public import Incognita.TransferBandits.LawDriftMean
public import Incognita.TransferBandits.LawDriftReach
public import TauCeti.Topology.Instances.ENNReal

/-! # P002, prop:lower: the lower bound `D_a(c̄_a)` on `Cons(N')`

Proof of [INC-P002, prop:lower] from the change of measure of `Incognita.P002.Lower`, and of its
consequence for the regret, claim 4 of [INC-P002, cor:optimal].

For `0 < x < D_a(c̄_a)`, the programme satisfies `J_a(x, c̄_a; μ⋆) < 1`, so some pair `(q, q')` of
`Γ_a(μ⋆)` has `x KL(ν_a, q) + c̄_a KL(ν'_a, q') < 1`. Moving it towards `δ_{x_max}` and towards
`(ν_a + ν'_a)/2` (Step 3 of the proof of [INC-P002, lem:D]) gives a strict pair: `m(q) > μ⋆`,
`d(q, q') < L_a`, finite divergences, and still `x KL(ν_a, q) + c KL(ν'_a, q') < 1` for some
`c > c̄_a` (`exists_strict_pair`). Replacing `(ν_a, ν'_a)` by the laws of `(q, q')` gives an
instance of `Θ` in which `a` is the only optimal arm, and
`Incognita.P002.eventually_mul_log_le_integral_onlineCount` gives `x log T ≤ E N_a(T)` eventually;
`Incognita.P002.ofReal_le_liminf_div_log` concludes. The paper's route through the supremum form
of `D_a` (lem:D (a)) is not needed: only the strict pairs of its proof are.

## Main statements

* `exists_perturbation`, `exists_strict_pair`: the strict pairs of [INC-P002, lem:D, proof,
  Step 3].
* `exists_update_mem_lawDriftClass`: the instance of `Θ` obtained by changing one arm.
* `lower_bound`: [INC-P002, prop:lower].
* `limsup_div_log_eq_ofReal`, `optimal_regret_lower`: [INC-P002, cor:optimal, claim 4], the sum
  over the suboptimal arms of `lower_bound` with `c̄_a = c_a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

variable {S : Finset ℝ}

/-- On a support `S ⊆ (-∞, b]`, a probability vector `q` that charges a point `y₀ < b` has mean
`m(q) < b`. -/
lemma vecMean_lt_of_apply_pos {b : ℝ} (hS : ∀ y ∈ S, y ≤ b) {q : S → ℝ} (hq : q ∈ probVecs S)
    {y₀ : S} (hy₀ : 0 < q y₀) (hy₀b : (y₀ : ℝ) < b) : vecMean q < b := by
  have hsum : b - vecMean q = ∑ y, q y * (b - y) := by
    rw [vecMean, Finset.sum_congr rfl fun y _ ↦ mul_sub (q y) b y, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hq.2, one_mul]
  have hle : q y₀ * (b - y₀) ≤ ∑ y, q y * (b - y) :=
    Finset.single_le_sum (f := fun y ↦ q y * (b - y))
      (fun y _ ↦ mul_nonneg (hq.1 y) (sub_nonneg.2 (hS y y.property))) (Finset.mem_univ y₀)
  have : 0 < q y₀ * (b - y₀) := mul_pos hy₀ (sub_pos.2 hy₀b)
  linarith

/-- A probability vector `r` of mean `m(r) < b` charges a point `y < b`. -/
lemma exists_apply_pos_lt_of_vecMean_lt {b : ℝ} {r : S → ℝ} (hr : r ∈ probVecs S)
    (hrb : vecMean r < b) : ∃ y, 0 < r y ∧ (y : ℝ) < b := by
  by_contra h
  push Not at h
  have : b ≤ vecMean r := by
    calc b = ∑ y, r y * b := by rw [← Finset.sum_mul, hr.2, one_mul]
      _ ≤ vecMean r := Finset.sum_le_sum fun y _ ↦ by
          rcases (hr.1 y).lt_or_eq with hy | hy
          · exact mul_le_mul_of_nonneg_left (h y hy) (hr.1 y)
          · rw [← hy, zero_mul, zero_mul]
  linarith

/-- The cost of the perturbation of `exists_perturbation`: for `0 < λ ≤ 1/4` and `0 ≤ τ ≤ λ`,
`log (1 / ((1 - τ)(1 - λ))) ≤ 4 λ`. -/
lemma log_one_div_mul_le {lam τ : ℝ} (hlam0 : 0 < lam) (hlam14 : lam ≤ 1 / 4) (hτ0 : 0 ≤ τ)
    (hτlam : τ ≤ lam) : Real.log (1 / ((1 - τ) * (1 - lam))) ≤ 4 * lam := by
  have hu0 : 0 < (1 - τ) * (1 - lam) := mul_pos (by linarith) (by linarith)
  have hu12 : 1 / 2 ≤ (1 - τ) * (1 - lam) := by nlinarith
  have hu1 : (1 - τ) * (1 - lam) ≤ 1 := by nlinarith
  have h1 := Real.log_le_sub_one_of_pos (one_div_pos.2 hu0)
  have h2 : 1 / ((1 - τ) * (1 - lam)) - 1 ≤ 2 * (1 - (1 - τ) * (1 - lam)) := by
    rw [div_sub_one hu0.ne', div_le_iff₀ hu0]
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu12)]
  nlinarith

/-- [INC-P002, lem:D, proof, Step 3] **The perturbation, for one weight `λ`.** Let `S ⊆ [0,1]`
have its point `b = y₁` with `μ < b`, `l > 0`, `0 ≤ μ`, `r, r' ∈ 𝒫_S`, `(p₁, p₂) ∈ Γ(μ)` and
`0 < λ ≤ 1/4`. Moving `(p₁, p₂)` towards `δ_b` (weight `λ`), then towards `(r + r')/2` (weight
`τ = λ (b - μ)/4`), gives a pair `(q, q')` with `m(q) > μ`, `d(q, q') < l`,
`KL(r, q) ≤ KL(r, p₁) + 4λ`, `KL(r', q') ≤ KL(r', p₂) + 4λ` and `KL(r', q') < ∞`. -/
lemma exists_perturbation (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ} {y₁ : S}
    (hy₁ : (y₁ : ℝ) = b) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l μ : ℝ} (hl : 0 < l)
    (hμ0 : 0 ≤ μ) (hμb : μ < b) {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S)
    {p : (S → ℝ) × (S → ℝ)} (hp : p ∈ altPairs 𝓕 l μ) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam14 : lam ≤ 1 / 4) :
    ∃ q q' : S → ℝ, q ∈ probVecs S ∧ q' ∈ probVecs S ∧ μ < vecMean q ∧ ipm 𝓕 q q' < l ∧
      vecKL r q ≤ vecKL r p.1 + ENNReal.ofReal (4 * lam) ∧
      vecKL r' q' ≤ vecKL r' p.2 + ENNReal.ofReal (4 * lam) ∧ vecKL r' q' ≠ ∞ := by
  have hb1 : b ≤ 1 := hy₁ ▸ (hS y₁ y₁.property).2
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = lam * (b - μ) / 4 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; have := sub_pos.2 hμb; positivity
  have hτlam : τ ≤ lam := by rw [hτ]; nlinarith
  have hτ1 : τ ≤ 1 := by linarith
  obtain ⟨w, hw⟩ : ∃ w : S → ℝ, w = (1 - (1 / 2 : ℝ)) • r + (1 / 2 : ℝ) • r' := ⟨_, rfl⟩
  have hwP : w ∈ probVecs S := hw ▸ smul_add_smul_mem_probVecs hr hr' (by norm_num) (by norm_num)
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : S → ℝ, q₁ = (1 - lam) • p.1 + lam • Pi.single y₁ 1 := ⟨_, rfl⟩
  obtain ⟨q₁', hq₁'⟩ : ∃ q₁' : S → ℝ, q₁' = (1 - lam) • p.2 + lam • Pi.single y₁ 1 := ⟨_, rfl⟩
  have hq₁P : q₁ ∈ probVecs S := hq₁ ▸ mix_single_mem_probVecs hp.1 y₁ hlam0.le (by linarith)
  have hq₁'P : q₁' ∈ probVecs S := hq₁' ▸ mix_single_mem_probVecs hp.2.1 y₁ hlam0.le (by linarith)
  have hu0 : 0 < (1 - τ) * (1 - lam) := mul_pos (by linarith) (by linarith)
  have hB := ENNReal.ofReal_le_ofReal (log_one_div_mul_le hlam0 hlam14 hτ0.le hτlam)
  have hsingle : ∀ y, 0 ≤ lam * (Pi.single y₁ (1 : ℝ) : S → ℝ) y := fun y ↦
    mul_nonneg hlam0.le ((single_mem_probVecs y₁).1 y)
  refine ⟨(1 - τ) • q₁ + τ • w, (1 - τ) • q₁' + τ • w,
    smul_add_smul_mem_probVecs hq₁P hwP hτ0.le hτ1,
    smul_add_smul_mem_probVecs hq₁'P hwP hτ0.le hτ1, ?_, ?_, ?_, ?_, ?_⟩
  · -- The mean is above `μ`.
    have hm₁ : μ + lam * (b - μ) ≤ vecMean q₁ := by
      rw [hq₁, vecMean_smul_add_smul, vecMean_single, one_mul, hy₁]
      nlinarith [hp.2.2.1]
    have hmw : 0 ≤ vecMean w := vecMean_nonneg hS hwP
    rw [vecMean_smul_add_smul]
    have h1 : (1 - τ) * (μ + lam * (b - μ)) ≤ (1 - τ) * vecMean q₁ :=
      mul_le_mul_of_nonneg_left hm₁ (by linarith)
    have h2 : 4 * τ = lam * (b - μ) := by rw [hτ]; ring
    nlinarith [mul_nonneg hτ0.le hmw]
  · -- The distance is below `l`.
    rw [ipm_mix_eq h𝓕 _ _ _ hτ1, hq₁, hq₁', ipm_mix_eq h𝓕 _ _ _ (by linarith)]
    have hu1 : (1 - τ) * (1 - lam) < 1 := by nlinarith
    calc (1 - τ) * ((1 - lam) * ipm 𝓕 p.1 p.2) = ((1 - τ) * (1 - lam)) * ipm 𝓕 p.1 p.2 := by
          ring
      _ ≤ ((1 - τ) * (1 - lam)) * l := mul_le_mul_of_nonneg_left hp.2.2.2 hu0.le
      _ < l := by nlinarith
  · -- `KL(r, q) ≤ KL(r, p₁) + 4λ`.
    refine (vecKL_le_add_of_mul_le hr hu0 fun y ↦ ?_).trans (add_le_add_right hB _)
    simp only [hq₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg hτ0.le (hwP.1 y), hsingle y]
  · -- `KL(r', q') ≤ KL(r', p₂) + 4λ`.
    refine (vecKL_le_add_of_mul_le hr' hu0 fun y ↦ ?_).trans (add_le_add_right hB _)
    simp only [hq₁', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg hτ0.le (hwP.1 y), hsingle y]
  · -- `KL(r', q') < ∞`, as `q' ≥ (τ/2) r'`.
    refine ne_top_of_le_ne_top ?_
      (vecKL_le_add_of_mul_le hr' (q := r') (by positivity : 0 < τ / 2) fun y ↦ ?_)
    · rw [vecKL_self, zero_add]
      exact ENNReal.ofReal_ne_top
    · simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg hτ0.le (hr.1 y), mul_nonneg (sub_nonneg.2 hτ1) (hq₁'P.1 y)]

/-- [INC-P002, lem:D, proof, Step 3] **Strict pairs.** Let `S ⊆ [0,1]`, `l > 0`, `r, r' ∈ 𝒫_S`
with `m(r) < μ`, `x > 0`, `c ≥ 0` and `J(x, c; μ) < 1`. Then there is a pair `(q, q') ∈ 𝒫_S²` with
`m(q) > μ`, `d(q, q') < l`, finite divergences `K = KL(r, q)`, `K' = KL(r', q')`, and
`x K + c K' < 1`: the pair of `Γ(μ)` that witnesses `J(x, c; μ) < 1`, perturbed by
`exists_perturbation` with a small weight `λ`. -/
lemma exists_strict_pair (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {l μ : ℝ} (hl : 0 < l) {r r' : S → ℝ} (hr : r ∈ probVecs S)
    (hr' : r' ∈ probVecs S) (hrμ : vecMean r < μ) {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (hJ : programme 𝓕 l r r' μ x c < 1) :
    ∃ q q' : S → ℝ, q ∈ probVecs S ∧ q' ∈ probVecs S ∧ μ < vecMean q ∧ ipm 𝓕 q q' < l ∧
      ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧ vecKL r q = ENNReal.ofReal K ∧
        vecKL r' q' = ENNReal.ofReal K' ∧ x * K + c * K' < 1 := by
  -- A pair of `Γ(μ)` with `x KL(r, p₁) + c KL(r', p₂) < 1`.
  obtain ⟨p, hp, hlt⟩ : ∃ p ∈ altPairs 𝓕 l μ,
      ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 < 1 := by
    rw [programme] at hJ
    simpa only [iInf_lt_iff, exists_prop] using hJ
  have hfin1 : vecKL r p.1 ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add] at hlt
    exact absurd hlt (not_lt.2 le_top)
  have hA : ENNReal.ofReal c * vecKL r' p.2 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hlt.le)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (vecKL r p.1).toReal := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (ENNReal.ofReal c * vecKL r' p.2).toReal := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := hK₀ ▸ ENNReal.toReal_nonneg
  have hK₀A : x * K₀ + A < 1 := by
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hx.le,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_lt_one] at hlt
    rw [hK₀, hAdef]
    exact hlt
  -- The largest point `b = x_max` of `S`, and `μ < b`.
  have hSne : S.Nonempty := by
    obtain ⟨y, _⟩ := exists_apply_pos_lt_of_vecMean_lt hr (lt_add_one (vecMean r))
    exact ⟨y, y.property⟩
  have hSb : ∀ y ∈ S, y ≤ S.max' hSne := fun y hy ↦ S.le_max' y hy
  have hμb : μ < S.max' hSne := by
    have hrb : vecMean r < S.max' hSne :=
      hrμ.trans_le (hp.2.2.1.trans (vecMean_le_of_le hSb hp.1))
    obtain ⟨y₀, hy₀, hy₀b⟩ := exists_apply_pos_lt_of_vecMean_lt hr hrb
    have hpos : 0 < p.1 y₀ := by
      by_contra h
      exact hfin1 (vecKL_eq_top hy₀ (le_antisymm (not_lt.1 h) (hp.1.1 y₀)))
    exact hp.2.2.1.trans_lt (vecMean_lt_of_apply_pos hSb hp.1 hpos hy₀b)
  have hμ0 : 0 ≤ μ := (vecMean_nonneg hS hr).trans hrμ.le
  -- The weight `λ`.
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = min (1 / 4) ((1 - (x * K₀ + A)) / (8 * (x + c) + 8)) :=
    ⟨_, rfl⟩
  have hlam0 : 0 < lam := hlam ▸ lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hlam14 : lam ≤ 1 / 4 := hlam ▸ min_le_left _ _
  have hlamη : lam * (8 * (x + c) + 8) ≤ 1 - (x * K₀ + A) :=
    (le_div_iff₀ (by positivity)).1 (hlam ▸ min_le_right _ _)
  obtain ⟨q, q', hq, hq', hμq, hd, hKL₁, hKL₂, hKL₂fin⟩ :=
    exists_perturbation hS (y₁ := ⟨S.max' hSne, S.max'_mem hSne⟩) rfl h𝓕 hl hμ0 hμb hr hr' hp
      hlam0 hlam14
  have hKL₁' : vecKL r q ≤ ENNReal.ofReal (K₀ + 4 * lam) := by
    rwa [ENNReal.ofReal_add hK₀0 (by positivity), hK₀, ENNReal.ofReal_toReal hfin1]
  have hK : (vecKL r q).toReal ≤ K₀ + 4 * lam :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hKL₁'
  -- `c K' ≤ A + 4 c λ`.
  have hcK' : c * (vecKL r' q').toReal ≤ A + c * (4 * lam) := by
    rcases hc.eq_or_lt with rfl | hcpos
    · simp [hAdef]
    · have hfin2 : vecKL r' p.2 ≠ ∞ := fun h ↦ hA (by
        rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcpos).ne'])
      have hKL₂' : vecKL r' q' ≤ ENNReal.ofReal ((vecKL r' p.2).toReal + 4 * lam) := by
        rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hfin2]
      have := ENNReal.toReal_le_of_le_ofReal (by positivity) hKL₂'
      rw [hAdef, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
      nlinarith
  refine ⟨q, q', hq, hq', hμq, hd, (vecKL r q).toReal, (vecKL r' q').toReal,
    ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL₁')).symm,
    (ENNReal.ofReal_toReal hKL₂fin).symm, ?_⟩
  have hxK : x * (vecKL r q).toReal ≤ x * (K₀ + 4 * lam) := mul_le_mul_of_nonneg_left hK hx.le
  nlinarith

/-- [INC-P002, prop:lower, proof, Setting] **Changing one arm of a pair of `Θ`.** For
`(ν, ν') ∈ Θ`, an arm `a` and `q, q' ∈ 𝒫_S` with `d(q, q') < L_a`, the pair obtained by replacing
`(ν_a, ν'_a)` by the laws `∑_y q(y) δ_y` and `∑_y q'(y) δ_y` is in `Θ`, agrees with `(ν, ν')`
outside `a`, and has the vectors `q`, `q'` at `a`. -/
lemma exists_update_mem_lawDriftClass {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {𝓕 : Set (S → ℝ)} {L : α → ℝ} {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) (a : α) {q q' : S → ℝ} (hq : q ∈ probVecs S)
    (hq' : q' ∈ probVecs S) (hd : ipm 𝓕 q q' < L a) :
    ∃ ν₂ ν₂' : Kernel α ℝ, (ν₂, ν₂') ∈ lawDriftClass 𝓕 L ∧ (∀ k ≠ a, ν₂ k = ν k) ∧
      (∀ k ≠ a, ν₂' k = ν' k) ∧ lawVec S (ν₂ a) = q ∧ lawVec S (ν₂' a) = q' := by
  classical
  have hν := hνν'.1
  have hν' := hνν'.2.1
  have := hν.1
  have := hν'.1
  have hQ := isProbabilityMeasure_sum_smul_dirac hq
  have hQ' := isProbabilityMeasure_sum_smul_dirac hq'
  set ν₂ : Kernel α ℝ := Kernel.ofFunOfCountable
    (Function.update (fun k ↦ ν k) a (∑ z : S, ENNReal.ofReal (q z) • Measure.dirac (z : ℝ)))
    with hν₂
  set ν₂' : Kernel α ℝ := Kernel.ofFunOfCountable
    (Function.update (fun k ↦ ν' k) a (∑ z : S, ENNReal.ofReal (q' z) • Measure.dirac (z : ℝ)))
    with hν₂'
  have h₂a : ν₂ a = ∑ z : S, ENNReal.ofReal (q z) • Measure.dirac (z : ℝ) := by
    rw [hν₂]; exact Function.update_self _ _ _
  have h₂'a : ν₂' a = ∑ z : S, ENNReal.ofReal (q' z) • Measure.dirac (z : ℝ) := by
    rw [hν₂']; exact Function.update_self _ _ _
  have h₂k : ∀ k ≠ a, ν₂ k = ν k := fun k hk ↦ by
    rw [hν₂]; exact Function.update_of_ne hk _ _
  have h₂'k : ∀ k ≠ a, ν₂' k = ν' k := fun k hk ↦ by
    rw [hν₂']; exact Function.update_of_ne hk _ _
  have hlaw : lawVec S (ν₂ a) = q := by rw [h₂a]; exact lawVec_sum_smul_dirac hq.1
  have hlaw' : lawVec S (ν₂' a) = q' := by rw [h₂'a]; exact lawVec_sum_smul_dirac hq'.1
  refine ⟨ν₂, ν₂', ⟨⟨⟨fun k ↦ ?_⟩, fun k ↦ ?_⟩, ⟨⟨fun k ↦ ?_⟩, fun k ↦ ?_⟩, fun k ↦ ?_⟩,
    h₂k, h₂'k, hlaw, hlaw'⟩
  · by_cases hk : k = a
    · rw [hk, h₂a]; exact hQ
    · rw [h₂k k hk]; infer_instance
  · by_cases hk : k = a
    · rw [hk, h₂a]; exact sum_smul_dirac_compl q
    · rw [h₂k k hk]; exact hν.2 k
  · by_cases hk : k = a
    · rw [hk, h₂'a]; exact hQ'
    · rw [h₂'k k hk]; infer_instance
  · by_cases hk : k = a
    · rw [hk, h₂'a]; exact sum_smul_dirac_compl q'
    · rw [h₂'k k hk]; exact hν'.2 k
  · by_cases hk : k = a
    · rw [hk, hlaw, hlaw']; exact hd
    · rw [h₂k k hk, h₂'k k hk]; exact hνν'.2.2 k

/-- [INC-P002, prop:lower] Every learner of `Cons(N')` pulls a suboptimal arm `a` at least
`(D_a(c̄_a) - o(1)) log T` times in expectation: `liminf_T E[N_a(T)] / log T ≥ D_a(c̄_a)`, where
`c̄_a = limsup_T N'_a(T) / log T < ∞`. For `0 < x < D_a(c̄_a)`, `J_a(x, c̄_a) < 1`; a strict pair
(`exists_strict_pair`) with `x K + c K' < 1` for some `c > c̄_a` gives an instance of `Θ` in which
`a` is the only optimal arm (`exists_update_mem_lawDriftClass`), and
`eventually_mul_log_le_integral_onlineCount` gives `x log T ≤ E N_a(T)` eventually.
The hypothesis `|S| ≥ 2` (`_hS2`) is not used. -/
theorem lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    (N' : ℕ → α → ℕ) {π : TransferAlgorithm α} (hπ : IsLawConsistent 𝓕 L N' π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hcbar : limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞) :
    ENNReal.ofReal (armConstant 𝓕 L ν ν' a
        (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  set cbar := limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop
    with hcbar_def
  have hν := hνν'.1
  have hν' := hνν'.2.1
  have := hν.1
  have := hν'.1
  have hr := lawVec_mem_probVecs (hν.2 a)
  have hr' := lawVec_mem_probVecs (hν'.2 a)
  have hrμ : vecMean (lawVec S (ν a)) < bestMean ν := by
    rw [← integral_id_eq_vecMean (hν.2 a)]; exact ha
  refine ofReal_le_liminf_div_log fun x hx ↦ ?_
  rcases le_or_gt x 0 with hx0 | hx0
  · refine Eventually.of_forall fun T ↦ ?_
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx0 (Real.log_natCast_nonneg T))]
    exact zero_le
  -- `J_a(x, c̄_a) < 1`, as `x < D_a(c̄_a)`.
  have hJ :
      programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x cbar.toReal < 1 := by
    by_contra h
    exact hx.not_ge (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hx0, not_lt.1 h⟩)
  obtain ⟨q, q', hq, hq', hμq, hd, K, K', hK0, hK'0, hKq, hKq', hxK⟩ :=
    exists_strict_pair hS h𝓕 (hL a) hr hr' hrμ hx0 ENNReal.toReal_nonneg hJ
  -- A rate `c > c̄_a` with `x K + c K' < 1`, and `N'_a(T) ≤ c log T` eventually.
  obtain ⟨c, hcc, hcK⟩ : ∃ c, cbar.toReal < c ∧ x * K + c * K' < 1 := by
    refine ⟨cbar.toReal + (1 - (x * K + cbar.toReal * K')) / (K' + 1), ?_, ?_⟩
    · have : 0 < (1 - (x * K + cbar.toReal * K')) / (K' + 1) :=
        div_pos (by linarith) (by linarith)
      linarith
    · have h1 : (1 - (x * K + cbar.toReal * K')) / (K' + 1) * K' <
          1 - (x * K + cbar.toReal * K') := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
  have hc0 : 0 < c := ENNReal.toReal_nonneg.trans_lt hcc
  have hN' : ∀ᶠ T : ℕ in atTop, (N' T a : ℝ) ≤ c * Real.log T := by
    have hlt : cbar < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hcbar.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hc0).2 hcc
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    filter_upwards [eventually_lt_of_limsup_lt hlt, hlog] with T hT hlogT
    simp only [Function.comp_apply] at hlogT
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hlogT).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hT
    exact hT.le
  -- The alternative instance, in which `a` is the only optimal arm.
  obtain ⟨ν₂, ν₂', hθ₂, hνa, hν'a, hq₂, hq₂'⟩ := exists_update_mem_lawDriftClass hνν' a hq hq' hd
  have := hθ₂.1.1
  have := hθ₂.2.1.1
  have hopt : ∀ k ≠ a, (ν₂ k)[id] < bestMean ν₂ := fun k hk ↦ by
    rw [hνa k hk]
    calc (ν k)[id] ≤ bestMean ν :=
          le_ciSup (f := fun k ↦ (ν k)[id]) (Set.finite_range _).bddAbove k
      _ < vecMean q := hμq
      _ = (ν₂ a)[id] := by rw [integral_id_eq_vecMean (hθ₂.1.2 a), hq₂]
      _ ≤ bestMean ν₂ := le_ciSup (f := fun k ↦ (ν₂ k)[id]) (Set.finite_range _).bddAbove a
  have hKν : klDiv (ν a) (ν₂ a) = ENNReal.ofReal K := by
    rw [klDiv_eq_vecKL (hν.2 a), hq₂, hKq]
  have hK'ν : klDiv (ν' a) (ν₂' a) = ENNReal.ofReal K' := by
    rw [klDiv_eq_vecKL (hν'.2 a), hq₂', hKq']
  filter_upwards [eventually_mul_log_le_integral_onlineCount hK hS hπ hνν' hθ₂ ha hopt hνa hν'a
    hK0 hK'0 hKν hK'ν hN' hcK] with T hT
  refine (ENNReal.ofReal_le_ofReal hT).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_onlineCount a _)
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  simp

/-! ### The regret lower bound of cor:optimal -/

/-- A real rate `n(T) / log T → c` is the `limsup` (indeed the limit) of the ratios in `ℝ≥0∞`. -/
lemma limsup_div_log_eq_ofReal {n : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun T : ℕ ↦ (n T : ℝ) / Real.log T) atTop (𝓝 c)) :
    limsup (fun T : ℕ ↦ (n T : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop = ENNReal.ofReal c := by
  refine Tendsto.limsup_eq (((ENNReal.continuous_ofReal.tendsto c).comp h).congr' ?_)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hlog] with T hT
  simp only [Function.comp_apply] at hT ⊢
  rw [ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_natCast]

/-- [INC-P002, cor:optimal, claim 4] On `Θ`, with rates `N'_k(T) / log T → c_k` for the
suboptimal arms, every learner of `Cons(N')` has `liminf_T R_T / log T ≥ 𝓡 = ∑_{a : μ_a < μ⋆}
Δ_a D_a(c_a)`: `lower_bound` for each suboptimal arm (where `c̄_a = c_a`), summed with the
superadditivity of the `liminf`. -/
theorem optimal_regret_lower {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k)))
    {π : TransferAlgorithm α} (hπ : IsLawConsistent 𝓕 L N' π) :
    (∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
        ENNReal.ofReal (Bandits.gap ν a) *
          ENNReal.ofReal (armConstant 𝓕 L ν ν' a (c a))) ≤
      liminf (fun T : ℕ ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) *
          ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞)
            ∂(gameMeasure ν' (constSize (N' T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  set F := Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν) with hF
  set E : α → ℕ → ℝ≥0∞ := fun k T ↦
    ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν π T) with hE
  -- `lower_bound` for each suboptimal arm, where `c̄_a = c_a`.
  have hlow : ∀ a ∈ F, ENNReal.ofReal (armConstant 𝓕 L ν ν' a (c a)) ≤
      liminf (fun T ↦ E a T / ENNReal.ofReal (Real.log T)) atTop := fun a ha ↦ by
    have ha' := (Finset.mem_filter.1 ha).2
    have hlim := limsup_div_log_eq_ofReal (hc a ha')
    have hc0 : 0 ≤ c a := ge_of_tendsto' (hc a ha') fun T ↦
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
    have h := lower_bound hK hS hS2 h𝓕 hL N' hπ hνν' ha' (by rw [hlim]; exact ENNReal.ofReal_lt_top)
    rwa [hlim, ENNReal.toReal_ofReal hc0] at h
  calc ∑ a ∈ F, ENNReal.ofReal (Bandits.gap ν a) * ENNReal.ofReal (armConstant 𝓕 L ν ν' a (c a))
      ≤ ∑ a ∈ F, ENNReal.ofReal (Bandits.gap ν a) *
          liminf (fun T ↦ E a T / ENNReal.ofReal (Real.log T)) atTop :=
        Finset.sum_le_sum fun a ha ↦ by gcongr; exact hlow a ha
    _ = ∑ a ∈ F, liminf (fun T ↦ ENNReal.ofReal (Bandits.gap ν a) *
          (E a T / ENNReal.ofReal (Real.log T))) atTop :=
        Finset.sum_congr rfl fun a _ ↦
          (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ liminf (fun T ↦ ∑ a ∈ F, ENNReal.ofReal (Bandits.gap ν a) *
          (E a T / ENNReal.ofReal (Real.log T))) atTop := ENNReal.sum_liminf_le_liminf_sum F _
    _ ≤ liminf (fun T ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) * E k T) /
          ENNReal.ofReal (Real.log T)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun T ↦ ?_)
        simp_rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
        refine (Finset.sum_le_sum fun a _ ↦ le_of_eq (by ring)).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

end Incognita.P002
