/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BoundRegimes
public import Incognita.P012.OneConfusing

/-! # Relations inside P012: one confusing instance, which changes one arm

Implications between the frozen statements of [INC-P012]
(`papers/P012-finite-classes-linear-factor`) on an instance `θ` and a confusing instance `λ` that
differs from `θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`. The implying statement is taken as a
hypothesis, in the form of its frozen statement. Placed in a separate module, after
`Incognita.P012.OneConfusing`, which imports `Incognita.BatchedBandits.RelationsP012`.

## Main statements

* `Relations.single_confusing_bound_of_finite_confusing`: Proposition `prop:lower`(ii) implies the
  bound for `λ` alone (the interpretation of Theorem `thm:fluct`).
* `Relations.twoInstance_regret_lower_of_single_confusing_bound`: this bound implies Corollary
  `cor:two`(i), the lower bound on `Θ_p`.
* `Relations.mul_structuredConstant_lt_batchEndConstant_of_bhattacharyya`: Theorem `thm:fluct`
  implies `x C(θ) < κ(θ)` on every class, with any number of arms and instances, where `λ` is the
  only confusing instance of `θ` and `θ_b`, `λ_b` are mutually absolutely continuous.
* `Relations.twoFull_regret_lower_of_bhattacharyya`: Theorem `thm:fluct` implies Corollary
  `cor:twofull`(i), the lower bound on `Θ_{q,r}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.BatchedBandits.Relations

section General

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)}

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P012, Proposition `prop:lower`(ii)] ⇒ the bound for one confusing
instance, in the interpretation of Theorem `thm:fluct`): a learner consistent on `Θ` is consistent
on `{θ, λ}`, where `θ` has one confusing instance and `C(θ) = Δ_b(θ) / KL(θ_b, λ_b)`. -/
lemma single_confusing_bound_of_finite_confusing {g : Grid (Fintype.card α)}
    {alg : Algorithm Unit α ℝ} {θ : Kernel α ℝ} [IsMarkovKernel θ] {x : ℝ}
    (hlower : ∀ {Θ' : Set (Kernel α ℝ)}, IsStructuredClass Θ' → IsConsistentAtBatchEnds alg g Θ' →
      θ ∈ Θ' → (confusing Θ' θ).Finite →
        ENNReal.ofReal x * structuredConstant Θ' θ ≤ liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c,
          gap θ c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop)
    (hΘ : IsStructuredClass Θ) (hx : 1 ≤ x) (hc : IsConsistentAtBatchEnds alg g Θ) (hθ : θ ∈ Θ)
    {l : Kernel α ℝ} (hl : l ∈ confusing Θ θ) {b : α} (hlb : l b ≠ θ b)
    (hlc : ∀ c, c ≠ b → l c = θ c) (hkl : klDiv (θ b) (l b) ≠ ∞) :
    ENNReal.ofReal (x * gap θ b) / klDiv (θ b) (l b) ≤
        liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c,
          gap θ c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop ∧
      (confusing Θ θ = {l} →
        ENNReal.ofReal (x * gap θ b) / klDiv (θ b) (l b) =
          ENNReal.ofReal x * structuredConstant Θ θ) := by
  have := ((hΘ.1 hl.1.1).1 b).1
  rw [ENNReal.ofReal_mul (by linarith), mul_div_assoc]
  refine ⟨?_, fun h ↦ by rw [P012.structuredConstant_eq_div_klDiv h hlb hlc hkl]⟩
  have hsub : ({θ, l} : Set (Kernel α ℝ)) ⊆ Θ := Set.pair_subset hθ hl.1.1
  have hS : IsStructuredClass {θ, l} := ⟨hsub.trans hΘ.1, fun ν hν ↦ hΘ.2 ν (hsub hν)⟩
  have hsing : confusing {θ, l} θ = {l} := by
    refine Set.Subset.antisymm (fun l' h ↦ h.1.1.resolve_left fun h' ↦ ?_)
      (Set.singleton_subset_iff.2 (P012.mem_confusing_of hS (Or.inl rfl) (Or.inr rfl) hl.1.2
        (P012.bestArm_ne_of_mem_confusing hl)))
    exact P012.not_mem_confusing_self _ θ (h' ▸ h)
  rw [← P012.structuredConstant_eq_div_klDiv hsing hlb hlc hkl]
  exact hlower hS (hc.mono hsub) (Or.inl rfl)
    (by rw [hsing]; exact Set.finite_singleton l)

/-- **Consequence** of [INC-P012, Theorem `thm:fluct`]: if `λ` is the only confusing instance of `θ`
in `Θ`, differs from `θ` on the arm `b` only, and `θ_b`, `λ_b` are mutually absolutely continuous
with `KL(θ_b, λ_b) < ∞`, then `x C(θ) < κ(θ)` on every grid with ratio limit `x > 1`. The paper
states it on classes of two Bernoulli instances with two arms. -/
lemma mul_structuredConstant_lt_batchEndConstant_of_bhattacharyya {g : Grid (Fintype.card α)}
    {θ : Kernel α ℝ} [IsMarkovKernel θ] {x : ℝ} {l : Kernel α ℝ} {b : α}
    (hfluct : ∀ alg : Algorithm Unit α ℝ, IsBatched alg g → IsConsistentAtBatchEnds alg g Θ →
      ENNReal.ofReal (x ^ 2 * gap θ b) / (klDiv (θ b) (l b) +
          ENNReal.ofReal (2 * (x - 1)) * chernoffCoeff (1 / 2) (θ b) (l b)) ≤
        limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c,
          gap θ c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop)
    (hΘ : IsStructuredClass Θ) (hx : 1 < x) (hθ : θ ∈ Θ) (hl : confusing Θ θ = {l})
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c) (hkl : klDiv (θ b) (l b) ≠ ∞)
    (hac : θ b ≪ l b) (hac' : l b ≪ θ b) :
    ENNReal.ofReal x * structuredConstant Θ θ < batchEndConstant Θ g θ := by
  have hmem : l ∈ confusing Θ θ := hl ▸ rfl
  have := ((hΘ.1 hmem.1.1).1 b).1
  rw [P012.structuredConstant_eq_div_klDiv hl hlb hlc hkl, ← mul_div_assoc,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ((P012.two_mul_chernoffCoeff_half_le_klDiv hΘ hx hθ hmem hlb hlc hkl).2.2.2
    hac hac').2.trans_le (le_iInf₂ fun alg h ↦ hfluct alg h.1 h.2)

end General

/-- **Implication** (the bound for one confusing instance, in the interpretation of [INC-P012,
Theorem `thm:fluct`] ⇒ Corollary `cor:two`(i)): on `Θ_p = {θ°, θ^p}`, `θ^p` is the only confusing
instance of `θ°`, and `C(θ°) = 1 / (2 k_p)`. -/
lemma twoInstance_regret_lower_of_single_confusing_bound {p : I} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {Θ : Set (Kernel Bool ℝ)} (hΘ : Θ = {twoArmInstance 0, twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ)))) {g : Grid (Fintype.card Bool)} {x : ℝ}
    (hx : 1 ≤ x) {alg : Algorithm Unit Bool ℝ}
    (hsingle : ∀ {l : Kernel Bool ℝ}, l ∈ confusing Θ (twoArmInstance 0) → ∀ {b : Bool},
      l b ≠ twoArmInstance 0 b → (∀ c, c ≠ b → l c = twoArmInstance 0 c) →
      klDiv (twoArmInstance 0 b) (l b) ≠ ∞ →
        ENNReal.ofReal (x * gap (twoArmInstance 0) b) / klDiv (twoArmInstance 0 b) (l b) ≤
            liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c, gap (twoArmInstance 0) c *
              ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
                ∂(trajMeasure alg (Environment.bandit (twoArmInstance 0)))) /
                  Real.log (g.t ℓ))) atTop ∧
          (confusing Θ (twoArmInstance 0) = {l} →
            ENNReal.ofReal (x * gap (twoArmInstance 0) b) / klDiv (twoArmInstance 0 b) (l b) =
              ENNReal.ofReal x * structuredConstant Θ (twoArmInstance 0))) :
    ENNReal.ofReal (x / (2 * k)) ≤
      liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c, gap (twoArmInstance 0) c *
        ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (twoArmInstance 0)))) /
            Real.log (g.t ℓ))) atTop := by
  obtain ⟨hmem, hlb, hlc, hkl, -⟩ := P012.twoInstance_bhattacharyya hp hp1 hΘ
  have hsing : confusing Θ (twoArmInstance 0) = {twoArmInstance p} := by
    refine Set.Subset.antisymm (fun l' h ↦ ?_) (Set.singleton_subset_iff.2 hmem)
    have h1 := h.1.1
    rw [hΘ] at h1
    exact h1.resolve_left fun h' ↦ P012.not_mem_confusing_self _ _ (h' ▸ h)
  obtain ⟨hle, heq⟩ := hsingle hmem hlb hlc hkl
  rw [heq hsing, (P012.twoInstance_constants hp hp1 hΘ hk rfl).2.1,
    ← ENNReal.ofReal_mul (by linarith), mul_one_div] at hle
  exact hle

/-- **Implication** ([INC-P012, Theorem `thm:fluct`] ⇒ Corollary `cor:twofull`(i)): on
`Θ_{q,r} = {θ^q, θ^r}`, `θ^r` is a confusing instance of `θ^q` that differs from it on the second
arm only, with the laws `Ber(q)` and `Ber(r)`. The strict inequality is that of
`two_mul_chernoffCoeff_half_le_klDiv`. -/
lemma twoFull_regret_lower_of_bhattacharyya {q r : I} (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1) {Θ : Set (Kernel Bool ℝ)}
    (hΘ : Θ = {twoArmInstance q, twoArmInstance r}) {Bh : ℝ≥0∞}
    (hBh : Bh = chernoffCoeff (1 / 2) (twoArmInstance q false) (twoArmInstance r false))
    {g : Grid (Fintype.card Bool)} {x : ℝ} (hx : 1 < x) {alg : Algorithm Unit Bool ℝ}
    (hfluct : ∀ {l : Kernel Bool ℝ}, l ∈ confusing Θ (twoArmInstance q) → ∀ {b : Bool},
      l b ≠ twoArmInstance q b → (∀ c, c ≠ b → l c = twoArmInstance q c) →
      klDiv (twoArmInstance q b) (l b) ≠ ∞ →
        ENNReal.ofReal (x ^ 2 * gap (twoArmInstance q) b) / (klDiv (twoArmInstance q b) (l b) +
            ENNReal.ofReal (2 * (x - 1)) * chernoffCoeff (1 / 2) (twoArmInstance q b) (l b)) ≤
          limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c, gap (twoArmInstance q) c *
            ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit (twoArmInstance q)))) /
                Real.log (g.t ℓ))) atTop) :
    ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
          (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
        limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ c, gap (twoArmInstance q) c *
          ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (twoArmInstance q)))) /
              Real.log (g.t ℓ))) atTop ∧
      ENNReal.ofReal x * structuredConstant Θ (twoArmInstance q) <
        ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
          (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) := by
  obtain ⟨hS, hmem, hlb, hac, hac'⟩ := P012.twoFull_setting hq hq2 hr2 hr
  have hC := (P012.twoFull_constants hq hq2 hr2 hr hΘ hBh rfl).2.1
  have hkl : klDiv (twoArmInstance q false) (twoArmInstance r false) = LMLExplore.klBer q r := by
    simp [P012.klDiv_twoArmInstance]
  have hkl' : klDiv (twoArmInstance q false) (twoArmInstance r false) ≠ ∞ :=
    P012.klDiv_twoArmInstance_ne_top q (by linarith) hr false
  have hlc (c : Bool) (hc : c ≠ false) : twoArmInstance r c = twoArmInstance q c := by
    obtain rfl : c = true := by simpa using hc
    exact P012.twoArmInstance_true _ _
  have hgap : gap (twoArmInstance q) false = 1 / 2 - q := by
    rw [P012.gap_twoArmInstance, max_eq_left hq2.le]
    simp
  have hlow := hfluct (hΘ ▸ hmem) hlb hlc hkl'
  have hlt := ((P012.two_mul_chernoffCoeff_half_le_klDiv hS hx (Or.inl rfl) hmem hlb hlc
    hkl').2.2.2 hac hac').2
  rw [hkl, hgap, ← hBh] at hlow hlt
  refine ⟨hlow, ?_⟩
  rwa [hC, ← mul_div_assoc, ← ENNReal.ofReal_mul (by linarith)]

end Incognita.BatchedBandits.Relations
