/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Linear
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # P012, after `cor:linear`: a linear instance at which the allocation is not continuous

Proof of the frozen statement `Incognita.Statements.P012.linear_irregular_allocation`, the example
in the text after [INC-P012, Corollary `cor:linear`]: `d = K = 2`, the canonical features, the open
triangle `D` with vertices `(0.5, 0.5)`, `(0.3, 0.48)`, `(0.8, 0.1)`, and
`θ = (Ber(0.5), Ber(0.4))`.

* `mem_interior_triangle_iff`: `D` is given by three strict linear inequalities;
* `meanVec_of_mem_irregular`, `exists_mem_irregular`: the means of the instances of `Θ_lin`, and the
  instances with optimal arm `2` near `(0.5, 0.5)`;
* `tendsto_allocation_irregular`: the allocation `η_{σ,2}(ϑ, 1, ρ)` is at least `1 / kl(ϑ_2, m_2)`
  for one localised alternative with `m_2 → 0.5`, and at most `1 / kl(ϑ_2, 0.5 - 3ρ/2)`, because
  every localised alternative has `m_2 > m_1 ≥ 0.5 - 3ρ/2`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Finset
open Incognita.BatchedBandits
open LMLExplore (klBer)

open scoped ENNReal Topology

namespace Incognita.P012

/-- The open triangle with vertices `(0.5, 0.5)`, `(0.3, 0.48)`, `(0.8, 0.1)` by the inequalities of
its three sides. -/
lemma mem_interior_triangle_iff {β : EuclideanSpace ℝ (Fin 2)} :
    β ∈ interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]}) ↔
      10 * β 1 - β 0 < 9 / 2 ∧ 4 * β 0 + 3 * β 1 < 7 / 2 ∧
        -(19 * β 0 + 25 * β 1) < -(177 / 10) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
    !₂[(4 / 5 : ℝ), 1 / 10]} with hS
  constructor
  · intro hβ
    -- a linear functional with values at most `r` on the vertices is less than `r` in the interior
    have key (a b r : ℝ) (h0 : b ≠ 0) (h : ∀ v ∈ S, a * v 0 + b * v 1 ≤ r) :
        a * β 0 + b * β 1 < r := by
      let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        a • EuclideanSpace.proj (0 : Fin 2) + b • EuclideanSpace.proj (1 : Fin 2)
      have hf (v : EuclideanSpace ℝ (Fin 2)) : f v = a * v 0 + b * v 1 := by simp [f]
      have hsurj : Function.Surjective f := fun y ↦ ⟨!₂[0, y / b], by
        rw [hf]
        simp [mul_div_cancel₀ _ h0]⟩
      have hsub : convexHull ℝ S ⊆ f ⁻¹' Set.Iic r :=
        convexHull_min (fun v hv ↦ (hf v).trans_le (h v hv))
          ((convex_Iic r).linear_preimage f.toLinearMap)
      have h1 := interior_mono hsub hβ
      rw [f.interior_preimage hsurj, interior_Iic] at h1
      exact (hf β).symm.trans_lt h1
    refine ⟨?_, ?_, ?_⟩
    · have := key (-1) 10 (9 / 2) (by norm_num) (by simp [hS]; norm_num)
      linarith
    · exact key 4 3 (7 / 2) (by norm_num) (by simp [hS]; norm_num)
    · have := key (-19) (-25) (-(177 / 10)) (by norm_num) (by simp [hS]; norm_num)
      linarith
  · intro h
    have hopen : IsOpen {β : EuclideanSpace ℝ (Fin 2) | 10 * β 1 - β 0 < 9 / 2 ∧
        4 * β 0 + 3 * β 1 < 7 / 2 ∧ -(19 * β 0 + 25 * β 1) < -(177 / 10)} := by
      refine IsOpen.and (isOpen_lt ?_ ?_) (IsOpen.and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)) <;>
        fun_prop
    refine interior_maximal (fun β hβ ↦ ?_) hopen h
    obtain ⟨h1, h2, h3⟩ := hβ
    -- the barycentric coordinates
    have hc := convex_convexHull ℝ S
    have hmem := hc.sum_mem (t := univ)
      (w := ![(19 * β 0 + 25 * β 1 - 177 / 10) / (43 / 10), (7 / 2 - 4 * β 0 - 3 * β 1) / (43 / 50),
        (9 / 2 + β 0 - 10 * β 1) / (43 / 10)])
      (z := ![!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25], !₂[(4 / 5 : ℝ), 1 / 10]])
      (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ ↦ subset_convexHull ℝ S (by fin_cases i <;> simp [hS]))
    convert hmem using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

section Irregular

variable {q : unitInterval} {φ : Bool → EuclideanSpace ℝ (Fin 2)}
  {D : Set (EuclideanSpace ℝ (Fin 2))} {Θ : Set (Kernel Bool ℝ)}

/-- The inner products with the canonical features are the coordinates. -/
lemma inner_irregular
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (β : EuclideanSpace ℝ (Fin 2)) (b : Bool) : inner ℝ (φ b) β = β (if b then 0 else 1) := by
  simp [hφ, EuclideanSpace.inner_single_left]

/-- The inner products with the features are in `(0, 1)` on the triangle. -/
lemma inner_mem_Ioo_irregular
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) (b : Bool) (β : EuclideanSpace ℝ (Fin 2)) (hβ : β ∈ D) :
    inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [hD, mem_interior_triangle_iff] at hβ
  obtain ⟨h1, h2, h3⟩ := hβ
  rw [inner_irregular hφ]
  cases b <;> simp <;> constructor <;> linarith

/-- An instance of `Θ_lin` with optimal arm `2` has `m_1 < m_2 < 1/2`, and one with `m_1 = 1/2` has
the optimal arm `1`. -/
lemma meanVec_of_mem_irregular
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) (hΘ : Θ = linearClass φ D) {l : Kernel Bool ℝ} (hl : l ∈ Θ)
    (hne : bestArm l ≠ true) :
    meanVec l true < meanVec l false ∧ meanVec l false < 1 / 2 := by
  subst hΘ
  obtain ⟨hB, β, hβ, hm⟩ := hl
  have h := meanVec_lt_bestArm_of_mem_bernoulliClass hB hne.symm
  rw [Bool.eq_false_of_not_eq_true hne] at h
  rw [hD, mem_interior_triangle_iff] at hβ
  obtain ⟨h1, -, -⟩ := hβ
  rw [hm, hm, inner_irregular hφ, inner_irregular hφ] at h ⊢
  simp only [ite_true, Bool.false_eq_true, ite_false] at h ⊢
  exact ⟨h, by linarith⟩

/-- For `s ∈ (0, 1/10]`, the instance with means `(1/2 - s, 1/2 - s/2)` is in `Θ_lin`, with optimal
arm `2`. -/
lemma exists_mem_irregular
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) (hΘ : Θ = linearClass φ D) {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 / 10)) :
    ∃ l ∈ Θ, bestArm l = false ∧ meanVec l true = 1 / 2 - s ∧ meanVec l false = 1 / 2 - s / 2 := by
  obtain ⟨hs0, hs1⟩ := hs
  have hβ : !₂[1 / 2 - s, 1 / 2 - s / 2] ∈ D := by
    rw [hD, mem_interior_triangle_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨l, hl, hbest, hm⟩ := exists_mem_linearClass (inner_mem_Ioo_irregular hφ hD) hβ
    (c := false) fun b hb ↦ by
      rw [Bool.eq_true_of_not_eq_false hb, inner_irregular hφ, inner_irregular hφ]
      simp
      linarith
  exact ⟨l, hΘ ▸ hl, hbest, (congrFun hm true).trans ((inner_irregular hφ _ _).trans (by simp)),
    (congrFun hm false).trans ((inner_irregular hφ _ _).trans (by simp))⟩

lemma meanVec_irregular (hq : (q : ℝ) = 2 / 5) :
    meanVec (twoArmInstance q) = fun b ↦ if b then 1 / 2 else 2 / 5 :=
  funext fun b ↦ by rw [meanVec_twoArmInstance, hq]

/-- `θ = (Ber(1/2), Ber(2/5)) ∈ Θ_lin`. -/
lemma twoArmInstance_mem_irregular (hq : (q : ℝ) = 2 / 5)
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) (hΘ : Θ = linearClass φ D) : twoArmInstance q ∈ Θ := by
  subst hΘ
  refine ⟨(mem_bernoulliClass_and_bestArm_eq (a := true) (fun b ↦ ?_) fun b hb ↦ ?_).1,
    !₂[1 / 2, 2 / 5], ?_, fun b ↦ ?_⟩
  · cases b <;> simp [hq] <;> norm_num
  · rw [Bool.eq_false_of_not_eq_true hb]
    simp [hq]
    norm_num
  · rw [hD, mem_interior_triangle_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [meanVec_irregular hq, inner_irregular hφ]
    cases b <;> simp

/-- `kl(2/5, 1/2) ∈ (0, ∞)`. -/
lemma toReal_klBer_irregular_pos : 0 < (klBer (2 / 5) (1 / 2)).toReal :=
  ENNReal.toReal_pos (fun h ↦ by
    have := (LMLExplore.klBer_eq_zero_iff (by norm_num) (by norm_num)).1 h
    norm_num at this) (LMLExplore.klBer_ne_top (by norm_num))

/-- `kl` is continuous at `(2/5, 1/2)`, along a filter. -/
lemma tendsto_klBer_irregular {ι : Type*} {F : Filter ι} {u w : ι → ℝ}
    (hu : Tendsto u F (𝓝 (2 / 5))) (hw : Tendsto w F (𝓝 (1 / 2))) :
    Tendsto (fun i ↦ (klBer (u i) (w i)).toReal) F (𝓝 (klBer (2 / 5) (1 / 2)).toReal) := by
  have h : ContinuousAt (Function.uncurry klBer) (2 / 5, 1 / 2) :=
    LMLExplore.continuousOn_klBer.continuousAt
      (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        (Ioo_mem_nhds (by norm_num) (by norm_num)))
  exact (ENNReal.tendsto_toReal (LMLExplore.klBer_ne_top (by norm_num))).comp
    (h.tendsto.comp (hu.prodMk_nhds hw))

/-- A localised alternative of `(ϑ, ρ)` at the arm `1`, `|ϑ_1 - 1/2| ≤ ρ/2`, has
`kl(ϑ_2, m_2) ≥ kl(ϑ_2, 1/2 - 3ρ/2)` when `ϑ_2 ≤ 1/2 - 3ρ/2`: its `m_2` is above its `m_1`. -/
lemma klBer_le_of_mem_localAlternatives_irregular
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) (hΘ : Θ = linearClass φ D) {v : Bool → ℝ} {ρ : ℝ}
    (hv : |v true - 1 / 2| ≤ 1 / 2 * ρ) (hv2 : v false ≤ 1 / 2 - 3 / 2 * ρ) {l : Kernel Bool ℝ}
    (hl : l ∈ BSP.localAlternatives Θ v true ρ) :
    (klBer (v false) (1 / 2 - 3 / 2 * ρ)).toReal ≤ (klBer (v false) (meanVec l false)).toReal := by
  have h1 := (meanVec_of_mem_irregular hφ hD hΘ hl.1 hl.2.1).1
  have h2 : 1 / 2 - 3 / 2 * ρ ≤ meanVec l false := by
    linarith [(abs_le.1 hv).1, (abs_le.1 hl.2.2).1]
  have hlB : l ∈ bernoulliClass Bool := (hΘ ▸ hl.1 : l ∈ linearClass φ D).1
  exact ENNReal.toReal_mono (LMLExplore.klBer_ne_top (meanVec_mem_Ioo hlB false))
    (LMLExplore.monotoneOn_klBer _ hv2 (hv2.trans h2) h2)

/-- **The allocation is not continuous** [INC-P012, the example after Corollary `cor:linear`]: along
`ϑ_n → (1/2, 2/5)` and `ρ_n → 0` with `ρ_n > 0` and `|ϑ_{n,1} - 1/2| ≤ ρ_n/2`,
`η_{σ,2}(ϑ_n, 1, ρ_n) → 1 / kl(2/5, 1/2)`. -/
lemma tendsto_allocation_irregular
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]})) (hΘ : Θ = linearClass φ D) {s : ℝ} (hs : 0 < s)
    {v : ℕ → Bool → ℝ} {ρ : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 fun b ↦ if b then 1 / 2 else 2 / 5)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hρ0 : ∀ᶠ n in atTop, 0 < ρ n) (hvρ : ∀ᶠ n in atTop, |v n true - 1 / 2| ≤ 1 / 2 * ρ n) :
    Tendsto (fun n ↦ BSP.allocation Θ s (v n) true (ρ n) false) atTop
      (𝓝 (1 / (klBer (2 / 5) (1 / 2)).toReal)) := by
  have hsub : Θ ⊆ bernoulliClass Bool := hΘ ▸ linearClass_subset φ D
  have hk0 := toReal_klBer_irregular_pos
  have hv1 : Tendsto (fun n ↦ v n true) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_pi_nhds.1 hv true
  have hv2 : Tendsto (fun n ↦ v n false) atTop (𝓝 (2 / 5)) := by
    simpa using tendsto_pi_nhds.1 hv false
  -- the two bounds
  have hlo : Tendsto (fun n ↦ (klBer (v n false) (1 / 2 - min (ρ n / 2) (1 / 10) / 2)).toReal) atTop
      (𝓝 (klBer (2 / 5) (1 / 2)).toReal) := by
    refine tendsto_klBer_irregular hv2 ?_
    have h : Continuous fun r : ℝ ↦ 1 / 2 - min (r / 2) (1 / 10) / 2 := by fun_prop
    simpa [Function.comp_def] using (h.tendsto 0).comp hρ
  have hup : Tendsto (fun n ↦ (klBer (v n false) (1 / 2 - 3 / 2 * ρ n)).toReal) atTop
      (𝓝 (klBer (2 / 5) (1 / 2)).toReal) := by
    refine tendsto_klBer_irregular hv2 ?_
    have h := (hρ.const_mul (3 / 2)).const_sub (1 / 2)
    rwa [mul_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds.div hlo hk0.ne')
    (tendsto_const_nhds.div hup hk0.ne') ?_ ?_
  all_goals
    filter_upwards [hρ0, hvρ, hup.eventually_const_lt hk0, hlo.eventually_const_lt hk0,
      hρ.eventually_lt_const (show (0 : ℝ) < 1 / 100 by norm_num),
      hv2.eventually_lt_const (show (2 / 5 : ℝ) < 41 / 100 by norm_num),
      hv1.eventually_const_lt (show (49 / 100 : ℝ) < 1 / 2 by norm_num)]
      with n h0 hvn hku hkl hρn hv2n hv1n
    -- the constant allocation of the upper bound is feasible
    have hw : (fun b ↦ if b then 0 else 1 / (klBer (v n false) (1 / 2 - 3 / 2 * ρ n)).toReal) ∈
        BSP.feasible Θ (v n) true (ρ n) := by
      refine (mem_feasible_iff hsub).2 ⟨fun b ↦ ?_, by simp, fun l hl ↦ ?_⟩
      · split_ifs <;> positivity
      · have h := klBer_le_of_mem_localAlternatives_irregular hφ hD hΘ hvn (by linarith) hl
        rw [show (univ.erase true : Finset Bool) = {false} by decide, sum_singleton]
        simp only [Bool.false_eq_true, ite_false]
        rwa [one_div_mul_eq_div, one_le_div hku]
    have hgap (b : Bool) (hb : b ≠ true) : v n b < v n true := by
      rw [Bool.eq_false_of_not_eq_true hb]
      linarith
    obtain ⟨hmem, hmin, -⟩ := allocation_spec hsub hs hgap ⟨_, hw⟩
  · -- one localised alternative
    have hsn : min (ρ n / 2) (1 / 10) ∈ Set.Ioc (0 : ℝ) (1 / 10) :=
      ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩
    obtain ⟨l, hl, hbest, hl1, hl2⟩ := exists_mem_irregular hφ hD hΘ hsn
    have h := ((mem_feasible_iff hsub).1 hmem).2.2 l ⟨hl, by simp [hbest], by
      rw [hl1, abs_le]
      constructor <;> linarith [(abs_le.1 hvn).1, (abs_le.1 hvn).2, min_le_left (ρ n / 2) (1 / 10),
        hsn.1]⟩
    rw [show (univ.erase true : Finset Bool) = {false} by decide, sum_singleton, hl2] at h
    exact (div_le_iff₀ hkl).2 h
  · -- the objective is increasing in `η_2`
    have h := hmin hw
    simp only [Set.mem_ofPred_eq, BSP.objective,
      show (univ.erase true : Finset Bool) = {false} by decide, sum_singleton, Bool.false_eq_true,
      ite_false] at h
    have hd : 0 < v n true - v n false := sub_pos.2 (hgap false (by decide))
    exact le_of_mul_le_mul_right ((Real.rpow_le_rpow_iff (mul_nonneg (hmem.1 false) hd.le)
      (mul_nonneg (one_div_nonneg.2 hku.le) hd.le) (by linarith)).1 h) hd

end Irregular

/-- [INC-P012, Corollary `cor:linear`, the example in the text after it, the allocation] On the
class `Θ_lin` of the canonical features on the open triangle with vertices `(0.5, 0.5)`,
`(0.3, 0.48)`, `(0.8, 0.1)`, the instance `θ = (Ber(0.5), Ber(0.4))` has no confusing instance,
`C(θ) = 0`, and is not regular; the localised alternatives at the leader `1` are never empty for
`ρ > 0`; and `η_{σ,2}` is `0` at `(μ(θ), 0)` and tends to `1 / kl(0.4, 0.5) > 0` along every
sequence `(ϑ_n, ρ_n) → (μ(θ), 0)` with `ρ_n > 0` and `|ϑ_{n,1} - 0.5| ≤ ρ_n/2`. -/
theorem linear_irregular_allocation {q : unitInterval}
    (hq : (q : ℝ) = 2 / 5) {φ : Bool → EuclideanSpace ℝ (Fin 2)}
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]}))
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D) :
    (Function.Injective φ ∧ D.Nonempty ∧ IsOpen D ∧ Convex ℝ D ∧
      ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
    (Incognita.BatchedBandits.twoArmInstance q ∈ Θ ∧
      Bandits.bestArm (Incognita.BatchedBandits.twoArmInstance q) = true ∧
      Incognita.BatchedBandits.confusing Θ (Incognita.BatchedBandits.twoArmInstance q) = ∅ ∧
      Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) = 0 ∧
      ¬ Incognita.BatchedBandits.IsRegularIn Θ (Incognita.BatchedBandits.twoArmInstance q)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ l ∈ Θ, Bandits.bestArm l = false ∧
      ∀ b, Incognita.BatchedBandits.meanVec l b ∈ Set.Ioo (1 / 2 - δ) (1 / 2)) ∧
    (∀ (v : Bool → ℝ) (ρ : ℝ), 0 < ρ → |v true - 1 / 2| ≤ 1 / 2 * ρ →
      (Incognita.BatchedBandits.BSP.localAlternatives Θ v true ρ).Nonempty) ∧
    0 < 1 / (LMLExplore.klBer (2 / 5) (1 / 2)).toReal ∧
    ∀ σ : ℝ, 0 < σ →
      Incognita.BatchedBandits.BSP.allocation Θ σ
        (Incognita.BatchedBandits.meanVec (Incognita.BatchedBandits.twoArmInstance q)) true 0 = 0 ∧
      ∀ (v : ℕ → Bool → ℝ) (ρ : ℕ → ℝ),
        Filter.Tendsto v Filter.atTop
          (nhds (Incognita.BatchedBandits.meanVec (Incognita.BatchedBandits.twoArmInstance q))) →
        Filter.Tendsto ρ Filter.atTop (nhds 0) → (∀ n, 0 < ρ n) →
        (∀ n, |v n true - 1 / 2| ≤ 1 / 2 * ρ n) →
        Filter.Tendsto
          (fun n ↦ Incognita.BatchedBandits.BSP.allocation Θ σ (v n) true (ρ n) false)
          Filter.atTop (nhds (1 / (LMLExplore.klBer (2 / 5) (1 / 2)).toReal)) := by
  have hsub : Θ ⊆ bernoulliClass Bool := hΘ ▸ linearClass_subset φ D
  have hθ := twoArmInstance_mem_irregular hq hφ hD hΘ
  have hbest : bestArm (twoArmInstance q) = true := bestArm_of_lt_half (by rw [hq]; norm_num)
  have hm := meanVec_irregular hq
  have hloc (v : Bool → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hv : |v true - 1 / 2| ≤ 1 / 2 * ρ) :
      (BSP.localAlternatives Θ v true ρ).Nonempty := by
    have hs : min (ρ / 2) (1 / 10) ∈ Set.Ioc (0 : ℝ) (1 / 10) :=
      ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩
    obtain ⟨l, hl, hlb, hl1, -⟩ := exists_mem_irregular hφ hD hΘ hs
    refine ⟨l, hl, by simp [hlb], ?_⟩
    rw [hl1, abs_le]
    constructor <;> linarith [(abs_le.1 hv).1, (abs_le.1 hv).2, min_le_left (ρ / 2) (1 / 10), hs.1]
  have hnear (δ : ℝ) (hδ : 0 < δ) : ∃ l ∈ Θ, bestArm l = false ∧
      ∀ b, meanVec l b ∈ Set.Ioo (1 / 2 - δ) (1 / 2) := by
    have hs : min (δ / 2) (1 / 10) ∈ Set.Ioc (0 : ℝ) (1 / 10) :=
      ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩
    obtain ⟨l, hl, hlb, hl1, hl2⟩ := exists_mem_irregular hφ hD hΘ hs
    have h := min_le_left (δ / 2) (1 / 10)
    have h0 := hs.1
    refine ⟨l, hl, hlb, fun b ↦ ?_⟩
    cases b
    · rw [hl2]; constructor <;> linarith
    · rw [hl1]; constructor <;> linarith
  -- an instance with `m_1 = 1/2` has the optimal arm `1`
  have hconf : confusing Θ (twoArmInstance q) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun l hl ↦ ?_
    obtain ⟨hlΘ, hne, hl1⟩ := (mem_confusing_iff_meanVec hsub hθ).1 hl
    rw [hbest] at hne hl1
    have h := meanVec_of_mem_irregular hφ hD hΘ hlΘ hne
    simp only [hl1, hm, ite_true] at h
    exact (h.1.trans h.2).false
  refine ⟨⟨fun b c h ↦ ?_, ?_, hD ▸ isOpen_interior, hD ▸ (convex_convexHull ℝ _).interior,
    inner_mem_Ioo_irregular hφ hD⟩, ⟨hθ, hbest, hconf,
    structuredConstant_eq_zero_of_confusing_eq_empty hconf, fun hr ↦ ?_⟩, hnear, hloc,
    one_div_pos.2 toReal_klBer_irregular_pos, fun s hs ↦ ⟨?_, fun v ρ hv hρ hρ0 hvρ ↦
      tendsto_allocation_irregular hφ hD hΘ hs (hm ▸ hv) hρ (Eventually.of_forall hρ0)
        (Eventually.of_forall hvρ)⟩⟩
  · have h1 := inner_irregular hφ (φ b) b
    have h2 := inner_irregular hφ (φ b) c
    rw [← h, h1] at h2
    cases b <;> cases c <;> simp [hφ] at h2 ⊢
  · obtain ⟨β, hβ, -⟩ := (hΘ ▸ hθ : twoArmInstance q ∈ linearClass φ D).2
    exact ⟨β, hβ⟩
  · -- `(1/2, 1/2)` is a limit of means of instances with optimal arm `2`
    have h : (fun _ ↦ 1 / 2 : Bool → ℝ) ∈ closure (meanVec '' confusing Θ (twoArmInstance q)) := by
      refine hr ⟨Metric.mem_closure_iff.2 fun δ hδ ↦ ?_, ?_⟩
      · obtain ⟨l, hl, hlb, hlm⟩ := hnear δ hδ
        refine ⟨_, ⟨l, ⟨hl, by simp [hlb, hbest]⟩, rfl⟩, (dist_pi_lt_iff hδ).2 fun b ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(hlm b).1, (hlm b).2]
      · refine Eq.trans ?_ (iSup_meanVec_twoArmInstance q).symm
        rw [hq]
        norm_num
    simp [hconf] at h
  · rw [← hbest]
    exact allocation_eq_zero hsub hs (fun b hb ↦
      meanVec_lt_bestArm_of_mem_bernoulliClass (hsub hθ) hb)
      ((localAlternatives_zero_eq_confusing hsub hθ).trans hconf)

end Incognita.P012
