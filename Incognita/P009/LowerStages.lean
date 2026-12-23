/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Explosion
public import Incognita.P009.MixtureLocalized

/-! # P009, `thm:lower`: the two stages of the lower bounds

The parts of the proofs of [INC-P009, Theorem `thm:lower`] that do not depend on the budget of the
class: `B` is the cost left to a sub-optimal arm by the class bound at one round `t`.

* `mixture_lower_localized_count`: `lem:mixture`(ii) for the count of an arm of a learner.
* `klDiv_mul_count_le`: fact (F1), the "`-1`" of the class.
* `arm_one_cost_le`, `arm_two_cost_le`: (F1) on the instances with two useful arms.
* `ghosts_cost_le`: the cost of the ghosts, from `lem:ghosts` (for every `K ≥ 2`).
* `stage_one_prob`: stage 1, the probability that the arm `1` is abandoned on `ν_x`.
* `stage_two_le`: stage 2, `lem:explosion` with the budget `B - Γ`, against the class bound on `ν'`.

The lemmas `…_of_close` assume the class bound only on the instances whose two useful arms differ by
at most `w₀`, as part (iii) of the theorem needs.
-/

@[expose] public section

open MeasureTheory Learning Bandits Bandits.ArrayModel Set

open ProbabilityTheory (cgf integrableExpSet IsMarkovKernel)

namespace Incognita.P009

open StochasticBandits

/-- **`lem:mixture`(ii) for the counts of a bandit** [INC-P009, Lemmas `lem:mixture`(ii) and
`lem:stopping`]: `mixture_lower_localized` for `τ = N_k(T)`, `k` an arm of a learner, the instances
`θ t` having the parameter `t` at `k` and the same parameters at the other arms. -/
lemma mixture_lower_localized_count (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {ϑ u₀ u₁ L δ : ℝ} (hu₀ : 0 < u₀)
    (hu₀₁ : u₀ < u₁) (hL : 0 < L) (hδ : δ ∈ Icc 0 (u₀ / L))
    (hW : Icc (ϑ - 2 * u₁) (ϑ + δ) ⊆ interior (integrableExpSet id 𝔪)) {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - 2 * u₁) (ϑ + δ), vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Icc (ϑ - 2 * u₁) (ϑ + δ), iteratedDeriv 2 (cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2)) {r : ℝ} (hrv : vp / vm = r)
    (hLr : max (24 * r) 20 ≤ L) (hΛ : Real.log (u₁ / u₀) * √L ≤ Real.exp (L / (8 * r)))
    (hJ : 2 * ((⌊Real.logb 2 (4 * L ^ 2 / (vm * u₀ ^ 2))⌋₊ : ℝ) + 1) ≤ Real.exp (L / (64 * r)))
    (alg : Algorithm Unit α ℝ) (k : α) (T : ℕ) {θ : ℝ → α → ℝ} (hθk : ∀ t, θ t k = t)
    (hθ : ∀ t t', ∀ j ≠ k, θ t j = θ t' j)
    (hν : ∀ t ∈ Icc (ϑ - 2 * u₁) (ϑ + δ), IsMarkovKernel (expFamilyBandit 𝔪 (θ t)))
    (hH : ∀ u ∈ Icc u₀ u₁, ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (θ (ϑ - u)))],
      (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u)) (𝔪.expFamily id ϑ)).toReal *
        ∫ ω, (pullCount IT.action k T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (θ (ϑ - u))))) ≤ L)
    [IsMarkovKernel (expFamilyBandit 𝔪 (θ (ϑ + δ)))] :
    0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) *
        Real.exp (-(1.1 * (8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (64 * r))))) -
          Real.exp (-(L / (64 * r))) * Real.log L) * Real.log (u₁ / u₀) * √L * Real.exp (-L) ≤
      (trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (θ (ϑ + δ))))).real
        {ω | (pullCount IT.action k T ω : ℝ) ≤ 4 * L ^ 2 / (vm * u₀ ^ 2)} := by
  subst hrv
  have : Nonempty α := ⟨k⟩
  have hϑ : ϑ ∈ Icc (ϑ - 2 * u₁) (ϑ + δ) := ⟨by linarith, by linarith [hδ.1]⟩
  have hset := array_setting k hθk hθ hν hϑ
  have hmin : ∀ ω : ℕ → Round Unit α ℝ, min (pullCount IT.action k T ω) T =
      pullCount IT.action k T ω := fun ω ↦ min_eq_left (pullCount_le k T ω)
  have h := mixture_lower_localized 𝔪 h𝔪 (hW hϑ) hu₀ hu₀₁ hL hδ hW hvm hvmW hvpW hnst
    (fun t ↦ arrayMeasure (expFamilyBandit 𝔪 (θ t))) (fun t ht ↦ (hset t ht).1)
    (X := fun i ω ↦ ω.2 i k) (U := fun ω ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1))
    (fun i ↦ by fun_prop) (by fun_prop) (fun t ht ↦ (hset t ht).2.1)
    (fun t ht ↦ (hset t ht).2.2.1) (fun t ht ↦ (hset t ht).2.2.2.1)
    (fun t ht ↦ (hset t ht).2.2.2.2)
    (τ := fun ω ↦ ((min (pullCount (action alg) k T ω) T : ℕ) : ℕ∞))
    (measurableSet_truncated_count_le_array alg k T T)
    (fun u hu ↦ by
      have := hν (ϑ - u) ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hδ.1]⟩
      refine array_cost_le alg k T T _ ENNReal.toReal_nonneg ?_
      simp only [hmin]
      exact hH u hu)
    hLr hΛ hJ
  have h' := le_measureReal_of_array alg k T T _ (by positivity) h
  simpa only [hmin] using h'

/-- **Fact (F1)** of [INC-P009, Appendix `sec:pf-lower`], the "`-1`" of the class: on an instance
with parameters in a segment where `ψ'' ≤ v₊`, if `𝒦_a (N - 1) ≤ Y` and `θ⋆ - θ_a ≤ w₀`, then
`I(θ_a, θ⋆) N ≤ Y + v₊ w₀² / 2`. -/
lemma klDiv_mul_count_le {𝔪 : Measure ℝ} (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {a b vm vp w₀ : ℝ}
    (hJ : Icc a b ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc a b) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc a b) = vp)
    {α : Type*} [Finite α] {θ : α → ℝ} (hθ : ∀ k, θ k ∈ Icc a b) {i : α} {s t N Y : ℝ}
    (hs : θ i = s) (ht : (⨆ k, θ k) = t) (hst : t - s ≤ w₀)
    (h : (expFamilyKinf 𝔪 θ i).toReal * (N - 1) ≤ Y) :
    (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal * N ≤
      Y + vp * w₀ ^ 2 / 2 := by
  have : Nonempty α := ⟨i⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := θ)
  have htJ : t ∈ Icc a b := by rw [← ht, ← hj]; exact hθ j
  have hsJ : s ∈ Icc a b := hs ▸ hθ i
  have hle : s ≤ t := by rw [← hs, ← ht]; exact le_ciSup (finite_range θ).bddAbove i
  rw [expFamilyKinf_eq_klDiv h𝔪 (hJ (hθ i)) (by rw [ht]; exact hJ htJ), hs, ht] at h
  obtain ⟨hvm0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (hsJ.1.trans hsJ.2) hJ hvm hvp
  have h1 := (hquad s hsJ t htJ).2
  have h2 := iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp hsJ
  have h3 : vp * (t - s) ^ 2 / 2 ≤ vp * w₀ ^ 2 / 2 := by
    have : (0 : ℝ) ≤ vp := hvm0.le.trans (h2.1.trans h2.2)
    have : 0 ≤ t - s := by linarith
    gcongr
  linarith

/-- The parameters of an instance `(y, z, ϑ₀ - 4w₀, …)` are in the segment. -/
lemma instance_mem_segment {α : Type*} [DecidableEq α] {i₁ i₂ : α} {ϑ₀ w₀ : ℝ} (hw₀ : 0 < w₀)
    {y z : ℝ} (hy : y ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) (hz : z ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀))
    (k : α) : (if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀) ∈
      Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := by
  split_ifs
  exacts [hy, hz, ⟨le_rfl, by linarith⟩]

section Segment

variable {𝔪 : Measure ℝ} [SigmaFinite 𝔪] [NeZero 𝔪] {ϑ₀ w₀ vm vp : ℝ}
  {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {i₁ i₂ : α}

variable (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (hw₀ : 0 < w₀)
  (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
  (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)

include h𝔪 hw₀ hvm hvp

omit [SigmaFinite 𝔪] [NeZero 𝔪] in
/-- `arm_two_cost_le` when the class bound is assumed only on the instances whose arms `i₁` and `i₂`
differ by at most `w₀`, as in [INC-P009, Theorem `thm:lower`(iii)]. -/
lemma arm_two_cost_le_of_close (hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ interior (integrableExpSet id 𝔪))
    [Finite α] (hi : i₁ ≠ i₂) {t : ℕ} (alg : Algorithm Unit α ℝ) {B : ℝ}
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      |θ i₁ - θ i₂| ≤ w₀ →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    {y z : ℝ} (hz : ϑ₀ - 4 * w₀ ≤ z) (hzy : z < y) (hyz : y - z ≤ w₀) (hy : y ≤ ϑ₀ + w₀) :
    let ν := expFamilyBandit 𝔪 fun k ↦ if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀
    ∀ [IsMarkovKernel ν], (InformationTheory.klDiv (𝔪.expFamily id z) (𝔪.expFamily id y)).toReal *
      ∫ ω, (pullCount IT.action i₂ t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤ B := by
  intro ν _
  have hθ : ∀ k, (if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀) ∈
      Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) :=
    instance_mem_segment hw₀ ⟨by linarith, hy⟩ ⟨hz, by linarith⟩
  have hsup : (⨆ k, if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀) = y := by
    rw [iSup_ite_ite_eq_max hi (by linarith), max_eq_left hzy.le]
  have h := klDiv_mul_count_le h𝔪 hJ hvm hvp hθ (i := i₂) (s := z) (by simp [hi.symm]) hsup hyz
    (hcl _ hθ (by simpa [hi.symm, abs_of_pos (sub_pos.2 hzy)] using hyz) i₂
      (by rw [hsup]; simpa [hi.symm] using hzy))
  rwa [sub_add_cancel] at h

omit [SigmaFinite 𝔪] [NeZero 𝔪] in
/-- (F1) for the arm `2` of the instance `(y, z, ϑ₀ - 4w₀, …)`, `z < y ≤ z + w₀` [INC-P009, proof of
Theorem `thm:lower`(i), Step 0]. -/
lemma arm_two_cost_le (hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ interior (integrableExpSet id 𝔪))
    [Finite α] (hi : i₁ ≠ i₂) {t : ℕ} (alg : Algorithm Unit α ℝ) {B : ℝ}
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    {y z : ℝ} (hz : ϑ₀ - 4 * w₀ ≤ z) (hzy : z < y) (hyz : y - z ≤ w₀) (hy : y ≤ ϑ₀ + w₀) :
    let ν := expFamilyBandit 𝔪 fun k ↦ if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀
    ∀ [IsMarkovKernel ν], (InformationTheory.klDiv (𝔪.expFamily id z) (𝔪.expFamily id y)).toReal *
      ∫ ω, (pullCount IT.action i₂ t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤ B :=
  arm_two_cost_le_of_close h𝔪 hw₀ hvm hvp hJ hi alg (fun θ hθ _ _ ↦ hcl θ hθ) hz hzy hyz hy

omit [SigmaFinite 𝔪] [NeZero 𝔪] in
/-- `arm_one_cost_le` when the class bound is assumed only on the instances whose arms `i₁` and `i₂`
differ by at most `w₀`. -/
lemma arm_one_cost_le_of_close (hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ interior (integrableExpSet id 𝔪))
    [Finite α] (hi : i₁ ≠ i₂) {t : ℕ} (alg : Algorithm Unit α ℝ) {B : ℝ}
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      |θ i₁ - θ i₂| ≤ w₀ →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    {y z : ℝ} (hy : ϑ₀ - 4 * w₀ < y) (hyz : y < z) (hzy : z - y ≤ w₀) (hz : z ≤ ϑ₀ + w₀) :
    let ν := expFamilyBandit 𝔪 fun k ↦ if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀
    ∀ [IsMarkovKernel ν], (InformationTheory.klDiv (𝔪.expFamily id y) (𝔪.expFamily id z)).toReal *
      ∫ ω, (pullCount IT.action i₁ t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤ B := by
  intro ν _
  have hθ : ∀ k, (if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀) ∈
      Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) :=
    instance_mem_segment hw₀ ⟨hy.le, by linarith⟩ ⟨by linarith, hz⟩
  have hsup : (⨆ k, if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀) = z := by
    rw [iSup_ite_ite_eq_max hi hy, max_eq_right hyz.le]
  have h := klDiv_mul_count_le h𝔪 hJ hvm hvp hθ (i := i₁) (s := y) (by simp) hsup hzy
    (hcl _ hθ (by simpa [hi.symm, abs_sub_comm y, abs_of_pos (sub_pos.2 hyz)] using hzy) i₁
      (by rw [hsup]; simpa using hyz))
  rwa [sub_add_cancel] at h

omit [SigmaFinite 𝔪] [NeZero 𝔪] in
/-- (F1) for the arm `1` of the instance `(y, z, ϑ₀ - 4w₀, …)`, `y < z ≤ y + w₀` [INC-P009, proof of
Theorem `thm:lower`(i), Step 0]. -/
lemma arm_one_cost_le (hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ interior (integrableExpSet id 𝔪))
    [Finite α] (hi : i₁ ≠ i₂) {t : ℕ} (alg : Algorithm Unit α ℝ) {B : ℝ}
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    {y z : ℝ} (hy : ϑ₀ - 4 * w₀ < y) (hyz : y < z) (hzy : z - y ≤ w₀) (hz : z ≤ ϑ₀ + w₀) :
    let ν := expFamilyBandit 𝔪 fun k ↦ if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀
    ∀ [IsMarkovKernel ν], (InformationTheory.klDiv (𝔪.expFamily id y) (𝔪.expFamily id z)).toReal *
      ∫ ω, (pullCount IT.action i₁ t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤ B :=
  arm_one_cost_le_of_close h𝔪 hw₀ hvm hvp hJ hi alg (fun θ hθ _ _ ↦ hcl θ hθ) hy hyz hzy hz

/-- `ghosts_cost_le` when the class bound is assumed only on the instances whose arms `i₁` and `i₂`
differ by at most `w₀`. -/
lemma ghosts_cost_le_of_close {A : Set ℝ} (hA : IsParameterSet 𝔪 A)
    (hseg : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    [Fintype α] (hi : i₁ ≠ i₂) {T t : ℕ} (hT : 3 ≤ T) (ht : t ≤ T) (alg : Algorithm Unit α ℝ)
    {Y : ℝ} (hY : Y ≤ Real.log T)
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      |θ i₁ - θ i₂| ≤ w₀ →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤ Y) :
    let δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2)
    let Kbar := ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + vp / vm / (36 * Real.exp 2))
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let inst : ℝ → α → ℝ := fun y k ↦ if k = i₁ then ϑ₀ else if k = i₂ then y else ϑ₀ - 4 * w₀
    let G : (ℕ → Round Unit α ℝ) → ℝ :=
      fun ω ↦ ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j t ω : ℝ)
    (∀ x ∈ Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T)),
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (inst (ϑ₀ - x)))], I (ϑ₀ - x) ϑ₀ * ∫ ω, G ω
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (inst (ϑ₀ - x))))) ≤
          Kbar / Real.log T) ∧
    ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (inst (ϑ₀ + δ')))], I ϑ₀ (ϑ₀ + δ') * ∫ ω, G ω
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (inst (ϑ₀ + δ'))))) ≤
        Kbar / Real.log T ^ 3 := by
  intro δ' Kbar I inst G
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.exp_one_lt_d9]
  rcases (Finset.card_pair hi ▸ Finset.card_le_univ {i₁, i₂} : 2 ≤ Fintype.card α).eq_or_lt with
    hK | hK
  · -- `K = 2`: no ghost
    have hKb : Kbar = 0 := by simp [Kbar, ← hK]
    have huniv : ({i₁, i₂} : Finset α) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hi, hK])
    have hG : ∀ ω, G ω = 0 := fun ω ↦ by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h1 : j ∈ ({i₁, i₂} : Finset α) := huniv ▸ Finset.mem_univ j
      have h2 := (Finset.mem_filter.1 hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      tauto
    simp [hKb, hG]
  · obtain ⟨h1, h2, h3, -⟩ := ghosts 𝔪 h𝔪 hA hw₀ hseg hvm hvp hK hi hT alg ht
    have hδ0 : 0 ≤ δ' := by positivity
    have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hE2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
    have hδw : δ' ≤ w₀ := div_le_self hw₀.le (by nlinarith [one_le_pow₀ hL (n := 2)])
    have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
    -- the ghosts of an instance `(ϑ₀, z)` satisfy the class bound
    have key : ∀ z ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀), |ϑ₀ - z| ≤ w₀ →
        ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (inst z))], ∀ j, j ≠ i₁ → j ≠ i₂ →
          (expFamilyKinf 𝔪 (inst z) j).toReal * (∫ ω, (pullCount IT.action j t ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (inst z)))) - 1) ≤
              Real.log T := by
      intro z hz hzw _ j hj1 hj2
      refine (hcl (inst z) (instance_mem_segment hw₀ hϑ hz)
        (by simpa [inst, hi.symm] using hzw) j ?_).trans hY
      rw [iSup_ite_ite_eq_max hi (by linarith)]
      simp only [inst, hj1, hj2, ite_false]
      exact lt_max_of_lt_left (by linarith)
    refine ⟨fun x hx _ ↦ ?_, ?_⟩
    · have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      have hxw : x ≤ w₀ := hx.2.trans (div_le_self hw₀.le (by nlinarith))
      have h4 := (h1 ϑ₀ (ϑ₀ - x) (Or.inl ⟨x, hx, Or.inl rfl⟩)).2.2.2.1
        (key (ϑ₀ - x) ⟨by linarith, by linarith⟩ (by rw [abs_le]; constructor <;> linarith))
      exact (mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg).trans (h2 x hx)
    · intro _
      have h4 := (h1 ϑ₀ (ϑ₀ + δ') (Or.inr rfl)).2.2.2.1
        (key (ϑ₀ + δ') ⟨by linarith, by linarith⟩ (by rw [abs_le]; constructor <;> linarith))
      exact (mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg).trans h3

/-- **The cost of the ghosts** [INC-P009, Lemma `lem:ghosts`(ii), (iii)], for every `K ≥ 2`: under
the class bound at the round `t`, with a right side at most `log T`, the ghosts cost at most
`K̄ / log T` on `ν_x` and `K̄ / (log T)³` on `ν'`. -/
lemma ghosts_cost_le {A : Set ℝ} (hA : IsParameterSet 𝔪 A)
    (hseg : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    [Fintype α] (hi : i₁ ≠ i₂) {T t : ℕ} (hT : 3 ≤ T) (ht : t ≤ T) (alg : Algorithm Unit α ℝ)
    {Y : ℝ} (hY : Y ≤ Real.log T)
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤ Y) :
    let δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2)
    let Kbar := ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + vp / vm / (36 * Real.exp 2))
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let inst : ℝ → α → ℝ := fun y k ↦ if k = i₁ then ϑ₀ else if k = i₂ then y else ϑ₀ - 4 * w₀
    let G : (ℕ → Round Unit α ℝ) → ℝ :=
      fun ω ↦ ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j t ω : ℝ)
    (∀ x ∈ Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T)),
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (inst (ϑ₀ - x)))], I (ϑ₀ - x) ϑ₀ * ∫ ω, G ω
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (inst (ϑ₀ - x))))) ≤
          Kbar / Real.log T) ∧
    ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (inst (ϑ₀ + δ')))], I ϑ₀ (ϑ₀ + δ') * ∫ ω, G ω
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (inst (ϑ₀ + δ'))))) ≤
        Kbar / Real.log T ^ 3 :=
  ghosts_cost_le_of_close h𝔪 hw₀ hvm hvp hA hseg hi hT ht alg hY fun θ hθ _ _ ↦ hcl θ hθ

/-- **Stage 1** [INC-P009, proof of Theorem `thm:lower`(i), Steps 1a and 1b]: if the arm `1` has a
cost at most `B ∈ [L / 4, L]` on the instances `ν_{x,u}`, then on `ν_x` it is pulled at most `n₁`
times with probability at least `(c'_E(r) / 2) √B e^{-B}`. The hypotheses on `L` are the conditions
(C0) and (C1) of the paper. -/
lemma stage_one_prob (hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ interior (integrableExpSet id 𝔪))
    [Finite α] (alg : Algorithm Unit α ℝ) (t : ℕ) {r L B x : ℝ} (hr : vp / vm = r)
    (hx : x ∈ Icc (w₀ / (2 * Real.exp 2 * L)) (w₀ / (2 * Real.exp 1 * L)))
    (hL : 96 * r ≤ L)
    (hlr : sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤ L / 4)
    (hn₁ : 16 * Real.exp 2 ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))
    (hJn : 2 * ((⌊Real.logb 2 (4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) ≤
      Real.exp (L / (256 * r)))
    (hC1 : 1.1 * (8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (256 * r)))) +
      Real.exp (-(L / (256 * r))) * Real.log L ≤ Real.log 2)
    (hB1 : L / 4 ≤ B) (hB2 : B ≤ L)
    (hH : ∀ u ∈ Icc (2 * x * L) w₀,
      let ν := expFamilyBandit 𝔪 fun k ↦
        if k = i₁ then ϑ₀ - x - u else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀
      ∀ [IsMarkovKernel ν],
        (InformationTheory.klDiv (𝔪.expFamily id (ϑ₀ - x - u)) (𝔪.expFamily id (ϑ₀ - x))).toReal *
          ∫ ω, (pullCount IT.action i₁ t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤ B) :
    let ν := expFamilyBandit 𝔪 fun k ↦
      if k = i₁ then ϑ₀ else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀
    ∀ [IsMarkovKernel ν],
      0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) / 2 * √B *
          Real.exp (-B) ≤
        (trajMeasure alg (Environment.bandit ν)).real
          {ω | (pullCount IT.action i₁ t ω : ℝ) ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2)} := by
  intro ν hνm
  have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  have hψ := fun t (ht : t ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) ↦
    iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp ht
  obtain ⟨hvm0, -⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (hϑ.1.trans hϑ.2) hJ hvm hvp
  have hr1 : 1 ≤ r := hr ▸ (one_le_div hvm0).2 ((hψ ϑ₀ hϑ).1.trans (hψ ϑ₀ hϑ).2)
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h21 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hE1 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hE2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  -- the range `u₀ = 2 x L ∈ [w₀ / e², w₀ / e]`
  have hu1 : w₀ / Real.exp 2 ≤ 2 * x * L := by
    have := mul_le_mul_of_nonneg_right hx.1 (by positivity : 0 ≤ 2 * L)
    calc w₀ / Real.exp 2 = w₀ / (2 * Real.exp 2 * L) * (2 * L) := by field_simp
      _ ≤ 2 * x * L := by linarith
  have hu2 : 2 * x * L ≤ w₀ / Real.exp 1 := by
    have := mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ 2 * L)
    calc 2 * x * L ≤ w₀ / (2 * Real.exp 1 * L) * (2 * L) := by linarith
      _ = w₀ / Real.exp 1 := by field_simp
  have hu0 : 0 < 2 * x * L := by positivity
  have hu3 : w₀ / Real.exp 1 ≤ w₀ / 2 := by gcongr
  have hxu : x ≤ 2 * x * L := by nlinarith
  have hlog1 : 1 ≤ Real.log (w₀ / (2 * x * L)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hu0]
    rw [le_div_iff₀ (Real.exp_pos 1)] at hu2
    linarith
  have hlog2 : Real.log (w₀ / (2 * x * L)) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hu0]
    rw [div_le_iff₀ (Real.exp_pos 2)] at hu1
    linarith
  -- the threshold `n* ∈ [1, n₁]`
  have hnle : 4 * B ^ 2 / (vm * (2 * x * L) ^ 2) ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2) := by
    calc 4 * B ^ 2 / (vm * (2 * x * L) ^ 2) ≤ 4 * L ^ 2 / (vm * (w₀ / Real.exp 2) ^ 2) := by gcongr
      _ = _ := by rw [h4]; field_simp
  have hn1 : 1 ≤ 4 * B ^ 2 / (vm * (2 * x * L) ^ 2) := by
    calc (1 : ℝ) = 16 * Real.exp 2 / (16 * Real.exp 2) := by field_simp
      _ ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2) / (16 * Real.exp 2) := by gcongr
      _ = 4 * (L / 4) ^ 2 / (vm * (w₀ / Real.exp 1) ^ 2) := by
        rw [h4, h21]; field_simp; norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hB4, hBexp⟩ := le_and_two_mul_sqrt_le_of_sInf_le (by linarith) (hlr.trans hB1)
  have hexpB : L / (256 * r) ≤ B / (64 * r) := by
    calc L / (256 * r) = L / 4 / (64 * r) := by field_simp; norm_num
      _ ≤ B / (64 * r) := by gcongr
  have hB1' : 1 ≤ B := by linarith
  -- the instances: the parameter of the arm `1` varies
  let θ : ℝ → α → ℝ := fun y k ↦ if k = i₁ then y else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀
  have hxmem : ϑ₀ - x ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  have hWseg : Icc (ϑ₀ - x - 2 * w₀) (ϑ₀ - x + x) ⊆ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hθ1 : IsMarkovKernel (expFamilyBandit 𝔪 (θ (ϑ₀ - x + x))) := by
    rw [sub_add_cancel]; exact hνm
  have hmix := mixture_lower_localized_count 𝔪 h𝔪 (ϑ := ϑ₀ - x) (u₀ := 2 * x * L) (u₁ := w₀)
    (L := B) (δ := x) hu0 (by linarith) hB0
    ⟨hx0.le, by rw [le_div_iff₀ hB0]; nlinarith⟩ (hWseg.trans hJ) hvm0
    (fun t ht ↦ (hψ t (hWseg ht)).1) (fun t ht ↦ (hψ t (hWseg ht)).2) hn1 hr
    (max_le (by linarith) (by linarith))
    ((mul_le_mul_of_nonneg_right hlog2 (Real.sqrt_nonneg B)).trans hBexp)
    (by
      calc 2 * ((⌊Real.logb 2 (4 * B ^ 2 / (vm * (2 * x * L) ^ 2))⌋₊ : ℝ) + 1)
          ≤ 2 * ((⌊Real.logb 2 (4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) := by
            gcongr
            exact one_lt_two
        _ ≤ Real.exp (L / (256 * r)) := hJn
        _ ≤ Real.exp (B / (64 * r)) := Real.exp_le_exp.2 hexpB)
    alg i₁ t (θ := θ) (fun y ↦ by simp [θ]) (fun y y' j hj ↦ by simp [θ, hj])
    (fun y hy ↦ isMarkovKernel_expFamilyBandit fun k ↦
      interior_subset (hJ (instance_mem_segment hw₀ (hWseg hy) hxmem k)))
    (fun u hu _ ↦ hH u hu)
  -- the exponential factor is at least `1/2`
  have hfac : 1 / 2 ≤ Real.exp (-(1.1 * (8 * r * (B / (16 * r) + 2) *
      Real.exp (-(B / (64 * r))))) - Real.exp (-(B / (64 * r))) * Real.log B) := by
    rw [show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div], Real.exp_le_exp]
    have h1 : 8 * r * (B / (16 * r) + 2) * Real.exp (-(B / (64 * r))) ≤
        8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (256 * r))) := by gcongr
    have h2 : Real.exp (-(B / (64 * r))) * Real.log B ≤
        Real.exp (-(L / (256 * r))) * Real.log L := by
      have := Real.log_nonneg hB1'
      gcongr
    linarith
  have hθν : expFamilyBandit 𝔪 (θ (ϑ₀ - x + x)) = ν := by rw [sub_add_cancel]
  simp only [hθν] at hmix
  refine le_trans ?_ (hmix.trans (measureReal_mono fun ω hω ↦ hω.trans hnle))
  set cE := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) with hcE
  have hcE0 : 0 ≤ cE := by positivity
  calc cE / 2 * √B * Real.exp (-B) = cE * (1 / 2) * 1 * √B * Real.exp (-B) := by ring
    _ ≤ _ := by gcongr

/-- `stage_two_le` when the class bound is assumed only on the instances whose arms `i₁` and `i₂`
differ by at most `w₀`. -/
lemma stage_two_le_of_close {A : Set ℝ} (hA : IsParameterSet 𝔪 A)
    (hseg : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    [Fintype α] (hi : i₁ ≠ i₂) {T : ℕ} (hT : 3 ≤ T) (alg : Algorithm Unit α ℝ)
    {B Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hB : B ≤ Real.log T - 1)
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      |θ i₁ - θ i₂| ≤ w₀ →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    (E : ℝ → Set (ℕ → Round Unit α ℝ)) :
    let r := vp / vm
    let XT := Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T))
    let n₂ : ℝ := 16 * Real.exp 4 * Real.log T ^ 4 / (vm * w₀ ^ 2)
    let cE := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) * Real.exp (-(5 * r)) / √r
    let cX := vm * w₀ ^ 2 * cE / (64 * √2 * Real.exp 4)
    let Kbar := ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2))
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let ν : ℝ → ProbabilityTheory.Kernel α ℝ := fun y ↦ expFamilyBandit 𝔪 fun k ↦
      if k = i₁ then ϑ₀ else if k = i₂ then y else ϑ₀ - 4 * w₀
    sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤
      Real.log T / 2 → 1 ≤ 4 * Real.exp 4 * Real.log T ^ 2 / (vm * w₀ ^ 2) → n₂ + 1 ≤ T / 2 →
    (∀ x ∈ XT, MeasurableSet (E x)) →
    (∀ x ∈ XT, ∀ [IsMarkovKernel (ν (ϑ₀ - x))], Γ ≤ I (ϑ₀ - x) ϑ₀ *
      ∫ ω in E x, (pullCount IT.action i₂ T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (ν (ϑ₀ - x))))) →
    (∀ x ∈ XT, ∀ [IsMarkovKernel (ν (ϑ₀ - x))], I (ϑ₀ - x) ϑ₀ * (⌊n₂⌋₊ + 1) *
      (trajMeasure alg (Environment.bandit (ν (ϑ₀ - x)))).real (E x) ≤ 1) →
    cX / (16 * Real.exp 4 * ((⌊Real.logb 2 n₂⌋₊ : ℝ) + 1) ^ 4) * Real.log T ^ (-7 / 2 : ℝ) *
        min (T * Real.exp (-(B - Γ) - 1)) √(T : ℝ) ≤ B + Kbar / Real.log T ^ 3 := by
  intro r XT n₂ cE cX Kbar I ν hlr hn₁ hn₂ hEm hΓ hX2
  have : Nontrivial α := ⟨i₁, i₂, hi⟩
  have hJ := hseg.trans hA.subset_interior
  have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  obtain ⟨hvm0, -⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (hϑ.1.trans hϑ.2) hJ hvm hvp
  have hvp0 : 0 ≤ vp := by
    have := iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp hϑ
    exact hvm0.le.trans (this.1.trans this.2)
  have hι : 0 ≤ vp * w₀ ^ 2 / 2 := by positivity
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.exp_one_lt_d9]
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hE2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
  set δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hδw : δ' ≤ w₀ := div_le_self hw₀.le (by nlinarith [one_le_pow₀ hL (n := 2)])
  have hδJ : ϑ₀ + δ' ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  have hν' : IsMarkovKernel (ν (ϑ₀ + δ')) := isMarkovKernel_expFamilyBandit fun k ↦
    interior_subset (hJ (instance_mem_segment hw₀ hϑ hδJ k))
  have hexp := explosion 𝔪 h𝔪 hA hw₀ hseg hvm hvp hi hT alg (lam := B - Γ) (by linarith) E
    hlr hn₁ hn₂ hEm (fun x hx _ ↦ by
      -- the budget left to the arm `2` on `ν_x`
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hxw : x ≤ w₀ := hx.2.trans (div_le_self hw₀.le (by nlinarith))
      have h1 := arm_two_cost_le_of_close h𝔪 hw₀ hvm hvp hJ hi alg hcl (y := ϑ₀) (z := ϑ₀ - x)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have h2 := hΓ x hx
      have h3 := integral_add_compl (hEm x hx) (integrable_pullCount
        (P := trajMeasure alg (Environment.bandit (ν (ϑ₀ - x)))) IT.measurable_action i₂ T)
      rw [← h3, mul_add] at h1
      linarith) hX2
  -- the class bound on `ν'`
  have h1 := arm_one_cost_le_of_close h𝔪 hw₀ hvm hvp hJ hi alg hcl (y := ϑ₀) (z := ϑ₀ + δ')
    (by linarith) (by linarith) (by linarith) hδJ.2
  have h2 := (ghosts_cost_le_of_close h𝔪 hw₀ hvm hvp hA hseg hi hT le_rfl alg (by linarith) hcl).2
  exact (sub_le_iff_le_add.1 hexp).trans (add_le_add h1 h2)

/-- **Stage 2** [INC-P009, proof of Theorem `thm:lower`(i), Steps 2 and 3]: under the class bound at
the horizon `T`, which leaves the budget `B ≤ log T - 1` to a sub-optimal arm, if the events `E_x`
cost at least `Γ ≥ 0` to the arm `2` on `ν_x`, then `lem:explosion` with the budget `B - Γ` bounds
the cost of the arm `1` on `ν'` below, and the class bound bounds it above. -/
lemma stage_two_le {A : Set ℝ} (hA : IsParameterSet 𝔪 A)
    (hseg : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    [Fintype α] (hi : i₁ ≠ i₂) {T : ℕ} (hT : 3 ≤ T) (alg : Algorithm Unit α ℝ)
    {B Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hB : B ≤ Real.log T - 1)
    (hcl : ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B - vp * w₀ ^ 2 / 2)
    (E : ℝ → Set (ℕ → Round Unit α ℝ)) :
    let r := vp / vm
    let XT := Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T))
    let n₂ : ℝ := 16 * Real.exp 4 * Real.log T ^ 4 / (vm * w₀ ^ 2)
    let cE := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) * Real.exp (-(5 * r)) / √r
    let cX := vm * w₀ ^ 2 * cE / (64 * √2 * Real.exp 4)
    let Kbar := ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2))
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let ν : ℝ → ProbabilityTheory.Kernel α ℝ := fun y ↦ expFamilyBandit 𝔪 fun k ↦
      if k = i₁ then ϑ₀ else if k = i₂ then y else ϑ₀ - 4 * w₀
    sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤
      Real.log T / 2 → 1 ≤ 4 * Real.exp 4 * Real.log T ^ 2 / (vm * w₀ ^ 2) → n₂ + 1 ≤ T / 2 →
    (∀ x ∈ XT, MeasurableSet (E x)) →
    (∀ x ∈ XT, ∀ [IsMarkovKernel (ν (ϑ₀ - x))], Γ ≤ I (ϑ₀ - x) ϑ₀ *
      ∫ ω in E x, (pullCount IT.action i₂ T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (ν (ϑ₀ - x))))) →
    (∀ x ∈ XT, ∀ [IsMarkovKernel (ν (ϑ₀ - x))], I (ϑ₀ - x) ϑ₀ * (⌊n₂⌋₊ + 1) *
      (trajMeasure alg (Environment.bandit (ν (ϑ₀ - x)))).real (E x) ≤ 1) →
    cX / (16 * Real.exp 4 * ((⌊Real.logb 2 n₂⌋₊ : ℝ) + 1) ^ 4) * Real.log T ^ (-7 / 2 : ℝ) *
        min (T * Real.exp (-(B - Γ) - 1)) √(T : ℝ) ≤ B + Kbar / Real.log T ^ 3 :=
  stage_two_le_of_close h𝔪 hw₀ hvm hvp hA hseg hi hT alg hΓ0 hB (fun θ hθ _ _ ↦ hcl θ hθ) E

end Segment

end Incognita.P009
