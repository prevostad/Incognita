/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.RandomizedStacks
public import Incognita.P009.RobbinsMixture
public import LMLExplore.Bandits.LaiRobbins

/-! # P009, `lem:ghosts`: the ghost arms

Proof of the frozen statement `ghosts` [INC-P009, Lemma `lem:ghosts`], with exactly its type.

* `expFamilyKinf_eq_klDiv`: `𝒦_a = I(θ_a, θ⋆)` when `θ_a` and `θ⋆` are in the interior of the
  natural parameters.
* `IsParameterSet.subset_interior`: a parameter set lies in that interior.
* `sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc`: on a segment `[a, b]` of that interior, the
  minimum `v₋` of `ψ''` is positive and `v₋ (t - s)² / 2 ≤ I(s, t) ≤ v₊ (t - s)² / 2` (the paper's
  (`eq:quad`)).
* `iSup_ite_ite_eq_max`: the best parameter of an instance `(y, z, c, …, c)` with `c < y, z`.
* `ghost_budget_le`: the arithmetic of (iii).

The law of the stacks of the ghosts is `hasLaw_rewardByCount_subtype` (`RandomizedStacks.lean`).
-/

@[expose] public section

open MeasureTheory Learning Bandits Set

namespace Incognita.P009

open StochasticBandits

section Family

open ProbabilityTheory InformationTheory

/-- A parameter set lies in the interior of the natural parameters. -/
lemma _root_.Incognita.StochasticBandits.IsParameterSet.subset_interior {𝔪 : Measure ℝ}
    {A : Set ℝ} (hA : IsParameterSet 𝔪 A) : A ⊆ interior (integrableExpSet id 𝔪) := by
  rcases hA with ⟨a₁, a₂, -, rfl, h⟩ | ⟨rfl, rfl⟩
  · exact h
  · simp [integrableExpSet_id_gaussianReal]

/-- `𝒦_a = I(θ_a, θ⋆)`: the infimum of `expFamilyKinf` is the divergence to the law of the best
arm, when `θ_a` and `θ⋆` are in the interior of the natural parameters. -/
lemma expFamilyKinf_eq_klDiv {𝔪 : Measure ℝ} (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {α : Type*} [Finite α] {θ : α → ℝ} {a : α} (ha : θ a ∈ interior (integrableExpSet id 𝔪))
    (hs : (⨆ k, θ k) ∈ interior (integrableExpSet id 𝔪)) :
    expFamilyKinf 𝔪 θ a = klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id (⨆ k, θ k)) := by
  have hle : θ a ≤ ⨆ k, θ k := le_ciSup (finite_range θ).bddAbove a
  have h := LMLExplore.Bandits.dInf_image_expFamily h𝔪 (Measure.deriv_cgf_mem_expFamilyMeans ha)
    (Measure.deriv_cgf_mem_expFamilyMeans hs) (monotoneOn_deriv_cgf ha hs hle)
  rw [← Measure.klDiv_expFamily_natParam (Measure.deriv_cgf_mem_expFamilyMeans ha)
    (Measure.deriv_cgf_mem_expFamilyMeans hs), Measure.natParam_deriv_cgf h𝔪 ha,
    Measure.natParam_deriv_cgf h𝔪 hs] at h
  rw [expFamilyKinf, ← h]
  congr 1
  exact Measure.integral_expFamily hs

/-- The quadratic bounds of the divergence on a segment [INC-P009, (`eq:quad`)]: with `v₋` and
`v₊` the minimum and the maximum of `ψ''` on `[a, b]`, `v₋ > 0` and
`v₋ (t - s)² / 2 ≤ I(s, t) ≤ v₊ (t - s)² / 2` for `s, t ∈ [a, b]`. -/
lemma sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc {𝔪 : Measure ℝ}
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {a b vm vp : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc a b) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc a b) = vp) :
    0 < vm ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal ∈
        Icc (vm * (t - s) ^ 2 / 2) (vp * (t - s) ^ 2 / 2) := by
  have han : AnalyticOnNhd ℝ (cgf id 𝔪) (Icc a b) := analyticOnNhd_cgf.mono hJ
  have hcomp : IsCompact (iteratedDeriv 2 (cgf id 𝔪) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (han.iterated_deriv 2 |>.continuousOn.congr fun x _ ↦ by
      rw [iteratedDeriv_eq_iterate])
  constructor
  · obtain ⟨u, hu, hu'⟩ := hcomp.sInf_mem ((nonempty_Icc.2 hab).image _)
    rw [← hvm, ← hu']
    exact iteratedDeriv_two_cgf_pos h𝔪 (hJ hu)
  · intro s hs t ht
    rw [Measure.toReal_klDiv_expFamily (hJ hs) (interior_subset (hJ ht))]
    exact sub_sub_deriv_mul_le han
      (fun u hu ↦ hvm ▸ csInf_le hcomp.bddBelow (mem_image_of_mem _ hu))
      (fun u hu ↦ hvp ▸ le_csSup hcomp.bddAbove (mem_image_of_mem _ hu)) hs ht

end Family

/-- The best parameter of an instance with the parameters `y` at `i₁`, `z` at `i₂` and `c < y, z`
at the other arms is `max y z`. -/
lemma iSup_ite_ite_eq_max {α : Type*} [Finite α] [DecidableEq α] {i₁ i₂ : α} (hi : i₁ ≠ i₂)
    {c y z : ℝ} (hy : c < y) :
    (⨆ k, if k = i₁ then y else if k = i₂ then z else c) = max y z := by
  have : Nonempty α := ⟨i₁⟩
  refine le_antisymm (ciSup_le fun k ↦ ?_) (max_le ?_ ?_)
  · split_ifs
    exacts [le_max_left _ _, le_max_right _ _, hy.le.trans (le_max_left _ _)]
  · simpa using le_ciSup (f := fun k ↦ if k = i₁ then y else if k = i₂ then z else c)
      (finite_range _).bddAbove i₁
  · simpa [hi.symm] using le_ciSup (f := fun k ↦ if k = i₁ then y else if k = i₂ then z else c)
      (finite_range _).bddAbove i₂

/-- [INC-P009, proof of Lemma `lem:ghosts`(iii)] The two products with `R̄`, for `E = e`,
`L = log T` and `k = K - 2`. -/
lemma ghost_budget_le {k vm vp w E L d D : ℝ} (hk : 0 ≤ k) (hvm : 0 < vm) (hvp : 0 ≤ vp)
    (hw : 0 < w) (hE : 1 ≤ E) (hL : 1 ≤ L) (hd : d ≤ vp * (w / (2 * E * L)) ^ 2 / 2)
    (hD : D ≤ vp * (w / (4 * E ^ 2 * L ^ 2)) ^ 2 / 2) :
    d * (k * (1 + 2 * L / (9 * vm * w ^ 2))) ≤
        k * (vp * w ^ 2 / (8 * E ^ 2) + vp / vm / (36 * E ^ 2)) / L ∧
      D * (k * (1 + 2 * L / (9 * vm * w ^ 2))) ≤
        k * (vp * w ^ 2 / (8 * E ^ 2) + vp / vm / (36 * E ^ 2)) / L ^ 3 := by
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hR : 0 ≤ k * (1 + 2 * L / (9 * vm * w ^ 2)) := by positivity
  set a := vp * w ^ 2 / (8 * E ^ 2) with ha
  set b := vp / vm / (36 * E ^ 2) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  constructor
  · refine (mul_le_mul_of_nonneg_right hd hR).trans ?_
    have h1 : vp * (w / (2 * E * L)) ^ 2 / 2 * (k * (1 + 2 * L / (9 * vm * w ^ 2))) =
        k * (a / L + b) / L := by
      rw [ha, hb]; field_simp; ring
    rw [h1]
    gcongr
    exact div_le_self ha0 hL
  · refine (mul_le_mul_of_nonneg_right hD hR).trans ?_
    have h1 : vp * (w / (4 * E ^ 2 * L ^ 2)) ^ 2 / 2 * (k * (1 + 2 * L / (9 * vm * w ^ 2))) =
        k * (a / (4 * E ^ 2 * L) + b / (4 * E ^ 2)) / L ^ 3 := by
      rw [ha, hb]; field_simp; ring
    have hE2 : 1 ≤ 4 * E ^ 2 := by nlinarith
    rw [h1]
    gcongr
    · exact div_le_self ha0 (by nlinarith)
    · exact div_le_self hb0 hE2

end Incognita.P009

/-- [INC-P009, Lemma `lem:ghosts`] Proof of the frozen statement
`Incognita.Statements.P009.ghosts`: the ghosts of the instances of the lower bound have a large
divergence, few pulls and stacks of the same law. -/
@[nolint unusedArguments]
theorem Incognita.P009.ghosts (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) {ϑ₀ w₀ vm vp : ℝ}
    (hw₀ : 0 < w₀) (hseg : Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    (hvm : sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
    (hvp : sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 3 ≤ Fintype.card α) {i₁ i₂ : α} (hi : i₁ ≠ i₂) {T : ℕ} (hT : 3 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) {t : ℕ} (_ht : t ≤ T) :
    let r := vp / vm
    let XT := Set.Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T))
    let δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2)
    let Rbar := ((Fintype.card α : ℝ) - 2) * (1 + 2 * Real.log T / (9 * vm * w₀ ^ 2))
    let Kbar := ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2))
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let inst : ℝ → ℝ → α → ℝ :=
      fun y z k ↦ if k = i₁ then y else if k = i₂ then z else ϑ₀ - 4 * w₀
    let S : Set (ℝ × ℝ) := {p | (∃ x ∈ XT, p = (ϑ₀, ϑ₀ - x) ∨
      ∃ u ∈ Set.Icc (2 * x * Real.log T) w₀, p = (ϑ₀ - x - u, ϑ₀ - x)) ∨ p = (ϑ₀, ϑ₀ + δ')}
    let N : α → (ℕ → Learning.Round Unit α ℝ) → ℝ :=
      fun k ω ↦ Learning.pullCount Learning.IT.action k t ω
    (∀ y z : ℝ, (y, z) ∈ S →
      (∀ k, inst y z k = (⨆ j, inst y z j) → k = i₁ ∨ k = i₂) ∧
      (⨆ j, inst y z j) ∈ Set.Icc (ϑ₀ - w₀ / (2 * Real.exp 1 * Real.log T)) (ϑ₀ + δ') ∧
      (∀ j, j ≠ i₁ → j ≠ i₂ → 9 * vm * w₀ ^ 2 / 2 ≤
        (Incognita.StochasticBandits.expFamilyKinf 𝔪 (inst y z) j).toReal) ∧
      ∀ [ProbabilityTheory.IsMarkovKernel
          (Incognita.StochasticBandits.expFamilyBandit 𝔪 (inst y z))],
        let ν := Incognita.StochasticBandits.expFamilyBandit 𝔪 (inst y z)
        let P := Learning.trajMeasure alg (Learning.Environment.bandit ν)
        ((∀ j, j ≠ i₁ → j ≠ i₂ →
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 (inst y z) j).toReal *
              (∫ ω, N j ω ∂P - 1) ≤ Real.log T) →
          ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω ∂P ≤ Rbar) ∧
        ProbabilityTheory.HasLaw
          (fun ω (p : {j // j ≠ i₁ ∧ j ≠ i₂} × ℕ) ↦ Learning.rewardByCount Learning.IT.action
            Learning.IT.feedback (p.1 : α) (p.2 + 1) ω)
          (MeasureTheory.Measure.infinitePi
            fun _ : {j // j ≠ i₁ ∧ j ≠ i₂} × ℕ ↦ 𝔪.expFamily id (ϑ₀ - 4 * w₀))
          (P.prod (Bandits.streamMeasure ν))) ∧
      (∀ x ∈ XT, I (ϑ₀ - x) ϑ₀ * Rbar ≤ Kbar / Real.log T) ∧
      I ϑ₀ (ϑ₀ + δ') * Rbar ≤ Kbar / Real.log T ^ 3 ∧
      ∀ ω, N i₁ ω + N i₂ ω = t - ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω := by
  intro r XT δ' Rbar Kbar I inst S N
  -- constants: `L = log T ≥ 1`, `E = e ≥ 1`
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.exp_one_lt_d9]
  have hE : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hE2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  set c := ϑ₀ - 4 * w₀ with hc
  have hJ : Icc c (ϑ₀ + w₀) ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪) :=
    hseg.trans hA.subset_interior
  obtain ⟨hvm0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (by linarith : c ≤ ϑ₀ + w₀) hJ hvm hvp
  have hvp0 : 0 ≤ vp := by
    have h := hquad c ⟨le_rfl, by linarith⟩ (ϑ₀ + w₀) ⟨by linarith, le_rfl⟩
    have h1 := h.1.trans h.2
    have h2 : 0 < (ϑ₀ + w₀ - c) ^ 2 := by rw [hc]; ring_nf; positivity
    nlinarith
  have hk : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card α := by exact_mod_cast hK
    linarith
  have hX0 : ∀ x ∈ XT, 0 ≤ x := fun x hx ↦ le_trans (by positivity) hx.1
  have hXw : w₀ / (2 * Real.exp 1 * Real.log T) ≤ w₀ / 2 := by
    gcongr
    nlinarith
  have hδ0 : 0 < δ' := by positivity
  have hδw : δ' ≤ w₀ := div_le_self hw₀.le (by
    rw [hE2]
    nlinarith [one_le_pow₀ hE (n := 2), one_le_pow₀ hL (n := 2)])
  -- the ghosts: `K - 2` arms
  have hcard : (((Finset.univ.filter fun j : α ↦ j ≠ i₁ ∧ j ≠ i₂).card : ℕ) : ℝ) =
      (Fintype.card α : ℝ) - 2 := by
    have h : (Finset.univ.filter fun j : α ↦ j ≠ i₁ ∧ j ≠ i₂) = Finset.univ \ {i₁, i₂} := by
      ext j; simp
    rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hi,
      Finset.card_univ, Nat.cast_sub (by omega)]
    simp
  refine ⟨fun y z hyz ↦ ?_, fun x hx ↦ ?_, ?_, fun ω ↦ ?_⟩
  · -- the parameters of the arms `1` and `2`
    obtain ⟨hy, hz, hy', hz', hM⟩ : c < y ∧ c < z ∧ y ≤ ϑ₀ + w₀ ∧ z ≤ ϑ₀ + w₀ ∧
        max y z ∈ Icc (ϑ₀ - w₀ / (2 * Real.exp 1 * Real.log T)) (ϑ₀ + δ') := by
      rcases hyz with ⟨x, hx, h | ⟨u, hu, h⟩⟩ | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have := hX0 x hx
        have := hx.2
        rw [max_eq_left (by linarith)]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have h0 := hX0 x hx
        have := hx.2
        have : 0 ≤ u := le_trans (by positivity) hu.1
        have := hu.2
        rw [max_eq_right (by linarith)]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have : 0 ≤ w₀ / (2 * Real.exp 1 * Real.log T) := by positivity
        rw [max_eq_right (by linarith)]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, le_rfl⟩
    have hsup : (⨆ j, inst y z j) = max y z := iSup_ite_ite_eq_max hi hy
    have hghost : ∀ j, j ≠ i₁ → j ≠ i₂ → inst y z j = c := fun j h1 h2 ↦ by
      simp [inst, h1, h2, hc]
    have hK' : ∀ j, j ≠ i₁ → j ≠ i₂ → 9 * vm * w₀ ^ 2 / 2 ≤
        (StochasticBandits.expFamilyKinf 𝔪 (inst y z) j).toReal := by
      intro j h1 h2
      have hcJ : c ∈ Icc c (ϑ₀ + w₀) := ⟨le_rfl, by linarith⟩
      have hMJ : max y z ∈ Icc c (ϑ₀ + w₀) := ⟨hy.le.trans (le_max_left _ _), max_le hy' hz'⟩
      rw [expFamilyKinf_eq_klDiv h𝔪 (by rw [hghost j h1 h2]; exact hJ hcJ)
        (by rw [hsup]; exact hJ hMJ), hghost j h1 h2, hsup]
      refine le_trans ?_ (hquad c hcJ _ hMJ).1
      have h3 : 3 * w₀ ≤ max y z - c := by linarith [hM.1]
      have h4 : (3 * w₀) ^ 2 ≤ (max y z - c) ^ 2 := by gcongr
      nlinarith
    refine ⟨fun k hk' ↦ ?_, hsup ▸ hM, hK', ?_⟩
    · by_contra! h
      rw [hghost k h.1 h.2, hsup] at hk'
      exact (hy.trans_le (le_max_left y z)).ne hk'
    · intro _ ν P
      have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
      refine ⟨fun hN ↦ ?_, ?_⟩
      · rw [integral_finsetSum _ fun j _ ↦ integrable_pullCount h.measurable_action j t]
        have hj : ∀ j ∈ Finset.univ.filter (fun j : α ↦ j ≠ i₁ ∧ j ≠ i₂),
            ∫ ω, N j ω ∂P ≤ 1 + 2 * Real.log T / (9 * vm * w₀ ^ 2) := by
          intro j hj
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hj).2
          have h3 := hN j h1 h2
          have h4 := hK' j h1 h2
          have hpos : 0 < 9 * vm * w₀ ^ 2 := by positivity
          have h5 : ∫ ω, N j ω ∂P - 1 ≤ 2 * Real.log T / (9 * vm * w₀ ^ 2) := by
            rw [le_div_iff₀ hpos]
            rcases le_total (∫ ω, N j ω ∂P - 1) 0 with h6 | h6
            · nlinarith
            · nlinarith [mul_le_mul_of_nonneg_right h4 h6]
          linarith
        refine (Finset.sum_le_card_nsmul _ _ _ hj).trans_eq ?_
        rw [nsmul_eq_mul, hcard]
      · convert hasLaw_rewardByCount_subtype h (fun j ↦ j ≠ i₁ ∧ j ≠ i₂) using 3 with q
        rw [StochasticBandits.expFamilyBandit_apply, hghost _ q.1.property.1 q.1.property.2]
  · -- (iii), first bound
    have h0 := hX0 x hx
    have h := (hquad (ϑ₀ - x) ⟨by linarith [hx.2], by linarith⟩ ϑ₀ ⟨by linarith, by linarith⟩).2
    have h' : I (ϑ₀ - x) ϑ₀ ≤ vp * (w₀ / (2 * Real.exp 1 * Real.log T)) ^ 2 / 2 := by
      refine h.trans ?_
      rw [sub_sub_cancel]
      gcongr
      exact hx.2
    simpa only [Rbar, Kbar, r, hE2] using
      (ghost_budget_le hk hvm0 hvp0 hw₀ hE hL h' (D := 0) (by positivity)).1
  · -- (iii), second bound
    have h := (hquad ϑ₀ ⟨by linarith, by linarith⟩ (ϑ₀ + δ') ⟨by linarith, by linarith⟩).2
    rw [add_sub_cancel_left] at h
    simp only [δ', hE2] at h
    simpa only [Rbar, Kbar, r, δ', hE2] using
      (ghost_budget_le hk hvm0 hvp0 hw₀ hE hL (d := 0) (by positivity) h).2
  · -- (iv): every round pulls one arm
    have h : ∑ j, N j ω = t := by
      simp only [N]
      exact_mod_cast sum_pullCount (A := IT.action) (t := t) (ω := ω)
    rw [← h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ≠ i₁ ∧ j ≠ i₂),
      add_sub_cancel_left, ← Finset.sum_pair (f := fun j ↦ N j ω) hi]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
