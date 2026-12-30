/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForTauCeti.Probability.BrownianMotion.ExponentialPi
public import Incognita.P001.ClockFrozen
public import Incognita.P001.StepBrownian
public import Incognita.P017.ExtendedArmsPath
public import Incognita.P017.ScalingExtend
public import Mathlib.MeasureTheory.Measure.Tight

/-! # P017, `lem:fresh`: arms read at perturbed clocks are independent Brownian motions

Let `Q ∈ 𝒲_∞` and let `β` be independent standard Brownian motions, independent of `(X, τ)` (the law
`gameLaw Q`). The clocks `C^ε_k(t) = τ_k(t) + ε t` have slopes in `[ε, 1 + ε]`, so
[INC-P001, Lemma `lem:g-time`] applies to the arms `X_k(t) + β_k(ε t)` read at them: restarted at a
time `s`, they are independent standard Brownian motions, independent of `𝓕_s`.

## Main statements

* `martingale_likelihoodAt_halfLine`: `ℓ_h` is a martingale on `[0, ∞)` for `Q ∈ 𝒲_∞`.
* `martingale_exp_perturbed`: the exponential martingales of the perturbed arms.
* `exists_perturbed_arms`: the perturbed arms `Y^ε`, and the law of their restarts.
* `ae_exists_eq_comp_clock`: almost surely, every `X_k` is a continuous function of its clock `τ_k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Likelihood

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **The likelihood is a martingale on `[0, ∞)`**: for `Q ∈ 𝒲_∞` and `h ∈ ℝ^K`,
`ℓ_h(t) = exp(∑_k h_k X_k(t) - ½ ∑_k h_k² τ_k(t))` is a martingale for `(𝓕_t)`. From
[INC-P001, Lemma `lem:g-like`(a)] for the rescaled restrictions of `Q` to `[0, L]`. -/
lemma martingale_likelihoodAt_halfLine {Q : Measure (OmegaHalfLine α)}
    (hQ : IsHalfLinePolicy α Q) (h : α → ℝ) :
    Martingale (fun t ω ↦ likelihoodAt h t ω) (halfLineFiltration α) Q := by
  have := hQ.isProbabilityMeasure
  have hg : ∀ h : α → ℝ, Continuous fun p : (α → ℝ) × (α → ℝ) ↦
      Real.exp (∑ k, h k * p.1 k - (∑ k, h k ^ 2 * p.2 k) / 2) := fun h ↦ by fun_prop
  have hbase : ∀ s t : ℝ≥0, s ≤ t → Integrable (fun ω ↦ likelihoodAt h t ω) Q ∧
      ∀ A, MeasurableSet[halfLineFiltration α s] A →
        ∫ ω in A, likelihoodAt h t ω ∂Q = ∫ ω in A, likelihoodAt h s ω ∂Q := by
    intro s t hst
    obtain ⟨L, hL, htL⟩ : ∃ L : ℝ≥0, 0 < L ∧ t ≤ L := ⟨t + 1, by positivity, le_self_add⟩
    have hs : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 hL)).ne'
    have hΦ := measurable_rescaleMap (α := α) (L : ℝ) (unitToHalfLine L)
    have := (isLimitPolicy_rescaleHalfLine hQ hL).isProbabilityMeasure
    obtain ⟨v, hv⟩ := exists_unitToHalfLine_eq hL htL
    obtain ⟨u, hu⟩ := exists_unitToHalfLine_eq hL (hst.trans htL)
    have huv : u ≤ v := le_of_unitToHalfLine_le hL (by rwa [hv, hu])
    have hM := (Incognita.P001.likelihood_martingale (isLimitPolicy_rescaleHalfLine hQ hL)
      (fun k ↦ √(L : ℝ) * h k)).1
    have hm : ∀ w : I, StronglyMeasurable fun ω : Omega α ↦ Real.exp
        (∑ k, √(L : ℝ) * h k * ω.1 w k - (∑ k, (√(L : ℝ) * h k) ^ 2 * ω.2 w k) / 2) := fun w ↦
      (stronglyMeasurable_comp_coord (hg fun k ↦ √(L : ℝ) * h k) w).mono ((filtration α).le w)
    have hcomp : ∀ w (ω : OmegaHalfLine α), Real.exp
        (∑ k, √(L : ℝ) * h k * (rescaleMap (L : ℝ) (unitToHalfLine L) ω).1 w k -
          (∑ k, (√(L : ℝ) * h k) ^ 2 * (rescaleMap (L : ℝ) (unitToHalfLine L) ω).2 w k) / 2) =
          likelihoodAt h (unitToHalfLine L w) ω := fun w ω ↦ by
      have hL0 : (L : ℝ) ≠ 0 := (NNReal.coe_pos.2 hL).ne'
      simp only [likelihoodAt, rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
        Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt L.coe_nonneg]
      congr 4 <;> funext k <;> field_simp
    refine ⟨?_, fun A hA ↦ ?_⟩
    · have hi := (integrable_map_measure (hm v).aestronglyMeasurable hΦ.aemeasurable).1
        (hM.integrable v)
      simpa only [Function.comp_def, hcomp, hv] using hi
    · obtain ⟨B, hB, rfl⟩ := exists_preimage_rescaleMap hL hu hA
      have h := hM.setIntegral_eq huv hB
      have hB' := (filtration α).le u B hB
      rw [rescaleHalfLine, setIntegral_map hB' (hm u).aestronglyMeasurable hΦ.aemeasurable,
        setIntegral_map hB' (hm v).aestronglyMeasurable hΦ.aemeasurable] at h
      simp only [hcomp, hu, hv] at h
      exact h.symm
  have hmap := martingale_map_of_setIntegral_eq (P := Q) (Φ := id)
    (f := fun t ω ↦ likelihoodAt h t ω) (𝒢 := halfLineFiltration α) measurable_id
    (fun t ↦ (hg h).comp_stronglyMeasurable (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord_halfLine α t).stronglyMeasurable) t))
    (fun t ↦ (hbase t t le_rfl).1) fun s t hst A hA ↦ (hbase s t hst).2 A hA
  rwa [Measure.map_id] at hmap

/-- **The exponential martingales of the perturbed arms**: for `Q ∈ 𝒲_∞`, `ε ≥ 0` and `h ∈ ℝ^K`,
`exp(∑_k h_k (X_k(t) + β_k(ε t)) - ½ ∑_k h_k² (τ_k(t) + ε t))` is a martingale under `gameLaw Q` for
the filtration `𝓕_t ⊗ σ(β(r) : r ≤ ε t)`. -/
lemma martingale_exp_perturbed {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q)
    (ε : ℝ≥0) {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ))}
    (hF : IsFilteredPreBrownianReal F (fun t y ↦ y t) TauCeti.wienerMeasure)
    (H : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))))
    (hH : ∀ t, H t = MeasurableSpace.comap Prod.fst (halfLineFiltration α t) ⊔
      MeasurableSpace.comap Prod.snd
        (⨆ k, MeasurableSpace.comap (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F (ε * t))))
    (h : α → ℝ) :
    Martingale (fun t (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) ↦ Real.exp
      (∑ k, h k * (p.1.1 t k + p.2 k (ε * t)) -
        1 / 2 * ∑ k, h k ^ 2 * (p.1.2 t k + ε * t))) H (gameLaw Q) := by
  have := hQ.isProbabilityMeasure
  have hmono : Monotone fun t : ℝ≥0 ↦ ε * t := fun s t hst ↦ mul_le_mul_right hst ε
  let G : Filtration ℝ≥0 (MeasurableSpace.pi : MeasurableSpace (α → C(ℝ≥0, ℝ))) :=
    ⟨fun t ↦ ⨆ k, MeasurableSpace.comap (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F t),
      fun _ _ hst ↦ iSup_mono fun _ ↦ MeasurableSpace.comap_mono (F.mono hst),
      fun t ↦ iSup_le fun k ↦ (MeasurableSpace.comap_mono (F.le t)).trans
        (measurable_pi_apply k).comap_le⟩
  let G' : Filtration ℝ≥0 (MeasurableSpace.pi : MeasurableSpace (α → C(ℝ≥0, ℝ))) :=
    ⟨fun t ↦ G (ε * t), fun _ _ hst ↦ G.mono (hmono hst), fun t ↦ G.le _⟩
  have h2 := Incognita.Martingale.comp_monotone
    (martingale_exp_sum_pi (fun _ : α ↦ hF) h G fun _ ↦ rfl) hmono G' fun _ ↦ rfl
  convert (show Martingale _ H (gameLaw Q) from
    (martingale_likelihoodAt_halfLine hQ h).mul_prod h2 H hH) using 1
  funext t p
  rw [likelihoodAt, ← Real.exp_add]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

end Likelihood

section Arms

variable {α : Type*} [Fintype α]

/-- An increment of a clock is at most the elapsed time. -/
lemma clock_sub_le {τ : C(ℝ≥0, α → ℝ)} (hτ : τ ∈ halfLineAllocations α) {u t : ℝ≥0} (hut : u ≤ t)
    (k : α) : τ t k - τ u k ≤ t - u := by
  rw [← hτ.2.2 t, ← hτ.2.2 u, ← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j ↦ τ t j - τ u j)
    (fun j _ ↦ sub_nonneg.2 (hτ.1 j hut)) (Finset.mem_univ k)

/-- The perturbed arms of a measurable family `q` of paths of the game: for `ε > 0` there are
measurable paths `Y_k` with `Y_k(τ_k(t) + ε t) = X_k(t) + β_k(ε t)` for all `t`. -/
lemma exists_measurable_perturbed {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {q : Ω' → OmegaHalfLine α × (α → C(ℝ≥0, ℝ))} (hqm : Measurable q)
    (hqG : ∀ p, (q p).1.2 ∈ halfLineAllocations α) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ Y : Ω' → α → C(ℝ≥0, ℝ), Measurable Y ∧ ∀ p k t,
      Y p k (((q p).1.2 t k).toNNReal + ε * t) = (q p).1.1 t k + (q p).2 k (ε * t) := by
  have he : ∀ p k, ∃ e : ℝ≥0 ≃o ℝ≥0, ∀ t, e t = ((q p).1.2 t k).toNNReal + ε * t := fun p k ↦
    exists_clock_orderIso (a := fun t ↦ ((q p).1.2 t k).toNNReal)
      (fun s t hst ↦ Real.toNNReal_le_toNNReal ((hqG p).1 k hst))
      (by fun_prop) (by simp [(hqG p).2.1]) hε
  choose e he using he
  have hec : ∀ p k, Continuous (e p k).symm := fun p k ↦ (e p k).symm.continuous
  have hem : ∀ k r, Measurable fun p ↦ (e p k).symm r := fun k r ↦ by
    refine measurable_of_Iic fun x ↦ ?_
    have : (fun p ↦ (e p k).symm r) ⁻¹' Set.Iic x =
        {p | r ≤ ((q p).1.2 x k).toNNReal + ε * x} := by
      ext p
      rw [Set.mem_preimage, Set.mem_Iic, OrderIso.symm_apply_le, he]
      rfl
    rw [this]
    exact measurableSet_le measurable_const ((((measurable_pi_apply k).comp
      ((ContinuousMap.measurable_eval x).comp measurable_fst.snd)).comp hqm).real_toNNReal.add_const
        _)
  refine ⟨fun p k ↦ ⟨fun r ↦ (q p).1.1 ((e p k).symm r) k + (q p).2 k (ε * (e p k).symm r), by
      have := hec p k
      fun_prop⟩, Incognita.P001.measurable_pi_continuousMap_of_eval fun k r ↦ ?_, fun p k t ↦ ?_⟩
  · simp only [ContinuousMap.coe_mk]
    refine ((measurable_pi_apply k).comp ((continuous_eval (F := C(ℝ≥0, α → ℝ))).measurable.comp
      ((measurable_fst.fst.comp hqm).prodMk (hem k r)))).add ?_
    exact (continuous_eval (F := C(ℝ≥0, ℝ))).measurable.comp
      (((measurable_pi_apply k).comp (measurable_snd.comp hqm)).prodMk ((hem k r).const_mul ε))
  · rw [← he]
    simp only [ContinuousMap.coe_mk, OrderIso.symm_apply_apply]

variable [Nontrivial α] [DecidableEq α]

/-- **The perturbed arms, and the law of their restarts.** Let `Q ∈ 𝒲_∞` and `ε > 0`. There are
random paths `Y^ε_k` with `Y^ε_k(τ_k(t) + ε t) = X_k(t) + β_k(ε t)` for all `t`, almost surely.
Restarted at the levels `τ_k(s) + ε s`, on an event `B ∈ 𝓕_s`, they have the law `Q(B) 𝕎^{⊗α}`:
they are independent standard Brownian motions, independent of `𝓕_s`. This is [INC-P001, Lemma
`lem:g-time`]. -/
lemma exists_perturbed_arms {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ Y : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ), Measurable Y ∧
      (∀ᵐ p ∂gameLaw Q, ∀ k t, Y p k ((p.1.2 t k).toNNReal + ε * t) =
        p.1.1 t k + p.2 k (ε * t)) ∧
      ∀ s B, MeasurableSet[halfLineFiltration α s] B →
        ((gameLaw Q).restrict (Prod.fst ⁻¹' B)).map
          (fun p k ↦ restartPath ((p.1.2 s k).toNNReal + ε * s) (Y p k)) =
            Q B • Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := by
  classical
  have := hQ.isProbabilityMeasure
  -- the paths, replaced on a null set by a path of the game
  have hGm : MeasurableSet (Prod.fst ⁻¹' {ω | ω.1 0 = 0 ∧ ω.2 ∈ halfLineAllocations α} :
      Set (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))) :=
    measurable_fst measurableSet_setOf_mem_halfLineAllocations
  obtain ⟨k₀⟩ : Nonempty α := inferInstance
  obtain ⟨q, hqm, hqG, hqae⟩ : ∃ q : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) →
      OmegaHalfLine α × (α → C(ℝ≥0, ℝ)), Measurable q ∧
        (∀ p, (q p).1.2 ∈ halfLineAllocations α) ∧ ∀ᵐ p ∂gameLaw Q, q p = p := by
    refine ⟨fun p ↦ if p.1.1 0 = 0 ∧ p.1.2 ∈ halfLineAllocations α then p
      else ((0, halfLineArm α k₀), 0), Measurable.ite hGm measurable_id measurable_const,
      fun p ↦ ?_, ?_⟩
    · beta_reduce
      split_ifs with h
      · exact h.2
      · exact halfLineArm_mem_halfLineAllocations k₀
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem] with p hp
      exact ite_eq_left hp
  have hτm : ∀ t k, Measurable fun p ↦ (q p).1.2 t k := fun t k ↦
    ((measurable_pi_apply k).comp ((ContinuousMap.measurable_eval t).comp measurable_fst.snd)).comp
      hqm
  obtain ⟨Y, hYm, hYe⟩ := exists_measurable_perturbed hqm hqG hε
  refine ⟨Y, hYm, hqae.mono fun p hp k t ↦ by simpa only [hp] using hYe p k t, fun s B hB ↦ ?_⟩
  -- the filtration, completed inside the measurable sets
  have hWm : ∀ t : ℝ≥0, StronglyMeasurable fun y : C(ℝ≥0, ℝ) ↦ y t := fun t ↦
    (ContinuousMap.measurable_eval t).stronglyMeasurable
  let F := Filtration.natural (fun t (y : C(ℝ≥0, ℝ)) ↦ y t) hWm
  have hF : IsFilteredPreBrownianReal F (fun t y ↦ y t) TauCeti.wienerMeasure :=
    TauCeti.isPreBrownianReal_eval_wienerMeasure.isFilteredPreBrownianReal_natural hWm
  let H : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))) :=
    ⟨fun t ↦ MeasurableSpace.comap Prod.fst (halfLineFiltration α t) ⊔
      MeasurableSpace.comap Prod.snd
        (⨆ k, MeasurableSpace.comap (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F (ε * t))),
      fun u t hut ↦ sup_le_sup (MeasurableSpace.comap_mono ((halfLineFiltration α).mono hut))
        (MeasurableSpace.comap_mono (iSup_mono fun _ ↦ MeasurableSpace.comap_mono
          (F.mono (mul_le_mul_right hut ε)))),
      fun t ↦ sup_le_sup (MeasurableSpace.comap_mono ((halfLineFiltration α).le t))
        (MeasurableSpace.comap_mono (iSup_le fun k ↦ (MeasurableSpace.comap_mono (F.le _)).trans
          (measurable_pi_apply k).comap_le))⟩
  set ℋ : ℝ → MeasurableSpace (OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) := fun t ↦
    eventuallyMeasurableSpace (H t.toNNReal) (ae (gameLaw Q)) ⊓ inferInstance with hℋ
  have hℋm : Monotone ℋ := fun u t hut ↦ inf_le_inf_right _ fun A ⟨A', hA', h⟩ ↦
    ⟨A', H.mono (Real.toNNReal_le_toNNReal hut) A' hA', h⟩
  have hℋa : ∀ (t : ℝ) (f g : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → ℝ),
      Measurable[H t.toNNReal] f → Measurable g → g =ᵐ[gameLaw Q] f → Measurable[ℋ t] g :=
    fun t f g hf hg hfg A hA ↦
      MeasurableSpace.measurableSet_inf.2 ⟨⟨f ⁻¹' A, hf hA, hfg.preimage A⟩, hg hA⟩
  have hXm : ∀ (t : ℝ≥0) k, Measurable[H t]
      fun p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) ↦ (p.1.1 t k, p.1.2 t k) := fun t k ↦ by
    have h1 := (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord_halfLine α t).stronglyMeasurable) t).measurable
    have h2 : Measurable fun x : (α → ℝ) × (α → ℝ) ↦ (x.1 k, x.2 k) := by fun_prop
    exact ((h2.comp h1).comp (comap_measurable (m := halfLineFiltration α t) Prod.fst)).mono
      le_sup_left le_rfl
  have hβm : ∀ (t : ℝ≥0) k, Measurable[H t]
      fun p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) ↦ p.2 k (ε * t) := fun t k ↦ by
    have h1 := (Filtration.stronglyAdapted_natural hWm (ε * t)).measurable
    have h2 := (h1.comp (comap_measurable (m := F (ε * t)) fun y : α → C(ℝ≥0, ℝ) ↦ y k)).mono
      (le_iSup (fun k ↦ MeasurableSpace.comap (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F (ε * t))) k) le_rfl
    exact (h2.comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl
  -- [INC-P001, Lemma `lem:g-time`] for the perturbed arms
  have hCs : ∀ (p) (k : α) {u t : ℝ}, (s : ℝ) ≤ u → u ≤ t →
      ε * (t - u) ≤ ((q p).1.2 t.toNNReal k + ε * t.toNNReal) -
        ((q p).1.2 u.toNNReal k + ε * u.toNNReal) ∧
      ((q p).1.2 t.toNNReal k + ε * t.toNNReal) - ((q p).1.2 u.toNNReal k + ε * u.toNNReal) ≤
        (1 + ε) * (t - u) := fun p k u t hu hut ↦ by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu
    have hle := Real.toNNReal_le_toNNReal hut
    have h1 : (q p).1.2 u.toNNReal k ≤ (q p).1.2 t.toNNReal k := (hqG p).1 k hle
    have h2 := clock_sub_le (hqG p) hle k
    simp only [Real.coe_toNNReal _ hu0, Real.coe_toNNReal _ (hu0.trans hut)] at h2 ⊢
    constructor <;> linarith
  have hRm : Measurable fun p k ↦ restartPath (((q p).1.2 s k).toNNReal + ε * s) (Y p k) :=
    Incognita.P001.measurable_restartPaths.comp
      ((Measurable.of_eval fun k ↦ (hτm s k).real_toNNReal.add_const _).prodMk hYm)
  obtain ⟨hlaw, hind⟩ := Incognita.P001.restart_clock_brownian (P := gameLaw Q) ℋ hℋm
    (fun t ↦ inf_le_right)
    (Z := fun t p k ↦ (q p).1.1 t.toNNReal k + (q p).2 k (ε * t.toNNReal))
    (C := fun t p k ↦ (q p).1.2 t.toNNReal k + ε * t.toNNReal) (s := s) (cm := ε) (cp := 1 + ε)
    (fun t ↦ hℋa t (fun p k ↦ p.1.1 t.toNNReal k + p.2 k (ε * t.toNNReal)) _
      (@Measurable.of_eval _ _ _ (H _) _ _ fun k ↦ (hXm _ k).fst.add (hβm _ k))
      (Measurable.of_eval fun k ↦ ((measurable_pi_apply k).comp
        ((ContinuousMap.measurable_eval _).comp (measurable_fst.fst.comp hqm))).add
        ((ContinuousMap.measurable_eval _).comp
          ((measurable_pi_apply k).comp (measurable_snd.comp hqm))))
      (hqae.mono fun p hp ↦ by simp only [hp]))
    (fun t ↦ hℋa t (fun p k ↦ p.1.2 t.toNNReal k + ε * t.toNNReal) _
      (@Measurable.of_eval _ _ _ (H _) _ _ fun k ↦ (hXm _ k).snd.add_const _)
      (Measurable.of_eval fun k ↦ (hτm _ k).add_const _)
      (hqae.mono fun p hp ↦ by simp only [hp]))
    (fun p k ↦ by fun_prop) (fun p k ↦ by fun_prop) (NNReal.coe_pos.2 hε)
    (fun p k u t hu hut ↦ hCs p k hu hut)
    (fun u t _ hut h A hA ↦ by
      obtain ⟨⟨A', hA', hAA'⟩, -⟩ := MeasurableSpace.measurableSet_inf.1 hA
      rw [setLIntegral_congr hAA', measure_congr hAA',
        ← Incognita.P001.setLIntegral_div_eq_measure_of_martingale
          (martingale_exp_perturbed hQ ε hF H (fun _ ↦ rfl) h) (fun _ _ ↦ Real.exp_pos _)
          (Real.toNNReal_le_toNNReal hut) hA']
      refine lintegral_congr_ae (ae_restrict_of_ae (hqae.mono fun p hp ↦ ?_))
      simp only [hp]
      rw [← Real.exp_sub]
      congr 2
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring)
    hRm
    (fun p k t ht ↦ by
      have hnn : ∀ t, 0 ≤ (q p).1.2 t k := fun t ↦ by
        have h0 : (q p).1.2 0 k = 0 := by rw [(hqG p).2.1]; rfl
        exact h0 ▸ (hqG p).1 k zero_le
      have hsum : ((q p).1.2 s k).toNNReal + ε * s + Real.toNNReal
          ((q p).1.2 t.toNNReal k + ε * t.toNNReal -
            ((q p).1.2 (s : ℝ).toNNReal k + ε * (s : ℝ).toNNReal)) =
          ((q p).1.2 t.toNNReal k).toNNReal + ε * t.toNNReal := by
        refine NNReal.coe_injective ?_
        have h0 := (mul_nonneg ε.coe_nonneg (sub_nonneg.2 ht)).trans (hCs p k le_rfl ht).1
        rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ h0,
          Real.coe_toNNReal _ (hnn _), Real.coe_toNNReal _ (hnn _), Real.toNNReal_coe]
        push_cast
        ring
      rw [restartPath, ContinuousMap.coe_mk, hsum, hYe, hYe, Real.toNNReal_coe])
  have hBℋ : MeasurableSet[ℋ s] (Prod.fst ⁻¹' B :
      Set (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))) := by
    refine MeasurableSpace.measurableSet_inf.2 ⟨⟨Prod.fst ⁻¹' B, ?_, .rfl⟩,
      measurable_fst ((halfLineFiltration α).le s B hB)⟩
    rw [Real.toNNReal_coe]
    exact (le_sup_left : _ ≤ H s) _ ⟨B, hB, rfl⟩
  have hmap := Incognita.P001.map_restrict_eq_smul_map_of_indep hRm hind hBℋ
  rw [hlaw] at hmap
  rw [← show gameLaw Q (Prod.fst ⁻¹' B) = Q B from
    measurePreserving_fst.measure_preimage ((halfLineFiltration α).le s B hB).nullMeasurableSet,
    ← hmap]
  exact Measure.map_congr (ae_restrict_of_ae (hqae.mono fun p hp ↦ by simp only [hp]))

omit [Nontrivial α] in
/-- **Every arm is a continuous function of its clock**: almost surely there are continuous `y_k`
with `X_k(t) = y_k(τ_k(t))` for all `k` and `t`. The perturbed arms all have the law `𝕎^{⊗α}`, which
is tight, so almost surely infinitely many of the `Y^{ε_n}` are in one compact set of paths; a
cluster point `y` of them satisfies `y_k(τ_k(t)) = lim (X_k(t) + β_k(ε_n t)) = X_k(t)`. -/
lemma ae_exists_eq_comp_clock {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q)
    {ε : ℕ → ℝ≥0} (hε0 : Tendsto ε atTop (𝓝 0))
    {Y : ℕ → OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ)} (hYm : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ p ∂gameLaw Q, ∀ k t, Y n p k ((p.1.2 t k).toNNReal + ε n * t) =
      p.1.1 t k + p.2 k (ε n * t))
    (hlaw : ∀ n, (gameLaw Q).map (Y n) = Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) :
    ∀ᵐ p ∂gameLaw Q, ∃ y : α → C(ℝ≥0, ℝ), ∀ k t, p.1.1 t k = y k (p.1.2 t k).toNNReal := by
  have := hQ.isProbabilityMeasure
  have hβ0 : ∀ᵐ p ∂gameLaw Q, ∀ k, p.2 k 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Filter.eventually_all.2 fun k ↦
      (measurePreserving_eval (fun _ : α ↦ TauCeti.wienerMeasure) k).quasiMeasurePreserving.ae
        TauCeti.ae_eval_zero_wienerMeasure)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ζ hζ _ ↦ ?_) zero_le
  rw [zero_add]
  obtain ⟨K, hK, hKζ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := Measure.pi fun _ : α ↦ TauCeti.wienerMeasure)) ζ
    (ENNReal.coe_pos.2 hζ)
  replace hKζ := hKζ _ rfl
  -- the event that only finitely many of the perturbed arms are in the compact set
  have hbad : gameLaw Q (⋃ N, ⋂ n ≥ N, (Y n) ⁻¹' Kᶜ) ≤ ζ := by
    have hmono : Monotone fun N ↦ ⋂ n ≥ N, (Y n) ⁻¹' Kᶜ := fun N M hNM ↦
      Set.iInter₂_mono' fun n hn ↦ ⟨n, hNM.trans hn, le_rfl⟩
    rw [hmono.measure_iUnion]
    refine iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset N le_rfl)).trans ?_
    rw [← Measure.map_apply (hYm N) hK.isClosed.measurableSet.compl, hlaw]
    exact hKζ
  refine (measure_mono_ae ?_).trans hbad
  filter_upwards [hβ0, ae_all_iff.2 hY] with p hp0 hp hne
  by_contra hfreq
  refine hne ?_
  have hfreq' : ∃ᶠ n in atTop, Y n p ∈ K := by
    refine Filter.frequently_atTop.2 fun N ↦ ?_
    by_contra h
    push Not at h
    exact hfreq (Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ h n hn⟩)
  have : (atTop ⊓ 𝓟 {n | Y n p ∈ K}).NeBot := Filter.frequently_mem_iff_neBot.1 hfreq'
  set 𝒰 := Ultrafilter.of (atTop ⊓ 𝓟 {n | Y n p ∈ K})
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | Y n p ∈ K} := Ultrafilter.of_le _
  obtain ⟨y, -, hy⟩ := hK.ultrafilter_le_nhds (𝒰.map fun n ↦ Y n p) (by
    rw [Filter.le_principal_iff]
    exact (h𝒰.trans inf_le_right) (Filter.mem_principal_self _))
  refine ⟨y, fun k t ↦ ?_⟩
  have hε𝒰 : Tendsto (fun n ↦ ε n * t) 𝒰 (𝓝 0) := by
    simpa using (hε0.mono_left (h𝒰.trans inf_le_left)).mul_const t
  have h1 : Tendsto (fun n ↦ Y n p k ((p.1.2 t k).toNNReal + ε n * t)) 𝒰
      (𝓝 (y k (p.1.2 t k).toNNReal)) := by
    have hyk : Tendsto (fun n ↦ Y n p k) 𝒰 (𝓝 (y k)) := ((continuous_apply k).tendsto y).comp hy
    have hr : Tendsto (fun n ↦ (p.1.2 t k).toNNReal + ε n * t) 𝒰 (𝓝 (p.1.2 t k).toNNReal) := by
      simpa using hε𝒰.const_add (p.1.2 t k).toNNReal
    exact ((continuous_eval (F := C(ℝ≥0, ℝ))).tendsto (y k, (p.1.2 t k).toNNReal)).comp
      (hyk.prodMk_nhds hr)
  have h2 : Tendsto (fun n ↦ p.1.1 t k + p.2 k (ε n * t)) 𝒰 (𝓝 (p.1.1 t k)) := by
    have := (((p.2 k).continuous.tendsto 0).comp hε𝒰).const_add (p.1.1 t k)
    simpa [hp0 k] using this
  simp only [hp] at h1
  exact tendsto_nhds_unique h2 h1

end Arms

end Incognita.P017
