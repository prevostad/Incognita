/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.EmbedGaussian
public import Incognita.P017.FreshArms
public import Incognita.P017.RequestStopping
public import LMLExplore.Probability.HasCondDistrib
public import TauCeti.MeasureTheory.Integral.Pi

/-! # P017, `thm:upper`: the law of the rewards of the requests

Step 2 and the likelihood ratio of Step 3 of the proof of [INC-P017, Theorem `thm:upper`], for any
nondecreasing sequence `M` of levels.

## Main statements

* `lintegral_comp_restarted`, `exists_extendedArm_eq_add`: the arms are the part read before a
  stopping time, plus restarted arms that are independent of the past.
* `hasCondDistrib_requestReward`: given the past requests, the reward of a request is a centered
  Gaussian variable, whose variance is the difference of the two levels read.
* `lintegral_exp_extendedArm_mul`, `lintegral_exp_extendedArm`: the likelihood ratio of the rewards
  of the requests, against a function of the past of the last request or of the numbers of
  requests, is the likelihood ratio of the anytime game at the time of the last request.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Restart

variable {α : Type*} [Fintype α] {Q : Measure (OmegaHalfLine α)}

/-- **The restarted arms are independent of the past**, for the integrals: `Z` is the vector of
`exists_restarted_extendedArm`, and `d` and `e` are random variables of the past of `θ`, the first
one with values in a countable type. -/
lemma lintegral_comp_restarted [IsProbabilityMeasure Q] {θ : OmegaHalfLine α → WithTop ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q) θ)
    {Z : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ)} (hZ : AEMeasurable Z (gameLaw Q))
    (hlaw : ∀ A, MeasurableSet[hθ.measurableSpace] A →
      ((gameLaw Q).restrict (Prod.fst ⁻¹' A)).map Z =
        Q A • Measure.pi fun _ : α ↦ TauCeti.wienerMeasure)
    {D E : Type*} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {d : OmegaHalfLine α → D} (hd : Measurable[hθ.measurableSpace] d)
    {e : OmegaHalfLine α → E} (he : Measurable[hθ.measurableSpace] e)
    {ψ : D → E × (α → C(ℝ≥0, ℝ)) → ℝ≥0∞} (hψ : ∀ x, Measurable (ψ x)) :
    ∫⁻ p, ψ (d p.1) (e p.1, Z p) ∂gameLaw Q =
      ∫⁻ ω, ∫⁻ w, ψ (d ω) (e ω, w) ∂(Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) ∂Q := by
  set G : OmegaHalfLine α → D × E := fun ω ↦ (d ω, e ω)
  have hG : Measurable[hθ.measurableSpace] G := hd.prodMk he
  set φ : (D × E) × (α → C(ℝ≥0, ℝ)) → ℝ≥0∞ := fun q ↦ ψ q.1.1 (q.1.2, q.2)
  have hφ : Measurable φ := by
    have h : Measurable fun q : D × E × (α → C(ℝ≥0, ℝ)) ↦ ψ q.1 q.2 :=
      measurable_from_prod_countable_right hψ
    exact h.comp MeasurableEquiv.prodAssoc.measurable
  change ∫⁻ p, φ (G p.1, Z p) ∂gameLaw Q = ∫⁻ ω, ∫⁻ w, φ (G ω, w) ∂_ ∂Q
  have hnull : NullMeasurable G Q := fun s hs ↦ hθ.measurableSpace_le _ (hG hs)
  have hG' : AEMeasurable G Q := hnull.aemeasurable
  have hG1 : AEMeasurable (fun p ↦ G p.1) (gameLaw Q) :=
    hG'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmap : (gameLaw Q).map (fun p ↦ (G p.1, Z p)) =
      (Q.map G).prod (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) := by
    have : IsProbabilityMeasure (Q.map G) :=
      (Measure.isProbabilityMeasure_map_iff hG').2 inferInstance
    refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
    have hS' : NullMeasurableSet (Prod.fst ⁻¹' (G ⁻¹' S)) (gameLaw Q) :=
      (hnull hS).preimage Measure.quasiMeasurePreserving_fst
    have h := congrArg (· T) (hlaw _ (hG hS))
    simp only [smul_apply, smul_eq_mul] at h
    rw [Measure.map_apply_of_aemeasurable (hG1.prodMk hZ) (hS.prod hT),
      Measure.map_apply_of_aemeasurable hG' hS, ← h,
      Measure.map_apply_of_aemeasurable hZ.restrict hT, Measure.restrict_apply₀' hS',
      Set.inter_comm]
    rfl
  rw [← lintegral_map' hφ.aemeasurable (hG1.prodMk hZ), hmap, lintegral_prod _ hφ.aemeasurable,
    lintegral_map' hφ.lintegral_prod_right'.aemeasurable hG']

variable [Nontrivial α] [DecidableEq α]

/-- The extended arm `Y_k` read at the clock `τ_k(t)` is `X_k(t)`. -/
lemma ae_extendedArm_clock (hQ : IsHalfLinePolicy α Q) :
    ∀ᵐ p ∂gameLaw Q, ∀ k t, extendedArm p k (p.1.2 t k).toNNReal = p.1.1 t k := by
  have := hQ.isProbabilityMeasure
  filter_upwards [ae_exists_comp_clock hQ, ae_snd_eval_zero Q,
    Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem] with p ⟨y, hy⟩ hp0 hp k t
  have hpos := clock_nonneg hp.2 t k
  rw [extendedArm_eq_add hp.2 (hp0 k) (hy k) (m := (p.1.2 t k).toNNReal) _ (fun _ ↦ rfl), hy k t,
    tsub_self, hp0, add_zero]
  intro h
  simp only [Real.coe_toNNReal _ hpos, not_exists, not_lt] at h
  refine ⟨⟨_, by rintro _ ⟨s, rfl⟩; exact h s⟩, congrArg _ (le_antisymm ?_ (ciSup_le h))⟩
  exact le_ciSup (f := fun t ↦ p.1.2 t k) ⟨_, by rintro _ ⟨s, rfl⟩; exact h s⟩ t

/-- **The extended arm at a level is the part read before `θ`, plus the restarted arm** at what
remains of the level. -/
lemma exists_extendedArm_eq_add (hQ : IsHalfLinePolicy α Q) {θ : OmegaHalfLine α → ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (θ ω : WithTop ℝ≥0))
    {Z : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ)}
    (hZ : ∀ᵐ p ∂gameLaw Q, ∀ k r, Z p k r =
      extendedArm p k ((p.1.2 (θ p.1) k).toNNReal + r) -
        extendedArm p k (p.1.2 (θ p.1) k).toNNReal) (k : α) (r : ℝ≥0) :
    ∃ U : OmegaHalfLine α → ℝ, Measurable[hθ.measurableSpace] U ∧
      ∀ᵐ p ∂gameLaw Q, extendedArm p k r = U p.1 + Z p k (r - (p.1.2 (θ p.1) k).toNNReal) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨U, hU, hUe⟩ := exists_measurable_stopped_arm (hQ.ae_mem.mono fun _ h ↦ h.2) hθ k r
  refine ⟨U, hU, ?_⟩
  filter_upwards [hZ, ae_extendedArm_clock hQ, Measure.quasiMeasurePreserving_fst.ae hUe,
    Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem] with p hp hX ⟨t, ht, htk⟩ hτ
  have hpos := clock_nonneg hτ.2 (θ p.1) k
  rw [hp, ht, ← hX, htk]
  rcases le_total r (p.1.2 (θ p.1) k).toNNReal with h | h
  · rw [min_eq_left ((Real.le_toNNReal_iff_coe_le hpos).1 h), Real.toNNReal_coe,
      tsub_eq_zero_of_le h, add_zero, sub_self, add_zero]
  · rw [min_eq_right (Real.toNNReal_le_iff_le_coe.1 h), add_tsub_cancel_of_le h]
    ring

end Restart

section Requests

variable {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Q : Measure (OmegaHalfLine α)}

/-- **The reward of a request is fresh** [INC-P017, proof of Theorem `thm:upper`, Step 2]: given the
past requests, the arm requested `a` and the numbers of requests `c`, the reward has the law
`N(0, M_{c_a + 1} - M_{c_a})`. -/
lemma hasCondDistrib_requestReward (hQ : IsHalfLinePolicy α Q) {M : ℕ → ℕ} (hM : Monotone M)
    (n : ℕ) {κ : Kernel ((Fin n → α × ℝ) × α × (α → ℕ)) ℝ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x =
      gaussianReal 0 ((M (x.2.2 x.2.1 + 1) : ℝ≥0) - (M (x.2.2 x.2.1) : ℝ≥0))) :
    HasCondDistrib (requestReward M n)
      (fun p ↦ (requestHist M n p, requestArm M n p, requestCounts M p.1.2 n)) κ (gameLaw Q) := by
  have := hQ.isProbabilityMeasure
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  have hθ := isStoppingTime_requestTime hclk hM n
  obtain ⟨Z, hZm, hZ, hlaw⟩ :=
    exists_restarted_extendedArm hQ hθ (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
  simp only [WithTop.untopD_coe] at hZ
  choose U hU hUe using fun k (j : ℕ) ↦ exists_extendedArm_eq_add hQ hθ hZ k (M j : ℝ≥0)
  -- the past `d`, `e`; the past rewards `H`, a function of the past and of the other arms
  let d : OmegaHalfLine α → Fin (n + 1) → (α → ℕ) × α := fun ω i ↦
    (requestCounts M ω.2 i, nextArm M (requestCounts M ω.2 i) ω.2)
  let e : OmegaHalfLine α → (α → ℕ → ℝ) × (α → ℝ) := fun ω ↦
    (fun k j ↦ U k j ω, ω.2 (requestTime M (requestCounts M ω.2 n) ω.2))
  let V : α → ((α → ℕ → ℝ) × (α → ℝ)) × (α → C(ℝ≥0, ℝ)) → α → ℕ → ℝ := fun a q k j ↦
    q.1.1 k j + if k = a then 0 else q.2 k ((M j : ℝ≥0) - (q.1.2 k).toNNReal)
  let H : (Fin (n + 1) → (α → ℕ) × α) → ((α → ℕ → ℝ) × (α → ℝ)) × (α → C(ℝ≥0, ℝ)) →
      Fin n → α × ℝ := fun x q i ↦ ((x i.castSucc).2,
    V (x (Fin.last n)).2 q (x i.castSucc).2 ((x i.castSucc).1 (x i.castSucc).2 + 1) -
      V (x (Fin.last n)).2 q (x i.castSucc).2 ((x i.castSucc).1 (x i.castSucc).2))
  have hd : Measurable[hθ.measurableSpace] d := @Measurable.of_eval _ _ _ hθ.measurableSpace _ _
    fun i ↦ measurable_request_of_le hclk hM (Nat.lt_succ_iff.1 i.isLt)
  have he : Measurable[hθ.measurableSpace] e :=
    (@Measurable.of_eval _ _ _ hθ.measurableSpace _ _ fun k ↦
      @Measurable.of_eval _ _ _ hθ.measurableSpace _ _ fun j ↦ hU k j).prodMk
        (measurable_snd.comp (measurable_stopped_coord hθ))
  have hV : ∀ a k j, Measurable fun q ↦ V a q k j := fun a k j ↦ by
    refine Measurable.add (by fun_prop) ?_
    split_ifs
    · exact measurable_const
    · have h : Measurable fun q : ((α → ℕ → ℝ) × (α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦
          (q.2 k, (M j : ℝ≥0) - (q.1.2 k).toNNReal) := by fun_prop
      exact (continuous_eval (F := C(ℝ≥0, ℝ))).measurable.comp h
  have hH : ∀ x, Measurable (H x) := fun x ↦ Measurable.of_eval fun i ↦
    measurable_const.prodMk ((hV _ _ _).sub (hV _ _ _))
  -- the rewards in terms of `d`, `e` and `Z`
  have hae : ∀ᵐ p ∂gameLaw Q, requestHist M n p = H (d p.1) (e p.1, Z p) ∧
      requestReward M n p = Z p (requestArm M n p)
        ((M (requestCounts M p.1.2 n (requestArm M n p) + 1) : ℝ≥0) -
          (M (requestCounts M p.1.2 n (requestArm M n p)) : ℝ≥0)) := by
    filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 (hUe k), hZ,
      Measure.quasiMeasurePreserving_fst.ae hclk] with p hp hpZ hτ
    have hcl : p.1.2 (requestTime M (requestCounts M p.1.2 n) p.1.2) (requestArm M n p) =
        M (requestCounts M p.1.2 n (requestArm M n p)) := clock_requestTime_nextArm hτ M _
    constructor
    · funext i
      refine Prod.ext rfl ?_
      have hle : requestCounts M p.1.2 i (requestArm M i p) + 1 ≤
          requestCounts M p.1.2 n (requestArm M i p) := by
        have := requestCounts_mono M p.1.2 (Nat.succ_le_of_lt i.isLt) (requestArm M i p)
        simpa [requestCounts, requestArm] using this
      have hY : ∀ j ≤ requestCounts M p.1.2 n (requestArm M i p),
          extendedArm p (requestArm M i p) (M j) =
            V (requestArm M n p) (e p.1, Z p) (requestArm M i p) j := by
        intro j hj
        rw [hp]
        simp only [V, e]
        congr 1
        split_ifs with h
        · rw [h] at hj ⊢
          rw [hcl, Real.toNNReal_natCast, tsub_eq_zero_of_le (Nat.cast_le.2 (hM hj)), hpZ,
            add_zero, sub_self]
        · rfl
      change extendedArm p (requestArm M i p) _ - extendedArm p (requestArm M i p) _ = _
      rw [hY _ hle, hY _ (Nat.le_of_succ_le hle)]
      rfl
    · rw [hpZ, hcl, Real.toNNReal_natCast,
        add_tsub_cancel_of_le (Nat.cast_le.2 (hM (Nat.le_succ _)))]
      rfl
  have hc : AEMeasurable (fun p ↦ requestCounts M p.1.2 n) (gameLaw Q) :=
    (NullMeasurable.aemeasurable fun s hs ↦ hθ.measurableSpace_le _
      ((measurable_request_of_le hclk hM le_rfl).fst hs)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
  refine (hasCondDistrib_iff_forall_lintegral_eq ((aemeasurable_requestHist hQ M n).prodMk
    ((aemeasurable_requestArm hQ M n).prodMk hc)) (aemeasurable_request hQ M n).snd).2
      fun g hg ↦ ?_
  -- both sides are integrals of functions of `d`, `e` and `Z`
  let Δ : (α → ℕ) × α → ℝ≥0 := fun x ↦ (M (x.1 x.2 + 1) : ℝ≥0) - (M (x.1 x.2) : ℝ≥0)
  let y : (Fin (n + 1) → (α → ℕ) × α) → ((α → ℕ → ℝ) × (α → ℝ)) × (α → C(ℝ≥0, ℝ)) →
      (Fin n → α × ℝ) × α × (α → ℕ) := fun x q ↦ (H x q, (x (Fin.last n)).2, (x (Fin.last n)).1)
  have hy : ∀ x, Measurable (y x) := fun x ↦ (hH x).prodMk measurable_const
  have : StandardBorelSpace (α → ℕ → ℝ) := inferInstance
  have hφ : ∀ x, Measurable fun q ↦ g (y x q, q.2 (x (Fin.last n)).2 (Δ (x (Fin.last n)))) :=
    fun x ↦ hg.comp ((hy x).prodMk ((ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply (x (Fin.last n)).2).comp measurable_snd)))
  have hψ : ∀ x, Measurable fun q ↦ ∫⁻ z, g (y x q, z) ∂κ (y x q) := fun x ↦
    hg.lintegral_kernel_prod_right'.comp (hy x)
  refine (lintegral_congr_ae (hae.mono fun p hp ↦ ?_)).trans
    ((lintegral_comp_restarted hθ hZm hlaw hd he hφ).trans ((lintegral_congr fun ω ↦ ?_).trans
      ((lintegral_comp_restarted hθ hZm hlaw hd he hψ).symm.trans
        (lintegral_congr_ae (hae.mono fun p hp ↦ ?_)))))
  · rw [hp.1, hp.2]
    rfl
  · -- resample the arm requested
    refine (TauCeti.lintegral_pi_update _
      ((hφ (d ω)).comp measurable_prodMk_left) (d ω (Fin.last n)).2).symm.trans
        (lintegral_congr fun w ↦ ?_)
    have hyw : ∀ v, y (d ω) (e ω, Function.update w (d ω (Fin.last n)).2 v) = y (d ω) (e ω, w) :=
      fun v ↦ by
        have hV : ∀ a k j, V a (e ω, Function.update w a v) k j = V a (e ω, w) k j := fun a k j ↦ by
          simp only [V]
          split_ifs with h
          · rfl
          · rw [Function.update_of_ne h]
        simp only [y, H, hV]
    simp only [Function.comp_apply, hyw, Function.update_self]
    rw [hκ]
    change _ = ∫⁻ z, g (y (d ω) (e ω, w), z) ∂gaussianReal 0 (Δ (d ω (Fin.last n)))
    rw [← (TauCeti.isPreBrownianReal_eval_wienerMeasure.hasLaw_eval _).map_eq]
    exact (lintegral_map (hg.comp measurable_prodMk_left) (ContinuousMap.measurable_eval _)).symm
  · beta_reduce
    rw [hp.1]
    rfl

omit [Nontrivial α] [LinearOrder α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The exponential martingales of independent Brownian motions have mean one
(`Incognita.P001.lintegral_exp_cell_eq_one`), for arms at the points `x`, whose clocks are at `m`,
and that are read up to the levels `c`. -/
lemma lintegral_exp_restarted (h x m : α → ℝ) (c : α → ℝ≥0) (hm : ∀ k, 0 ≤ m k ∧ m k ≤ c k) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (∑ k,
        (h k * (x k + w k (c k - (m k).toNNReal)) - h k ^ 2 * c k / 2)))
      ∂(Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) =
        ENNReal.ofReal (Real.exp (∑ k, h k * x k - (∑ k, h k ^ 2 * m k) / 2)) := by
  obtain ⟨P, U, Y, hY⟩ := Incognita.P001.exists_isStrongModel α
  let s : α → ℝ≥0 := fun k ↦ c k - (m k).toNNReal
  have hs : ∀ k, (s k : ℝ) = c k - m k := fun k ↦ by
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 (hm k).2), Real.coe_toNNReal _ (hm k).1]
  have hexp : ∀ w : α → C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (∑ k,
        (h k * (x k + w k (c k - (m k).toNNReal)) - h k ^ 2 * c k / 2))) =
      ENNReal.ofReal (Real.exp (∑ k, h k * x k - (∑ k, h k ^ 2 * m k) / 2)) *
        ENNReal.ofReal (Real.exp (∑ k, h k * w k (s k) - (∑ k, h k ^ 2 * (s k : ℝ)) / 2)) :=
    fun w ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      simp only [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hs k]
      ring
  have hw : Measurable fun w : α → C(ℝ≥0, ℝ) ↦ ENNReal.ofReal
      (Real.exp (∑ k, h k * w k (s k) - (∑ k, h k ^ 2 * (s k : ℝ)) / 2)) :=
    ((Finset.measurable_fun_sum _ fun k _ ↦ ((ContinuousMap.measurable_eval (s k)).comp
      (measurable_pi_apply k)).const_mul _).sub_const _).exp.ennreal_ofReal
  simp_rw [hexp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← Incognita.P001.map_Y_eq_pi_wienerMeasure hY, lintegral_map hw hY.measurable_Y,
    Incognita.P001.lintegral_exp_cell_eq_one hY, mul_one]

/-- **The likelihood ratio of the rewards of the requests** [INC-P017, proof of Theorem `thm:upper`,
Step 3]: against a function `f` of the past of the request `n`, the exponential of the arms read up
to their levels `M_{c_k}`, with `c` the numbers of requests after the request `n`, has the integral
of the likelihood ratio of the anytime game at the time of this request. -/
lemma lintegral_exp_extendedArm_mul (hQ : IsHalfLinePolicy α Q) {M : ℕ → ℕ} (hM : Monotone M)
    (n : ℕ) (h : α → ℝ)
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (requestTime M (requestCounts M ω.2 n) ω.2 : WithTop ℝ≥0))
    {f : OmegaHalfLine α → ℝ≥0∞} (hf : Measurable[hθ.measurableSpace] f) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (∑ k,
        (h k * extendedArm p k (M (requestCounts M p.1.2 (n + 1) k)) -
          h k ^ 2 * M (requestCounts M p.1.2 (n + 1) k) / 2))) * f p.1 ∂gameLaw Q =
      ∫⁻ ω, ENNReal.ofReal
        (likelihoodAt h (requestTime M (requestCounts M ω.2 n) ω.2) ω) * f ω ∂Q := by
  have := hQ.isProbabilityMeasure
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  obtain ⟨Z, hZm, hZ, hlaw⟩ :=
    exists_restarted_extendedArm hQ hθ (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
  simp only [WithTop.untopD_coe] at hZ
  have hle : ∀ ω : OmegaHalfLine α, ω.2 ∈ halfLineAllocations α → ∀ k,
      0 ≤ ω.2 (requestTime M (requestCounts M ω.2 n) ω.2) k ∧
        ω.2 (requestTime M (requestCounts M ω.2 n) ω.2) k ≤
          (M (requestCounts M ω.2 (n + 1) k) : ℝ≥0) := fun ω hω k ↦ by
    rw [NNReal.coe_natCast]
    exact ⟨clock_nonneg hω _ k, (clock_requestTime_le hω M _ k).trans
      (Nat.cast_le.2 (hM (requestCounts_mono M ω.2 n.le_succ k)))⟩
  -- the function of the past and of the restarted arms
  let ψ : (α → ℕ) → (((α → ℝ) × (α → ℝ)) × ℝ≥0∞) × (α → C(ℝ≥0, ℝ)) → ℝ≥0∞ := fun c q ↦
    ENNReal.ofReal (Real.exp (∑ k, (h k * (q.1.1.1 k +
      q.2 k ((M (c k) : ℝ≥0) - (q.1.1.2 k).toNNReal)) - h k ^ 2 * (M (c k) : ℝ≥0) / 2)))
  have hψ : ∀ c, Measurable (ψ c) := fun c ↦ by
    refine (Finset.measurable_fun_sum _ fun k _ ↦ ?_).exp.ennreal_ofReal
    have he : Measurable fun q : (((α → ℝ) × (α → ℝ)) × ℝ≥0∞) × (α → C(ℝ≥0, ℝ)) ↦
        (q.2 k, (M (c k) : ℝ≥0) - (q.1.1.2 k).toNNReal) := by fun_prop
    exact ((((measurable_pi_apply k).comp measurable_fst.fst.fst).add
      ((continuous_eval (F := C(ℝ≥0, ℝ))).measurable.comp he)).const_mul _).sub_const _
  refine Eq.trans (lintegral_congr_ae ?_) ((lintegral_comp_restarted hθ hZm hlaw
    (measurable_requestCounts_succ hclk hM n) ((measurable_stopped_coord hθ).prodMk hf)
      fun c ↦ (hψ c).mul measurable_fst.snd).trans (lintegral_congr_ae (hclk.mono fun ω hω ↦ ?_)))
  · filter_upwards [hZ, ae_extendedArm_clock hQ,
      Measure.quasiMeasurePreserving_fst.ae hclk] with p hp hX hτ
    simp only [ψ]
    congr 4
    funext k
    rw [hp, add_tsub_cancel_of_le (Real.toNNReal_le_iff_le_coe.2 (hle _ hτ k).2), hX,
      NNReal.coe_natCast]
    ring
  · refine (lintegral_mul_const _ ((hψ _).comp measurable_prodMk_left)).trans ?_
    exact congrArg (· * _) (lintegral_exp_restarted h _ _ _ (hle ω hω))

/-- **The likelihood ratio of the rewards of the requests** [INC-P017, proof of Theorem `thm:upper`,
Step 3]: against a function of the numbers of requests `c` after the request `n`, the exponential of
the arms read up to their levels `M_{c_k}` has the integral of the likelihood ratio of the anytime
game at the time of the request `n`. -/
lemma lintegral_exp_extendedArm (hQ : IsHalfLinePolicy α Q) {M : ℕ → ℕ} (hM : Monotone M)
    (n : ℕ) (h : α → ℝ) (f : (α → ℕ) → ℝ≥0∞) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (∑ k,
        (h k * extendedArm p k (M (requestCounts M p.1.2 (n + 1) k)) -
          h k ^ 2 * M (requestCounts M p.1.2 (n + 1) k) / 2))) *
            f (requestCounts M p.1.2 (n + 1)) ∂gameLaw Q =
      ∫⁻ ω, ENNReal.ofReal
        (likelihoodAt h (requestTime M (requestCounts M ω.2 n) ω.2) ω) *
          f (requestCounts M ω.2 (n + 1)) ∂Q := by
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  exact lintegral_exp_extendedArm_mul hQ hM n h (isStoppingTime_requestTime hclk hM n)
    ((measurable_of_countable f).comp (measurable_requestCounts_succ hclk hM n))

end Requests

end Incognita.P017
