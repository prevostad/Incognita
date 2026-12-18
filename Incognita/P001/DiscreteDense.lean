/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.StepConvergence
public import Incognita.P001.StepCopyLaw
public import Incognita.P001.StepExponential

/-! # P001, `lem:g-step`: discrete policies are dense

The proof of [INC-P001, Lemma `lem:g-step`] (the frozen statement
`Incognita.Statements.P001.discrete_dense`), from its steps proved in the modules `ClockFrozen`,
`StepExponential`, `StepCopy`, `StepCopyLaw` and `StepConvergence`.

Step 1 enlarges the space `(Ω, Q)` of the limit policy by `K` independent Brownian motions
`β_k(t) = y_k(t) - y_k(0)` under Wiener measure, and reads the arms on the clocks
`C_k(t) = τ_k(t ∧ 1) + δ t` with the paths `Z_k(t) = X_k(t ∧ 1) + √δ β_k(t)`. A limit policy is
carried by the paths with `X(0) = 0` and `τ ∈ 𝒜` only almost surely, while `lem:g-time` and the
cells of Step 2 use them on every path: the enlarged space is the subtype of the pairs whose first
coordinate is such a path, a set of full measure (`Incognita.Martingale.comp_subtype_val` keeps the
exponential martingales of `martingale_exp_enlarged`). Steps 2–4 are
`exists_discretePolicy_of_clocks`; Step 5 is `tendsto_integral_map_of_clock_delay`, with the bound
`|X^n_k(t) - X_k(t)| ≤ |Ŷ_k(τ^n_k(t)) - Ŷ_k(C_k(t))| + √δ |β_k(t)|`. The closure claim is
`setOf_isLimitPolicy_eq_closure`.

## Main statements

* `Incognita.P001.discrete_dense`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

/-- The coordinates of an allocation increase by at most the elapsed time. -/
lemma allocations_sub_le {α : Type*} [Fintype α] {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α)
    {a b : I} (hab : a ≤ b) (k : α) :
    0 ≤ τ b k - τ a k ∧ τ b k - τ a k ≤ (b : ℝ) - a := by
  have h0 : ∀ j, 0 ≤ τ b j - τ a j := fun j ↦ sub_nonneg.2 (hτ.1 j hab)
  refine ⟨h0 k, ?_⟩
  have hs : ∑ j, (τ b j - τ a j) = (b : ℝ) - a := by
    rw [Finset.sum_sub_distrib, hτ.2.2, hτ.2.2]
  rw [← hs]
  exact Finset.single_le_sum (f := fun j ↦ τ b j - τ a j) (fun j _ ↦ h0 j) (Finset.mem_univ k)

/-- `t ↦ t ∧ 1` on `[0, ∞)` with values in `[0, 1]`. -/
lemma coe_projIcc_nnreal (t : ℝ≥0) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) : ℝ) = min (t : ℝ) 1 := by
  rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one t.coe_nonneg), min_comm]

/-- [INC-P001, Lemma `lem:g-step`] **The sequence of discrete policies.** For every limit policy
`Q` there are discrete policies `π_n` on the grids `(i/(n+1))_{i ≤ n+1}` with `Q^{π_n} → Q`
weakly. -/
theorem exists_seq_discretePolicy {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (U : Ω₀ → ℝ) (Y : Ω₀ → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P₀ U Y) {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) :
    ∃ π : ℕ → DiscretePolicy α, (∀ n, (π n).grid = TimeGrid.uniform (n + 1) n.succ_pos) ∧
      ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P₀ U Y) atTop (𝓝 (∫ ω, φ ω ∂Q)) := by
  classical
  have := hQ.isProbabilityMeasure
  set K := Fintype.card α with hK
  -- the good paths: `X(0) = 0` and `τ ∈ 𝒜`
  set G : Set (Omega α) := {ω | ω.1 0 = 0 ∧ ω.2 ∈ allocations α} with hG
  have hGm : MeasurableSet G := measurableSet_setOf_mem_allocations α
  -- the Brownian motions of the enlargement
  set W := TauCeti.wienerMeasure with hW
  set B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t y ↦ y t - y 0 with hBdef
  have hBm : ∀ t, Measurable (B t) := fun t ↦
    ((continuous_eval_const t).sub (continuous_eval_const 0)).measurable
  have hB : IsPreBrownianReal B W :=
    TauCeti.isPreBrownianReal_eval_wienerMeasure.congr fun _ ↦
      TauCeti.ae_eval_zero_wienerMeasure.mono fun ω h ↦ by simp [B, h]
  have hBF := hB.isFilteredPreBrownianReal_natural fun t ↦ (hBm t).stronglyMeasurable
  set F := Filtration.natural B fun t ↦ (hBm t).stronglyMeasurable with hF
  -- the enlarged space: the pairs whose first coordinate is a good path
  set μ := Q.prod (Measure.pi fun _ : α ↦ W) with hμ
  set S : Set (Omega α × (α → C(ℝ≥0, ℝ))) := Prod.fst ⁻¹' G with hS
  have hSm : MeasurableSet S := measurable_fst hGm
  have hSc : μ Sᶜ = 0 := by
    have hGc : Q Gᶜ = 0 := ae_iff.1 hQ.ae_mem
    rw [show Sᶜ = Gᶜ ×ˢ (Set.univ : Set (α → C(ℝ≥0, ℝ))) by ext; simp [S], Measure.prod_prod,
      hGc, zero_mul]
  set ν : Measure S := μ.comap Subtype.val with hνdef
  have hν : ν.map Subtype.val = μ := map_comap_subtype_val_of_measure_compl hSm hSc
  have : IsProbabilityMeasure ν := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : S → _)),
      ← Measure.map_apply measurable_subtypeVal MeasurableSet.univ, hν]
    exact measure_univ⟩
  -- the filtration `𝓗_t = 𝓕_{t ∧ 1} ∨ σ(β(r) : r ≤ t)`, on the product and on the subtype
  set Hp : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Omega α × (α → C(ℝ≥0, ℝ)))) :=
    ⟨fun t ↦ MeasurableSpace.comap Prod.fst
        (filtration α (Set.projIcc 0 1 zero_le_one (t : ℝ))) ⊔
      MeasurableSpace.comap Prod.snd
        (⨆ k, MeasurableSpace.comap (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F t)),
      fun s t hst ↦ sup_le_sup (MeasurableSpace.comap_mono ((filtration α).mono
          (Set.monotone_projIcc _ (NNReal.coe_le_coe.2 hst))))
        (MeasurableSpace.comap_mono (iSup_mono fun _ ↦ MeasurableSpace.comap_mono (F.mono hst))),
      fun t ↦ sup_le ((MeasurableSpace.comap_mono ((filtration α).le _)).trans
          measurable_fst.comap_le)
        ((MeasurableSpace.comap_mono (iSup_le fun k ↦ (MeasurableSpace.comap_mono (F.le t)).trans
          (measurable_pi_apply k).comap_le)).trans measurable_snd.comap_le)⟩ with hHp
  set H : Filtration ℝ≥0 (inferInstance : MeasurableSpace S) :=
    ⟨fun t ↦ (Hp t).comap Subtype.val, fun _ _ hst ↦ MeasurableSpace.comap_mono (Hp.mono hst),
      fun t ↦ MeasurableSpace.comap_mono (Hp.le t)⟩ with hH
  have hfst : ∀ (t : ℝ≥0) k, Measurable[Hp t] fun p : Omega α × (α → C(ℝ≥0, ℝ)) ↦
      (p.1.1 (Set.projIcc 0 1 zero_le_one (t : ℝ)) k,
        p.1.2 (Set.projIcc 0 1 zero_le_one (t : ℝ)) k) := by
    intro t k
    have h := (Filtration.stronglyAdapted_natural (u := fun t (ω : Omega α) ↦ (ω.1 t, ω.2 t))
      (fun t ↦ (measurable_coord α t).stronglyMeasurable)
      (Set.projIcc 0 1 zero_le_one (t : ℝ))).measurable
    have h2 := ((measurable_pi_apply k).comp (measurable_fst.comp h)).prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp h))
    exact (h2.comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
  have hsnd : ∀ (t : ℝ≥0) k, Measurable[Hp t] fun p : Omega α × (α → C(ℝ≥0, ℝ)) ↦ B t (p.2 k) := by
    intro t k
    have h : Measurable[F t] (B t) :=
      (Filtration.stronglyAdapted_natural (u := B) (fun t ↦ (hBm t).stronglyMeasurable)
        t).measurable
    have h2 : Measurable[⨆ k, MeasurableSpace.comap (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F t)]
        fun y : α → C(ℝ≥0, ℝ) ↦ B t (y k) :=
      (h.comp (comap_measurable _)).mono (le_iSup (fun k ↦ MeasurableSpace.comap
        (fun y : α → C(ℝ≥0, ℝ) ↦ y k) (F t)) k) le_rfl
    exact (h2.comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl
  have hgood : ∀ x : S, x.val.1.1 0 = 0 ∧ x.val.1.2 ∈ allocations α := fun x ↦ x.prop
  have hproj : ∀ t : I, Set.projIcc (0 : ℝ) 1 zero_le_one ((Real.toNNReal t : ℝ≥0) : ℝ) = t :=
    fun t ↦ by
      rw [Real.coe_toNNReal _ t.prop.1]
      exact Set.projIcc_val zero_le_one t
  -- the sup of `|β_k|` on `[0, 1]`, bounded by `∑_k 2 ‖y_k|_{[0,1]}‖`
  set Bsup : S → ℝ := fun x ↦ ∑ k, 2 * ‖(x.val.2 k).restrict (Set.Icc (0 : ℝ≥0) 1)‖ with hBsup
  have hBsupm : Measurable Bsup := Finset.measurable_sum _ fun k _ ↦
    ((((ContinuousMap.continuous_restrict _).norm).measurable.comp
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_subtypeVal)))).const_mul _
  have hBle : ∀ (x : S) (t : I) k, |B (Real.toNNReal t) (x.val.2 k)| ≤ Bsup x := by
    intro x t k
    have hle : ∀ s : Set.Icc (0 : ℝ≥0) 1, |(x.val.2 k) s| ≤
        ‖(x.val.2 k).restrict (Set.Icc (0 : ℝ≥0) 1)‖ := fun s ↦
      ((x.val.2 k).restrict (Set.Icc (0 : ℝ≥0) 1)).norm_coe_le_norm s
    have ht : Real.toNNReal t ∈ Set.Icc (0 : ℝ≥0) 1 :=
      ⟨by positivity, Real.toNNReal_le_one.2 t.prop.2⟩
    have h1 := hle ⟨_, ht⟩
    have h2 := hle ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    calc |B (Real.toNNReal t) (x.val.2 k)| ≤ 2 * ‖(x.val.2 k).restrict (Set.Icc (0 : ℝ≥0) 1)‖ := by
          simp only [hBdef]
          refine (abs_sub _ _).trans ?_
          linarith
      _ ≤ Bsup x := Finset.single_le_sum
          (f := fun k ↦ 2 * ‖(x.val.2 k).restrict (Set.Icc (0 : ℝ≥0) 1)‖)
          (fun k _ ↦ by positivity) (Finset.mem_univ k)
  -- the copy for `δ = 1/N`, `N > K`
  have key : ∀ N (hKN : K < N), ∃ π : DiscretePolicy α,
      π.grid = TimeGrid.uniform N ((Nat.zero_le _).trans_lt hKN) ∧
      ∃ Xn τn : S → C(I, α → ℝ), ∃ Yh : S → α → C(ℝ≥0, ℝ),
        π.law P₀ U Y = ν.map (fun x ↦ ((Xn x, τn x) : Omega α)) ∧
        Measurable (fun x ↦ ((Xn x, τn x) : Omega α)) ∧ Measurable Yh ∧
        ν.map Yh = Measure.pi (fun _ : α ↦ W) ∧
        (∀ x t k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧ dist r r' ≤ 4 * (K + 1) / N ∧
          |Xn x t k - x.val.1.1 t k| ≤ |Yh x k r - Yh x k r'| + √((N : ℝ)⁻¹) * Bsup x) ∧
        ∀ x t k, |τn x t k - x.val.1.2 t k| ≤ 4 * (K + 1) / N + (N : ℝ)⁻¹ := by
    intro N hKN
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hKN
    set δ : ℝ := (N : ℝ)⁻¹ with hδ
    have hδ0 : 0 < δ := by positivity
    set Z : ℝ≥0 → S → α → ℝ := fun t x k ↦
      x.val.1.1 (Set.projIcc 0 1 zero_le_one (t : ℝ)) k + √δ * B t (x.val.2 k) with hZ
    set C : ℝ≥0 → S → α → ℝ := fun t x k ↦
      x.val.1.2 (Set.projIcc 0 1 zero_le_one (t : ℝ)) k + δ * t with hC
    have hZa : Adapted H Z := fun t ↦ by
      refine @Measurable.of_eval S α (fun _ ↦ ℝ) (H t) _ _ fun k ↦ ?_
      exact ((measurable_fst.comp (hfst t k)).add ((hsnd t k).const_mul _)).comp
        (comap_measurable Subtype.val)
    have hCa : Adapted H C := fun t ↦ by
      refine @Measurable.of_eval S α (fun _ ↦ ℝ) (H t) _ _ fun k ↦ ?_
      exact ((measurable_snd.comp (hfst t k)).add_const _).comp (comap_measurable Subtype.val)
    have hpc : Continuous fun t : ℝ≥0 ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) :=
      continuous_projIcc.comp NNReal.continuous_coe
    have hZc : ∀ x, Continuous fun t ↦ Z t x := fun x ↦ continuous_pi fun k ↦
      ((continuous_apply k).comp (x.val.1.1.continuous.comp hpc)).add
        (continuous_const.mul ((x.val.2 k).continuous.sub continuous_const))
    have hCc : ∀ x, Continuous fun t ↦ C t x := fun x ↦ continuous_pi fun k ↦
      ((continuous_apply k).comp (x.val.1.2.continuous.comp hpc)).add
        (continuous_const.mul NNReal.continuous_coe)
    have hZ0 : ∀ x, Z 0 x = 0 := fun x ↦ funext fun k ↦ by
      simp [hZ, hBdef, (hgood x).1]
    have hC0 : ∀ x, C 0 x = 0 := fun x ↦ funext fun k ↦ by
      simp [hC, (hgood x).2.2.1]
    have hslope : ∀ x k (u t : ℝ≥0), u ≤ t →
        δ * ((t : ℝ) - u) ≤ C t x k - C u x k ∧ C t x k - C u x k ≤ (1 + δ) * ((t : ℝ) - u) := by
      intro x k u t hut
      have h := allocations_sub_le (hgood x).2 (Set.monotone_projIcc zero_le_one
        (NNReal.coe_le_coe.2 hut)) k
      rw [coe_projIcc_nnreal, coe_projIcc_nnreal] at h
      have hm := abs_min_sub_min_le_max (t : ℝ) 1 u 1
      rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hut)),
        max_eq_left (sub_nonneg.2 (NNReal.coe_le_coe.2 hut))] at hm
      simp only [hC]
      constructor <;> nlinarith [le_abs_self (min (t : ℝ) 1 - min (u : ℝ) 1)]
    have hsum : ∀ x (t : ℝ≥0), (t : ℝ) ≤ 1 → ∑ k, C t x k = (1 + K * δ) * t := by
      intro x t ht
      simp only [hC, Finset.sum_add_distrib, (hgood x).2.2.2, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, coe_projIcc_nnreal, min_eq_left ht]
      ring
    have hexp : ∀ h : α → ℝ, Martingale
        (fun t x ↦ Real.exp (∑ k, h k * Z t x k - 1 / 2 * ∑ k, h k ^ 2 * C t x k)) H ν :=
      fun h ↦ Incognita.Martingale.comp_subtype_val
        (martingale_exp_enlarged hQ hBF hδ0.le Hp (fun _ ↦ rfl) h) hSm hSc H fun _ ↦ rfl
    have hCm : ∀ x k, StrictMono fun t ↦ C t x k := fun x k u t hut ↦ by
      have h1 := (hslope x k u t hut.le).1
      have h2 : (0 : ℝ) < (t : ℝ) - u := sub_pos.2 (NNReal.coe_lt_coe.2 hut)
      nlinarith
    set Yhat : ℝ → S → α → ℝ := fun r x k ↦
      Z (Function.invFun (fun t ↦ C t x k) r) x k with hYhatdef
    have hYhat : ∀ t x k, Yhat (C t x k) x k = Z t x k := fun t x k ↦ by
      simp only [hYhatdef]
      rw [Function.leftInverse_invFun (hCm x k).injective t]
    obtain ⟨π, hπg, Xn, τn, hlaw, hmeas, hXeq, hτb, hdelay, hYm⟩ :=
      exists_discretePolicy_of_clocks P₀ U Y hM ν H Z C hZa hCa hZc hCc hZ0 hC0 hKN hslope hsum
        hexp Yhat hYhat
    -- `Ŷ` is a `K`-dimensional Brownian motion (`clock_brownian` at `s = 0`)
    have hC0' : ∀ x k, C 0 x k = 0 := fun x k ↦ by rw [hC0 x, Pi.zero_apply]
    have hY0 : ∀ x k, Yhat 0 x k = 0 := fun x k ↦ by
      have := hYhat 0 x k
      rwa [hC0', hZ0, Pi.zero_apply] at this
    have hcb := clock_brownian ν H Z C hZa hCa hZc hCc hZ0 hC0 δ (1 + δ) hδ0 (by linarith)
      hslope hexp Yhat hYhat 0
    simp only [hC0', zero_add, hY0, sub_zero] at hcb
    obtain ⟨hYmeas, hYlaw⟩ := map_paths_eq_pi_wienerMeasure (Y := fun (t : ℝ≥0) x k ↦ Yhat t x k)
      (fun t ↦ measurable_pi_iff.2 (hYm t)) (fun x ↦ continuous_pi fun k ↦ hcb.2.2.1 x k)
      hcb.1 hcb.2.1
    refine ⟨π, hπg, Xn, τn, _, hlaw, hmeas, hYmeas, hYlaw, fun x t k ↦ ?_, fun x t k ↦ ?_⟩
    · -- the paths: `X^N_k(t) - X_k(t) = Ŷ_k(τ^N_k(t)) - Ŷ_k(C_k(t)) + √δ β_k(t)`
      have hCt : C (Real.toNNReal t) x k = x.val.1.2 t k + δ * t := by
        simp only [hC, Real.coe_toNNReal _ t.prop.1, Set.projIcc_val]
      have hZt : Z (Real.toNNReal t) x k =
          x.val.1.1 t k + √δ * B (Real.toNNReal t) (x.val.2 k) := by
        simp only [hZ, hproj]
      have hτt := mem_Icc_of_mem_allocations _ (hgood x).2 t k
      have hCnn : 0 ≤ C (Real.toNNReal t) x k := by
        rw [hCt]; exact add_nonneg hτt.1 (mul_nonneg hδ0.le t.prop.1)
      refine ⟨Real.toNNReal (τn x t k), Real.toNNReal (C (Real.toNNReal t) x k), ?_, ?_, ?_, ?_⟩
      · rw [Real.toNNReal_le_iff_le_coe]
        exact (hτb x t k).2.trans (by norm_num)
      · rw [Real.toNNReal_le_iff_le_coe, hCt]
        have hδ1 : δ ≤ 1 := by
          rw [hδ]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.zero_le _).trans_lt hKN)
        have := mul_le_mul hδ1 t.prop.2 t.prop.1 zero_le_one
        push_cast
        linarith [hτt.2]
      · rw [NNReal.dist_eq, Real.coe_toNNReal _ (hτb x t k).1, Real.coe_toNNReal _ hCnn]
        exact hdelay x t k
      · simp only [ContinuousMap.coe_mk, Real.coe_toNNReal _ (hτb x t k).1,
          Real.coe_toNNReal _ hCnn]
        rw [hXeq, hYhat, hZt]
        have hB := hBle x t k
        have hs : 0 ≤ √δ := Real.sqrt_nonneg _
        calc |Yhat (τn x t k) x k - x.val.1.1 t k|
            = |(Yhat (τn x t k) x k - (x.val.1.1 t k + √δ * B (Real.toNNReal t) (x.val.2 k))) +
                √δ * B (Real.toNNReal t) (x.val.2 k)| := by ring_nf
          _ ≤ |Yhat (τn x t k) x k - (x.val.1.1 t k + √δ * B (Real.toNNReal t) (x.val.2 k))| +
                √δ * |B (Real.toNNReal t) (x.val.2 k)| := by
              rw [← abs_of_nonneg hs, ← abs_mul, abs_of_nonneg hs]
              exact abs_add_le _ _
          _ ≤ _ := by gcongr
    · -- the clocks: `|τ^N - τ| ≤ |τ^N - C| + δ t`
      have hCt : C (Real.toNNReal t) x k = x.val.1.2 t k + δ * t := by
        simp only [hC, Real.coe_toNNReal _ t.prop.1, Set.projIcc_val]
      have h1 := hdelay x t k
      rw [hCt] at h1
      have h2 : δ * t ≤ δ := mul_le_of_le_one_right hδ0.le t.prop.2
      have h3 : 0 ≤ δ * t := mul_nonneg hδ0.le t.prop.1
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
  choose πc hπcg Xn τn Yh hlaw hmeas hYm hYlaw hX hτ using key
  -- the sequence: the copy for `N = n + 1 > K`, any policy on the grid otherwise
  set π : ℕ → DiscretePolicy α := fun n ↦ if h : K < n + 1 then πc (n + 1) h else
    ⟨TimeGrid.uniform (n + 1) n.succ_pos, fun _ _ _ ↦ (K : ℝ)⁻¹, fun _ ↦ measurable_const,
      fun _ _ ↦ LMLExplore.uniform_mem_simplex α⟩ with hπ
  refine ⟨π, fun n ↦ ?_, fun φ ↦ ?_⟩
  · simp only [hπ]
    split_ifs with h
    · exact hπcg (n + 1) h
    · rfl
  -- Step 5, along the shifted sequence `n = m + K`
  rw [← Filter.tendsto_add_atTop_iff_nat K]
  have hKm : ∀ m, K < m + K + 1 := fun m ↦ by omega
  have hlawm : ∀ m, (π (m + K)).law P₀ U Y =
      ν.map (fun x ↦ ((Xn (m + K + 1) (hKm m) x, τn (m + K + 1) (hKm m) x) : Omega α)) :=
    fun m ↦ by
      simp only [hπ, hKm m, ↓reduceDIte]
      exact hlaw _ _
  simp only [hlawm]
  have hQν : ν.map (fun x : S ↦ ((x.val.1.1, x.val.1.2) : Omega α)) = Q := by
    have : (fun x : S ↦ ((x.val.1.1, x.val.1.2) : Omega α)) = Prod.fst ∘ Subtype.val := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_subtypeVal, hν, hμ,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hQν]
  have h1 : Tendsto (fun m : ℕ ↦ ((m + K + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m ↦ show m ≤ m + K + 1 by omega) tendsto_id))
  have hρ : Tendsto (fun m : ℕ ↦ 4 * ((K : ℝ) + 1) / ((m + K + 1 : ℕ) : ℝ) +
      ((m + K + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (h1.const_mul (4 * ((K : ℝ) + 1))).add h1
  have hε : Tendsto (fun m : ℕ ↦ √(((m + K + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  exact tendsto_integral_map_of_clock_delay (P := ν) (μ := Measure.pi fun _ : α ↦ W)
    (X := fun x ↦ x.val.1.1) (τ := fun x ↦ x.val.1.2)
    (Xn := fun m ↦ Xn (m + K + 1) (hKm m)) (τn := fun m ↦ τn (m + K + 1) (hKm m))
    (fun m ↦ hmeas _ _) (Yh := fun m ↦ Yh (m + K + 1) (hKm m)) (fun m ↦ hYm _ _)
    (fun m ↦ hYlaw _ _) hBsupm hρ hε
    (fun m x t k ↦ by
      obtain ⟨r, r', hr, hr', hd, hle⟩ := hX _ (hKm m) x t k
      exact ⟨r, r', hr, hr', hd.trans (le_add_of_nonneg_right (by positivity)), hle⟩)
    (fun m x t k ↦ hτ _ (hKm m) x t k) φ

/-- [INC-P001, Lemma `lem:g-step`] **Discrete policies are dense.** For every limit policy
`Q ∈ 𝒲` there are discrete policies `π_n` with grids `(i/(n+1))_{i ≤ n+1}` such that
`Q^{π_n} → Q` weakly, and `𝒲` is the weak closure of `{Q^π : π ∈ 𝒟}`.

The sequence is `exists_seq_discretePolicy` (Steps 1–5 of the paper's proof); the closure is
`setOf_isLimitPolicy_eq_closure` (`lem:g-disc`(b) and the closedness of `𝒲`). -/
theorem discrete_dense
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) :
    (∃ π : ℕ → Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
      (∀ n, (π n).grid =
        Incognita.StochasticBandits.LimitGame.TimeGrid.uniform (n + 1) n.succ_pos) ∧
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) Filter.atTop
          (nhds (∫ ω, φ ω ∂Q))) ∧
    {Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) |
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q' : MeasureTheory.Measure _)} =
      closure {Q' : MeasureTheory.ProbabilityMeasure
          (Incognita.StochasticBandits.LimitGame.Omega α) |
        ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
          (Q' : MeasureTheory.Measure _) = π.law P U Y} := by
  refine ⟨exists_seq_discretePolicy P U Y hM hQ, ?_⟩
  have h := setOf_isLimitPolicy_eq_closure hM (fun _ ↦ True) fun Q hQ ↦ by
    obtain ⟨π, -, hπ⟩ := exists_seq_discretePolicy P U Y hM hQ
    exact ⟨π, fun _ ↦ trivial, hπ⟩
  simpa only [true_and] using h

end Incognita.P001
