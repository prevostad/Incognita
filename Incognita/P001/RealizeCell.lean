/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BridgeBatched
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.MeasureTheory.Measure.ContinuousMap
public import Incognita.ForMathlib.Probability.Kernel.CompProdMap

/-! # P001, `lem:g-real`, Step 1: the cell kernel of a filtered Brownian motion

Step 1 of the proof of the frozen statement `Incognita.Statements.P001.realize_discrete`
[INC-P001, Lemma `lem:g-real`]: on a probability space `(Ω', P')` with a filtration `𝒢` on
`[0, 1]` and a `K`-dimensional `𝒢`-Brownian motion `B` (adapted, continuous, `B(0) = 0`, the
increment `B(t) - B(s)` independent of `𝒢_s` with law `𝒩(0, (t - s) I_K)`), the cell path
`s ↦ √p ⊙ (B(a + s Δ) - B(a))`, `s ∈ [0, 1]`, has, given `𝒢_a`, the law `γ_0(Δ p, ·)` of
`lem:g-disc`(a), for every `𝒢_a`-measurable `p`.

The paper says "`B(t_i + ·) - B(t_i)` is a Brownian motion independent of `𝒢_{t_i}` (Brownian
scaling)". Here this is proved from the increments: on each grid `0 = s_0 < ⋯ < s_N` of `[0, 1]`,
the increments of `B` at the times `a + s_j Δ` and those of a standard Brownian motion `Y` at the
times `Δ s_j` satisfy the same product formula on every `A ∈ 𝒢_a`
(`measure_inter_iInter_increments`, `map_restrict_increments`), and a finite law on
`C([0, 1], ℝ^α)` is determined by its values on these grids
(`measure_ext_of_forall_grid_unitInterval`, from Tau Ceti's
`continuousMap_measure_ext_of_forall_finset_map_restrict_eq`). Brownian scaling is then
`map_scaledPath_drift` (the path `s ↦ Y(Δ s)` has the law of `√Δ Y`).

## Main statements

* `Incognita.P001.map_restrict_cellIncrement`: on every `A ∈ 𝒢_a`, the law of the increment path
  `s ↦ B(a + s Δ) - B(a)` is `P'(A)` times the law of `s ↦ Y(Δ s)` on a strong model.
* `Incognita.P001.map_cellPath_eq_compProd`: the cell kernel,
  `law(Z, c) = law(Z) ⊗ₘ γ_0(Δ p(Z), ·)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Increments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [MeasurableSpace E]

/-- **Independent increments, the product formula**: if each increment `D_j` is measurable for
`F_{j+1}`, independent of `F_j` and of law `μ_j`, then
`P(A ∩ ⋂_{j < N} {D_j ∈ S_j}) = P(A) ∏_{j < N} μ_j(S_j)` for every `A ∈ F_0`. -/
lemma measure_inter_iInter_increments (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (hFle : ∀ j, F j ≤ mΩ) (D : ℕ → Ω → E) (hDm : ∀ j, Measurable[F (j + 1)] (D j))
    (hDi : ∀ j, Indep (MeasurableSpace.comap (D j) inferInstance) (F j) P)
    (μ : ℕ → Measure E) (hDl : ∀ j, P.map (D j) = μ j) {A : Set Ω} (hA : MeasurableSet[F 0] A)
    (S : ℕ → Set E) (hS : ∀ j, MeasurableSet (S j)) (N : ℕ) :
    MeasurableSet[F N] (A ∩ ⋂ j ∈ Finset.range N, D j ⁻¹' S j) ∧
      P (A ∩ ⋂ j ∈ Finset.range N, D j ⁻¹' S j) = P A * ∏ j ∈ Finset.range N, μ j (S j) := by
  induction N with
  | zero => simpa using hA
  | succ N ih =>
    have hset : A ∩ ⋂ j ∈ Finset.range (N + 1), D j ⁻¹' S j =
        D N ⁻¹' S N ∩ (A ∩ ⋂ j ∈ Finset.range N, D j ⁻¹' S j) := by
      ext ω
      simp only [Finset.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨hA, h⟩
        exact ⟨h N (Nat.lt_succ_self N), hA, fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩
      · rintro ⟨hN, hA, h⟩
        refine ⟨hA, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        exacts [h j hj, hN]
    have hDN : MeasurableSet[F (N + 1)] (D N ⁻¹' S N) := hDm N (hS N)
    refine ⟨?_, ?_⟩
    · rw [hset]
      exact hDN.inter (hF (Nat.le_succ N) _ ih.1)
    · rw [hset, (Indep_iff _ _ _).1 (hDi N) _ _ ⟨S N, hS N, rfl⟩ ih.1, ih.2,
        ← Measure.map_apply ((hDm N).mono (hFle _) le_rfl) (hS N), hDl N,
        Finset.prod_range_succ]
      ring

/-- **Independent increments, the law of the vector of increments** on `A ∈ F_0`:
`law_{P|A}(D_0, …, D_{N-1}) = P(A) ⨂_j μ_j`. -/
lemma map_restrict_increments [IsFiniteMeasure P] (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (hFle : ∀ j, F j ≤ mΩ) (D : ℕ → Ω → E) (hDm : ∀ j, Measurable[F (j + 1)] (D j))
    (hDi : ∀ j, Indep (MeasurableSpace.comap (D j) inferInstance) (F j) P)
    (μ : ℕ → Measure E) [∀ j, IsProbabilityMeasure (μ j)] (hDl : ∀ j, P.map (D j) = μ j)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) (N : ℕ) :
    (P.restrict A).map (fun ω (j : Fin N) ↦ D j ω) = P A • Measure.pi fun j : Fin N ↦ μ j := by
  have hDm' : ∀ j, Measurable (D j) := fun j ↦ (hDm j).mono (hFle _) le_rfl
  have hV : Measurable fun ω (j : Fin N) ↦ D j ω := measurable_pi_iff.2 fun j ↦ hDm' j
  have hAm : MeasurableSet A := hFle 0 _ hA
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    set S : ℕ → Set E := fun j ↦ if h : j < N then s ⟨j, h⟩ else Set.univ with hSdef
    have hS : ∀ j, MeasurableSet (S j) := fun j ↦ by
      simp only [hSdef]
      split_ifs with h
      exacts [hs ⟨j, h⟩ (Set.mem_univ _), MeasurableSet.univ]
    have h := (measure_inter_iInter_increments F hF hFle D hDm hDi μ hDl hA S hS N).2
    have hpre : (fun ω (j : Fin N) ↦ D j ω) ⁻¹' Set.univ.pi s ∩ A =
        A ∩ ⋂ j ∈ Finset.range N, D j ⁻¹' S j := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter,
        Finset.mem_range, hSdef]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun j hj ↦ by simpa [hj] using h1 ⟨j, hj⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun j ↦ by simpa [j.isLt] using h2 j j.isLt, h1⟩
    rw [Measure.map_apply hV (MeasurableSet.univ_pi fun j ↦ hs j (Set.mem_univ _)),
      Measure.restrict_apply (hV (MeasurableSet.univ_pi fun j ↦ hs j (Set.mem_univ _))), hpre, h,
      smul_apply, Measure.pi_pi, smul_eq_mul, ← Fin.prod_univ_eq_prod_range]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [hSdef, j.isLt]
  · rw [Measure.map_apply hV MeasurableSet.univ, Measure.restrict_apply (hV MeasurableSet.univ),
      Set.preimage_univ, Set.univ_inter, smul_apply, measure_univ, smul_eq_mul, mul_one]

end Increments

section Grid

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- **Finite measures on `C([0, 1], ℝ^α)` are determined by their grids**: a measure `μ` with the
same laws of the values `(x(t_i))_i` as a finite measure `ν`, on every strictly increasing grid `t`
of `[0, 1]` starting at `0`, is `ν` (Tau Ceti's
`TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq`), as
`measure_ext_of_forall_grid` on `C([0, ∞), ℝ)^α`. -/
lemma measure_ext_of_forall_grid_unitInterval [Finite α] {μ ν : Measure C(I, α → ℝ)}
    [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin (n + 1) → I), StrictMono t → t 0 = 0 →
      μ.map (fun x (i : Fin (n + 1)) ↦ x (t i)) = ν.map (fun x (i : Fin (n + 1)) ↦ x (t i))) :
    μ = ν := by
  classical
  have := Fintype.ofFinite α
  refine TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun S ↦ ?_
  set S' := insert 0 S with hS'
  have hcard : S'.card = (S'.card - 1) + 1 := by
    have := Finset.card_pos.2 (⟨0, Finset.mem_insert_self 0 S⟩ : S'.Nonempty)
    omega
  set e := S'.orderIsoOfFin hcard
  set t : Fin (S'.card - 1 + 1) → I := fun i ↦ (e i : I) with htdef
  have ht : StrictMono t := fun i j hij ↦ e.strictMono hij
  have ht0 : t 0 = 0 := by
    simp only [htdef, e, Finset.coe_orderIsoOfFin_apply]
    have h0 := Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)
    rw [show (⟨0, Nat.succ_pos _⟩ : Fin (S'.card - 1 + 1)) = 0 from rfl] at h0
    rw [h0]
    exact le_antisymm (Finset.min'_le S' 0 (Finset.mem_insert_self 0 S)) unitInterval.nonneg'
  set Sel : (Fin (S'.card - 1 + 1) → α → ℝ) → (S → α → ℝ) := fun x τ ↦
    x (e.symm ⟨τ, Finset.mem_insert_of_mem τ.property⟩) with hSel
  have hSm : Measurable Sel := measurable_pi_iff.2 fun τ ↦ measurable_pi_apply _
  have hgv : Measurable fun (x : C(I, α → ℝ)) (i : Fin (S'.card - 1 + 1)) ↦ x (t i) :=
    measurable_pi_iff.2 fun i ↦ (continuous_eval_const (t i)).measurable
  have hcomp : (fun x : C(I, α → ℝ) ↦ S.restrict (x : I → α → ℝ)) =
      Sel ∘ fun (x : C(I, α → ℝ)) (i : Fin (S'.card - 1 + 1)) ↦ x (t i) := by
    funext x
    funext τ
    simp only [Function.comp_apply, Finset.restrict, hSel, htdef, OrderIso.apply_symm_apply]
  rw [hcomp, ← Measure.map_map hSm hgv, ← Measure.map_map hSm hgv, h _ t ht ht0]

omit [Fintype α] in
/-- The values of a path `x` with `x(0) = 0` on a grid `t` starting at `0` are the partial sums of
its increments on the grid. -/
lemma grid_eq_sum_increments {n : ℕ} {t : Fin (n + 1) → I} (ht0 : t 0 = 0) {x : C(I, α → ℝ)}
    (hx : x 0 = 0) (i : ℕ) (hi : i ≤ n) :
    x (t ⟨i, by omega⟩) = ∑ j ∈ Finset.range i,
      (if h : j < n then x (t (Fin.succ ⟨j, h⟩)) - x (t (Fin.castSucc ⟨j, h⟩)) else 0) := by
  induction i with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; rw [← hx, ← ht0]; rfl
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih (by omega),
      dite_eq_left_of_eq_true (eq_true (by omega : i < n))]
    simp only [Fin.succ_mk, Fin.castSucc_mk]
    abel

end Grid

section Cell

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}

omit [Fintype α] in
/-- On a strong model, the arm paths form a vector pre-Brownian motion (Tau Ceti's
`IsPreBrownianVector`). -/
lemma isPreBrownianVector_of_isStrongModel (hM : IsStrongModel α P U Y) :
    TauCeti.Probability.IsPreBrownianVector (fun k t ω ↦ Y ω k t) P where
  isPreBrownianReal := hM.brownian
  iIndepFun := hM.iIndep.comp (fun _ (y : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ y t)
    fun _ ↦ measurable_pi_iff.2 fun t ↦ (continuous_eval_const t).measurable

/-- **The increment path of a `𝒢`-Brownian motion on a cell** [INC-P001, Lemma `lem:g-real`,
Step 1]: for `a ∈ [0, 1]`, `Δ ≥ 0` with `a + Δ ≤ 1`, the path `W(s) = B(a + s Δ) - B(a)`,
`s ∈ [0, 1]`, has on every `A ∈ 𝒢_a` the law `P'(A)` times the law of `V(s) = Y(Δ s)` on a strong
model. In particular `W` has the law of `V` and is independent of `𝒢_a`. -/
lemma map_restrict_cellIncrement [IsProbabilityMeasure P'] (hM : IsStrongModel α P U Y)
    (G : Filtration I mΩ') {B : I → Ω' → α → ℝ} (hBa : Adapted G B)
    (hBi : ∀ s t : I, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (G s) P')
    (hBl : ∀ s t : I, s ≤ t → HasLaw (fun ω ↦ B t ω - B s ω)
      (Measure.pi fun _ : α ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) P')
    (a : I) {Δ : ℝ} (hΔ : 0 ≤ Δ) (haΔ : (a : ℝ) + Δ ≤ 1) {W : Ω' → C(I, α → ℝ)}
    (hW : ∀ ω s, W ω s = B (Set.projIcc 0 1 zero_le_one (a + s * Δ)) ω - B a ω)
    {V : Ω → C(I, α → ℝ)} (hV : ∀ ω s k, V ω s k = Y ω k (Real.toNNReal (s * Δ)))
    {A : Set Ω'} (hA : MeasurableSet[G a] A) :
    (P'.restrict A).map W = P' A • P.map V := by
  classical
  have hP := hM.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hBa t).mono (G.le t) le_rfl
  have hWm : Measurable W := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
    simp_rw [hW]
    exact (hBm _).sub (hBm _)
  have hVm : Measurable V := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp_rw [hV]
    exact (continuous_eval_const _).measurable.comp ((measurable_pi_apply k).comp hM.measurable_Y)
  have hproj : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ((Set.projIcc (0 : ℝ) 1 zero_le_one x : I) : ℝ) = x :=
    fun x h0 h1 ↦ by rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
  have hW0 : ∀ ω, W ω 0 = 0 := fun ω ↦ by
    rw [hW, Set.Icc.coe_zero, zero_mul, add_zero, Set.projIcc_val, sub_self]
  have hY0 : ∀ᵐ ω ∂P, V ω 0 = 0 := by
    have : ∀ᵐ y ∂(P.map Y), ∀ k, y k 0 = 0 := by
      rw [map_Y_eq_pi_wienerMeasure hM]
      exact Filter.eventually_all.2 fun k ↦
        (measurePreserving_eval (fun _ : α ↦ TauCeti.wienerMeasure) k).quasiMeasurePreserving.ae
          TauCeti.ae_eval_zero_wienerMeasure
    filter_upwards [ae_of_ae_map hM.measurable_Y.aemeasurable this] with ω hω
    funext k
    rw [hV, Set.Icc.coe_zero, zero_mul, Real.toNNReal_zero]
    exact hω k
  have := (P.map V).smul_finite (measure_ne_top P' A)
  refine measure_ext_of_forall_grid_unitInterval fun n t ht ht0 ↦ ?_
  -- the grid, its times in the cell and on the clock of `Y`
  set sq : ℕ → I := fun j ↦ t ⟨min j n, by omega⟩ with hsq
  have hsqm : Monotone sq := fun i j hij ↦
    ht.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
  have hsq0 : sq 0 = 0 := by rw [← ht0]; rfl
  set r : ℕ → I := fun j ↦ Set.projIcc 0 1 zero_le_one (a + sq j * Δ) with hrdef
  have hr : ∀ j, (r j : ℝ) = a + sq j * Δ := fun j ↦ hproj _
    (add_nonneg a.property.1 (mul_nonneg (sq j).property.1 hΔ))
    (by nlinarith [(sq j).property.2, a.property.1, (sq j).property.1])
  have hrm : Monotone r := fun i j hij ↦ Subtype.coe_le_coe.1 (by
    rw [hr, hr]; nlinarith [Subtype.coe_le_coe.2 (hsqm hij)])
  have hr0 : r 0 = a := by
    simp only [hrdef, hsq0, Set.Icc.coe_zero, zero_mul, add_zero, Set.projIcc_val]
  set u : ℕ → ℝ≥0 := fun j ↦ Real.toNNReal (sq j * Δ) with hudef
  have hu : ∀ j, (u j : ℝ) = sq j * Δ := fun j ↦
    Real.coe_toNNReal _ (mul_nonneg (sq j).property.1 hΔ)
  have hum : Monotone u := fun i j hij ↦ Real.toNNReal_le_toNNReal
    (mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 (hsqm hij)) hΔ)
  -- the laws of the increments
  set μ : ℕ → Measure (α → ℝ) := fun j ↦
    Measure.pi fun _ : α ↦ gaussianReal 0 (Real.toNNReal ((r (j + 1) : ℝ) - r j)) with hμ
  have hvar : ∀ j, Real.toNNReal ((r (j + 1) : ℝ) - r j) = u (j + 1) - u j := fun j ↦ by
    refine NNReal.eq ?_
    rw [NNReal.coe_sub (hum j.le_succ), hu, hu, hr, hr,
      Real.coe_toNNReal _ (by nlinarith [Subtype.coe_le_coe.2 (hsqm j.le_succ)])]
    ring
  -- the side of `B`
  set D' : ℕ → Ω' → α → ℝ := fun j ω ↦ B (r (j + 1)) ω - B (r j) ω with hD'
  have hP' := map_restrict_increments (fun j ↦ G (r j)) (fun i j hij ↦ G.mono (hrm hij))
    (fun j ↦ G.le _) D' (fun j ↦ (hBa _).sub ((hBa _).mono (G.mono (hrm j.le_succ)) le_rfl))
    (fun j ↦ hBi _ _ (hrm j.le_succ)) μ (fun j ↦ (hBl _ _ (hrm j.le_succ)).map_eq)
    (show MeasurableSet[G (r 0)] A by rwa [hr0]) n
  -- the side of `Y`
  have hYv := isPreBrownianVector_of_isStrongModel hM
  set F : ℕ → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap
    (fun ω (k : α) (v : Set.Iic (u j)) ↦ Y ω k v) inferInstance with hF
  have hpast : ∀ j, Measurable fun ω (k : α) (v : Set.Iic (u j)) ↦ Y ω k v := fun j ↦
    measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun v ↦
      (continuous_eval_const _).measurable.comp ((measurable_pi_apply k).comp hM.measurable_Y)
  have hevF : ∀ j (v : ℝ≥0) (hv : v ≤ u j) k, Measurable[F j] fun ω ↦ Y ω k v := by
    intro j v hv k
    have h1 : Measurable[F j] fun ω (k : α) (v : Set.Iic (u j)) ↦ Y ω k v := comap_measurable _
    exact (measurable_pi_apply (⟨v, hv⟩ : Set.Iic (u j))).comp ((measurable_pi_apply k).comp h1)
  have hFm : Monotone F := fun i j hij ↦ by
    have hres : Measurable fun (f : α → Set.Iic (u j) → ℝ) (k : α) (v : Set.Iic (u i)) ↦
        f k ⟨v, v.property.trans (hum hij)⟩ :=
      measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun v ↦
        (measurable_pi_apply _).comp (measurable_pi_apply k)
    change MeasurableSpace.comap ((fun (f : α → Set.Iic (u j) → ℝ) (k : α) (v : Set.Iic (u i)) ↦
        f k ⟨v, v.property.trans (hum hij)⟩) ∘ fun ω (k : α) (v : Set.Iic (u j)) ↦ Y ω k v)
      inferInstance ≤ F j
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  set D : ℕ → Ω → α → ℝ := fun j ω k ↦ Y ω k (u (j + 1)) - Y ω k (u j) with hD
  have hDF : ∀ j, Measurable[F (j + 1)] (D j) := fun j ↦ by
    have hg : Measurable fun (f : α → Set.Iic (u (j + 1)) → ℝ) (k : α) ↦
        f k ⟨u (j + 1), le_rfl⟩ - f k ⟨u j, hum j.le_succ⟩ :=
      measurable_pi_iff.2 fun k ↦ Measurable.sub
        (f := fun x : α → Set.Iic (u (j + 1)) → ℝ ↦ x k ⟨u (j + 1), le_rfl⟩)
        (g := fun x ↦ x k ⟨u j, hum j.le_succ⟩) (by fun_prop) (by fun_prop)
    exact hg.comp (comap_measurable _)
  have hPY := map_restrict_increments (P := P) F hFm (fun j ↦ (hpast j).comap_le) D hDF
    (fun j ↦ (IndepFun_iff_Indep _ _ _).1 (hYv.indepFun_sub_past (hum j.le_succ)))
    μ (fun j ↦ by simp only [hμ, hvar]; exact (hYv.hasLaw_sub_pi (hum j.le_succ)).map_eq)
    MeasurableSet.univ n
  rw [Measure.restrict_univ, measure_univ, one_smul] at hPY
  -- the values on the grid are the partial sums of the increments
  set Ssum : (Fin n → α → ℝ) → Fin (n + 1) → α → ℝ := fun d i ↦
    ∑ j ∈ Finset.range i, if h : j < n then d ⟨j, h⟩ else 0 with hSs
  have hSsm : Measurable Ssum := measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun j _ ↦ by
    split_ifs
    exacts [measurable_pi_apply _, measurable_const]
  have hvm : Measurable fun (x : C(I, α → ℝ)) (i : Fin (n + 1)) ↦ x (t i) :=
    measurable_pi_iff.2 fun i ↦ (continuous_eval_const (t i)).measurable
  have hsqs : ∀ j (h : j < n), sq (j + 1) = t (Fin.succ ⟨j, h⟩) ∧ sq j = t (Fin.castSucc ⟨j, h⟩) :=
    fun j h ↦ ⟨congrArg t (Fin.ext (by simp; omega)), congrArg t (Fin.ext (by simp; omega))⟩
  have hvals : ∀ x : C(I, α → ℝ), x 0 = 0 → (fun i : Fin (n + 1) ↦ x (t i)) =
      Ssum fun j : Fin n ↦ x (t j.succ) - x (t j.castSucc) := fun x hx ↦ by
    funext i
    rw [show t i = t ⟨i, by omega⟩ from rfl, grid_eq_sum_increments ht0 hx i (by omega)]
  clear_value Ssum
  have hD'v : ∀ ω, (fun i : Fin (n + 1) ↦ W ω (t i)) = Ssum fun j : Fin n ↦ D' j ω := fun ω ↦ by
    rw [hvals _ (hW0 ω)]
    congr 1
    funext j
    obtain ⟨h1, h2⟩ := hsqs j j.isLt
    simp only [hD', hW, hrdef, h1, h2]
    abel
  have hDv : ∀ᵐ ω ∂P, (fun i : Fin (n + 1) ↦ V ω (t i)) = Ssum fun j : Fin n ↦ D j ω := by
    filter_upwards [hY0] with ω hω
    rw [hvals _ hω]
    congr 1
    funext j
    obtain ⟨h1, h2⟩ := hsqs j j.isLt
    funext k
    simp only [hD, Pi.sub_apply, hV, hudef, h1, h2]
  have hD'm : Measurable fun ω (j : Fin n) ↦ D' j ω :=
    measurable_pi_iff.2 fun j ↦ (hBm _).sub (hBm _)
  have hDm : Measurable fun ω (j : Fin n) ↦ D j ω :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦
      ((continuous_eval_const _).measurable.comp ((measurable_pi_apply k).comp
        hM.measurable_Y)).sub
      ((continuous_eval_const _).measurable.comp ((measurable_pi_apply k).comp hM.measurable_Y))
  rw [Measure.map_map hvm hWm, Measure.map_smul, Measure.map_map hvm hVm,
    show (fun x : C(I, α → ℝ) ↦ fun i : Fin (n + 1) ↦ x (t i)) ∘ W =
      Ssum ∘ fun ω (j : Fin n) ↦ D' j ω from funext hD'v,
    Measure.map_congr (show (fun x : C(I, α → ℝ) ↦ fun i : Fin (n + 1) ↦ x (t i)) ∘ V =ᵐ[P]
      Ssum ∘ fun ω (j : Fin n) ↦ D j ω from hDv),
    ← Measure.map_map hSsm hD'm, ← Measure.map_map hSsm hDm, hP', hPY, Measure.map_smul]
  all_goals first | exact hSsm.aemeasurable | exact hvm.aemeasurable

omit [Fintype α] in
/-- A probability `μ`, an independent variable of law `ν` and a measurable family `f` whose laws
`ν.map (f x)` are the measures `κ x` of a Markov kernel: the law of `(x, f x y)` under `μ ⊗ ν` is
`μ ⊗ₘ κ` (`prod_volume_map_eq_compProd` for any `ν`; the library's
`MeasureTheory.Measure.map_compProd_of_map_fiber` with the constant kernel `ν`). -/
lemma prod_map_eq_compProd {X V Z : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V)
    [IsProbabilityMeasure ν] (κ : Kernel X Z) [IsMarkovKernel κ] {f : X → V → Z}
    (hf : Measurable (Function.uncurry f)) (hfκ : ∀ x, ν.map (f x) = κ x) :
    (μ.prod ν).map (fun p ↦ (p.1, f p.1 p.2)) = μ ⊗ₘ κ := by
  have h := Measure.map_compProd_of_map_fiber μ (Kernel.const X ν) κ measurable_id
    (g := fun p ↦ f p.1 p.2) hf fun x ↦ by rw [Kernel.const_apply]; exact hfκ x
  rwa [Measure.compProd_const, Measure.map_id] at h

/-- **The cell kernel of a `𝒢`-Brownian motion** [INC-P001, Lemma `lem:g-real`, Step 1]: for a
`𝒢_a`-measurable `Z` and proportions `q(Z)`, the cell path
`c(s) = √q(Z) ⊙ (B(a + s Δ) - B(a))`, `s ∈ [0, 1]`, satisfies
`law(Z, c) = law(Z) ⊗ₘ γ_0(Δ q(·), ·)`, where `γ_0(b, ·)` is the law of `scaledDriftPath 0 b`
under `𝕎^{⊗α}` (the kernel of `lem:g-disc`(a)). -/
lemma map_cellPath_eq_compProd [IsProbabilityMeasure P'] (hM : IsStrongModel α P U Y)
    (G : Filtration I mΩ') {B : I → Ω' → α → ℝ} (hBa : Adapted G B)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hBi : ∀ s t : I, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (G s) P')
    (hBl : ∀ s t : I, s ≤ t → HasLaw (fun ω ↦ B t ω - B s ω)
      (Measure.pi fun _ : α ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) P')
    (a : I) {Δ : ℝ} (hΔ : 0 ≤ Δ) (haΔ : (a : ℝ) + Δ ≤ 1)
    {γ : Kernel (α → ℝ) C(I, α → ℝ)} [IsMarkovKernel γ]
    (hγ : ∀ b, γ b = (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure).map (scaledDriftPath 0 b))
    {X : Type*} [MeasurableSpace X] {Z : Ω' → X} (hZ : Measurable[G a] Z) {q : X → α → ℝ}
    (hq : Measurable q) {c : Ω' → C(I, α → ℝ)}
    (hc : ∀ ω s k, c ω s k =
      √(q (Z ω) k) * (B (Set.projIcc 0 1 zero_le_one (a + s * Δ)) ω k - B a ω k)) :
    P'.map (fun ω ↦ (Z ω, c ω)) = P'.map Z ⊗ₘ
      γ.comap (fun x k ↦ Δ * q x k) (measurable_pi_iff.2 fun k ↦
        measurable_const.mul ((measurable_pi_apply k).comp hq)) := by
  have hP := hM.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hBa t).mono (G.le t) le_rfl
  have hZm : Measurable Z := hZ.mono (G.le a) le_rfl
  set W : Ω' → C(I, α → ℝ) := fun ω ↦
    ⟨fun s ↦ B (Set.projIcc 0 1 zero_le_one (a + s * Δ)) ω - B a ω,
      ((hBc ω).comp (continuous_projIcc.comp (by fun_prop))).sub continuous_const⟩ with hWdef
  set V : Ω → C(I, α → ℝ) := fun ω ↦ ⟨fun s k ↦ Y ω k (Real.toNNReal (s * Δ)),
    continuous_pi fun k ↦ (Y ω k).continuous.comp (continuous_real_toNNReal.comp
      (continuous_subtypeVal.mul continuous_const))⟩ with hVdef
  have key := fun {A : Set Ω'} (hA : MeasurableSet[G a] A) ↦
    map_restrict_cellIncrement hM G hBa hBi hBl a hΔ haΔ (W := W) (fun _ _ ↦ rfl) (V := V)
      (fun _ _ _ ↦ rfl) hA
  have hWm : Measurable W := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
    exact (hBm _).sub (hBm _)
  have hlaw : P'.map W = P.map V := by
    have := key MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  -- `W` is independent of `𝒢_a`, hence of `Z`
  have hind : IndepFun W Z P' := by
    refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right ?_ hZ.comap_le)
    refine (Indep_iff _ _ _).2 fun t1 t2 ht1 ht2 ↦ ?_
    obtain ⟨T, hT, rfl⟩ := ht1
    have h2 : MeasurableSet t2 := G.le a _ ht2
    rw [← Measure.restrict_apply (hWm hT), ← Measure.map_apply hWm hT, key ht2,
      ← Measure.map_apply hWm hT, hlaw, smul_apply, smul_eq_mul, mul_comm]
  have hpair : P'.map (fun ω ↦ (Z ω, W ω)) = (P'.map Z).prod (P'.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hWm.aemeasurable).1 hind.symm
  -- the scaled path, as a function of the proportions and of the increment path
  set Φ : (α → ℝ) → C(I, α → ℝ) → C(I, α → ℝ) := fun q w ↦
    ⟨fun s k ↦ √(q k) * w s k, continuous_pi fun k ↦ continuous_const.mul
      ((continuous_apply k).comp w.continuous)⟩ with hΦ
  have hΦm : Measurable fun p : X × C(I, α → ℝ) ↦ Φ (q p.1) p.2 := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    exact ((measurable_pi_apply k).comp (hq.comp measurable_fst)).sqrt.mul
      ((measurable_pi_apply k).comp ((continuous_eval_const s).measurable.comp measurable_snd))
  have hceq : (fun ω ↦ (Z ω, c ω)) = (fun p : X × C(I, α → ℝ) ↦ (p.1, Φ (q p.1) p.2)) ∘
      fun ω ↦ (Z ω, W ω) := by
    funext ω
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    ext s k
    simp only [hc, hΦ, hWdef, ContinuousMap.coe_mk, Pi.sub_apply]
  have hsd : ∀ b : α → ℝ, Measurable (scaledDriftPath (α := α) 0 b) := fun b ↦ by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp only [scaledDriftPath, ContinuousMap.coe_mk]
    exact measurable_const.add (measurable_const.mul
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply k)))
  -- Brownian scaling: `V` has the law of `√Δ Y`
  have hV : P.map V = P.map fun ω ↦ scaledDriftPath 0 (fun _ ↦ Δ) (Y ω) := by
    rw [← map_scaledPath_drift hM 0 (fun _ ↦ Δ) fun _ ↦ hΔ]
    simp only [drift_zero]
    rfl
  have hVq : ∀ x, (P.map V).map (Φ (q x)) = γ (Δ • q x) := by
    intro x
    have hΦx : Measurable (Φ (q x)) := hΦm.comp (measurable_const.prodMk measurable_id)
    have hcomp : Φ (q x) ∘ scaledDriftPath 0 (fun _ ↦ Δ) =
        scaledDriftPath (α := α) 0 (Δ • q x) := by
      funext y
      ext s k
      simp only [Function.comp_apply, hΦ, scaledDriftPath, ContinuousMap.coe_mk, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, zero_add,
        Real.sqrt_mul hΔ (q x k)]
      ring
    rw [hV, show (fun ω ↦ scaledDriftPath 0 (fun _ ↦ Δ) (Y ω)) =
        scaledDriftPath (α := α) 0 (fun _ ↦ Δ) ∘ Y from rfl,
      Measure.map_map hΦx ((hsd _).comp hM.measurable_Y), ← Function.comp_assoc, hcomp,
      ← Measure.map_map (hsd _) hM.measurable_Y, map_Y_eq_pi_wienerMeasure hM, hγ]
  have : IsProbabilityMeasure (P.map V) := inferInstance
  rw [hceq, ← Measure.map_map (measurable_fst.prodMk hΦm) (hZm.prodMk hWm), hpair, hlaw,
    prod_map_eq_compProd (P'.map Z) (P.map V) (γ.comap (fun x k ↦ Δ * q x k) _)
      (f := fun x w ↦ Φ (q x) w) hΦm fun x ↦ by rw [Kernel.comap_apply]; exact hVq x]

end Cell

end Incognita.P001
