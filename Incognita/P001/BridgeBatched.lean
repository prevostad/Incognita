/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteLikelihood
public import Incognita.P001.RiskContinuous
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.CondDistrib

/-! # P001, `lem:g-bridge`: reading the whole path does not help

The proof of the frozen statement `Incognita.Statements.P001.bridge_batched` [INC-P001, Lemma
`lem:g-bridge`]: for every discrete policy `π` there is a batched policy `π^♭` on the same grid
whose allocation has, under every `ℙ_h`, the law of the allocation of `π`; in particular the two
risk functions agree.

The proof follows the paper's three steps, with one change in Step 1.

* **Step 1, construction.** `π^♭` splits its randomization `U` into `U'` (fed to the rules of `π`)
  and one uniform `V_i ∈ [0, 1]^α` per cell (Kallenberg's randomization lemma, Mathlib's
  `Measure.exists_measurable_map_eq`). It rebuilds a fictitious path `X̂` cell by cell: at the end
  of cell `i` it glues to `X̂|_{[0, t_i]}` the chord `s ↦ s Δ_i` of the observed increment
  `Δ_i = X(t_{i+1}) - X(t_i)` plus a bridge. The paper samples the bridge of a Brownian motion,
  independent of its endpoint (a Gaussian computation); here the bridge is that of a path sampled
  from the **conditional law under Wiener measure of a path given its value at time `1`**
  (Mathlib's `condDistrib`, sampled by `Kernel.exists_measurable_map_eq_unitInterval`), at the
  rescaled endpoint `Δ_{i,k} / √b_{i,k}`. `map_resample`: the resampled cell path has the law
  `γ_0(b, ·)` (`(eq:g-bridge)`). The rules of `π^♭` read only `U` and `X(t_1), …, X(t_i)`.
* **Step 2, the fictitious path has the right law under `ℙ_0`**, by induction on the cells. The
  paper's conditional laws are written as laws of pairs `law(H_i) ⊗ₘ γ_0(b(H_i), ·)`
  (`map_cell_eq_compProd`, from `lem:g-disc`(a), `Incognita.P001.discrete_cell_law`), and the
  induction carries the uniforms of the cells not used yet, masked (`map_mask_succ`), so that the
  uniform of the next cell is independent of the history; one step is `map_compProd_resample`.
* **Step 3, all instances**, as in the paper, by `lem:g-disc`(c)
  (`Incognita.P001.discrete_likelihood`): the likelihood only reads `X(1)`, which the fictitious
  path keeps.

## Main statements

* `Incognita.P001.bridge_batched` [INC-P001, Lemma `lem:g-bridge`].
* `Incognita.P001.map_resample`: resampling a Brownian cell path from its endpoint.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Resampling

/-- A probability `μ` on `X`, a uniform variable and a measurable family `Γ` of samplers of a kernel
`κ`: the law of `(d, Γ d v)` under `μ ⊗ Leb` is `μ ⊗ₘ κ`. -/
lemma prod_volume_map_eq_compProd {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Z) [IsMarkovKernel κ]
    {Γ : X → I → Z} (hΓ : Measurable (Function.uncurry Γ)) (hΓκ : ∀ d, volume.map (Γ d) = κ d) :
    (μ.prod (volume : Measure I)).map (fun p ↦ (p.1, Γ p.1 p.2)) = μ ⊗ₘ κ := by
  have hm : Measurable fun p : X × I ↦ (p.1, Γ p.1 p.2) := measurable_fst.prodMk hΓ
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.compProd_apply_prod hs ht,
    Measure.prod_apply (hm (hs.prod ht))]
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun d ↦ ?_
  by_cases hd : d ∈ s
  · have hΓd : Measurable (Γ d) := hΓ.comp measurable_prodMk_left
    rw [Set.indicator_of_mem hd, ← hΓκ d, Measure.map_apply hΓd ht]
    congr 1
    ext v
    simp [hd]
  · rw [Set.indicator_of_notMem hd]
    convert measure_empty (μ := (volume : Measure I))
    ext v
    simp [hd]

/-- **Resampling a Brownian path from its value at time `1`**: if `Γ d` samples the conditional law
under Wiener measure of the path given its value `d` at time `1`, then `(y(1), Γ (y(1)) v)` under
`𝕎 ⊗ Leb` has the law of `(y(1), y)` under `𝕎`. -/
lemma map_resample_wiener {Γ : ℝ → I → C(ℝ≥0, ℝ)} (hΓ : Measurable (Function.uncurry Γ))
    (hΓκ : ∀ d, volume.map (Γ d) =
      condDistrib (fun y : C(ℝ≥0, ℝ) ↦ y) (fun y ↦ y 1) TauCeti.wienerMeasure d) :
    (TauCeti.wienerMeasure.prod (volume : Measure I)).map (fun p ↦ (p.1 1, Γ (p.1 1) p.2)) =
      TauCeti.wienerMeasure.map fun y ↦ (y 1, y) := by
  have h1 : Measurable fun y : C(ℝ≥0, ℝ) ↦ y 1 := continuous_eval_const 1 |>.measurable
  have hsplit : (fun p : C(ℝ≥0, ℝ) × I ↦ (p.1 1, Γ (p.1 1) p.2)) =
      (fun q : ℝ × I ↦ (q.1, Γ q.1 q.2)) ∘ Prod.map (fun y : C(ℝ≥0, ℝ) ↦ y 1) id := rfl
  have hm : Measurable fun q : ℝ × I ↦ (q.1, Γ q.1 q.2) := measurable_fst.prodMk hΓ
  rw [hsplit, ← Measure.map_map hm (h1.prodMap measurable_id),
    ← Measure.map_prod_map _ _ h1 measurable_id, Measure.map_id,
    prod_volume_map_eq_compProd _ _ hΓ hΓκ]
  exact compProd_map_condDistrib (Y := fun y : C(ℝ≥0, ℝ) ↦ y) h1.aemeasurable
    measurable_id.aemeasurable

/-- **The resampled cell path has the law `γ_0(b, ·)`** [INC-P001, proof of Lemma `lem:g-bridge`,
Step 1, `(eq:g-bridge)`]: let `R b Δ v` be the path `s ↦ s Δ_k + √b_k β_k(s)`, where `β_k` is the
bridge `z(s) - z(0) - s (z(1) - z(0))` of `z = Γ (Δ_k / √b_k) v_k`. If `Δ` has the law of the value
at time `1` of a path of law `γ_0(b, ·)` (the law of `scaledDriftPath 0 b` under `𝕎^{⊗α}`) and
`v` is uniform on `[0, 1]^α`, independent, then `R b Δ v` has the law `γ_0(b, ·)`. -/
lemma map_resample {α : Type*} [Fintype α] {Γ : ℝ → I → C(ℝ≥0, ℝ)}
    (hΓ : Measurable (Function.uncurry Γ))
    (hΓκ : ∀ d, volume.map (Γ d) =
      condDistrib (fun y : C(ℝ≥0, ℝ) ↦ y) (fun y ↦ y 1) TauCeti.wienerMeasure d)
    (R : (α → ℝ) → (α → ℝ) → (α → I) → C(I, α → ℝ))
    (hR : ∀ b Δ v s k, R b Δ v s k = (s : ℝ) * Δ k + √(b k) *
      (Γ (Δ k / √(b k)) (v k) ⟨s, s.property.1⟩ - Γ (Δ k / √(b k)) (v k) 0 -
        s * (Γ (Δ k / √(b k)) (v k) 1 - Γ (Δ k / √(b k)) (v k) 0)))
    (hRm : Measurable fun p : (α → ℝ) × (α → ℝ) × (α → I) ↦ R p.1 p.2.1 p.2.2) (b : α → ℝ) :
    ((Measure.pi fun _ : α ↦ (volume : Measure I)).prod
        (((Measure.pi fun _ : α ↦ TauCeti.wienerMeasure).map (scaledDriftPath 0 b)).map
          fun c ↦ c 1)).map (fun p ↦ R b p.2 p.1) =
      (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure).map (scaledDriftPath 0 b) := by
  set w := TauCeti.wienerMeasure
  have hev : ∀ t : ℝ≥0, Measurable fun y : C(ℝ≥0, ℝ) ↦ y t := fun t ↦
    (continuous_eval_const t).measurable
  -- the per-arm maps
  set E : α → I × C(ℝ≥0, ℝ) → C(I, ℝ) := fun k q ↦
    ⟨fun s ↦ (s : ℝ) * (√(b k) * q.2 1) + √(b k) *
      (Γ (√(b k) * q.2 1 / √(b k)) q.1 ⟨s, s.property.1⟩ - Γ (√(b k) * q.2 1 / √(b k)) q.1 0 -
        s * (Γ (√(b k) * q.2 1 / √(b k)) q.1 1 - Γ (√(b k) * q.2 1 / √(b k)) q.1 0)),
      by fun_prop⟩ with hE
  set F : α → C(ℝ≥0, ℝ) → C(I, ℝ) := fun k y ↦ ⟨fun s ↦ b k * 0 * s + √(b k) * y ⟨s, s.property.1⟩,
      by fun_prop⟩ with hF
  set T : (α → C(I, ℝ)) → C(I, α → ℝ) := fun f ↦ ⟨fun s k ↦ f k s, by fun_prop⟩ with hT
  have hTm : Measurable T := ContinuousMap.measurable_iff_eval.2 fun s ↦
    Measurable.of_eval fun k ↦ (continuous_eval_const s).measurable.comp (measurable_pi_apply k)
  have hΓe : ∀ (f : I × C(ℝ≥0, ℝ) → ℝ), Measurable f → ∀ t : ℝ≥0,
      Measurable fun q : I × C(ℝ≥0, ℝ) ↦ Γ (f q) q.1 t := fun f hf t ↦
    (continuous_eval_const t).measurable.comp (hΓ.comp (hf.prodMk measurable_fst))
  have hEm : ∀ k, Measurable (E k) := fun k ↦ by
    have hd : Measurable fun q : I × C(ℝ≥0, ℝ) ↦ √(b k) * q.2 1 / √(b k) :=
      ((hev 1).comp measurable_snd).const_mul _ |>.div_const _
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
    simp only [hE, ContinuousMap.coe_mk]
    exact (measurable_const.mul (((hev 1).comp measurable_snd).const_mul _)).add
      (measurable_const.mul (((hΓe _ hd _).sub (hΓe _ hd _)).sub
        (measurable_const.mul ((hΓe _ hd _).sub (hΓe _ hd _)))))
  have hFm : ∀ k, Measurable (F k) := fun k ↦ ContinuousMap.measurable_iff_eval.2 fun s ↦ by
    simp only [hF, ContinuousMap.coe_mk]
    exact measurable_const.add (measurable_const.mul (hev _))
  -- the right side is `T` of independent arms
  have hrhs : (Measure.pi fun _ : α ↦ w).map (scaledDriftPath 0 b) =
      (Measure.pi fun k ↦ w.map (F k)).map T := by
    have : scaledDriftPath 0 b = T ∘ fun y k ↦ F k (y k) := by
      ext y s k; simp [scaledDriftPath, hT, hF]
    have hFpi : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ fun k ↦ F k (y k) :=
      measurable_pi_iff.2 fun k ↦ (hFm k).comp (measurable_pi_apply k)
    rw [this, ← Measure.map_map hTm hFpi, Measure.pi_map_pi fun k ↦ (hFm k).aemeasurable]
  -- the left side is `T` of independent arms
  have hD : (fun c : C(I, α → ℝ) ↦ c 1) ∘ scaledDriftPath 0 b =
      fun y k ↦ √(b k) * y k 1 := by
    ext y k
    simp only [Function.comp_apply, scaledDriftPath, ContinuousMap.coe_mk, Set.Icc.coe_one,
      Pi.zero_apply, mul_zero, zero_mul, zero_add]
    rfl
  have hDm : Measurable fun y : α → C(ℝ≥0, ℝ) ↦ fun k ↦ √(b k) * y k 1 :=
    Measurable.of_eval fun k ↦ ((hev 1).comp (measurable_pi_apply k)).const_mul _
  have hRb : Measurable fun p : (α → I) × (α → ℝ) ↦ R b p.2 p.1 :=
    hRm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  have hlhs : ((Measure.pi fun _ : α ↦ (volume : Measure I)).prod
        (((Measure.pi fun _ : α ↦ w).map (scaledDriftPath 0 b)).map fun c ↦ c 1)).map
        (fun p ↦ R b p.2 p.1) =
      (Measure.pi fun k ↦ ((volume : Measure I).prod w).map (E k)).map T := by
    have hEpi : Measurable fun q : α → I × C(ℝ≥0, ℝ) ↦ fun k ↦ E k (q k) :=
      measurable_pi_iff.2 fun k ↦ (hEm k).comp (measurable_pi_apply k)
    have hsc : Measurable (scaledDriftPath (α := α) 0 b) :=
      ContinuousMap.measurable_iff_eval.2 fun s ↦ Measurable.of_eval fun k ↦
        measurable_const.add (measurable_const.mul ((hev _).comp (measurable_pi_apply k)))
    rw [Measure.map_map (continuous_eval_const 1).measurable hsc, hD,
      ← Measure.map_id (μ := Measure.pi fun _ : α ↦ (volume : Measure I)),
      Measure.map_prod_map _ _ measurable_id hDm,
      Measure.map_map hRb (measurable_id.prodMap hDm),
      ← (measurePreserving_arrowProdEquivProdArrow I C(ℝ≥0, ℝ) α (fun _ ↦ volume)
        (fun _ ↦ w)).map_eq,
      Measure.map_map (hRb.comp (measurable_id.prodMap hDm))
        (MeasurableEquiv.arrowProdEquivProdArrow I C(ℝ≥0, ℝ) α).measurable,
      ← Measure.pi_map_pi fun k ↦ (hEm k).aemeasurable, Measure.map_map hTm hEpi]
    congr 1
    ext q s k
    simp [hR, hE, hT, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [hlhs, hrhs]
  congr 2
  funext k
  rcases (Real.sqrt_nonneg (b k)).eq_or_lt with h0 | hpos
  · -- `b_k = 0`: both cell paths vanish
    have hE0 : E k = fun _ ↦ 0 := by
      funext q; ext s; simp [hE, ← h0]
    have hF0 : F k = fun _ ↦ 0 := by
      funext y; ext s; simp [hF, ← h0]
    rw [hE0, hF0, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · -- `b_k > 0`: resample the path given its value at time `1`
    set G : ℝ × C(ℝ≥0, ℝ) → C(I, ℝ) := fun p ↦
      ⟨fun s ↦ (s : ℝ) * (√(b k) * p.1) +
        √(b k) * (p.2 ⟨s, s.property.1⟩ - p.2 0 - s * (p.2 1 - p.2 0)), by fun_prop⟩ with hG
    have hGm : Measurable G := ContinuousMap.measurable_iff_eval.2 fun s ↦ by
      simp only [hG, ContinuousMap.coe_mk]
      exact (measurable_const.mul (measurable_fst.const_mul _)).add (measurable_const.mul
        ((((hev _).comp measurable_snd).sub ((hev _).comp measurable_snd)).sub
          (measurable_const.mul (((hev _).comp measurable_snd).sub ((hev _).comp measurable_snd)))))
    have hpair : Measurable fun q : I × C(ℝ≥0, ℝ) ↦ (q.2 1, Γ (q.2 1) q.1) :=
      ((hev 1).comp measurable_snd).prodMk
        (hΓ.comp (((hev 1).comp measurable_snd).prodMk measurable_fst))
    have hEG : E k = G ∘ fun q ↦ (q.2 1, Γ (q.2 1) q.1) := by
      funext q; ext s
      simp only [hE, hG, Function.comp_apply, ContinuousMap.coe_mk]
      rw [mul_div_cancel_left₀ _ hpos.ne']
    have hswap : ((volume : Measure I).prod w).map (fun q ↦ (q.2 1, Γ (q.2 1) q.1)) =
        w.map fun y ↦ (y 1, y) := by
      rw [← Measure.prod_swap, Measure.map_map hpair measurable_swap]
      exact map_resample_wiener hΓ hΓκ
    have hy1 : Measurable fun y : C(ℝ≥0, ℝ) ↦ (y 1, y) := (hev 1).prodMk measurable_id
    rw [hEG, ← Measure.map_map hGm hpair, hswap, Measure.map_map hGm hy1]
    refine Measure.map_congr ?_
    filter_upwards [TauCeti.ae_eval_zero_wienerMeasure] with y hy
    ext s
    simp only [hG, hF, Function.comp_apply, ContinuousMap.coe_mk, hy]
    ring

end Resampling

section CellLaw

variable {α : Type*} [Fintype α]

/-- The cell laws `γ_0(b, ·)` (the laws of `scaledDriftPath 0 b` under `𝕎^{⊗α}`) form a Markov
kernel in `b`. -/
lemma exists_gammaKernel : ∃ γ : Kernel (α → ℝ) C(I, α → ℝ), IsMarkovKernel γ ∧
    ∀ b, γ b = (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure).map (scaledDriftPath 0 b) := by
  have hm : Measurable fun p : (α → ℝ) × (α → C(ℝ≥0, ℝ)) ↦ scaledDriftPath 0 p.1 p.2 := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp only [scaledDriftPath, ContinuousMap.coe_mk, Pi.zero_apply, mul_zero, zero_mul,
      zero_add]
    exact ((measurable_pi_apply k).comp measurable_fst).sqrt.mul
      ((continuous_eval_const _).measurable.comp ((measurable_pi_apply k).comp measurable_snd))
  refine ⟨(Kernel.deterministic id measurable_id ×ₖ
    Kernel.const _ (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure)).map
      (fun p ↦ scaledDriftPath 0 p.1 p.2), Kernel.IsMarkovKernel.map _ hm, fun b ↦ ?_⟩
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

/-- **A conditional law from a product identity**: if `P(A ∈ s, B ∈ t) = E[1{A ∈ s} κ(A)(t)]` for
all measurable `s`, `t` (written with real integrals of indicators), then the law of `(A, B)` is
`law(A) ⊗ₘ κ`. -/
lemma map_prod_eq_compProd_of_integral {Ω X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → X} {B : Ω → Z}
    (hA : Measurable A) (hB : Measurable B) (κ : Kernel X Z) [IsMarkovKernel κ]
    (h : ∀ s t, MeasurableSet s → MeasurableSet t →
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) (A ω) * t.indicator (fun _ ↦ (1 : ℝ)) (B ω) ∂P =
        ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) (A ω) * (κ (A ω)).real t ∂P) :
    P.map (fun ω ↦ (A ω, B ω)) = P.map A ⊗ₘ κ := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hAs : MeasurableSet (A ⁻¹' s) := hA hs
  rw [Measure.map_apply (hA.prodMk hB) (hs.prod ht), Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs (κ.measurable_coe ht) hA]
  have h1 := h s t hs ht
  have hl : ∀ ω, s.indicator (fun _ ↦ (1 : ℝ)) (A ω) * t.indicator (fun _ ↦ (1 : ℝ)) (B ω) =
      ((fun ω ↦ (A ω, B ω)) ⁻¹' s ×ˢ t).indicator 1 ω := fun ω ↦ by
    by_cases ha : A ω ∈ s <;> by_cases hb : B ω ∈ t <;> simp [ha, hb, Set.indicator]
  have hr : ∀ ω, s.indicator (fun _ ↦ (1 : ℝ)) (A ω) * (κ (A ω)).real t =
      (A ⁻¹' s).indicator (fun ω ↦ (κ (A ω)).real t) ω := fun ω ↦ by
    by_cases ha : A ω ∈ s <;> simp [ha]
  simp_rw [hl, hr] at h1
  rw [integral_indicator_one ((hA.prodMk hB) (hs.prod ht)),
    integral_indicator hAs] at h1
  have hfin : ∫⁻ ω in A ⁻¹' s, κ (A ω) t ∂P ≠ ⊤ :=
    ((setLIntegral_mono measurable_const fun _ _ ↦ prob_le_one).trans_lt
      (by simp [measure_lt_top])).ne
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← ENNReal.ofReal_toReal hfin]
  congr 1
  calc (P ((fun ω ↦ (A ω, B ω)) ⁻¹' s ×ˢ t)).toReal
      = P.real ((fun ω ↦ (A ω, B ω)) ⁻¹' s ×ˢ t) := rfl
    _ = ∫ ω in A ⁻¹' s, (κ (A ω) t).toReal ∂P := h1
    _ = _ := integral_toReal ((κ.measurable_coe ht).comp hA).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- The history `(U, X|_{[0, t_i]})` of a discrete policy is measurable. -/
lemma measurable_history (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (i : ℕ) :
    Measurable fun ω ↦ (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) i) :=
  hM.measurable_U.prodMk ((π.measurable_obsFrom i).comp (hM.measurable_Y.prodMk
    ((π.measurable_propsUpTo _).comp (hM.measurable_U.prodMk hM.measurable_Y))))

/-- The cell path of the observed path of a discrete policy is measurable. -/
lemma measurable_cell (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (i : Fin π.grid.m) :
    Measurable fun ω ↦ π.grid.cellPath i (π.obs (U ω) (Y ω)) := by
  have hc : Continuous (π.grid.cellPath (α := α) i) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [TimeGrid.cellPath, ContinuousMap.coe_mk, Function.uncurry_def]
    fun_prop
  exact hc.measurable.comp (measurable_fst.comp
    (π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)))

/-- **The cell kernel** [INC-P001, Lemma `lem:g-disc`(a)], in the form used by `lem:g-bridge`: for a
discrete policy `π` and a cell `i`, if `A` is a measurable function of the history
`H_i = (U, X|_{[0, t_i]})` through which the cell budget `b_i = (t_{i+1} - t_i) F_i(H_i)` factors
(`b_i = β(A(H_i))`), then the law of `(A(H_i), B(c_i))`, for the cell path `c_i` and any measurable
`B`, is `law(A(H_i)) ⊗ₘ (γ_0(β(·), ·) mapped by B)`. -/
lemma map_cell_eq_compProd [Nontrivial α] (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (i : Fin π.grid.m) {γ : Kernel (α → ℝ) C(I, α → ℝ)} [IsMarkovKernel γ]
    (hγ : ∀ b, γ b = (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure).map (scaledDriftPath 0 b))
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {A : ℝ × C(I, α → ℝ) → X} (hA : Measurable A) {β : X → α → ℝ} (hβ : Measurable β)
    (hAβ : ∀ z, (fun k ↦ ((π.grid.t i.succ : ℝ) - π.grid.t i.castSucc) * π.rule i z k) = β (A z))
    {B : C(I, α → ℝ) → Z} (hB : Measurable B) :
    P.map (fun ω ↦ (A (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) i),
        B (π.grid.cellPath i (π.obs (U ω) (Y ω))))) =
      P.map (fun ω ↦ A (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) i)) ⊗ₘ
        ((γ.comap β hβ).map B) := by
  have := hM.isProbabilityMeasure
  have hH := measurable_history hM π i
  have : IsMarkovKernel ((γ.comap β hβ).map B) := Kernel.IsMarkovKernel.map _ hB
  refine map_prod_eq_compProd_of_integral (hA.comp hH) (hB.comp (measurable_cell hM π i)) _
    fun s t hs ht ↦ ?_
  have hcl := (discrete_cell_law P U Y hM π 0 i).2.2
    (fun z ↦ s.indicator (fun _ ↦ (1 : ℝ)) (A z)) (fun c ↦ t.indicator (fun _ ↦ (1 : ℝ)) (B c))
    ((measurable_const.indicator hs).comp hA) ((measurable_const.indicator ht).comp hB)
    ⟨1, fun z ↦ by by_cases h : A z ∈ s <;> simp [h]⟩
    ⟨1, fun c ↦ by by_cases h : B c ∈ t <;> simp [h]⟩
  simp only [drift_zero] at hcl
  simp only [Function.comp_apply]
  rw [hcl]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  congr 1
  have hb := hAβ (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) i)
  rw [← props_of_lt π (U ω) (Y ω) i.isLt] at hb
  have hsc : Measurable (scaledDriftPath (α := α) 0
      (β (A (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) i)))) := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp only [scaledDriftPath, ContinuousMap.coe_mk]
    exact measurable_const.add (measurable_const.mul
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply k)))
  rw [hb, Kernel.map_apply _ hB, Kernel.comap_apply, hγ, Measure.map_map hB hsc,
    ← map_Y_eq_pi_wienerMeasure hM, Measure.map_map (hB.comp hsc) hM.measurable_Y,
    Measure.real, Measure.map_apply ((hB.comp hsc).comp hM.measurable_Y) ht]
  change _ = P.real _
  rw [← integral_indicator_one (((hB.comp hsc).comp hM.measurable_Y) ht)]
  rfl

end CellLaw

section Glue

/-! ### Gluing a cell path at the end of a stopped path

`θ_j(s) = (time spent in cell j up to s) / (t_{j+1} - t_j) ∈ [0, 1]`, and the path
`x + c ∘ θ_j` continues `x` (stopped at `t_j`) by the cell path `c` on `[t_j, t_{j+1}]`. -/

variable (g : TimeGrid)

lemma time_lt_time_succ {j : ℕ} (hj : j < g.m) : g.time j < g.time (j + 1) := by
  rw [time_eq g hj.le, time_eq g hj]
  exact Subtype.coe_lt_coe.2 (g.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j)))

lemma theta_of_le {j : ℕ} {s : ℝ} (hs : s ≤ g.time j) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (g.cellTime j s / (g.time (j + 1) - g.time j)) = 0 := by
  rw [cellTime_of_le g hs, zero_div]
  exact Set.projIcc_left _

lemma theta_of_ge {j : ℕ} (hj : j < g.m) {s : ℝ} (hs : g.time (j + 1) ≤ s) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (g.cellTime j s / (g.time (j + 1) - g.time j)) = 1 := by
  rw [cellTime_of_ge g hs, div_self (sub_pos.2 (time_lt_time_succ g hj)).ne']
  exact Set.projIcc_right _

lemma theta_of_mem {j : ℕ} (hj : j < g.m) {s : ℝ} (h1 : g.time j ≤ s) (h2 : s ≤ g.time (j + 1)) :
    g.time j + (Set.projIcc (0 : ℝ) 1 zero_le_one
      (g.cellTime j s / (g.time (j + 1) - g.time j)) : ℝ) * (g.time (j + 1) - g.time j) = s := by
  have hpos := sub_pos.2 (time_lt_time_succ g hj)
  rw [cellTime_of_mem g h1 h2, Set.projIcc_of_mem]
  · simp only
    field_simp
    ring
  · exact ⟨div_nonneg (sub_nonneg.2 h1) hpos.le, (div_le_one hpos).2 (by linarith)⟩

variable {α : Type*}

/-- **The path identity**: stopping `x` at `t_{j+1}` is stopping it at `t_j` and gluing its cell
path `c_j`. -/
lemma stop_succ_eq_glue {j : ℕ} (hj : j < g.m) (x : C(I, α → ℝ)) (s : I) :
    x (min s (g.t ⟨j + 1, by omega⟩)) = x (min s (g.t ⟨j, by omega⟩)) +
      g.cellPath ⟨j, hj⟩ x (Set.projIcc 0 1 zero_le_one
        (g.cellTime j s / (g.time (j + 1) - g.time j))) := by
  have htj : (g.t ⟨j, by omega⟩ : ℝ) = g.time j := (time_eq g hj.le).symm
  have htj1 : (g.t ⟨j + 1, by omega⟩ : ℝ) = g.time (j + 1) := (time_eq g hj).symm
  have hcs : ((⟨j, hj⟩ : Fin g.m).castSucc) = ⟨j, by omega⟩ := rfl
  have hsu : ((⟨j, hj⟩ : Fin g.m).succ) = ⟨j + 1, by omega⟩ := rfl
  simp only [TimeGrid.cellPath, ContinuousMap.coe_mk, hcs, hsu, htj, htj1]
  rcases le_total (s : ℝ) (g.time j) with h | h
  · rw [theta_of_le g h]
    have h1 : min s (g.t ⟨j + 1, by omega⟩) = s := min_eq_left (Subtype.coe_le_coe.1
      (by rw [htj1]; exact h.trans (time_mono g j.le_succ)))
    have h2 : min s (g.t ⟨j, by omega⟩) = s := min_eq_left (Subtype.coe_le_coe.1 (by rwa [htj]))
    simp only [h1, h2, Set.Icc.coe_zero, zero_mul, add_zero]
    rw [← htj, Set.projIcc_val]
    simp
  rcases le_total (s : ℝ) (g.time (j + 1)) with h' | h'
  · have h1 : min s (g.t ⟨j + 1, by omega⟩) = s := min_eq_left (Subtype.coe_le_coe.1
      (by rwa [htj1]))
    have h2 : min s (g.t ⟨j, by omega⟩) = g.t ⟨j, by omega⟩ :=
      min_eq_right (Subtype.coe_le_coe.1 (by rwa [htj]))
    rw [h1, h2, theta_of_mem g hj h h', ← Subtype.coe_eta s s.property, Set.projIcc_of_mem]
    · simp
    · exact s.property
  · have h1 : min s (g.t ⟨j + 1, by omega⟩) = g.t ⟨j + 1, by omega⟩ :=
      min_eq_right (Subtype.coe_le_coe.1 (by rwa [htj1]))
    have h2 : min s (g.t ⟨j, by omega⟩) = g.t ⟨j, by omega⟩ :=
      min_eq_right (Subtype.coe_le_coe.1 (by rw [htj]; exact (time_mono g j.le_succ).trans h'))
    rw [h1, h2, theta_of_ge g hj h']
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel, ← htj1, Set.projIcc_val]

end Glue

section Step

variable {α : Type*} [Fintype α]

/-- **One step of the induction of `lem:g-bridge`, Step 2**, as a computation on measures: a
history `h ∼ μ`, unused uniforms `v' ∼ ν'` and a fresh uniform `v ∼ Leb^α`, independent, and the
endpoint `Δ` of a cell path of law `γ_0(β(h), ·)` given them; gluing the resampled cell path
`R (β h) Δ v` to `h` gives the law of `h` glued with a cell path of law `γ_0(β(h), ·)`, independent
of `v'`. -/
lemma map_compProd_resample (R : (α → ℝ) → (α → ℝ) → (α → I) → C(I, α → ℝ))
    (hRm : Measurable fun p : (α → ℝ) × (α → ℝ) × (α → I) ↦ R p.1 p.2.1 p.2.2)
    {γ : Kernel (α → ℝ) C(I, α → ℝ)} [IsMarkovKernel γ]
    (hres : ∀ b, ((Measure.pi fun _ : α ↦ (volume : Measure I)).prod ((γ b).map fun c ↦ c 1)).map
      (fun p ↦ R b p.2 p.1) = γ b)
    {H V' : Type*} [MeasurableSpace H] [MeasurableSpace V']
    (μ : Measure H) [IsProbabilityMeasure μ] (ν' : Measure V') [IsProbabilityMeasure ν']
    {β : H → α → ℝ} (hβ : Measurable β) {G : H → C(I, α → ℝ) → H}
    (hG : Measurable (Function.uncurry G)) :
    ((μ.prod (ν'.prod (Measure.pi fun _ : α ↦ (volume : Measure I)))) ⊗ₘ
        (((γ.comap β hβ).map fun c ↦ c 1).comap Prod.fst measurable_fst)).map
        (fun p ↦ (G p.1.1 (R (β p.1.1) p.2 p.1.2.2), p.1.2.1)) =
      ((μ ⊗ₘ γ.comap β hβ).map fun p ↦ G p.1 p.2).prod ν' := by
  set Lα := Measure.pi fun _ : α ↦ (volume : Measure I)
  have hev : Measurable fun c : C(I, α → ℝ) ↦ c 1 := (continuous_eval_const 1).measurable
  set κ := ((γ.comap β hβ).map fun c ↦ c 1).comap Prod.fst measurable_fst
  have : IsMarkovKernel ((γ.comap β hβ).map fun c ↦ c 1) := Kernel.IsMarkovKernel.map _ hev
  have hΦ : Measurable fun p : (H × V' × (α → I)) × (α → ℝ) ↦
      (G p.1.1 (R (β p.1.1) p.2 p.1.2.2), p.1.2.1) :=
    (hG.comp (measurable_fst.comp measurable_fst |>.prodMk (hRm.comp
      ((hβ.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))))).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hGm : Measurable fun p : H × C(I, α → ℝ) ↦ G p.1 p.2 := hG
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.prod_prod,
    Measure.map_apply hGm hs, Measure.compProd_apply (hΦ (hs.prod ht)),
    Measure.compProd_apply (hGm hs)]
  -- the inner measure of a section, for a fixed history `h` and uniform `v`
  have hsec : ∀ (h : H) (v' : V') (v : α → I),
      κ ((h, v', v)) (Prod.mk (h, v', v) ⁻¹'
        ((fun p : (H × V' × (α → I)) × (α → ℝ) ↦ (G p.1.1 (R (β p.1.1) p.2 p.1.2.2), p.1.2.1)) ⁻¹'
          s ×ˢ t)) =
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) v' *
          ((γ (β h)).map fun c ↦ c 1) {Δ | G h (R (β h) Δ v) ∈ s} := by
    intro h v' v
    by_cases hv' : v' ∈ t
    · simp only [κ, Kernel.comap_apply, Kernel.map_apply _ hev, Set.indicator_of_mem hv', one_mul]
      congr 1
      ext Δ
      simp [hv']
    · simp only [Set.indicator_of_notMem hv', zero_mul]
      convert measure_empty (μ := κ (h, v', v))
      ext Δ
      simp [hv']
  have hmeas : ∀ h : H, Measurable fun p : (α → I) × (α → ℝ) ↦ G h (R (β h) p.2 p.1) := fun h ↦
    hG.comp (measurable_const.prodMk (hRm.comp (measurable_const.prodMk
      (measurable_snd.prodMk measurable_fst))))
  have hint : ∀ h : H, ∫⁻ v, ((γ (β h)).map fun c ↦ c 1) {Δ | G h (R (β h) Δ v) ∈ s} ∂Lα =
      γ (β h) {c | G h c ∈ s} := by
    intro h
    have h1 : ((Lα.prod ((γ (β h)).map fun c ↦ c 1)).map fun p ↦ R (β h) p.2 p.1)
        {c | G h c ∈ s} = γ (β h) {c | G h c ∈ s} := by rw [hres]
    have hRh : Measurable fun p : (α → I) × (α → ℝ) ↦ R (β h) p.2 p.1 :=
      hRm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
    have hsG : MeasurableSet {c | G h c ∈ s} := (hG.comp (measurable_const.prodMk measurable_id)) hs
    rw [← h1, Measure.map_apply hRh hsG, Measure.prod_apply (hRh hsG)]
    rfl
  have hS := hΦ (hs.prod ht)
  rw [lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hS).aemeasurable]
  have hin : ∀ h : H, ∫⁻ q, κ (h, q) (Prod.mk (h, q) ⁻¹'
      ((fun p : (H × V' × (α → I)) × (α → ℝ) ↦ (G p.1.1 (R (β p.1.1) p.2 p.1.2.2), p.1.2.1)) ⁻¹'
        s ×ˢ t)) ∂(ν'.prod Lα) = ν' t * γ (β h) {c | G h c ∈ s} := by
    intro h
    have hmq : Measurable fun q : V' × (α → I) ↦ κ (h, q) (Prod.mk (h, q) ⁻¹'
        ((fun p : (H × V' × (α → I)) × (α → ℝ) ↦
          (G p.1.1 (R (β p.1.1) p.2 p.1.2.2), p.1.2.1)) ⁻¹' s ×ˢ t)) :=
      (Kernel.measurable_kernel_prodMk_left hS).comp measurable_prodMk_left
    rw [lintegral_prod _ hmq.aemeasurable]
    simp_rw [hsec]
    have hne : ∀ v' : V', t.indicator (fun _ ↦ (1 : ℝ≥0∞)) v' ≠ ⊤ := fun v' ↦ by
      by_cases hv : v' ∈ t <;> simp [hv]
    refine (lintegral_congr fun v' ↦ lintegral_const_mul' _ _ (hne v')).trans ?_
    rw [hint h, lintegral_mul_const _ (measurable_const.indicator ht), lintegral_indicator_const ht,
      one_mul]
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _), mul_comm]
  rfl

/-- **The unused uniforms**: under the product of uniform laws on `([0, 1]^α)^m`, the uniforms
of the cells after `n` (masked: those of the cells `≤ n` set to `0`) are independent of the
uniform of the cell `n`. -/
lemma map_mask_succ {m n : ℕ} (hn : n < m) :
    (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : α ↦ (volume : Measure I)).map
        (fun v ↦ ((fun j : Fin m ↦ if (j : ℕ) < n + 1 then 0 else v j), v ⟨n, hn⟩)) =
      ((Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : α ↦ (volume : Measure I)).map
        (fun v (j : Fin m) ↦ if (j : ℕ) < n + 1 then 0 else v j)).prod
        (Measure.pi fun _ : α ↦ (volume : Measure I)) := by
  set μ := Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : α ↦ (volume : Measure I)
  set S : Finset (Fin m) := Finset.univ.filter fun j ↦ n + 1 ≤ (j : ℕ)
  set T : Finset (Fin m) := {⟨n, hn⟩}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have hind := (iIndepFun_pi (μ := fun _ : Fin m ↦ Measure.pi fun _ : α ↦ (volume : Measure I))
    (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable).indepFun_finset S T hST
    fun _ ↦ measurable_pi_apply _
  set f : (S → α → I) → Fin m → α → I := fun w j ↦ if h : n + 1 ≤ (j : ℕ) then
    w ⟨j, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩ else 0
  set e : (T → α → I) → α → I := fun w ↦ w ⟨⟨n, hn⟩, by simp [T]⟩
  have hf : Measurable f := measurable_pi_iff.2 fun j ↦ by
    by_cases h : n + 1 ≤ (j : ℕ)
    · simp only [f, h, dite_true]; exact measurable_pi_apply _
    · simp only [f, h, dite_false]; exact measurable_const
  have he : Measurable e := measurable_pi_apply _
  have hind' := hind.comp hf he
  have hfe : (f ∘ fun v (j : S) ↦ id (v j)) =
      fun (v : Fin m → α → I) (j : Fin m) ↦ if (j : ℕ) < n + 1 then 0 else v j := by
    funext v j
    simp only [Function.comp_apply, f, id]
    by_cases h : n + 1 ≤ (j : ℕ)
    · have h' : ¬ (j : ℕ) < n + 1 := by omega
      simp only [h, h', ↓reduceDIte, ↓reduceIte]
    · have h' : (j : ℕ) < n + 1 := by omega
      simp only [h, h', ↓reduceDIte, ↓reduceIte]
  rw [hfe] at hind'
  have hmask : Measurable fun (v : Fin m → α → I) (j : Fin m) ↦
      if (j : ℕ) < n + 1 then 0 else v j := measurable_pi_iff.2 fun j ↦ by
    split_ifs
    exacts [measurable_const, measurable_pi_apply _]
  have he2 : Measurable (e ∘ fun (a : Fin m → α → I) (i : T) ↦ id (a i)) :=
    he.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (μ := μ) hmask.aemeasurable
    he2.aemeasurable).1 hind'
  have he' : (e ∘ fun (a : Fin m → α → I) (i : T) ↦ id (a i)) = fun v ↦ v ⟨n, hn⟩ := rfl
  rw [he'] at h2
  rw [h2]
  congr 1
  exact (measurePreserving_eval _ _).map_eq

end Step

section Uniform

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [Fintype α] in
/-- On a strong model, `U` has the law of the coordinate of `[0, 1]` under Lebesgue measure. -/
lemma map_U_eq (hM : IsStrongModel α P U Y) :
    P.map U = (volume : Measure I).map Subtype.val := by
  rw [hM.uniform.map_eq, unitInterval.measurePreserving_subtypeVal.map_eq,
    ProbabilityTheory.cond,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

omit [Fintype α] in
/-- On a strong model, `projIcc U` has the law of Lebesgue measure on `[0, 1]`. -/
lemma map_projIcc_U (hM : IsStrongModel α P U Y) :
    P.map (fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω)) = (volume : Measure I) := by
  rw [show (fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω)) =
      Set.projIcc (0 : ℝ) 1 zero_le_one ∘ U from rfl,
    ← Measure.map_map continuous_projIcc.measurable hM.measurable_U, map_U_eq hM,
    Measure.map_map continuous_projIcc.measurable measurable_subtypeVal]
  have : (Set.projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val) = id := by
    funext x; exact Set.projIcc_val zero_le_one x
  rw [this, Measure.map_id]

end Uniform

section GlueStop

variable (g : TimeGrid)

lemma theta_min_of_le {l j : ℕ} (hl : l ≤ g.m) (hlj : l ≤ j) (s : I) :
    Set.projIcc (0 : ℝ) 1 zero_le_one
      (g.cellTime j ((min s (g.t ⟨l, by omega⟩) : I) : ℝ) / (g.time (j + 1) - g.time j)) = 0 := by
  refine theta_of_le g ?_
  exact (Subtype.coe_le_coe.2 (min_le_right _ _)).trans_eq (time_eq g hl).symm |>.trans
    (time_mono g hlj)

lemma theta_one {j : ℕ} (hj : j < g.m) :
    Set.projIcc (0 : ℝ) 1 zero_le_one
      (g.cellTime j ((1 : I) : ℝ) / (g.time (j + 1) - g.time j)) = 1 := by
  refine theta_of_ge g hj ?_
  rw [time_eq g hj]
  exact (g.t _).property.2

lemma theta_min_succ {j : ℕ} (hj : j < g.m) (s : I) :
    Set.projIcc (0 : ℝ) 1 zero_le_one
      (g.cellTime j ((min s (g.t ⟨j + 1, by omega⟩) : I) : ℝ) / (g.time (j + 1) - g.time j)) =
    Set.projIcc (0 : ℝ) 1 zero_le_one
      (g.cellTime j (s : ℝ) / (g.time (j + 1) - g.time j)) := by
  rcases le_total s (g.t ⟨j + 1, by omega⟩) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, theta_of_ge g hj (by rw [time_eq g hj]),
      theta_of_ge g hj (by rw [time_eq g hj]; exact h)]

end GlueStop

section Main

/-- [INC-P001, Lemma `lem:g-bridge`] For every discrete policy `π` with grid `(t_i)_{i ≤ m}`
there is a batched policy `π^♭` on the same grid such that, for every `h ∈ ℝ^K`, the allocation
`τ` has the same law under `ℙ_h` for `π^♭` as for `π`. In particular `r(π^♭, h) = r(π, h)` for
every `h`. -/
theorem bridge_batched
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) :
    ∃ πb : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, πb.IsBatched ∧ πb.grid = π.grid ∧
      ∀ h : α → ℝ,
        P.map (fun ω ↦ πb.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) =
          P.map (fun ω ↦ π.alloc (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) ∧
        πb.risk P U Y h = π.risk P U Y h := by
  classical
  have hP := hM.isProbabilityMeasure
  set g := π.grid with hg
  set m := g.m with hm
  -- the samplers
  obtain ⟨Γ, hΓ, hΓκ⟩ := Kernel.exists_measurable_map_eq_unitInterval
    (condDistrib (fun y : C(ℝ≥0, ℝ) ↦ y) (fun y ↦ y 1) TauCeti.wienerMeasure)
  obtain ⟨γ, hγM, hγ⟩ := exists_gammaKernel (α := α)
  set ρ : Measure (I × (Fin m → α → I)) := (volume : Measure I).prod
    (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : α ↦ (volume : Measure I)) with hρ
  obtain ⟨f, hf, hfρ⟩ := ρ.exists_measurable_map_eq
  set sp : ℝ → I × (Fin m → α → I) := fun u ↦ f (Set.projIcc 0 1 zero_le_one u) with hspdef
  have hsp : Measurable sp := hf.comp continuous_projIcc.measurable
  have hsplaw : P.map (fun ω ↦ sp (U ω)) = ρ := by
    have hpU : Measurable fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) :=
      continuous_projIcc.measurable.comp hM.measurable_U
    rw [show (fun ω ↦ sp (U ω)) = f ∘ fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) from rfl,
      ← Measure.map_map hf hpU,
      map_projIcc_U hM, hfρ]
  -- the resampled cell path
  set R : (α → ℝ) → (α → ℝ) → (α → I) → C(I, α → ℝ) := fun b Δ v ↦
    ⟨fun s k ↦ (s : ℝ) * Δ k + √(b k) *
      (Γ (Δ k / √(b k)) (v k) ⟨s, s.property.1⟩ - Γ (Δ k / √(b k)) (v k) 0 -
        s * (Γ (Δ k / √(b k)) (v k) 1 - Γ (Δ k / √(b k)) (v k) 0)), by fun_prop⟩ with hRdef
  have hR : ∀ b Δ v s k, R b Δ v s k = (s : ℝ) * Δ k + √(b k) *
      (Γ (Δ k / √(b k)) (v k) ⟨s, s.property.1⟩ - Γ (Δ k / √(b k)) (v k) 0 -
        s * (Γ (Δ k / √(b k)) (v k) 1 - Γ (Δ k / √(b k)) (v k) 0)) :=
    fun _ _ _ _ _ ↦ rfl
  have hRm : Measurable fun p : (α → ℝ) × (α → ℝ) × (α → I) ↦ R p.1 p.2.1 p.2.2 := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp only [hR]
    have hb : Measurable fun p : (α → ℝ) × (α → ℝ) × (α → I) ↦ p.1 k :=
      (measurable_pi_apply k).comp measurable_fst
    have hΔ : Measurable fun p : (α → ℝ) × (α → ℝ) × (α → I) ↦ p.2.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have hg : ∀ t : ℝ≥0, Measurable fun p : (α → ℝ) × (α → ℝ) × (α → I) ↦
        Γ (p.2.1 k / √(p.1 k)) (p.2.2 k) t := fun t ↦
      (continuous_eval_const t).measurable.comp (hΓ.comp ((hΔ.div hb.sqrt).prodMk
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))
    exact (measurable_const.mul hΔ).add (hb.sqrt.mul (((hg _).sub (hg _)).sub
      (measurable_const.mul ((hg _).sub (hg _)))))
  have hR0 : ∀ b Δ v, R b Δ v 0 = 0 := fun b Δ v ↦ by
    ext k
    rw [hR]
    have e0 : (⟨((0 : I) : ℝ), (0 : I).property.1⟩ : ℝ≥0) = 0 := NNReal.eq rfl
    rw [e0]
    simp only [Set.Icc.coe_zero, zero_mul, zero_add, sub_zero, Pi.zero_apply]
    exact mul_eq_zero_of_right _ (sub_self _)
  have hR1 : ∀ b Δ v, R b Δ v 1 = Δ := fun b Δ v ↦ by
    ext k
    rw [hR]
    have e1 : (⟨((1 : I) : ℝ), (1 : I).property.1⟩ : ℝ≥0) = 1 := NNReal.eq rfl
    rw [e1]
    simp only [Set.Icc.coe_one, one_mul]
    exact add_eq_left.2 (mul_eq_zero_of_right _ (sub_self _))
  -- gluing a cell path
  set θ : ℕ → I → I := fun j s ↦
    Set.projIcc 0 1 zero_le_one (g.cellTime j s / (g.time (j + 1) - g.time j)) with hθ
  have hθc : ∀ j, Continuous (θ j) := fun j ↦ continuous_projIcc.comp
    (((continuous_cellTime g j).comp continuous_subtypeVal).div_const _)
  set glue : ℕ → C(I, α → ℝ) → C(I, α → ℝ) → C(I, α → ℝ) := fun j x c ↦
    ⟨fun s ↦ x s + c (θ j s), x.continuous.add (c.continuous.comp (hθc j))⟩ with hglue
  -- budgets, increments and uniforms of the cells
  set bud : ℝ → C(I, α → ℝ) → ℕ → α → ℝ := fun u x j ↦
    if hj : j < m then fun k ↦ (g.time (j + 1) - g.time j) * π.rule ⟨j, hj⟩ (u, x) k else 0
    with hbud
  set incr : (ℕ → α → ℝ) → ℕ → α → ℝ := fun z j ↦ z j - if j = 0 then 0 else z (j - 1)
    with hincr
  set vv : I × (Fin m → α → I) → ℕ → α → I := fun w j ↦
    if hj : j < m then w.2 ⟨j, hj⟩ else 0 with hvv
  -- the fictitious path, cell by cell
  set hist : I × (Fin m → α → I) → (ℕ → α → ℝ) → ℕ → C(I, α → ℝ) := fun w z n ↦
    Nat.rec 0 (fun j x ↦ glue j x (R (bud w.1 x j) (incr z j) (vv w j))) n with hhist
  have hist_zero : ∀ w z, hist w z 0 = 0 := fun _ _ ↦ rfl
  have hist_succ : ∀ w z j, hist w z (j + 1) =
      glue j (hist w z j) (R (bud w.1 (hist w z j) j) (incr z j) (vv w j)) := fun _ _ _ ↦ rfl
  set vals : C(I, α → ℝ) → ℕ → α → ℝ := fun x j ↦ x (g.t ⟨min (j + 1) m, by omega⟩)
    with hvals
  have hmhist : ∀ n, Measurable fun p : (I × (Fin m → α → I)) × (ℕ → α → ℝ) ↦
      hist p.1 p.2 n := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hbud : Measurable fun p : (I × (Fin m → α → I)) × (ℕ → α → ℝ) ↦
          bud p.1.1 (hist p.1 p.2 n) n := by
        simp only [hbud]
        split_ifs with hn
        · exact measurable_pi_iff.2 fun k ↦ measurable_const.mul ((measurable_pi_apply k).comp
            ((π.measurable_rule _).comp ((measurable_subtypeVal.comp
              (measurable_fst.comp measurable_fst)).prodMk ih)))
        · exact measurable_const
      have hincr : Measurable fun p : (I × (Fin m → α → I)) × (ℕ → α → ℝ) ↦ incr p.2 n := by
        simp only [hincr]
        exact ((measurable_pi_apply n).comp measurable_snd).sub (by
          split_ifs
          exacts [measurable_const, (measurable_pi_apply _).comp measurable_snd])
      have hvv : Measurable fun p : (I × (Fin m → α → I)) × (ℕ → α → ℝ) ↦ vv p.1 n := by
        simp only [hvv]
        split_ifs
        exacts [(measurable_pi_apply _).comp (measurable_snd.comp measurable_fst),
          measurable_const]
      have hc := hRm.comp (hbud.prodMk (hincr.prodMk hvv))
      refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
      simp only [hist_succ, hglue, ContinuousMap.coe_mk]
      exact ((continuous_eval_const s).measurable.comp ih).add
        ((continuous_eval_const _).measurable.comp hc)
  have hmvals : Measurable vals :=
    measurable_pi_iff.2 fun j ↦ (continuous_eval_const _).measurable
  have hmrule : ∀ i : Fin m, Measurable fun z : ℝ × C(I, α → ℝ) ↦
      π.rule i (((sp z.1).1 : ℝ), hist (sp z.1) (vals z.2) i) := fun i ↦
    (π.measurable_rule i).comp ((measurable_subtypeVal.comp (measurable_fst.comp
      (hsp.comp measurable_fst))).prodMk ((hmhist i).comp ((hsp.comp measurable_fst).prodMk
        (hmvals.comp measurable_snd))))
  have hcongr : ∀ w z z' n, (∀ j < n, z j = z' j) → hist w z n = hist w z' n := by
    intro w z z' n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hz
      have h1 := ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
      have h2 : incr z n = incr z' n := by
        simp only [hincr]
        rw [hz n (Nat.lt_succ_self n)]
        split_ifs with h0
        · rfl
        · rw [hz (n - 1) (by omega)]
      rw [hist_succ, hist_succ, h1, h2]
  -- the fictitious path after `n` cells is stopped at `t_n`, and extends the earlier ones
  have hstopped : ∀ w z j (hj : j ≤ m) (s : I),
      hist w z j (min s (g.t ⟨j, by omega⟩)) = hist w z j s := by
    intro w z j
    induction j with
    | zero => intro _ s; rfl
    | succ j ih =>
      intro hj s
      have hjm : j < m := by omega
      simp only [hist_succ, hglue, ContinuousMap.coe_mk, hθ]
      rw [theta_min_succ g hjm s]
      congr 1
      rw [← ih (by omega) (min s _), ← ih (by omega) s, min_assoc]
      congr 2
      exact min_eq_right (g.strictMono.monotone (Fin.mk_le_mk.2 (Nat.le_succ j)))
  have hstop : ∀ w z j n (hj : j ≤ n) (hn : n ≤ m) (s : I),
      hist w z n (min s (g.t ⟨j, by omega⟩)) = hist w z j s := by
    intro w z j n hj hn
    induction n, hj using Nat.le_induction with
    | base => exact hstopped w z j (by omega)
    | succ n hjn ih =>
      intro s
      simp only [hist_succ, hglue, ContinuousMap.coe_mk, hθ]
      rw [theta_min_of_le g (by omega) hjn s, hR0, add_zero]
      exact ih (by omega) s
  have hval : ∀ w z n, n ≤ m → hist w z n 1 = if n = 0 then 0 else z (n - 1) := by
    intro w z n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [hist_succ, hglue, ContinuousMap.coe_mk, hθ]
      rw [theta_one g (by omega), hR1, ih (by omega)]
      simp only [hincr, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      abel
  let πb : DiscretePolicy α :=
    { grid := g
      rule := fun i z ↦ π.rule i (((sp z.1).1 : ℝ), hist (sp z.1) (vals z.2) i)
      measurable_rule := hmrule
      rule_mem := fun i z ↦ π.rule_mem i _ }
  -- the two histories: `(U', X̂|_{[0, t_n]})` for `πb`, `(U, X|_{[0, t_n]})` for `π`
  set Xb : Ω → C(I, α → ℝ) := fun ω ↦ πb.obs (U ω) (Y ω) with hXb
  set Hh : ℕ → Ω → ℝ × C(I, α → ℝ) := fun n ω ↦
    (((sp (U ω)).1 : ℝ), hist (sp (U ω)) (vals (Xb ω)) n) with hHh
  set Hp : ℕ → Ω → ℝ × C(I, α → ℝ) := fun n ω ↦
    (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n) with hHp
  set mask : ℕ → (Fin m → α → I) → Fin m → α → I := fun n v j ↦
    if (j : ℕ) < n then 0 else v j with hmask
  set Lα := Measure.pi fun _ : α ↦ (volume : Measure I) with hLα
  set ν : ℕ → Measure (Fin m → α → I) := fun n ↦
    (Measure.pi fun _ : Fin m ↦ Lα).map (mask n) with hν
  have hmmask : ∀ n, Measurable (mask n) := fun n ↦ measurable_pi_iff.2 fun j ↦ by
    simp only [hmask]
    split_ifs
    exacts [measurable_const, measurable_pi_apply _]
  have hνP : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ inferInstance
  have hmXb : Measurable Xb :=
    measurable_fst.comp (πb.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y))
  have hmHh : ∀ n, Measurable (Hh n) := fun n ↦
    (measurable_subtypeVal.comp (measurable_fst.comp (hsp.comp hM.measurable_U))).prodMk
      ((hmhist n).comp ((hsp.comp hM.measurable_U).prodMk (hmvals.comp hmXb)))
  have hmHp : ∀ n, Measurable (Hp n) := fun n ↦ measurable_history hM π n
  have hmV : Measurable fun ω ↦ (sp (U ω)).2 := measurable_snd.comp (hsp.comp hM.measurable_U)
  -- `πb` reads the fictitious path through `hist`
  have hb1 : ∀ u y j, j ≤ m → hist (sp u) (vals (πb.obsFrom y (πb.props u y) j)) j =
      hist (sp u) (vals (πb.obs u y)) j := by
    intro u y j hj
    refine hcongr _ _ _ _ fun l hl ↦ ?_
    have hst := obsFrom_eq_stop πb y (πb.props u y) hj le_rfl
    simp only [hvals]
    rw [hst]
    change πb.obsFrom y (πb.props u y) m (min (g.t ⟨min (l + 1) m, by omega⟩)
      (g.t ⟨j, by omega⟩)) = πb.obs u y (g.t ⟨min (l + 1) m, by omega⟩)
    congr 1
    refine min_eq_left (g.strictMono.monotone (Fin.mk_le_mk.2 ?_))
    omega
  -- `Y(0) = 0` almost surely
  have hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 := by
    have : ∀ᵐ y ∂(P.map Y), ∀ k, y k 0 = 0 := by
      rw [map_Y_eq_pi_wienerMeasure hM]
      exact Filter.eventually_all.2 fun k ↦
        (measurePreserving_eval (fun _ : α ↦ TauCeti.wienerMeasure) k).quasiMeasurePreserving.ae
          TauCeti.ae_eval_zero_wienerMeasure
    exact ae_of_ae_map hM.measurable_Y.aemeasurable this
  have hmask0 : mask 0 = id := by
    funext v j
    simp [hmask]
  have hind : ∀ n ≤ m,
      P.map (fun ω ↦ (Hh n ω, mask n (sp (U ω)).2)) = (P.map (Hp n)).prod (ν n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hHp0 : Hp 0 =ᵐ[P] fun ω ↦ (U ω, (0 : C(I, α → ℝ))) := by
        filter_upwards [hY0] with ω hω
        simp only [hHp, Prod.mk.injEq, true_and]
        ext s k
        simp [DiscretePolicy.obsFrom, DiscretePolicy.allocFrom, hω k]
      have hu0 : Measurable fun u : ℝ ↦ (u, (0 : C(I, α → ℝ))) :=
        measurable_id.prodMk measurable_const
      have hw0 : Measurable fun w : I × (Fin m → α → I) ↦
          ((((w.1 : ℝ), (0 : C(I, α → ℝ)))), w.2) :=
        ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
      rw [Measure.map_congr hHp0, hmask0, show ν 0 = Measure.pi fun _ : Fin m ↦ Lα by
          simp only [hν, hmask0, Measure.map_id],
        show (fun ω ↦ (U ω, (0 : C(I, α → ℝ)))) = (fun u ↦ (u, (0 : C(I, α → ℝ)))) ∘ U from rfl,
        ← Measure.map_map hu0 hM.measurable_U, map_U_eq hM,
        Measure.map_map hu0 measurable_subtypeVal]
      have : (fun ω ↦ (Hh 0 ω, id (sp (U ω)).2)) =
          (fun w : I × (Fin m → α → I) ↦ ((((w.1 : ℝ), (0 : C(I, α → ℝ)))), w.2)) ∘
            fun ω ↦ sp (U ω) := rfl
      have hspU : Measurable fun ω ↦ sp (U ω) := hsp.comp hM.measurable_U
      rw [this, ← Measure.map_map hw0 hspU, hsplaw, hρ,
        show (fun w : I × (Fin m → α → I) ↦ ((((w.1 : ℝ), (0 : C(I, α → ℝ)))), w.2)) =
          Prod.map (fun u : I ↦ ((u : ℝ), (0 : C(I, α → ℝ)))) id from rfl,
        ← Measure.map_prod_map _ _ (measurable_subtypeVal.prodMk measurable_const) measurable_id,
        Measure.map_id]
      rfl
    | succ n ih =>
      intro hn
      have hnm : n < m := by omega
      have ih := ih (by omega)
      set i : Fin m := ⟨n, hnm⟩ with hi
      set β' : ℝ × C(I, α → ℝ) → α → ℝ := fun x ↦ bud x.1 x.2 n with hβ'
      have hmβ' : Measurable β' := by
        simp only [hβ', hbud, hnm, dite_true]
        exact measurable_pi_iff.2 fun k ↦ measurable_const.mul
          ((measurable_pi_apply k).comp (π.measurable_rule _))
      set Gl : ℝ × C(I, α → ℝ) → C(I, α → ℝ) → ℝ × C(I, α → ℝ) := fun x c ↦
        (x.1, glue n x.2 c) with hGl
      have hmGl : Measurable (Function.uncurry Gl) := by
        refine (measurable_fst.comp measurable_fst).prodMk ?_
        refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
        simp only [hglue, ContinuousMap.coe_mk]
        exact ((continuous_eval_const s).measurable.comp (measurable_snd.comp measurable_fst)).add
          ((continuous_eval_const _).measurable.comp measurable_snd)
      have hdt : ((g.t i.succ : ℝ) - g.t i.castSucc) = g.time (n + 1) - g.time n := by
        rw [grid_time_succ, grid_time_castSucc]
      -- the side of `π`: `H_{n+1}` is `H_n` glued with a cell path of law `γ_0(β'(H_n), ·)`
      have hF1 := map_cell_eq_compProd hM π i hγ (A := id) measurable_id hmβ'
        (fun z ↦ by funext k; simp only [hβ', hbud, hnm, dite_true, id]; rw [← hdt])
        (B := id) measurable_id
      rw [Kernel.map_id] at hF1
      have hcell : Measurable fun ω ↦ g.cellPath i (π.obs (U ω) (Y ω)) := measurable_cell hM π i
      have hHp1 : Hp (n + 1) = fun ω ↦ Gl (Hp n ω) (g.cellPath i (π.obs (U ω) (Y ω))) := by
        funext ω
        simp only [hHp, hGl, Prod.mk.injEq, true_and]
        ext s k
        have h1 := obsFrom_eq_stop π (Y ω) (π.props (U ω) (Y ω)) (j := n + 1) hn le_rfl
        have h0 := obsFrom_eq_stop π (Y ω) (π.props (U ω) (Y ω)) (j := n) hnm.le le_rfl
        rw [h1, h0]
        simp only [hglue, ContinuousMap.coe_mk]
        exact congrFun (stop_succ_eq_glue g hnm (π.obs (U ω) (Y ω)) s) k
      have hFπ : P.map (Hp (n + 1)) =
          (P.map (Hp n) ⊗ₘ γ.comap β' hmβ').map (Function.uncurry Gl) := by
        have h2 : (P.map fun ω ↦ (Hp n ω, g.cellPath i (π.obs (U ω) (Y ω)))) =
            P.map (Hp n) ⊗ₘ γ.comap β' hmβ' := hF1
        rw [← h2, Measure.map_map hmGl ((hmHp n).prodMk hcell), hHp1]
        rfl
      -- the side of `πb`: the history, the unused uniforms, the uniform of the cell `n`
      set A : ℝ × C(I, α → ℝ) → (ℝ × C(I, α → ℝ)) × (Fin m → α → I) × (α → I) := fun z ↦
        ((((sp z.1).1 : ℝ), hist (sp z.1) (vals z.2) n), mask (n + 1) (sp z.1).2,
          vv (sp z.1) n) with hA
      have hmA : Measurable A := by
        have h1 : Measurable fun z : ℝ × C(I, α → ℝ) ↦ sp z.1 := hsp.comp measurable_fst
        refine ((measurable_subtypeVal.comp (measurable_fst.comp h1)).prodMk
          ((hmhist n).comp (h1.prodMk (hmvals.comp measurable_snd)))).prodMk
          (((hmmask _).comp (measurable_snd.comp h1)).prodMk ?_)
        simp only [hvv, hnm, dite_true]
        exact (measurable_pi_apply _).comp (measurable_snd.comp h1)
      have hev1 : Measurable fun c : C(I, α → ℝ) ↦ c 1 := (continuous_eval_const 1).measurable
      have hb := map_cell_eq_compProd hM πb i hγ hmA (hmβ'.comp measurable_fst)
        (fun z ↦ by funext k; simp only [hβ', hbud, hnm, dite_true, hA]; rw [← hdt]; rfl)
        hev1
      have hAeq : ∀ ω, A (U ω, πb.obsFrom (Y ω) (πb.props (U ω) (Y ω)) (i : ℕ)) =
          (Hh n ω, mask (n + 1) (sp (U ω)).2, vv (sp (U ω)) n) := by
        intro ω
        simp only [hA, hHh, hXb]
        rw [hb1 (U ω) (Y ω) n hnm.le]
      simp_rw [hAeq] at hb
      -- the law of (history, unused uniforms, uniform of the cell `n`)
      have hmHV : Measurable fun ω ↦ (Hh n ω, mask n (sp (U ω)).2) :=
        (hmHh n).prodMk ((hmmask n).comp hmV)
      have hΨ : Measurable fun v : Fin m → α → I ↦ (mask (n + 1) v, v i) :=
        (hmmask _).prodMk (measurable_pi_apply _)
      have hD : P.map (fun ω ↦ (Hh n ω, mask (n + 1) (sp (U ω)).2, vv (sp (U ω)) n)) =
          (P.map (Hp n)).prod ((ν (n + 1)).prod Lα) := by
        have e1 : (fun ω ↦ (Hh n ω, mask (n + 1) (sp (U ω)).2, vv (sp (U ω)) n)) =
            Prod.map id (fun v ↦ (mask (n + 1) v, v i)) ∘
              fun ω ↦ (Hh n ω, mask n (sp (U ω)).2) := by
          funext ω
          simp only [Function.comp_apply, Prod.map, id, hvv, hnm, dite_true, hmask, Prod.mk.injEq,
            true_and]
          refine ⟨?_, ?_⟩
          · funext j
            split_ifs <;> first | rfl | omega
          · simp [hi]
        rw [e1, ← Measure.map_map (measurable_id.prodMap hΨ) hmHV, ih,
          ← Measure.map_prod_map _ _ measurable_id hΨ, Measure.map_id, hν,
          Measure.map_map hΨ (hmmask n)]
        congr 1
        have e2 : ((fun v ↦ (mask (n + 1) v, v i)) ∘ mask n) =
            fun v : Fin m → α → I ↦ ((fun j : Fin m ↦ if (j : ℕ) < n + 1 then 0 else v j),
              v ⟨n, hnm⟩) := by
          funext v
          simp only [Function.comp_apply, hmask, Prod.mk.injEq]
          refine ⟨?_, by simp [hi]⟩
          funext j
          split_ifs <;> first | rfl | omega
        rw [e2, map_mask_succ hnm]
      -- the endpoint of the cell path is the increment read by `πb`
      have hΔ : ∀ᵐ ω ∂P, (πb.grid.cellPath i (πb.obs (U ω) (Y ω))) 1 = incr (vals (Xb ω)) n := by
        filter_upwards [hY0] with ω hω
        have ht : Set.projIcc (0 : ℝ) 1 zero_le_one
            ((g.t i.castSucc : ℝ) + ((1 : I) : ℝ) * ((g.t i.succ : ℝ) - g.t i.castSucc)) =
              g.t i.succ := by
          rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
          exact Set.projIcc_val zero_le_one _
        simp only [TimeGrid.cellPath, ContinuousMap.coe_mk, hincr, hvals, hXb]
        rw [ht]
        have hsucc : g.t i.succ = g.t ⟨min (n + 1) m, by omega⟩ := by
          congr 1; ext; simp [hi]; omega
        rw [← hsucc]
        congr 1
        split_ifs with h0
        · -- the first cell: the observed path starts at `Y(0) = 0`
          have hc : g.t i.castSucc = 0 := by
            rw [← g.t_zero]; congr 1; ext; simp [hi, h0]
          rw [hc]
          ext k
          have h0 := congrFun (alloc_mem_allocations πb (U ω) (Y ω)).2.1 k
          simp only [DiscretePolicy.alloc, ContinuousMap.coe_mk, Set.Icc.coe_zero,
            Pi.zero_apply] at h0
          simp only [DiscretePolicy.obs, DiscretePolicy.obsFrom, ContinuousMap.coe_mk,
            Set.Icc.coe_zero, Pi.zero_apply, h0, Real.toNNReal_zero]
          exact hω k
        · congr 1
          congr 1
          ext
          simp [hi]
          omega
      -- combine: resample, glue, and compare with the side of `π`
      have hκ : (((γ.comap (β' ∘ Prod.fst) (hmβ'.comp measurable_fst)).map fun c ↦ c 1 :
            Kernel ((ℝ × C(I, α → ℝ)) × (Fin m → α → I) × (α → I)) (α → ℝ))) =
          ((γ.comap β' hmβ').map fun c ↦ c 1).comap Prod.fst measurable_fst := by
        ext x : 1
        simp only [Kernel.comap_apply, Kernel.map_apply _ hev1, Function.comp_apply]
      have hres := map_compProd_resample R hRm (fun b ↦ by
        rw [hγ]; exact map_resample hΓ hΓκ R hR hRm b) (P.map (Hp n)) (ν (n + 1)) hmβ' hmGl
      set Φ : ((ℝ × C(I, α → ℝ)) × (Fin m → α → I) × (α → I)) × (α → ℝ) →
          (ℝ × C(I, α → ℝ)) × (Fin m → α → I) := fun p ↦
        (Gl p.1.1 (R (β' p.1.1) p.2 p.1.2.2), p.1.2.1) with hΦ
      have hmΦ : Measurable Φ :=
        (hmGl.comp ((measurable_fst.comp measurable_fst).prodMk (hRm.comp
          ((hmβ'.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have hmvv : Measurable fun ω ↦ vv (sp (U ω)) n := by
        simp only [hvv, hnm, dite_true]
        exact (measurable_pi_apply _).comp hmV
      have hmP : Measurable fun ω ↦ ((Hh n ω, mask (n + 1) (sp (U ω)).2, vv (sp (U ω)) n),
          (πb.grid.cellPath i (πb.obs (U ω) (Y ω))) 1) :=
        ((hmHh n).prodMk (((hmmask _).comp hmV).prodMk hmvv)).prodMk
          (hev1.comp (measurable_cell hM πb i))
      have hlhs : (fun ω ↦ (Hh (n + 1) ω, mask (n + 1) (sp (U ω)).2)) =ᵐ[P]
          Φ ∘ fun ω ↦ ((Hh n ω, mask (n + 1) (sp (U ω)).2, vv (sp (U ω)) n),
            (πb.grid.cellPath i (πb.obs (U ω) (Y ω))) 1) := by
        filter_upwards [hΔ] with ω hω
        simp only [Function.comp_apply, hΦ, hω]
        rfl
      rw [Measure.map_congr hlhs, ← Measure.map_map hmΦ hmP, hb, hD, hκ, hres, hFπ]
      rfl
  have hlaw : P.map (Hh m) = P.map (Hp m) := by
    have h1 : (P.map (fun ω ↦ (Hh m ω, mask m (sp (U ω)).2))).map Prod.fst =
        ((P.map (Hp m)).prod (ν m)).map Prod.fst := by rw [hind m le_rfl]
    have hm2 : Measurable fun ω ↦ (Hh m ω, mask m (sp (U ω)).2) :=
      (hmHh m).prodMk ((hmmask m).comp hmV)
    rw [Measure.map_map measurable_fst hm2, Measure.map_fst_prod, measure_univ, one_smul] at h1
    exact h1
  -- the allocation as a function of the randomization and of the observed path
  set Θ : ℝ × C(I, α → ℝ) → C(I, α → ℝ) := fun z ↦ ⟨fun s k ↦ ∑ j ∈ Finset.range m,
      g.cellTime j s * (if hj : j < m then
        π.rule ⟨j, hj⟩ (z.1, ⟨fun r ↦ z.2 (min r (g.t ⟨j, by omega⟩)), by fun_prop⟩) k else 0), by
      refine continuous_pi fun k ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact ((continuous_cellTime g j).comp continuous_subtypeVal).mul continuous_const⟩ with hΘ
  have hmΘ : Measurable Θ := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ measurable_pi_iff.2 fun k ↦ ?_
    simp only [hΘ, ContinuousMap.coe_mk]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
    split_ifs with hj
    · exact (measurable_pi_apply k).comp ((π.measurable_rule _).comp (measurable_fst.prodMk
        ((measurable_stop_unitInterval _).comp measurable_snd)))
    · exact measurable_const
  have hπΘ : ∀ u y, π.alloc u y = Θ (u, π.obs u y) := by
    intro u y
    ext s k
    simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, hΘ, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.1 hj
    simp only [hjm, dite_true]
    rw [props_eq_rule_stop π u y hjm.le hjm le_rfl]
    rfl
  have hbΘ : ∀ u y, πb.alloc u y =
      Θ (((sp u).1 : ℝ), hist (sp u) (vals (πb.obs u y)) m) := by
    intro u y
    ext s k
    simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, hΘ, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.1 hj
    simp only [hjm, dite_true]
    rw [props_of_lt πb u y hjm]
    congr 1
    change π.rule _ _ k = π.rule _ _ k
    rw [hb1 u y j hjm.le]
    congr 3
    ext r k'
    exact congrFun (hstop _ _ j m hjm.le le_rfl r).symm k'
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 := g.t_last
    have h2 := g.t_zero
    have : (Fin.last g.m) = 0 := Fin.ext (by simp [← hm, h0])
    rw [this, h2] at h1
    exact zero_ne_one h1
  have hbX1 : ∀ u y, πb.obs u y 1 = hist (sp u) (vals (πb.obs u y)) m 1 := by
    intro u y
    rw [hval _ _ m le_rfl]
    simp only [hm0, ↓reduceIte, hvals]
    congr 1
    rw [← g.t_last]
    congr 1
    ext
    simp only [Fin.val_last]
    omega
  -- integrals of functions of `(X(1), τ)` agree under `Q^{πb}` and `Q^π`
  have hF : ∀ F : Omega α → ℝ≥0∞, Measurable F →
      (∀ x x' τ, x 1 = x' 1 → F (x, τ) = F (x', τ)) →
      ∫⁻ ω, F ω ∂(πb.law P U Y) = ∫⁻ ω, F ω ∂(π.law P U Y) := by
    intro F hFm hF1
    have hF' : Measurable fun z : ℝ × C(I, α → ℝ) ↦ F (z.2, Θ z) :=
      hFm.comp (measurable_snd.prodMk hmΘ)
    have hrb : Measurable fun ω ↦ πb.run (U ω) (Y ω) :=
      πb.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
    have hrp : Measurable fun ω ↦ π.run (U ω) (Y ω) :=
      π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
    rw [DiscretePolicy.law, DiscretePolicy.law, lintegral_map hFm hrb, lintegral_map hFm hrp]
    have hb : ∀ ω, F (πb.run (U ω) (Y ω)) = F ((Hh m ω).2, Θ (Hh m ω)) := by
      intro ω
      simp only [DiscretePolicy.run, hHh]
      rw [hbΘ]
      exact hF1 _ _ _ (hbX1 _ _)
    have hp : ∀ ω, F (π.run (U ω) (Y ω)) = F ((Hp m ω).2, Θ (Hp m ω)) := by
      intro ω
      simp only [DiscretePolicy.run, hHp]
      rw [hπΘ]
      rfl
    simp_rw [hb, hp]
    rw [← lintegral_map hF' (hmHh m), hlaw, lintegral_map hF' (hmHp m)]
  refine ⟨πb, ?_, rfl, fun h ↦ ?_⟩
  · -- `πb` reads `u` and the values of the observed path at the decision times
    intro i
    have hext : Measurable fun p : ℝ × (Fin i → α → ℝ) ↦
        fun j : ℕ ↦ if hj : j < i then p.2 ⟨j, hj⟩ else 0 :=
      measurable_pi_iff.2 fun j ↦ by
        split_ifs
        exacts [(measurable_pi_apply _).comp measurable_snd, measurable_const]
    refine ⟨fun p ↦ π.rule i (((sp p.1).1 : ℝ),
      hist (sp p.1) (fun j ↦ if hj : j < i then p.2 ⟨j, hj⟩ else 0) i), ?_, fun u x ↦ ?_⟩
    · exact (π.measurable_rule i).comp ((measurable_subtypeVal.comp (measurable_fst.comp
        (hsp.comp measurable_fst))).prodMk ((hmhist i).comp
          ((hsp.comp measurable_fst).prodMk hext)))
    · change π.rule i _ = π.rule i _
      congr 2
      refine hcongr _ _ _ _ fun j hj ↦ ?_
      simp only [hvals, hj, dite_true]
      congr 2
      ext
      simp only
      omega
  · have hℓ : ∀ x x' τ, x 1 = x' 1 → likelihood α h (x, τ) = likelihood α h (x', τ) := by
      intro x x' τ hx
      simp only [likelihood, hx]
    have hmℓ : Measurable fun ω : Omega α ↦ ENNReal.ofReal (likelihood α h ω) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
        fun k _ ↦ measurable_const.mul ((measurable_pi_apply k).comp
          ((continuous_eval_const 1).measurable.comp measurable_fst))).sub
        ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((measurable_pi_apply k).comp
          ((continuous_eval_const 1).measurable.comp measurable_snd))).div_const _)))
    refine ⟨?_, ?_⟩
    · have hd := fun (ϖ : DiscretePolicy α) ↦ (discrete_likelihood P U Y hM ϖ h).2.1
      have hrun : ∀ ϖ : DiscretePolicy α, P.map (fun ω ↦ ϖ.alloc (U ω) (drift α h (Y ω))) =
          ((ϖ.law P U Y).withDensity
            fun ω ↦ ENNReal.ofReal (likelihood α h ω)).map Prod.snd := by
        intro ϖ
        have hrd : Measurable fun ω ↦ ϖ.run (U ω) (drift α h (Y ω)) :=
          ϖ.measurable_run.comp (hM.measurable_U.prodMk (measurable_drift hM h))
        rw [← hd ϖ, Measure.map_map measurable_snd hrd]
        rfl
      rw [hrun, hrun]
      ext S hS
      rw [Measure.map_apply measurable_snd hS, Measure.map_apply measurable_snd hS,
        withDensity_apply _ (measurable_snd hS), withDensity_apply _ (measurable_snd hS),
        ← lintegral_indicator (measurable_snd hS), ← lintegral_indicator (measurable_snd hS)]
      refine hF _ (hmℓ.indicator (measurable_snd hS)) fun x x' τ hx ↦ ?_
      by_cases hτ : τ ∈ S
      · rw [Set.indicator_of_mem (show (x, τ) ∈ Prod.snd ⁻¹' S from hτ),
          Set.indicator_of_mem (show (x', τ) ∈ Prod.snd ⁻¹' S from hτ), hℓ x x' τ hx]
      · rw [Set.indicator_of_notMem (show (x, τ) ∉ Prod.snd ⁻¹' S from hτ),
          Set.indicator_of_notMem (show (x', τ) ∉ Prod.snd ⁻¹' S from hτ)]
    · rw [(discrete_likelihood P U Y hM πb h).2.2, (discrete_likelihood P U Y hM π h).2.2]
      refine hF _ (ENNReal.measurable_ofReal.comp
        ((continuous_likelihood_mul_loss (α := α)).measurable.comp
          (measurable_const.prodMk measurable_id))) fun x x' τ hx ↦ ?_
      simp only [hℓ x x' τ hx, loss]

end Main

end Incognita.P001
