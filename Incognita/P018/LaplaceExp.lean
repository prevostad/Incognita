/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LaplaceEvidence
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import LMLExplore.EValues.TestSupermartingale.Predictor
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Log.ERealExp
import TauCeti.Probability.Independence.Sup

/-! # P018, `lem:laplace`(b): the exponential of the evidence at a random size

The paper compares the law of the observations with a second law, under which the cells follow
Laplace's rule. Here the exponential of the evidence is bounded by a product of factors of
conditional mean exactly `1`: to the ratio `q_i(C) / P(C)` of the cell `C` observed, one adds the
probability that Laplace's rule gives to the cells that `P` does not charge. This product is a
martingale indexed by `ℕ^𝓛`, so its mean on an event of `𝓕_n` does not change when the size
increases from `n` to `m`.

## Main statements

* `lintegral_mul_prod_eq`: the martingale property, for abstract factors and σ-fields.
* `laplace_exp`: [INC-P018, lem:laplace (b)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning LMLExplore Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P018

section Lemmas

variable {Ω 𝓛 W β : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A martingale indexed by `ℕ^𝓛`.** Let `𝓕` be an increasing family of σ-fields, let `ξ_{l,i}`
be `𝓕_n`-measurable for `i < n_l` and independent of `𝓕_n` for `n_l ≤ i`, and let the factors
`g_{l,i}(ξ_{l,i})` have coefficients measurable for the past, with `∑_c g_{l,i}(c) P(ξ_{l,i} = c) =
1`. For `φ ≥ 0` measurable for `𝓕_n` and `n ∧ m ≤ v ≤ m`,
`E[φ ∏_l ∏_{i < v_l} g_{l,i}(ξ_{l,i})]` is its value at `v = m`. -/
lemma lintegral_mul_prod_eq [IsFiniteMeasure μ] [Fintype 𝓛] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {𝓕 : (𝓛 → ℕ) → MeasurableSpace Ω} (hle : ∀ n, 𝓕 n ≤ mΩ)
    (hmono : Monotone 𝓕) {ξ : 𝓛 → ℕ → Ω → β}
    (hξ : ∀ l i n, i < n l → Measurable[𝓕 n] (ξ l i))
    (hind : ∀ l i n, n l ≤ i → Indep (𝓕 n) (MeasurableSpace.comap (ξ l i) inferInstance) μ)
    {g : 𝓛 → ℕ → Ω → β → ℝ≥0∞} (hg : ∀ l i n c, i ≤ n l → Measurable[𝓕 n] fun ω ↦ g l i ω c)
    (hsum : ∀ l i ω, ∑ c, g l i ω c * μ (ξ l i ⁻¹' {c}) = 1) {n : 𝓛 → ℕ} {φ : Ω → ℝ≥0∞}
    (hφ : Measurable[𝓕 n] φ) {m : ℕ} (v : 𝓛 → ℕ) (hnv : ∀ l, min (n l) m ≤ v l)
    (hvm : ∀ l, v l ≤ m) :
    ∫⁻ ω, φ ω * ∏ l, ∏ i ∈ range (v l), g l i ω (ξ l i ω) ∂μ =
      ∫⁻ ω, φ ω * ∏ l, ∏ i ∈ range m, g l i ω (ξ l i ω) ∂μ := by
  classical
  induction hd : ∑ l, (m - v l) using Nat.strong_induction_on generalizing v with
  | _ d ih =>
  by_cases hv : ∀ l, v l = m
  · simp_rw [hv]
  push Not at hv
  obtain ⟨a, ha⟩ := hv
  have ham : v a < m := lt_of_le_of_ne (hvm a) ha
  have hna : n a ≤ v a := by have := hnv a; omega
  -- one more observation of the sequence `a`
  have hvle : ∀ l, v l ≤ Function.update v a (v a + 1) l := fun l ↦ by
    rcases eq_or_ne l a with rfl | hl <;> simp [*]
  have hupm : ∀ l, Function.update v a (v a + 1) l ≤ m := fun l ↦ by
    rcases eq_or_ne l a with rfl | hl
    · simpa using ham
    · simpa [hl] using hvm l
  rw [← ih _ ?_ (Function.update v a (v a + 1)) (fun l ↦ (hnv l).trans (hvle l)) hupm rfl]
  swap
  · rw [← hd]
    refine sum_lt_sum (fun l _ ↦ Nat.sub_le_sub_left (hvle l) m) ⟨a, mem_univ a, ?_⟩
    simp only [Function.update_self]
    omega
  have hprod : ∀ ω, ∏ l, ∏ i ∈ range (Function.update v a (v a + 1) l), g l i ω (ξ l i ω) =
      (∏ l, ∏ i ∈ range (v l), g l i ω (ξ l i ω)) * g a (v a) ω (ξ a (v a) ω) := fun ω ↦ by
    rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase univ (fun l ↦ ∏ i ∈ range (v l), _)
      (mem_univ a), Function.update_self, prod_range_succ, mul_right_comm]
    congr 2
    refine prod_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hl)]
  simp_rw [hprod, ← mul_assoc]
  have hw : max (n a) (v a) = v a := max_eq_right hna
  have hgm : ∀ l i, i ≤ (n ⊔ v) l →
      Measurable[(𝓕 (n ⊔ v)).prod inferInstance] (Function.uncurry (g l i)) := fun l i hi ↦
    let _ := 𝓕 (n ⊔ v)
    measurable_from_prod_countable_left fun c ↦ hg l i _ c hi
  have hcoord : ∀ l, ∀ i < v l, Measurable[𝓕 (n ⊔ v)] fun ω ↦ g l i ω (ξ l i ω) :=
    fun l i hi ↦ by
      have hi' : i < (n ⊔ v) l := lt_of_lt_of_le hi le_sup_right
      exact (hgm l i hi'.le).comp_prodMk_of_le le_rfl (hξ l i _ hi')
  -- the new factor has conditional mean `1`
  have hX : Measurable (ξ a (v a)) :=
    (hξ a (v a) (fun _ ↦ v a + 1) (Nat.lt_succ_self _)).mono (hle _) le_rfl
  refine (((hasCondLaw_of_indep (hle (n ⊔ v)) (hind a (v a) _ hw.le).symm
    ⟨hX.aemeasurable, rfl⟩).isExactCondEVar_comp (hle _) hX (hgm a (v a) le_sup_right)
      (.of_forall fun ω ↦ ?_)).lintegral_mul_eq (hle _) rfl ?_).symm
  · rw [lintegral_fintype, ← hsum a (v a) ω]
    exact sum_congr rfl fun c _ ↦ by rw [Measure.map_apply hX (measurableSet_singleton c)]
  · exact (hφ.mono (hmono le_sup_left) le_rfl).mul (Finset.measurable_fun_prod _ fun l _ ↦
      Finset.measurable_fun_prod _ fun i hi ↦ hcoord l i (mem_range.1 hi))

/-- The exponential of the evidence is the product of the ratios `q_i(C(y_i)) / P(C(y_i))`, in
`[0, ∞]`. -/
lemma exp_laplaceEvidence (h n : ℕ) (y : ℕ → ℝ) (P : Measure ℝ) :
    EReal.exp (laplaceEvidence h n y P) = ∏ i ∈ range n,
      ENNReal.ofReal (laplacePredictor (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) i y
        (dyadicCell h (y i))) / cellLaw P h {dyadicCell h (y i)} := by
  rw [laplaceEvidence, TauCeti.EReal.exp_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [sub_eq_add_neg, EReal.exp_add, EReal.exp_neg, ENNReal.exp_log, EReal.exp_coe, Real.exp_log,
    div_eq_mul_inv]
  rw [laplacePredictor_def]
  positivity

/-- [INC-P018, proof of Lemma `lem:laplace`(b)] With the laws `Q` and `q` on a finite set, the
factors `q(c) / Q(c) + q(Q = 0)` have mean `1` under `Q`. -/
lemma sum_div_add_mul_eq_one [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (Q : Measure β) [IsProbabilityMeasure Q] {q : β → ℝ} (hq : ∀ c, 0 ≤ q c)
    (hsum : ∑ c, q c = 1) :
    ∑ c, (ENNReal.ofReal (q c) / Q {c} +
      ∑ c', if Q {c'} = 0 then ENNReal.ofReal (q c') else 0) * Q {c} = 1 := by
  simp_rw [add_mul]
  rw [sum_add_distrib, ← mul_sum, sum_measure_singleton, coe_univ, measure_univ, mul_one,
    ← sum_add_distrib, ← ENNReal.ofReal_one, ← hsum, ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hq c]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases h0 : Q {c} = 0
  · simp [h0]
  · simp [h0, ENNReal.div_mul_cancel h0 (measure_ne_top Q _)]

section Sequences

variable [MeasurableSpace W] {ζ : 𝓛 → ℕ → Ω → ℝ} {ϖ : Ω → W}

/-- [INC-P018, proof of Lemma `lem:laplace`(b)] The variable `ζ_{l,i}` is independent of `ϖ` and of
the variables `ζ_{l',i'}`, `i' < n_{l'}`, when `n_l ≤ i`. -/
lemma indepFun_past [IsProbabilityMeasure μ] [Finite 𝓛] (hζ : ∀ l i, Measurable (ζ l i))
    (hϖ : Measurable ϖ) (hind : iIndepFun (fun p : 𝓛 × ℕ ↦ ζ p.1 p.2) μ)
    (hindϖ : IndepFun ϖ (fun ω (p : 𝓛 × ℕ) ↦ ζ p.1 p.2 ω) μ) {n : 𝓛 → ℕ} {l : 𝓛} {i : ℕ}
    (hi : n l ≤ i) :
    IndepFun (fun ω ↦ (ϖ ω, fun (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω)) (ζ l i) μ := by
  classical
  have := Fintype.ofFinite 𝓛
  set S : Finset (𝓛 × ℕ) := (univ.sigma fun l ↦ range (n l)).map
    (Equiv.sigmaEquivProd 𝓛 ℕ).toEmbedding with hS
  have hmem : ∀ (l : 𝓛) (i : ℕ), (l, i) ∈ S ↔ i < n l := fun l i ↦ by simp [hS]
  let f : (S → ℝ) → (l : 𝓛) → Fin (n l) → ℝ := fun z l i ↦ z ⟨(l, i), (hmem l i).2 i.isLt⟩
  let g : (({(l, i)} : Finset (𝓛 × ℕ)) → ℝ) → ℝ := fun z ↦ z ⟨(l, i), mem_singleton_self _⟩
  let k : (𝓛 × ℕ → ℝ) → ((l : 𝓛) → Fin (n l) → ℝ) × ℝ := fun z ↦ (fun l i ↦ z (l, i), z (l, i))
  have hf : Measurable f := .of_eval fun l ↦ .of_eval fun i ↦ measurable_pi_apply _
  have hk : Measurable k := .prodMk (.of_eval fun l ↦ .of_eval fun i ↦ measurable_pi_apply _)
    (measurable_pi_apply _)
  have h1 : IndepFun (fun ω (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω) (ζ l i) μ :=
    (hind.indepFun_finset S {(l, i)} (by simpa [hmem] using hi) fun p ↦ hζ p.1 p.2).comp
      (φ := f) (ψ := g) hf (measurable_pi_apply _)
  have h2 : IndepFun ϖ (fun ω ↦ ((fun (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω), ζ l i ω)) μ :=
    hindϖ.comp (φ := id) (ψ := k) measurable_id hk
  have hY : Measurable fun ω (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω :=
    .of_eval fun l ↦ .of_eval fun i ↦ hζ l i
  rw [IndepFun_iff_Indep] at h1 h2 ⊢
  change Indep _ (MeasurableSpace.comap (fun ω ↦ (_, _)) (MeasurableSpace.prod _ _)) _ at h2
  change Indep (MeasurableSpace.comap (fun ω ↦ (_, _)) (MeasurableSpace.prod _ _)) _ _
  rw [MeasurableSpace.comap_prodMk] at h2 ⊢
  rw [sup_comm]
  exact h1.sup_left h2 hY.comap_le hϖ.comap_le (hζ l i).comap_le

end Sequences

end Lemmas

/-- [INC-P018, Lemma `lem:laplace`(b)] Let `h ≥ 1` and let `𝓛` be a finite set. For `l ∈ 𝓛` let
`(ζ_{l,i})_i` be i.i.d. of law `P_l` on `[0, 1]`, and let `ϖ` be a random variable, all
independent. Let `E` be an event and let `τ ∈ ℕ^𝓛` be random, such that, for every `n ∈ ℕ^𝓛`, the
event `E ∩ {τ = n}` belongs to the σ-field `𝓕_n` generated by `ϖ` and the `ζ_{l,i}`, `i ≤ n_l`.
Let `m ∈ ℕ`, and let `ℓ_{l,s}` be the evidence of `ζ_{l,1}, …, ζ_{l,s}` against `P_l`. Then
`E[1_E exp (∑_l ℓ_{l, τ_l ∧ m})] ≤ 1`. That `h ≥ 1` is not used. -/
@[nolint unusedArguments]
theorem laplace_exp {Ω 𝓛 W : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype 𝓛] [MeasurableSpace W] {h : ℕ} (_hh : 1 ≤ h) {P : 𝓛 → Measure ℝ}
    (hP : ∀ l, IsProbabilityMeasure (P l) ∧ ∀ᵐ x ∂(P l), x ∈ Set.Icc (0 : ℝ) 1)
    {ζ : 𝓛 → ℕ → Ω → ℝ} (hζ : ∀ l i, Measurable (ζ l i)) (hlaw : ∀ l i, HasLaw (ζ l i) (P l) μ)
    {ϖ : Ω → W} (hϖ : Measurable ϖ) (hind : iIndepFun (fun p : 𝓛 × ℕ ↦ ζ p.1 p.2) μ)
    (hindϖ : IndepFun ϖ (fun ω (p : 𝓛 × ℕ) ↦ ζ p.1 p.2 ω) μ)
    {E : Set Ω} {τ : Ω → 𝓛 → ℕ}
    (hτ : ∀ n : 𝓛 → ℕ, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (ϖ ω, fun (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω)) inferInstance] (E ∩ {ω | τ ω = n}))
    (m : ℕ) :
    ∫⁻ ω in E, EReal.exp (∑ l, laplaceEvidence h (min (τ ω l) m) (fun i ↦ ζ l i ω) (P l)) ∂μ ≤
      1 := by
  have := fun l ↦ (hP l).1
  -- the σ-fields, the cells and the factors
  let 𝓕 : (𝓛 → ℕ) → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap
    (fun ω ↦ (ϖ ω, fun (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω)) inferInstance
  let ξ : 𝓛 → ℕ → Ω → Fin (2 ^ h) := fun l i ω ↦ dyadicCell h (ζ l i ω)
  let q : 𝓛 → ℕ → Ω → Fin (2 ^ h) → ℝ := fun l i ω ↦
    laplacePredictor (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) i fun j ↦ ζ l j ω
  let g : 𝓛 → ℕ → Ω → Fin (2 ^ h) → ℝ≥0∞ := fun l i ω c ↦
    ENNReal.ofReal (q l i ω c) / cellLaw (P l) h {c} +
      ∑ c', if cellLaw (P l) h {c'} = 0 then ENNReal.ofReal (q l i ω c') else 0
  have hle : ∀ n, 𝓕 n ≤ (inferInstance : MeasurableSpace Ω) := fun n ↦ Measurable.comap_le
    (hϖ.prodMk (.of_eval fun l ↦ .of_eval fun i ↦ hζ l i))
  have hζF : ∀ l i n, i < n l → Measurable[𝓕 n] (ζ l i) := fun l i n hi ↦
    (show Measurable fun z : W × ((l : 𝓛) → Fin (n l) → ℝ) ↦ z.2 l ⟨i, hi⟩ by fun_prop).comp
      (comap_measurable _)
  have hmono : Monotone 𝓕 := fun n n' hn ↦ by
    have h1 : Measurable[𝓕 n'] ϖ := measurable_fst.comp (comap_measurable _)
    have h2 : Measurable[𝓕 n'] fun ω (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω :=
      @Measurable.of_eval _ _ _ (𝓕 n') _ _ fun l ↦
        @Measurable.of_eval _ _ _ (𝓕 n') _ _ fun i ↦ hζF l i n' (i.isLt.trans_le (hn l))
    have h3 : Measurable[𝓕 n'] fun ω ↦ (ϖ ω, fun (l : 𝓛) (i : Fin (n l)) ↦ ζ l i ω) :=
      h1.prodMk h2
    exact h3.comap_le
  have hξ : ∀ l i n, i < n l → Measurable[𝓕 n] (ξ l i) := fun l i n hi ↦
    (measurable_dyadicCell h).comp (hζF l i n hi)
  have hindF : ∀ l i n, n l ≤ i →
      Indep (𝓕 n) (MeasurableSpace.comap (ξ l i) inferInstance) μ := fun l i n hi ↦
    (indepFun_past hζ hϖ hind hindϖ hi).comp measurable_id (measurable_dyadicCell h)
  have hq : ∀ l i n c, i ≤ n l → Measurable[𝓕 n] fun ω ↦ ENNReal.ofReal (q l i ω c) :=
    fun l i n c hi ↦ by
      refine ENNReal.measurable_ofReal.comp ?_
      simp only [q, laplacePredictor_def, pullCount_eq_sum, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      refine ((Finset.measurable_fun_sum _ fun s hs ↦ Measurable.ite ?_ measurable_const
        measurable_const).add_const 1).div_const _
      exact hξ l s n ((mem_range.1 hs).trans_le hi) (measurableSet_singleton c)
  have hg : ∀ l i n c, i ≤ n l → Measurable[𝓕 n] fun ω ↦ g l i ω c := fun l i n c hi ↦ by
    refine ((hq l i n c hi).div_const _).add (Finset.measurable_fun_sum _ fun c' _ ↦ ?_)
    split_ifs
    exacts [hq l i n c' hi, measurable_const]
  have hcell : ∀ l i c, μ (ξ l i ⁻¹' {c}) = cellLaw (P l) h {c} := fun l i c ↦ by
    rw [cellLaw, ← (hlaw l i).map_eq, Measure.map_map (measurable_dyadicCell h) (hζ l i),
      Measure.map_apply ((measurable_dyadicCell h).comp (hζ l i)) (measurableSet_singleton c)]
    rfl
  have hsum : ∀ l i ω, ∑ c, g l i ω c * μ (ξ l i ⁻¹' {c}) = 1 := fun l i ω ↦ by
    simp_rw [hcell]
    exact sum_div_add_mul_eq_one _ (laplacePredictor_nonneg _ _) (sum_laplacePredictor _ _)
  -- the exponential of the evidence is at most the product of the factors
  have hexp : ∀ (n : 𝓛 → ℕ) ω, EReal.exp (∑ l, laplaceEvidence h (n l) (fun i ↦ ζ l i ω) (P l)) ≤
      ∏ l, ∏ i ∈ range (n l), g l i ω (ξ l i ω) := fun n ω ↦ by
    rw [TauCeti.EReal.exp_sum]
    refine prod_le_prod fun l _ ↦ ?_
    rw [exp_laplaceEvidence]
    exact prod_le_prod fun i _ ↦ le_self_add
  have hmain := fun (n : 𝓛 → ℕ) (φ : Ω → ℝ≥0∞) (hφ : Measurable[𝓕 n] φ) ↦
    lintegral_mul_prod_eq hle hmono hξ hindF hg hsum hφ (m := m) (fun l ↦ min (n l) m)
      (fun l ↦ le_rfl) fun l ↦ min_le_right _ _
  have hEn : ∀ n : 𝓛 → ℕ, MeasurableSet (E ∩ {ω | τ ω = n}) := fun n ↦ hle n _ (hτ n)
  have hE : E = ⋃ n : 𝓛 → ℕ, E ∩ {ω | τ ω = n} := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : 𝓛 → ℕ ↦ E ∩ {ω | τ ω = n}) :=
    fun n n' hn ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hn (h1.2.symm.trans h2.2)
  have hset : ∀ (n : 𝓛 → ℕ) (f : Ω → ℝ≥0∞), ∫⁻ ω in E ∩ {ω | τ ω = n}, f ω ∂μ =
      ∫⁻ ω, (E ∩ {ω | τ ω = n}).indicator 1 ω * f ω ∂μ := fun n f ↦ by
    rw [← lintegral_indicator (hEn n)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E ∩ {ω | τ ω = n}
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  calc _ = ∑' n : 𝓛 → ℕ, ∫⁻ ω in E ∩ {ω | τ ω = n},
        EReal.exp (∑ l, laplaceEvidence h (min (τ ω l) m) (fun i ↦ ζ l i ω) (P l)) ∂μ := by
        conv_lhs => rw [hE]
        exact lintegral_iUnion hEn hdisj _
    _ ≤ ∑' n : 𝓛 → ℕ, ∫⁻ ω in E ∩ {ω | τ ω = n}, ∏ l, ∏ i ∈ range m, g l i ω (ξ l i ω) ∂μ := by
        refine tsum_le_tsum fun n ↦ ?_
        have hone : Measurable[𝓕 n] (1 : Ω → ℝ≥0∞) := @measurable_const _ _ _ (_) 1
        rw [hset n fun ω ↦ ∏ l, ∏ i ∈ range m, g l i ω (ξ l i ω), ← hmain n _
          (hone.indicator (hτ n)), ← hset]
        refine setLIntegral_mono' (hEn n) fun ω hω ↦ ?_
        rw [show τ ω = n from hω.2]
        exact hexp (fun l ↦ min (n l) m) ω
    _ = ∫⁻ ω in E, ∏ l, ∏ i ∈ range m, g l i ω (ξ l i ω) ∂μ := by
        conv_rhs => rw [hE]
        exact (lintegral_iUnion hEn hdisj _).symm
    _ ≤ ∫⁻ ω, 1 * ∏ l, ∏ i ∈ range m, g l i ω (ξ l i ω) ∂μ := by
        simp_rw [one_mul]
        exact setLIntegral_le_lintegral _ _
    _ = 1 := by
        rw [← hmain 0 (fun _ ↦ 1) (@measurable_const _ _ _ (_) 1)]
        simp

end Incognita.P018
