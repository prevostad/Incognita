/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Escape
public import Incognita.P017.Invariant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! # P017, `lem:prior`: the limit of the least favourable priors

The proof of the frozen statement `Incognita.Statements.P017.prior_limit`
[INC-P017, Lemma `lem:prior`].

The priors `ρ^n` are given by [INC-P017, Lemma `lem:invariant`(ii)]. In place of Helly's theorem,
they are seen as probabilities on the compact metrizable space `[-∞, ∞]^K`, where a subsequence
converges weakly to some `ν`; the limit `ρ` is the restriction of `ν` to `ℝ^K`. A continuous
function on `ℝ^K` that tends to `0` at infinity extends by `0` to a continuous function on
`[-∞, ∞]^K` (`exists_continuousMap_ereal`), so the integrals converge. The nondegeneracy is that of
the paper: by [INC-P017, Lemma `lem:escape`] the `ρ^n` give a mass at least `c` to one compact set
of instances with a positive spread, and so does `ρ`.

## Main statements

* `Incognita.P017.prior_limit` [INC-P017, Lemma `lem:prior`].
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Compactification

variable {α : Type*} [Finite α]

/-- A continuous function on `ℝ^K` that tends to `0` at infinity extends by `0` to a continuous
function on `[-∞, ∞]^K`. -/
lemma exists_continuousMap_ereal (f : ZeroAtInftyContinuousMap (α → ℝ) ℝ) :
    ∃ F : C(α → EReal, ℝ), (∀ g : α → ℝ, F (fun k ↦ (g k : EReal)) = f g) ∧
      ∀ x, x ∉ Set.range (fun (g : α → ℝ) k ↦ ((g k : ℝ) : EReal)) → F x = 0 := by
  set c : (α → ℝ) → α → EReal := fun g k ↦ (g k : EReal) with hc
  have hemb : IsOpenEmbedding c := .piMap fun _ ↦ EReal.isOpenEmbedding_coe
  have hF : ∀ g, Function.extend c f 0 (c g) = f g := fun g ↦
    hemb.injective.extend_apply _ _ _
  have hF0 : ∀ x, x ∉ Set.range c → Function.extend c f 0 x = 0 := fun x hx ↦
    Function.extend_apply' _ _ _ hx
  refine ⟨⟨Function.extend c f 0, continuous_iff_continuousAt.2 fun x ↦ ?_⟩, hF, hF0⟩
  by_cases hx : x ∈ Set.range c
  · obtain ⟨g, rfl⟩ := hx
    rw [← hemb.continuousAt_iff]
    have : Function.extend c f 0 ∘ c = f := funext hF
    rw [this]
    exact f.continuous.continuousAt
  · rw [ContinuousAt, hF0 x hx, Metric.tendsto_nhds]
    intro ε hε
    have h0 := Metric.tendsto_nhds.1 (zero_at_infty f) ε hε
    obtain ⟨K, hK, hKf⟩ := Filter.mem_cocompact.1 h0
    have hopen : IsOpen (c '' K)ᶜ := (hK.image hemb.continuous).isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds fun h ↦ hx (Set.image_subset_range _ _ h)] with y hy
    by_cases hy' : y ∈ Set.range c
    · obtain ⟨g, rfl⟩ := hy'
      rw [hF]
      exact hKf fun hg ↦ hy (Set.mem_image_of_mem c hg)
    · rw [hF0 y hy', dist_self]
      exact hε

/-- **A limit of probabilities on `ℝ^K`, up to mass at infinity.** A sequence of probabilities on
`ℝ^K` has a subsequence and a measure `ρ` of mass at most `1` such that the integrals of the
continuous functions that tend to `0` at infinity converge, the mass of an open set is at most the
lower limit, that of a compact set at least the upper limit, and `ρ` has the permutation symmetries
of the sequence.
LMLExplore's newest `main` has `MeasureTheory.exists_subseq_tendstoVaguely_of_measure_univ_le`, for
the continuous functions with compact support; it is not in the pinned version. -/
lemma exists_subseq_tendsto_integral_zeroAtInfty (ρs : ℕ → Measure (α → ℝ))
    [∀ n, IsProbabilityMeasure (ρs n)] :
    ∃ (ρ : Measure (α → ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ ρ Set.univ ≤ 1 ∧
      (∀ f : ZeroAtInftyContinuousMap (α → ℝ) ℝ,
        Tendsto (fun n ↦ ∫ g, f g ∂ρs (φ n)) atTop (𝓝 (∫ g, f g ∂ρ))) ∧
      (∀ U : Set (α → ℝ), IsOpen U → ρ U ≤ liminf (fun n ↦ ρs (φ n) U) atTop) ∧
      (∀ K : Set (α → ℝ), IsCompact K → limsup (fun n ↦ ρs (φ n) K) atTop ≤ ρ K) ∧
      ∀ e : Equiv.Perm α, (∀ n, (ρs n).map (fun g k ↦ g (e k)) = ρs n) →
        ρ.map (fun g k ↦ g (e k)) = ρ := by
  set c : (α → ℝ) → α → EReal := fun g k ↦ (g k : EReal) with hc
  have hemb : IsOpenEmbedding c := .piMap fun _ ↦ EReal.isOpenEmbedding_coe
  have hme : MeasurableEmbedding c := hemb.measurableEmbedding
  let ν : ℕ → ProbabilityMeasure (α → EReal) := fun n ↦
    ⟨(ρs n).map c, inferInstance⟩
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq ν
  have hν : ∀ n A, (ν n : Measure (α → EReal)) (c '' A) = ρs n A := fun n A ↦ by
    change (ρs n).map c (c '' A) = _
    rw [hme.map_apply, hemb.injective.preimage_image]
  have hρ : ∀ A, (μ : Measure (α → EReal)).comap c A = (μ : Measure (α → EReal)) (c '' A) :=
    fun A ↦ hme.comap_apply _ A
  refine ⟨(μ : Measure (α → EReal)).comap c, φ, hφ, (hρ _).trans_le prob_le_one,
    fun f ↦ ?_, fun U hU ↦ ?_, fun K hK ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨F, hF, hF0⟩ := exists_continuousMap_ereal f
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ)
      (BoundedContinuousFunction.mkOfCompact F)
    have h1 : ∫ x, F x ∂(μ : Measure (α → EReal)) =
        ∫ g, f g ∂(μ : Measure (α → EReal)).comap c := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.range c)
        fun x hx ↦ hF0 x hx, ← hme.map_comap, hme.integral_map]
      exact integral_congr_ae (ae_of_all _ hF)
    have h2 : ∀ n, ∫ x, F x ∂(ν n : Measure (α → EReal)) = ∫ g, f g ∂ρs n := fun n ↦ by
      change ∫ x, F x ∂(ρs n).map c = _
      rw [hme.integral_map]
      exact integral_congr_ae (ae_of_all _ hF)
    simpa only [BoundedContinuousFunction.mkOfCompact_apply, Function.comp_apply, h1, h2] using h
  · rw [hρ]
    simpa only [Function.comp_apply, hν] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (hemb.isOpenMap U hU)
  · rw [hρ]
    simpa only [Function.comp_apply, hν] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
        (hK.image hemb.continuous).isClosed
  · have hcont : Continuous fun (x : α → EReal) k ↦ x (e k) := by fun_prop
    have hmap := ((ProbabilityMeasure.continuous_map hcont).tendsto μ).comp hμ
    have hfix : (fun x : ProbabilityMeasure (α → EReal) ↦ x.map fun y k ↦ y (e k)) ∘
        (ν ∘ φ) = ν ∘ φ := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      change ((ρs (φ n)).map c).map _ = (ρs (φ n)).map c
      conv_rhs => rw [← he (φ n)]
      rw [Measure.map_map hcont.measurable hme.measurable,
        Measure.map_map hme.measurable (by fun_prop)]
      rfl
    have hinv := congrArg (fun p : ProbabilityMeasure (α → EReal) ↦ (p : Measure (α → EReal)))
      (tendsto_nhds_unique (hfix ▸ hmap) hμ)
    change (μ : Measure (α → EReal)).map (fun x k ↦ x (e k)) = μ at hinv
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (by fun_prop) hA, hρ, hρ]
    conv_rhs => rw [← hinv, Measure.map_apply hcont.measurable (hme.measurableSet_image.2 hA)]
    congr 1
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, hg, rfl⟩
    · rintro ⟨g, hg, hgx⟩
      refine ⟨fun k ↦ g (e.symm k), ?_, ?_⟩
      · simpa using hg
      · funext k
        simpa [hc] using congrFun hgx (e.symm k)

end Compactification

/-- [INC-P017, Lemma `lem:prior`] Under Assumption `ass:good` there are finitely supported
exchangeable probabilities `ρ^n` on `S = {g | ∑_k g_k = 0}`, `n ≥ 1`, with `b(ρ^n) ≥ V_K - 1/n`,
and a measure `ρ` on `S`, such that `∫ f dρ^n → ∫ f dρ` for every continuous `f` that tends to `0`
at infinity. The measure `ρ` is exchangeable, its mass is at most `1`, and `ρ({g : g_i ≠ g_k}) > 0`
for all `i ≠ k` (`(eq:nondeg)`). Of the assumption, only `V_K > V_{K-1}` is used. -/
theorem prior_limit
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (hV : Incognita.StochasticBandits.LimitGame.value (Fin (Fintype.card α - 1)) <
      Incognita.StochasticBandits.LimitGame.value α) :
    ∃ (ρs : ℕ → MeasureTheory.Measure (α → ℝ)) (ρ : MeasureTheory.Measure (α → ℝ)),
      (∀ n, MeasureTheory.IsProbabilityMeasure (ρs n) ∧
        (∃ F : Finset (α → ℝ), ρs n (↑F)ᶜ = 0) ∧
        Incognita.StochasticBandits.LimitGame.IsExchangeablePrior (ρs n) ∧
        Incognita.StochasticBandits.LimitGame.value α ≤
          Incognita.StochasticBandits.LimitGame.invariantBayesValue α (ρs n) + 1 / (n + 1)) ∧
      (∀ f : ZeroAtInftyContinuousMap (α → ℝ) ℝ,
        Filter.Tendsto (fun n ↦ ∫ g, f g ∂ρs n) Filter.atTop (nhds (∫ g, f g ∂ρ))) ∧
      Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ ∧ ρ Set.univ ≤ 1 ∧
      ∀ i k : α, i ≠ k → 0 < ρ {g | g i ≠ g k} := by
  have hfin : value α ≠ ⊤ := ((value_bounds (α := α)).2.1.trans_lt
    ((value_bounds (α := α)).2.2.1.trans_lt (value_bounds (α := α)).2.2.2.1)).ne
  have hpos : value α ≠ 0 := (value_bounds (α := α)).1.ne'
  -- the priors that are almost least favourable
  have hex : ∀ n : ℕ, ∃ ρ : Measure (α → ℝ), IsProbabilityMeasure ρ ∧
      (∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0) ∧ IsExchangeablePrior ρ ∧
      value α ≤ invariantBayesValue α ρ + 1 / (n + 1) := fun n ↦ by
    have hlt : value α - 1 / (n + 1) < value α := ENNReal.sub_lt_self hfin hpos (by simp)
    conv_rhs at hlt => rw [invariant_minimax]
    simp only [lt_iSup_iff] at hlt
    obtain ⟨ρ, h1, h2, h3, h4⟩ := hlt
    exact ⟨ρ, h1, h2, h3, tsub_le_iff_right.1 h4.le⟩
  choose ρs hprob hsupp hexch hval using hex
  obtain ⟨ρ, φ, hφ, hmass, hint, hopen, hcomp, hperm⟩ :=
    exists_subseq_tendsto_integral_zeroAtInfty ρs
  have hval' : ∀ n, value α ≤ invariantBayesValue α (ρs (φ n)) + 1 / (n + 1) := fun n ↦
    (hval (φ n)).trans (by gcongr; exact hφ.id_le n)
  have hsumc : Continuous fun g : α → ℝ ↦ ∑ k, g k := by fun_prop
  have hS : ρ {g | ∑ k, g k ≠ 0} = 0 := by
    refine le_antisymm ((hopen _ (isOpen_ne_fun hsumc continuous_const)).trans ?_) zero_le
    have h0 : ∀ n, ρs (φ n) {g | ∑ k, g k ≠ 0} = 0 := fun n ↦
      ae_iff.1 (hexch (φ n)).ae_sum_eq_zero
    simp [h0]
  have hρ : IsExchangeablePrior ρ := ⟨ae_iff.2 hS, ProbabilityTheory.mem_exchangeableLaws.2
    fun e ↦ hperm e fun n ↦ (hexch n).map_perm e⟩
  refine ⟨fun n ↦ ρs (φ n), ρ, fun n ↦ ⟨hprob _, hsupp _, hexch _, hval' n⟩, hint, hρ, hmass, ?_⟩
  -- the mass of the instances of a positive and bounded spread
  obtain ⟨a, b, c, ha, -, hc, hesc⟩ := escape hV
  have hbdd : ∀ g : α → ℝ, ∀ k, (⨅ i, g i) ≤ g k ∧ g k ≤ ⨆ i, g i := fun g k ↦
    ⟨ciInf_le (Set.finite_range g).bddBelow k, le_ciSup (Set.finite_range g).bddAbove k⟩
  set K : Set (α → ℝ) := {g | ∑ k, g k = 0 ∧ a ≤ (⨆ k, g k) - ⨅ k, g k ∧
    (⨆ k, g k) - ⨅ k, g k ≤ b} with hK
  have hKc : IsCompact K := by
    refine (isCompact_univ_pi fun _ : α ↦ isCompact_Icc (a := -b) (b := b)).of_isClosed_subset
      ((isClosed_eq hsumc continuous_const).inter ((isClosed_le continuous_const
        Incognita.P001.continuous_spread).inter (isClosed_le Incognita.P001.continuous_spread
          continuous_const))) fun g hg k _ ↦ ?_
    obtain ⟨h0, -, hb⟩ := hg
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := g) (g := 0)
      Finset.univ_nonempty (by simp [h0])
    obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := 0) (g := g)
      Finset.univ_nonempty (by simp [h0])
    simp only [Pi.zero_apply] at hi hj
    constructor <;> linarith [hbdd g i, hbdd g j, hbdd g k]
  have hd : (value α - value (Fin (Fintype.card α - 1))) / 4 ≠ 0 :=
    (ENNReal.div_pos (tsub_pos_of_lt hV).ne' (by simp)).ne'
  have hKρ : ENNReal.ofReal c ≤ ρ K := by
    refine le_trans ?_ (hcomp K hKc)
    refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
    filter_upwards [(ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (pos_iff_ne_zero.2 hd))] with n hn
    have h := hesc _ (hprob (φ n)) (hsupp _) (hexch _) ((hval' n).trans (by
      refine add_le_add_right (le_trans (le_of_eq ?_) hn.le) _
      simp))
    refine h.trans (measure_mono_ae ?_)
    filter_upwards [(hexch (φ n)).ae_sum_eq_zero] with g hg hg'
    exact ⟨hg, hg'⟩
  -- if two arms are almost surely equal, so are all the arms
  intro i k hik
  by_contra h0
  replace h0 : ρ {g | g i ≠ g k} = 0 := by simpa using h0
  have hall : ∀ j l : α, ∀ᵐ g ∂ρ, g j = g l := fun j l ↦ by
    by_cases hjl : j = l
    · exact ae_of_all _ fun g ↦ by rw [hjl]
    obtain ⟨e, he1, he2⟩ : ∃ e : Equiv.Perm α, e i = j ∧ e k = l := by
      refine ⟨Equiv.swap (Equiv.swap i j k) l * Equiv.swap i j, ?_, by simp⟩
      have h1 : j ≠ Equiv.swap i j k := fun h ↦ hik (by
        have := congrArg (Equiv.swap i j) h
        simpa using this)
      simp [Equiv.swap_apply_of_ne_of_ne h1 hjl]
    have hm : MeasurableSet {g : α → ℝ | g i ≠ g k} :=
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply k)).compl
    rw [← hρ.map_perm e, Measure.map_apply (by fun_prop) hm] at h0
    simpa [ae_iff, he1, he2] using h0
  have hzero : ρ K = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_all_iff.2 fun j ↦ ae_all_iff.2 fun l ↦ hall j l))
    intro g hg hall'
    have : (⨆ j, g j) = ⨅ j, g j := by
      have : g = fun _ ↦ g i := funext fun j ↦ hall' j i
      rw [this, ciSup_const, ciInf_const]
    linarith [hg.2.1]
  exact (ENNReal.ofReal_pos.2 hc).ne' (le_antisymm (hzero ▸ hKρ) zero_le)

end Incognita.P017
