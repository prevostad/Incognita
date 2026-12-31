/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Window

/-! # The posterior means and the payoff on a short window

Tools for [INC-P017, Lemma `lem:follow`]. The posterior means `m_i(t, ·)` are measurable, and
bounded and Lipschitz near a compact set of states (`measurable_postMean`, `abs_postMean_le`,
`exists_abs_postMean_sub_le`). So the payoff of a window that starts at `u` is that of the posterior
means at `u`, up to the largest move of the state (`ofReal_abs_window_sub_le`), whose mean is
bounded by `(eq:move)`.

The paper compares `m_l(t, st(v))` with its value at `u` by the martingale property. The Lipschitz
constant is used here for all the arms and for the two policies, for convenience.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval Topology

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section States

variable {α : Type*} [Fintype α]

/-- The state `st(v)` is jointly measurable in the path and in the time `v`. -/
lemma measurable_pathState_joint : Measurable fun p : Omega α × I ↦ pathState p.2 p.1 := by
  have h1 : ∀ k, Measurable fun q : Omega α × I ↦ q.1.1 q.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  have h2 : ∀ k, Measurable fun q : Omega α × I ↦ q.1.2 q.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  unfold pathState empiricalMean
  exact (Measurable.of_eval fun k ↦ by fun_prop).prodMk (Measurable.of_eval h2)

/-- The posterior means `m_k(t, s)` are measurable in the state `s`. -/
lemma measurable_postMean {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ] (t : ℝ) (k : α) :
    Measurable fun s ↦ postMean ρ t s k := by
  have : IsFiniteMeasure (scaledPrior t ρ) := by unfold scaledPrior; infer_instance
  have h : Measurable fun p : ((α → ℝ) × (α → ℝ)) × (α → ℝ) ↦
      p.2 k * stateLikelihood p.2 p.1 := by
    unfold stateLikelihood clockMean
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν := scaledPrior t ρ)).measurable

/-- The posterior means are bounded at the states at which `(1 + |g|²)² Λ_g(s) ≤ C` on `S`. -/
lemma abs_postMean_le {ρ : Measure (α → ℝ)} (hρ : IsExchangeablePrior ρ)
    (h1 : ρ Set.univ ≤ 1) {C : ℝ} (hC : 0 ≤ C) {s : (α → ℝ) × (α → ℝ)}
    (hs : ∀ g : α → ℝ, ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * stateLikelihood g s ≤ C)
    (t : ℝ) (k : α) : |postMean ρ t s k| ≤ C := by
  have : IsFiniteMeasure ρ := ⟨h1.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (scaledPrior t ρ) := by unfold scaledPrior; infer_instance
  have h2 := norm_integral_le_of_norm_le_const (μ := scaledPrior t ρ)
    (f := fun g ↦ g k * stateLikelihood g s) (C := C)
    ((hρ.scaledPrior t).ae_sum_eq_zero.mono fun g hg ↦ by
      have h3 : 0 ≤ stateLikelihood g s := (Real.exp_pos _).le
      have h4 : 0 ≤ ∑ k, g k ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
      refine (mul_le_mul_of_nonneg_right (((norm_le_pi_norm g k).trans
        (norm_prod_le_iff.1 (norm_monomials_le g)).1).trans ?_) h3).trans (hs g hg)
      nlinarith)
  refine h2.trans (mul_le_of_le_one_right hC ?_)
  rw [measureReal_def, scaledPrior, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ]
  exact ENNReal.toReal_mono ENNReal.one_ne_top h1

variable [Nontrivial α] {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η m : ℝ}

/-- **The posterior means are Lipschitz near a compact set of states**, by [INC-P017, Lemma
`lem:gauss`]. -/
lemma exists_abs_postMean_sub_le {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeablePrior ρ) (h𝒦 : IsCompact 𝒦) (hη : 0 ≤ η) (hm0 : 0 < m)
    (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, ∀ s ∈ closeStates 𝒦 η, ∀ s' ∈ closeStates 𝒦 η,
      |postMean ρ t s i - postMean ρ t s' i| ≤ L * stateDist s s' := by
  have hdist : ∀ s s' : (α → ℝ) × (α → ℝ), dist s s' ≤ stateDist s s' := fun s s' ↦ by
    have h0 : 0 ≤ stateDist s s' := Real.sqrt_nonneg _
    exact max_le ((dist_pi_le_iff h0).2 fun k ↦ (abs_sub_le_stateDist s s' k).1)
      ((dist_pi_le_iff h0).2 fun k ↦ (abs_sub_le_stateDist s s' k).2)
  have hG : IsCompact (closeStates 𝒦 η) := by
    obtain ⟨B, hB⟩ := h𝒦.isBounded.subset_closedBall 0
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_closeStates h𝒦 hη hm0 hm)
      ((Metric.isBounded_closedBall (x := 0) (r := η + B)).subset fun s hs ↦ ?_)
    obtain ⟨-, s', hs', hd⟩ := hs
    exact (dist_triangle s s' 0).trans (add_le_add ((hdist s s').trans hd) (hB hs'))
  have hloc : ∀ i, ∃ K, LipschitzOnWith K (fun s ↦ postMean ρ t s i) (closeStates 𝒦 η) := fun i ↦
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hG fun s hs ↦ by
      have h1 := (gauss_smooth hρ ht hs.1 i).1.1.comp s
        ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
      obtain ⟨K, U, hU, hK⟩ := (h1.of_le (m := 1) (by simp)).exists_lipschitzOnWith
      exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  choose K hK using hloc
  refine ⟨∑ i, (K i : ℝ) + 1, by positivity, fun i s hs s' hs' ↦ ?_⟩
  refine ((hK i).dist_le_mul s hs s' hs').trans (mul_le_mul ?_ (hdist s s') dist_nonneg
    (by positivity))
  have h := Finset.single_le_sum (f := fun i ↦ (K i : ℝ)) (fun i _ ↦ (K i).coe_nonneg)
    (Finset.mem_univ i)
  linarith

end States

section Payoff

variable {α : Type*} [Fintype α] {G : Set ((α → ℝ) × (α → ℝ))} {φ : α → (α → ℝ) × (α → ℝ) → ℝ}

/-- **The payoff of a window with the posterior means at its start**: if the `φ_i` are Lipschitz on
the states of the path in `[u, κ]`, the values `φ_i(st(v))` may be replaced by `φ_i(st(u))`, up to
the largest move of the state. -/
lemma ofReal_abs_window_sub_le {u κ : I} (huκ : u ≤ κ) {ω : Omega α} (hω : ω.2 ∈ allocations α)
    (hGu : ∀ v ∈ Set.Icc u κ, pathState v ω ∈ G) (hφ : ∀ i, Measurable (φ i)) {L ζ : ℝ}
    (hL : 0 < L) (hLip : ∀ i, ∀ s ∈ G, ∀ s' ∈ G, |φ i s - φ i s'| ≤ L * stateDist s s')
    (hζ : 0 < ζ) (hκζ : (κ : ℝ) - u ≤ ζ) (c : ℝ) :
    ENNReal.ofReal |∑ i, ∫ v in Set.Ioc u κ, (φ i (pathState v ω) - c) ∂clockMeasure ω.2 i -
        ∑ i, (φ i (pathState u ω) - c) * (ω.2 κ i - ω.2 u i)| ≤
      ENNReal.ofReal (L * ζ) * ⨆ v ∈ Set.Icc u κ,
        ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω)) := by
  set S : ℝ≥0∞ := ⨆ v ∈ Set.Icc u κ, ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω))
  rcases eq_or_ne S ⊤ with hS | hS
  · rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hB : ∀ i, ∀ v ∈ Set.Icc u κ, |φ i (pathState v ω) - φ i (pathState u ω)| ≤ L * S.toReal :=
    fun i v hv ↦ (hLip i _ (hGu v hv) _ (hGu u ⟨le_rfl, huκ⟩)).trans
      (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hS).1
        (le_iSup₂ (f := fun v (_ : v ∈ Set.Icc u κ) ↦
          ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω))) v hv)) hL.le)
  have hfin : ∀ i, IsFiniteMeasure (clockMeasure ω.2 i) := fun i ↦
    isFiniteMeasure_of_le _ (clockMeasure_le_volume hω i)
  have hr : ∀ i, (clockMeasure ω.2 i).real (Set.Ioc u κ) = ω.2 κ i - ω.2 u i := fun i ↦ by
    rw [measureReal_def, clockMeasure_Ioc (hω.1 i), ENNReal.toReal_ofReal
      (sub_nonneg.2 (hω.1 i huκ))]
  have hi : ∀ i, Integrable (fun v ↦ φ i (pathState v ω) - φ i (pathState u ω))
      ((clockMeasure ω.2 i).restrict (Set.Ioc u κ)) := fun i ↦
    .of_bound (((hφ i).comp (measurable_pathState_joint.comp
      measurable_prodMk_left)).sub_const _).aestronglyMeasurable (L * S.toReal)
        ((ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ hB i v ⟨hv.1.le, hv.2⟩)
  have h1 : ∀ i, ∫ v in Set.Ioc u κ, (φ i (pathState v ω) - c) ∂clockMeasure ω.2 i -
      (φ i (pathState u ω) - c) * (ω.2 κ i - ω.2 u i) =
        ∫ v in Set.Ioc u κ, (φ i (pathState v ω) - φ i (pathState u ω)) ∂clockMeasure ω.2 i :=
    fun i ↦ by
      rw [← hr i, mul_comm, ← smul_eq_mul, ← setIntegral_const, sub_eq_iff_eq_add,
        ← integral_add (hi i) (integrable_const _)]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ h1 i, ← ENNReal.ofReal_toReal hS,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc _ ≤ ∑ i, L * S.toReal * (ω.2 κ i - ω.2 u i) := Finset.sum_le_sum fun i _ ↦ by
        rw [← hr i]
        exact norm_setIntegral_le_of_norm_le_const
          (f := fun v ↦ φ i (pathState v ω) - φ i (pathState u ω)) (measure_lt_top _ _)
            fun v hv ↦ hB i v ⟨hv.1.le, hv.2⟩
    _ = L * S.toReal * ((κ : ℝ) - u) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hω.2.2, hω.2.2]
    _ ≤ L * S.toReal * ζ := by gcongr
    _ = _ := by ring

end Payoff

end Incognita.P017
