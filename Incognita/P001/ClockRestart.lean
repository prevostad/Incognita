/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ClockGrid
public import Incognita.ForTauCeti.Probability.Moments.DeterminacyPi
public import TauCeti.Probability.BrownianMotion.NormalizedIncrements
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.MeasureTheory.Measure.ContinuousMap
public import Mathlib.Probability.ProductMeasure

/-! # P001, `lem:g-time`: arms read at their own clocks are independent Brownian motions

The proof of [INC-P001, Lemma `lem:g-time`], a step of the proof of `lem:g-step` (the frozen
statement `Incognita.Statements.P001.discrete_dense`, still open). Steps 2–4 of the paper's proof,
the identity `(eq:g-laplace)`, are `Incognita.P001.lintegral_mul_exp_clock_increments`
(`Incognita/P001/ClockGrid.lean`); this file proves Step 1, from `(eq:g-laplace)` to the law of
the restarted processes and their independence from `𝓗_s`.

The restarted process `Ŷ^s_k(r) = Ŷ_k(C_k(s) + r) - Ŷ_k(C_k(s))` of the paper is given as a
measurable `Y : Ω → ι → C(ℝ≥0, ℝ)` with `Y_k(C_k(t) - C_k(s)) = Z_k(t) - Z_k(s)` for `t ≥ s`; it
is the only such process, since `C_k(·) - C_k(s)` maps `[s, ∞)` onto `[0, ∞)`.

The proof follows the paper's Step 1: for a grid of levels `0 = r_0 < r_1 < ⋯ < r_n` and
`A ∈ 𝓗_s`, `(eq:g-laplace)` with `G = 1_A` is the Laplace transform of the normalized increments
of `Y` under `P` restricted to `A`, that of `P(A)` times the standard Gaussian law
(`lintegral_exp_normalizedIncrements_restart`); the Laplace transform determines the law
(`TauCeti.Measure.ext_of_lintegral_exp_sum`, the Cramér–Wold device on Tau Ceti's
`TauCeti.Measure.ext_of_mgf`, in place of the paper's analytic continuation). The normalized
increments of `K` independent Wiener paths have the same law
(`map_normalizedIncrements_pi_wienerMeasure`), and a finite measure on `ι → C(ℝ≥0, ℝ)` is
determined by the laws of its values on the grids starting at `0`
(`measure_ext_of_forall_grid`). So the law of `Y` under `P` restricted to `A` is `P(A) 𝕎^{⊗ι}`:
with `A = Ω`, `Y` has the law `𝕎^{⊗ι}`; for every `A`, `Y` is independent of `𝓗_s`.

## Main statements

* `Incognita.P001.restart_clock_brownian` [INC-P001, Lemma `lem:g-time`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace Incognita.P001

section Level

/-- A clock with slopes at least `c₋ > 0` after time `s` reaches every level `C(s) + r`, `r ≥ 0`,
after time `s` (the intermediate value theorem). -/
lemma exists_clock_level {c : ℝ → ℝ} (hc : Continuous c) {s cm : ℝ} (hcm : 0 < cm)
    (hsl : ∀ u t, s ≤ u → u ≤ t → cm * (t - u) ≤ c t - c u) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v, s ≤ v ∧ c v = c s + r := by
  have hb : s ≤ s + r / cm := le_add_of_nonneg_right (div_nonneg hr hcm.le)
  have hcb := hsl s (s + r / cm) le_rfl hb
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hcm.ne'] at hcb
  obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc hb hc.continuousOn
    (show c s + r ∈ Set.Icc (c s) (c (s + r / cm)) from ⟨by linarith, by linarith⟩)
  exact ⟨v, hv.1, hvc⟩

end Level

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

omit [Fintype ι] in
/-- The normalized increments of the coordinates of `y : ι → C(ℝ≥0, ℝ)` on the grid `t`, indexed
by `ι × Fin n`, are measurable. -/
lemma measurable_normalizedIncrements_pi {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    Measurable fun (y : ι → C(ℝ≥0, ℝ)) (p : ι × Fin n) ↦
      TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (y p.1) p.2 :=
  measurable_pi_iff.2 fun p ↦ by
    simp only [TauCeti.normalizedBrownianIncrements_apply]
    exact ((((continuous_eval_const _).measurable.comp (measurable_pi_apply p.1))).sub
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply p.1))).div_const _

/-- **Step 1 of the proof of [INC-P001, Lemma `lem:g-time`], the Laplace transform**: in the
setting of `lintegral_mul_exp_clock_increments`, let `Y` be the process restarted at `s`
(`Y_k(C_k(t) - C_k(s)) = Z_k(t) - Z_k(s)` for `t ≥ s`). For a strictly increasing grid `t` of
levels starting at `0` and `A ∈ 𝓗_s`, the Laplace transform of the normalized increments of `Y`
on `A` is `P(A) exp(½ ∑ l²)`: `(eq:g-laplace)` with `G = 1_A`. -/
lemma lintegral_exp_normalizedIncrements_restart (ℋ : ℝ → MeasurableSpace Ω)
    [IsProbabilityMeasure P] (hℋm : Monotone ℋ) (hℋle : ∀ t, ℋ t ≤ mΩ) {Z C : ℝ → Ω → ι → ℝ}
    (hZm : ∀ t, Measurable[ℋ t] (Z t)) (hCm : ∀ t, Measurable[ℋ t] (C t))
    (hZc : ∀ ω k, Continuous fun t ↦ Z t ω k) (hCc : ∀ ω k, Continuous fun t ↦ C t ω k)
    {s cm cp : ℝ} (hcm : 0 < cm)
    (hslope : ∀ ω k u t, s ≤ u → u ≤ t →
      cm * (t - u) ≤ C t ω k - C u ω k ∧ C t ω k - C u ω k ≤ cp * (t - u))
    (hmart : ∀ u t, s ≤ u → u ≤ t → ∀ h : ι → ℝ, ∀ A, MeasurableSet[ℋ u] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ k, h k * (Z t ω k - Z u ω k) -
        (1 / 2) * ∑ k, h k ^ 2 * (C t ω k - C u ω k))) ∂P = P A)
    {Y : Ω → ι → C(ℝ≥0, ℝ)}
    (hY : ∀ ω k t, s ≤ t → Y ω k (Real.toNNReal (C t ω k - C s ω k)) = Z t ω k - Z s ω k)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) {A : Set Ω}
    (hA : MeasurableSet[ℋ s] A) (l : ι × Fin n → ℝ) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ p, l p *
        TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (Y ω p.1) p.2)) ∂P =
      P A * ENNReal.ofReal (Real.exp ((1 / 2) * ∑ p, l p ^ 2)) := by
  classical
  -- the levels `r_j = t_{min(j, n)}` and the weights `λ_{kj} = l_{kj} / √(r_{j+1} - r_j)`
  set r : ℕ → ℝ := fun j ↦ (t ⟨min j n, by omega⟩ : ℝ) with hr
  have hrm : Monotone r := fun i j hij ↦ by
    simp only [hr]
    exact_mod_cast ht.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
  have hr0 : r 0 = 0 := by
    simp only [hr, Nat.zero_min]
    exact_mod_cast ht0
  have hr_nn : ∀ j, 0 ≤ r j := fun j ↦ hr0 ▸ hrm (Nat.zero_le j)
  have hrs : ∀ i : Fin n, r (i + 1) = t i.succ ∧ r i = t i.castSucc := fun i ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [hr] <;> congr 2 <;> ext <;> simp
  have hdpos : ∀ i : Fin n, 0 < r (i + 1) - r i := fun i ↦ by
    rw [(hrs i).1, (hrs i).2, sub_pos]
    exact_mod_cast ht Fin.castSucc_lt_succ
  set lam : ι → ℕ → ℝ := fun k j ↦
    if h : j < n then l (k, ⟨j, h⟩) / √(r (j + 1) - r j) else 0 with hlam
  -- the times at which the clocks reach the levels
  have hex : ∀ k j ω, ∃ v, s ≤ v ∧ C v ω k = C s ω k + r j := fun k j ω ↦
    exists_clock_level (hCc ω k) hcm (fun u t hu hut ↦ (hslope ω k u t hu hut).1) (hr_nn j)
  choose v hvs hvC using hex
  have hvm : ∀ k ω, Monotone fun j ↦ v k j ω := fun k ω i j hij ↦ by
    by_contra hlt
    push Not at hlt
    have h1 := (hslope ω k (v k j ω) (v k i ω) (hvs k j ω) hlt.le).1
    have h2 : 0 < cm * (v k i ω - v k j ω) := mul_pos hcm (sub_pos.2 hlt)
    rw [hvC, hvC] at h1
    have := hrm hij
    linarith
  -- `(eq:g-laplace)` with `G = 1_A`
  have hG : Measurable[ℋ s] (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hA
  have hmain := lintegral_mul_exp_clock_increments (P := P) ℋ hℋm hℋle hZm hCm hZc hCc hcm hslope
    hmart (J := n) hrm hr0 lam (v := v) (fun k j ω _ ↦ hvC k j ω) hvm (fun k ω ↦ hvs k 0 ω) hG
    (fun ω ↦ by by_cases h : ω ∈ A <;> simp [h])
  -- the increments of `Z` between the times `v` are those of `Y` between the levels `t`
  have hZY : ∀ ω k (i : Fin n), Z (v k (i + 1) ω) ω k - Z (v k i ω) ω k =
      Y ω k (t i.succ) - Y ω k (t i.castSucc) := fun ω k i ↦ by
    have e1 := hY ω k (v k (i + 1) ω) (hvs k _ ω)
    have e2 := hY ω k (v k i ω) (hvs k _ ω)
    rw [hvC, add_sub_cancel_left, (hrs i).1, Real.toNNReal_coe] at e1
    rw [hvC, add_sub_cancel_left, (hrs i).2, Real.toNNReal_coe] at e2
    rw [e1, e2]
    ring
  have hsum : ∀ ω, ∑ p : ι × Fin n, l p *
      TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (Y ω p.1) p.2 =
      ∑ k, ∑ j ∈ Finset.range n, lam k j * (Z (v k (j + 1) ω) ω k - Z (v k j ω) ω k) := by
    intro ω
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ lam k j * (Z (v k (j + 1) ω) ω k - Z (v k j ω) ω k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hlam, i.isLt, dite_true, TauCeti.normalizedBrownianIncrements_apply, hZY,
      (hrs i).1, (hrs i).2]
    ring
  have hvar : ∑ k, ∑ j ∈ Finset.range n, lam k j ^ 2 * (r (j + 1) - r j) = ∑ p, l p ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ lam k j ^ 2 * (r (j + 1) - r j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hlam, i.isLt, dite_true, div_pow, Real.sq_sqrt (hdpos i).le]
    field_simp [(hdpos i).ne']
  have hA' : MeasurableSet A := hℋle s _ hA
  rw [hvar, lintegral_indicator_one hA'] at hmain
  rw [← hmain, ← lintegral_indicator hA']
  refine lintegral_congr fun ω ↦ ?_
  by_cases h : ω ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul, hsum]
  · simp [h]

/-- The normalized increments of `|ι|` independent Wiener paths on a strictly increasing grid are
independent standard Gaussian variables (Tau Ceti's
`ProbabilityTheory.IsPreBrownianReal.hasLaw_normalizedBrownianIncrements`, arm by arm). -/
lemma map_normalizedIncrements_pi_wienerMeasure {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : StrictMono t) :
    (Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure).map (fun (y : ι → C(ℝ≥0, ℝ)) (p : ι × Fin n) ↦
      TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (y p.1) p.2) =
      Measure.pi fun _ : ι × Fin n ↦ gaussianReal 0 1 := by
  set N := TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t
  have hN : Measurable N := TauCeti.measurable_normalizedBrownianIncrements fun _ ↦
    (continuous_eval_const _).measurable
  have hlaw : TauCeti.wienerMeasure.map N = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 :=
    (TauCeti.isPreBrownianReal_eval_wienerMeasure.hasLaw_normalizedBrownianIncrements ht).map_eq
  have hcomp : (fun (y : ι → C(ℝ≥0, ℝ)) (p : ι × Fin n) ↦ N (y p.1) p.2) =
      (MeasurableEquiv.curry ι (Fin n) ℝ).symm ∘ fun y k ↦ N (y k) := by
    funext y p
    rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry ι (Fin n) ℝ).symm.measurable
      (f := fun (y : ι → C(ℝ≥0, ℝ)) k ↦ N (y k))
      (measurable_pi_iff.2 fun k ↦ hN.comp (measurable_pi_apply k)),
    Measure.pi_map_pi (fun _ ↦ hN.aemeasurable), hlaw]
  have h1 := Measure.infinitePi_map_curry_symm (ι := ι) (κ := Fin n)
    (fun _ _ ↦ gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h1
  exact h1

/-- **Finite measures on `ι → C(ℝ≥0, ℝ)` are determined by their grids**: a measure `μ` with the
same laws of the values `(y_k(t_i))_{k, i}` as a finite measure `ν`, on every strictly increasing
grid `t` starting at `0`, is `ν` (Tau Ceti's
`TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq`, through
`ι → C(ℝ≥0, ℝ) ≃ C(ℝ≥0, ι → ℝ)`). -/
lemma measure_ext_of_forall_grid {ι : Type*} [Finite ι] {μ ν : Measure (ι → C(ℝ≥0, ℝ))}
    [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      μ.map (fun y (k : ι) (i : Fin (n + 1)) ↦ y k (t i)) =
        ν.map (fun y (k : ι) (i : Fin (n + 1)) ↦ y k (t i))) :
    μ = ν := by
  classical
  set Φ : (ι → C(ℝ≥0, ℝ)) → C(ℝ≥0, ι → ℝ) := fun y ↦
    ⟨fun r k ↦ y k r, continuous_pi fun k ↦ (y k).continuous⟩ with hΦdef
  set Ψ : C(ℝ≥0, ι → ℝ) → (ι → C(ℝ≥0, ℝ)) := fun γ k ↦
    ⟨fun r ↦ γ r k, (continuous_apply k).comp γ.continuous⟩ with hΨdef
  have hΦ : Measurable Φ := ContinuousMap.measurable_iff_eval.2 fun r ↦
    measurable_pi_iff.2 fun k ↦ (continuous_eval_const r).measurable.comp (measurable_pi_apply k)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun k ↦ ContinuousMap.measurable_iff_eval.2
    fun r ↦ (measurable_pi_apply k).comp (continuous_eval_const r).measurable
  have hΨΦ : Ψ ∘ Φ = id := by
    funext y k
    ext r
    rfl
  have hgv : ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0),
      Measurable fun (y : ι → C(ℝ≥0, ℝ)) (k : ι) (i : Fin (m + 1)) ↦ y k (t i) :=
    fun t ↦ measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun i ↦
      (continuous_eval_const (t i)).measurable.comp (measurable_pi_apply k)
  have hmap : μ.map Φ = ν.map Φ := by
    refine TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun I ↦ ?_
    set I' := insert 0 I with hI'
    have hcard : I'.card = (I'.card - 1) + 1 := by
      have := Finset.card_pos.2 (⟨0, Finset.mem_insert_self 0 I⟩ : I'.Nonempty)
      omega
    set e := I'.orderIsoOfFin hcard
    set t : Fin (I'.card - 1 + 1) → ℝ≥0 := fun i ↦ (e i : ℝ≥0) with htdef
    have ht : StrictMono t := fun i j hij ↦ e.strictMono hij
    have ht0 : t 0 = 0 := by
      simp only [htdef, e, Finset.coe_orderIsoOfFin_apply]
      have h0 := Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)
      rw [show (⟨0, Nat.succ_pos _⟩ : Fin (I'.card - 1 + 1)) = 0 from rfl] at h0
      rw [h0]
      exact le_antisymm (Finset.min'_le I' 0 (Finset.mem_insert_self 0 I)) zero_le
    set Sel : (ι → Fin (I'.card - 1 + 1) → ℝ) → (I → ι → ℝ) := fun x τ k ↦
      x k (e.symm ⟨τ, Finset.mem_insert_of_mem τ.property⟩) with hSel
    have hSm : Measurable Sel := measurable_pi_iff.2 fun τ ↦ measurable_pi_iff.2 fun k ↦
      (measurable_pi_apply _).comp (measurable_pi_apply k)
    have hR : Measurable fun γ : C(ℝ≥0, ι → ℝ) ↦ I.restrict (γ : ℝ≥0 → ι → ℝ) :=
      measurable_pi_iff.2 fun τ ↦ (continuous_eval_const _).measurable
    have hcomp : (fun γ : C(ℝ≥0, ι → ℝ) ↦ I.restrict (γ : ℝ≥0 → ι → ℝ)) ∘ Φ =
        Sel ∘ fun (y : ι → C(ℝ≥0, ℝ)) (k : ι) (i : Fin (I'.card - 1 + 1)) ↦ y k (t i) := by
      funext y
      funext τ k
      simp only [Function.comp_apply, Finset.restrict, hΦdef, ContinuousMap.coe_mk, hSel, htdef,
        OrderIso.apply_symm_apply]
    rw [Measure.map_map hR hΦ, Measure.map_map hR hΦ, hcomp, ← Measure.map_map hSm (hgv t),
      ← Measure.map_map hSm (hgv t), h _ t ht ht0]
  calc μ = (μ.map Φ).map Ψ := by rw [Measure.map_map hΨ hΦ, hΨΦ, Measure.map_id]
    _ = (ν.map Φ).map Ψ := by rw [hmap]
    _ = ν := by rw [Measure.map_map hΨ hΦ, hΨΦ, Measure.map_id]

omit [Fintype ι] in
/-- **The values on a grid are the partial sums of the increments**: for a path vector `y` with
`y_k(0) = 0` and a strictly increasing grid `t` starting at `0`,
`y_k(t_i) = ∑_{j < i} √(t_{j+1} - t_j) N_{kj}(y)`, where `N(y)` are the normalized increments. -/
lemma grid_eq_sum_normalizedIncrements {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t)
    (ht0 : t 0 = 0) {y : ι → C(ℝ≥0, ℝ)} (hy : ∀ k, y k 0 = 0) (k : ι) (i : Fin (n + 1)) :
    y k (t i) = ∑ j ∈ Finset.range i, if h : j < n then
      √((t (Fin.succ ⟨j, h⟩) : ℝ) - t (Fin.castSucc ⟨j, h⟩)) *
        TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (y k) ⟨j, h⟩
      else 0 := by
  set f : ℕ → ℝ := fun j ↦ y k (t ⟨min j n, by omega⟩) with hf
  have hterm : ∀ j ∈ Finset.range i, (if h : j < n then
      √((t (Fin.succ ⟨j, h⟩) : ℝ) - t (Fin.castSucc ⟨j, h⟩)) *
        TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (y k) ⟨j, h⟩
      else 0) = f (j + 1) - f j := by
    intro j hj
    have hjn : j < n := by have := Finset.mem_range.1 hj; omega
    have hpos : 0 < √((t (Fin.succ ⟨j, hjn⟩) : ℝ) - t (Fin.castSucc ⟨j, hjn⟩)) :=
      Real.sqrt_pos.2 (sub_pos.2 (by exact_mod_cast ht Fin.castSucc_lt_succ))
    rw [dite_eq_left_of_eq_true (eq_true hjn), TauCeti.normalizedBrownianIncrements_apply,
      mul_div_cancel₀ _ hpos.ne']
    simp only [hf]
    congr 3 <;> ext <;> simp <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
  simp only [hf, Nat.zero_min]
  have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
  rw [h0, ht0, hy k, sub_zero]
  congr 2
  ext
  simp only
  omega

/-- [INC-P001, Lemma `lem:g-time`] **Arms read at their own clocks are independent Brownian
motions.** Let `𝓗` be a filtration on times `t ∈ ℝ`, `Z, C` adapted processes with continuous
paths, the clocks `C_k` with slopes in `[c₋, c₊]`, `c₋ > 0`, on `[s, ∞)`, and the exponential
martingale identity `∫⁻_A exp(∑_k h_k (Z_k(t) - Z_k(u)) - ½ ∑_k h_k² (C_k(t) - C_k(u))) dP = P(A)`
for `s ≤ u ≤ t` and `A ∈ 𝓗_u`. Let `Y` be the processes read at their own clocks and restarted at
`s`: `Y_k(C_k(t) - C_k(s)) = Z_k(t) - Z_k(s)` for `t ≥ s` (the paper's
`Ŷ^s_k(r) = Ŷ_k(C_k(s) + r) - Ŷ_k(C_k(s))`). Then `Y` has the law `𝕎^{⊗ι}` of `|ι|` independent
standard Brownian motions, and it is independent of `𝓗_s`.

Differences of form with the paper: the hypotheses are those of
`lintegral_mul_exp_clock_increments` (slopes and exponential identity on `[s, ∞)`, the latter in
the set-integral form of `Incognita.P001.lintegral_exp_increment_eq_measure`); the restarted
process `Y` is given, measurable, by its defining identity. -/
theorem restart_clock_brownian (ℋ : ℝ → MeasurableSpace Ω) [IsProbabilityMeasure P]
    (hℋm : Monotone ℋ) (hℋle : ∀ t, ℋ t ≤ mΩ) {Z C : ℝ → Ω → ι → ℝ}
    (hZm : ∀ t, Measurable[ℋ t] (Z t)) (hCm : ∀ t, Measurable[ℋ t] (C t))
    (hZc : ∀ ω k, Continuous fun t ↦ Z t ω k) (hCc : ∀ ω k, Continuous fun t ↦ C t ω k)
    {s cm cp : ℝ} (hcm : 0 < cm)
    (hslope : ∀ ω k u t, s ≤ u → u ≤ t →
      cm * (t - u) ≤ C t ω k - C u ω k ∧ C t ω k - C u ω k ≤ cp * (t - u))
    (hmart : ∀ u t, s ≤ u → u ≤ t → ∀ h : ι → ℝ, ∀ A, MeasurableSet[ℋ u] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ k, h k * (Z t ω k - Z u ω k) -
        (1 / 2) * ∑ k, h k ^ 2 * (C t ω k - C u ω k))) ∂P = P A)
    {Y : Ω → ι → C(ℝ≥0, ℝ)} (hYm : Measurable Y)
    (hY : ∀ ω k t, s ≤ t → Y ω k (Real.toNNReal (C t ω k - C s ω k)) = Z t ω k - Z s ω k) :
    P.map Y = Measure.pi (fun _ : ι ↦ TauCeti.wienerMeasure) ∧
      Indep (MeasurableSpace.comap Y inferInstance) (ℋ s) P := by
  classical
  set W := Measure.pi fun _ : ι ↦ TauCeti.wienerMeasure with hWdef
  have hY0 : ∀ ω k, Y ω k 0 = 0 := fun ω k ↦ by simpa using hY ω k s le_rfl
  have hW0 : ∀ᵐ y ∂W, ∀ k, y k 0 = 0 :=
    Filter.eventually_all.2 fun k ↦
      (measurePreserving_eval (fun _ : ι ↦ TauCeti.wienerMeasure) k).quasiMeasurePreserving.ae
        TauCeti.ae_eval_zero_wienerMeasure
  -- the law of `Y` under `P` restricted to `A ∈ 𝓗_s` is `P(A) 𝕎^{⊗ι}`
  have key : ∀ A, MeasurableSet[ℋ s] A → (P.restrict A).map Y = P A • W := by
    intro A hA
    have := W.smul_finite (measure_ne_top P A)
    refine measure_ext_of_forall_grid fun n t ht ht0 ↦ ?_
    have := (Measure.pi fun _ : ι × Fin n ↦ gaussianReal 0 1).smul_finite (measure_ne_top P A)
    set N : (ι → C(ℝ≥0, ℝ)) → ι × Fin n → ℝ := fun y p ↦
      TauCeti.normalizedBrownianIncrements (fun r (z : C(ℝ≥0, ℝ)) ↦ z r) t (y p.1) p.2 with hN
    set S : (ι × Fin n → ℝ) → ι → Fin (n + 1) → ℝ := fun d k i ↦
      ∑ j ∈ Finset.range i, if h : j < n then
        √((t (Fin.succ ⟨j, h⟩) : ℝ) - t (Fin.castSucc ⟨j, h⟩)) * d (k, ⟨j, h⟩) else 0 with hS
    set gv : (ι → C(ℝ≥0, ℝ)) → ι → Fin (n + 1) → ℝ := fun y k i ↦ y k (t i) with hgvdef
    have hNm : Measurable N := measurable_normalizedIncrements_pi t
    have hSm : Measurable S := measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun i ↦
      Finset.measurable_sum _ fun j _ ↦ by
        split_ifs
        · exact (measurable_pi_apply _).const_mul _
        · exact measurable_const
    have hgvm : Measurable gv := measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun i ↦
      (continuous_eval_const (t i)).measurable.comp (measurable_pi_apply k)
    have hgv : ∀ y : ι → C(ℝ≥0, ℝ), (∀ k, y k 0 = 0) → gv y = S (N y) := fun y hy ↦ by
      funext k i
      exact grid_eq_sum_normalizedIncrements ht ht0 hy k i
    have hexpm : ∀ l : ι × Fin n → ℝ,
        Measurable fun x : ι × Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (∑ p, l p * x p)) :=
      fun l ↦ Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (Finset.measurable_sum _ fun p _ ↦ (measurable_pi_apply p).const_mul _))
    have hlap := fun l ↦ lintegral_exp_normalizedIncrements_restart ℋ hℋm hℋle hZm hCm hZc hCc
      hcm hslope hmart hY ht ht0 hA l
    -- the normalized increments of `Y` on `A`: `P(A)` times the standard Gaussian law
    have hlawA : (P.restrict A).map (N ∘ Y) =
        P A • Measure.pi fun _ : ι × Fin n ↦ gaussianReal 0 1 := by
      refine TauCeti.Measure.ext_of_lintegral_exp_sum (fun l ↦ ?_) (fun l ↦ ?_)
      · rw [lintegral_map (hexpm l) (hNm.comp hYm)]
        exact (hlap l).trans_ne (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      · obtain ⟨hint, heq⟩ := TauCeti.integral_exp_mul_dotProduct_pi_gaussianReal l 1 1
        simp only [one_mul, dotProduct] at hint heq
        rw [lintegral_map (hexpm l) (hNm.comp hYm), lintegral_smul_measure,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          heq, smul_eq_mul]
        exact (hlap l).trans (by norm_num)
    have hlhs : (P.restrict A).map (gv ∘ Y) = (P.restrict A).map (S ∘ (N ∘ Y)) := by
      congr 1
      funext ω
      exact hgv (Y ω) (hY0 ω)
    have hrhs : W.map gv = W.map (S ∘ N) := Measure.map_congr (by
      filter_upwards [hW0] with y hy
      exact hgv y hy)
    rw [Measure.map_map hgvm hYm, hlhs, ← Measure.map_map hSm (hNm.comp hYm), hlawA,
      Measure.map_smul, Measure.map_smul, hrhs, ← Measure.map_map hSm hNm,
      map_normalizedIncrements_pi_wienerMeasure ht]
    exacts [hgvm.aemeasurable, hSm.aemeasurable]
  have hlaw : P.map Y = W := by
    have := key Set.univ MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  refine ⟨hlaw, (Indep_iff _ _ _).2 fun t1 t2 ht1 ht2 ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := ht1
  have h2 : MeasurableSet t2 := hℋle s _ ht2
  rw [← Measure.restrict_apply (hYm hB), ← Measure.map_apply hYm hB, key t2 ht2,
    ← Measure.map_apply hYm hB, hlaw, smul_apply, smul_eq_mul, mul_comm]

end Incognita.P001
