/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BoundsValueLower
public import Incognita.P001.LowerBound
public import Incognita.StochasticBandits.SmallLossRegret

/-! # P001, `thm:bounds`: `κ λ_K √(K - 1) ≤ V_K ≤ 2 √2 √K`

The proof of the frozen statement `Incognita.Statements.P001.bounds` [INC-P001, Theorem
`thm:bounds`]. The lower bound is `le_iSup_risk`, in the limit game.

For the upper bound the paper uses the constant of the laws on `[0, 1]`, `V_K / 2`, and the minimax
regret `√(2 K T)` of adversarial bandits [LS19, Theorem 6.1], whose proof is not constructive. Here
the learner is explicit (LMLExplore's mirror descent with the 1/2-Tsallis potential,
`minimaxRegret_le_of_sq_loss`): on the laws on `[0, 1]` with `∫ (1 - x)² ≤ 1 - p`, its
regret is at most `2 √(2 (1 - p) K T)`. This class satisfies (R2) with the variance `p (1 - p)`,
through `Ber(p)` and its exponential family towards `1`, so `thm:main`(i) (`lower_bound`) gives
`√(p (1 - p)) V_K ≤ 2 √(2 (1 - p) K)`, that is `√p V_K ≤ 2 √2 √K`, and `p → 1` concludes. For
losses close to `0` the second moment and the variance have the same order: this is what gives the
constant `2 √2` with the simplest (importance-weighted) estimator.

## Main statements

* `regularR2_sq_loss`: the class of the laws on `[0, 1]` with `∫ (1 - x)² ≤ 1 - p` satisfies (R2).
* `sqrt_mul_value_le`: `√p V_K ≤ 2 √2 √K` for `p ∈ (0, 1)`.
* `Incognita.P001.bounds` [INC-P001, Theorem `thm:bounds`, the two-sided bound].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Incognita.StochasticBandits LMLExplore

open scoped ENNReal unitInterval

namespace Incognita.P001

/-- The second moment of the loss `1 - x` under the law `Ber(p)` tilted by `e^{θ x}`, `θ ≥ 0`, is at
most `1 - p`: the tilt moves the mass towards `1`. -/
lemma integral_sq_loss_expFamily_le (p : I) (hp1 : (p : ℝ) < 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, (1 - x) ^ 2 ∂((bernoulliMeasure (1 : ℝ) 0 p).expFamily id θ) ≤ 1 - (p : ℝ) := by
  have hp0 := p.property.1
  have he : 1 ≤ Real.exp θ := Real.one_le_exp hθ
  have hZ : ∫ x, Real.exp (θ * x) ∂(bernoulliMeasure (1 : ℝ) 0 p) =
      1 - p + p * Real.exp θ := TauCeti.Probability.mgf_id_bernoulliMeasure p θ
  have hZ1 : 1 ≤ 1 - p + p * Real.exp θ := by nlinarith
  rw [Measure.expFamily_def, integral_tilted]
  simp only [id]
  rw [hZ, integral_bernoulliMeasure]
  simp only [mul_one, sub_self, mul_zero, Real.exp_zero, sub_zero, smul_eq_mul]
  norm_num
  exact mul_le_of_le_one_right (by linarith) (inv_le_one_of_one_le₀ hZ1)

/-- **(R2) for small losses.** For `p ∈ (0, 1)`, the class of the laws on `[0, 1]` with
`∫ (1 - x)² ≤ 1 - p` satisfies (R2) with `σ̄² = p (1 - p)`: it contains `Ber(p)`, of variance
`p (1 - p)`, and its exponential family on the side `θ ≥ 0`. -/
lemma regularR2_sq_loss (p : I) (hp1 : (p : ℝ) < 1) :
    RegularR2 {Q | Q ∈ BatchedBandits.unitLaws ∧ ∫ x, (1 - x) ^ 2 ∂Q ≤ 1 - (p : ℝ)}
      √(p * (1 - p)) := by
  intro σ₀ hσ₀ hσ₀'
  have hp0 := p.property.1
  have hν₀ := BatchedBandits.bernoulliMeasure_mem_unitLaws p
  have := hν₀.1
  have hint : ∀ t, t ∈ integrableExpSet id (bernoulliMeasure (1 : ℝ) 0 p) := fun t ↦
    integrable_exp_mul_of_mem_unitLaws hν₀ t
  have hmem : ∀ θ : ℝ, 0 ≤ θ → (bernoulliMeasure (1 : ℝ) 0 p).expFamily id θ ∈
      {Q | Q ∈ BatchedBandits.unitLaws ∧ ∫ x, (1 - x) ^ 2 ∂Q ≤ 1 - (p : ℝ)} := fun θ hθ ↦
    ⟨⟨Measure.isProbabilityMeasure_expFamily (hint θ),
      (Measure.expFamily_absolutelyContinuous (bernoulliMeasure (1 : ℝ) 0 p) id θ).ae_le hν₀.2⟩,
      integral_sq_loss_expFamily_le p hp1 hθ⟩
  refine ⟨bernoulliMeasure (1 : ℝ) 0 p, ?_, hν₀.1,
    Integrable.of_mem_Icc 0 1 aemeasurable_id hν₀.2, ?_, Or.inl ⟨?_, 1, one_pos,
      Or.inr (Or.inr fun θ hθ ↦ hmem θ hθ.1)⟩⟩
  · simpa using hmem 0 le_rfl
  · have hL2 : MemLp id 2 (bernoulliMeasure (1 : ℝ) 0 p) :=
      memLp_of_bounded (a := 0) (b := 1) hν₀.2 aestronglyMeasurable_id 2
    rw [← hL2.ofReal_variance_eq, TauCeti.Probability.variance_id_bernoulliMeasure]
    exact ENNReal.ofReal_le_ofReal ((Real.lt_sqrt hσ₀.le).1 hσ₀').le
  · have : integrableExpSet id (bernoulliMeasure (1 : ℝ) 0 p) = Set.univ :=
      Set.eq_univ_of_forall hint
    simp [this]

/-- `√p V_K ≤ 2 √2 √K` for every `p ∈ (0, 1)`: the lower bound of `thm:main`(i) on the class of
`regularR2_sq_loss` against the regret of online mirror descent. -/
lemma sqrt_mul_value_le {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ENNReal.ofReal √p * LimitGame.value α ≤ ENNReal.ofReal (2 * √2 * √(Fintype.card α)) := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hs : 0 < 1 - (p : ℝ) := by linarith
  have hsq : 0 < √(1 - (p : ℝ)) := Real.sqrt_pos.2 hs
  -- the bound at the scale of the class
  have h1 : ENNReal.ofReal √(p * (1 - p)) * LimitGame.value α ≤
      ENNReal.ofReal (2 * √(2 * (1 - p) * Fintype.card α)) := by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨c', hcc', hc'⟩ := exists_between hc
    obtain ⟨T, hT, hT0⟩ := ((lower_bound (α := α) (regularR2_sq_loss p hp1) c' hc').and
      (eventually_gt_atTop 0)).exists
    have hT' : (0 : ℝ) < √T := Real.sqrt_pos.2 (by exact_mod_cast hT0)
    have h := hT.trans (minimaxRegret_le_of_sq_loss (α := α)
      (C := {Q | Q ∈ BatchedBandits.unitLaws ∧ ∫ x, (1 - x) ^ 2 ∂Q ≤ 1 - (p : ℝ)}) hs
      (fun Q hQ ↦ ⟨hQ.1.2, hQ.2⟩) hT0)
    rw [Real.sqrt_mul (by positivity), ← mul_assoc, ENNReal.ofReal_mul (by positivity)] at h
    exact hcc'.trans_le ((ENNReal.mul_le_mul_iff_left (by simpa using hT')
      ENNReal.ofReal_ne_top).1 h)
  -- division by `√(1 - p)`
  rw [Real.sqrt_mul hp0.le, ENNReal.ofReal_mul (by positivity), mul_right_comm,
    show 2 * √(2 * (1 - p) * Fintype.card α) = 2 * √2 * √(Fintype.card α) * √(1 - (p : ℝ)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]; ring,
    ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.mul_le_mul_iff_left (by simpa using hsq) ENNReal.ofReal_ne_top).1 h1

/-- [INC-P001, Theorem `thm:bounds`, the two-sided bound] For every `K ≥ 2`,
`κ λ_K √(K - 1) ≤ V_K ≤ 2 √2 √K`.

The lower bound holds for each limit policy (`le_iSup_risk`); the upper bound is the limit `p → 1`
of `sqrt_mul_value_le`. -/
theorem bounds
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    ENNReal.ofReal (Incognita.StochasticBandits.kappa *
        Incognita.StochasticBandits.lambdaK (Fintype.card α) *
        Real.sqrt ((Fintype.card α : ℝ) - 1)) ≤ Incognita.StochasticBandits.LimitGame.value α ∧
      Incognita.StochasticBandits.LimitGame.value α ≤
        ENNReal.ofReal (2 * Real.sqrt 2 * Real.sqrt (Fintype.card α)) := by
  refine ⟨le_iInf₂ fun Q hQ ↦ le_iSup_risk hQ, ?_⟩
  -- `p = n / (n + 1)`
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal √((n : ℝ) / (n + 1)) * LimitGame.value α) atTop
      (𝓝 (ENNReal.ofReal √1 * LimitGame.value α)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_natCast_div_add_atTop (1 : ℝ)))) ?_
    simp
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hlim
  refine le_of_tendsto hlim ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : (n : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact sqrt_mul_value_le ⟨(n : ℝ) / (n + 1), by positivity, hp1.le⟩ (by positivity) hp1

end Incognita.P001
