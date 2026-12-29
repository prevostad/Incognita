/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.LikelihoodClock
public import Incognita.P017.SelfSimilar
public import Incognita.P017.TwoArmSpider

/-! # P017, `prop:known-average`: no price when the average of the two means is known

The proof of the frozen statement `Incognita.Statements.P017.known_average` [INC-P017, Proposition
`prop:known-average`].

* **The myopic policy.** The paper builds it on `[0, ∞)` from the stochastic integrals
  `∫ 1(M > 0) dM`. Here it comes from the policy on `[0, 1]` that follows the leader
  (`exists_isLimitPolicy_leader`). The laws carried by the paths on which the clock of an arm stops
  while this arm is behind form a compact convex set, stable by the exchange of the two arms and by
  the changes of unit. These maps commute, so they have a common fixed point `R`, by the
  Markov–Kakutani theorem (`exists_leader_invariant`). Then `R` is the restriction to every
  `[0, t]`, brought to `[0, 1]`, of one policy `Q^m` on `[0, ∞)`.
* **The bound.** As in the paper, with `M = X_0 - X_1`: the sum of the risks of the instances
  `(d, -d)` and `(-d, d)` is `2 d E[∫ ℓ_+ dτ_1 + ∫ ℓ_- dτ_0]` (`risk_add_risk_eq`), which is at
  least `2 d E[∫ min(ℓ_+, ℓ_-) ds]`, a number that depends on the law of the `M(s)` only, with
  equality when the arm behind is not pulled (`exists_le_risk_add_risk`).
* The two values follow, by the change of unit of [INC-P017, Lemma `lem:scaling`]. The numerical
  value of the paper's `Ψ^⋆` is not in the statement, and its finiteness is that of `V_2`.

## Main statements

* `Incognita.P017.known_average` [INC-P017, Proposition `prop:known-average`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-! ### The policy that follows the leader, invariant by the exchange and the changes of unit -/

/-- The paths on which the clock of an arm stops while this arm is behind form a closed set. -/
lemma isClosed_setOf_leader : IsClosed {p : Omega (Fin 2) | ∀ k k' : Fin 2, k ≠ k' →
    ∀ a b : I, a ≤ b → (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun k' ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ ?_
  have hU : IsOpen {x : Fin 2 → ℝ | x k < x k'} := isOpen_lt (by fun_prop) (by fun_prop)
  have h1 : IsOpen {p : Omega (Fin 2) | ∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k'} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).preimage continuous_fst
  have h2 : IsClosed {p : Omega (Fin 2) | p.2 a k = p.2 b k} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h3 := h1.isClosed_compl.union h2
  convert h3 using 1
  ext p
  exact imp_iff_not_or

/-- A limit policy on `[0, 1]`, for two arms, that never pulls the arm behind, and that is invariant
by the exchange of the arms and by the changes of unit. -/
lemma exists_leader_invariant :
    ∃ R : Measure (Omega (Fin 2)), IsLimitPolicy (Fin 2) R ∧
      (∀ᵐ p ∂R, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
        (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k) ∧
      relabel (Fin 2) (Equiv.swap 0 1) R = R ∧ ∀ t : I, 0 < t → rescaleUnit (Fin 2) t R = R := by
  set F : Set (Omega (Fin 2)) := {p | ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
    (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k} with hF
  have hFc : IsClosed F := isClosed_setOf_leader
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  -- the exchange of the arms and the changes of unit, as maps of the paths
  let g : Option {t : I // 0 < t} → Omega (Fin 2) → Omega (Fin 2) := fun i ↦
    i.elim (relabelMap (Fin 2) e) fun t ↦ rescaleMap ((t : I) : ℝ) (unitDilation t)
  have hg : ∀ i, Continuous (g i) := fun i ↦ by
    cases i
    · exact continuous_relabelMap e
    · exact continuous_rescaleMap _ _
  have hgW : ∀ i (Q : Measure (Omega (Fin 2))), IsLimitPolicy (Fin 2) Q →
      IsLimitPolicy (Fin 2) (Q.map (g i)) := fun i Q hQ ↦ by
    rcases i with _ | t
    · exact Incognita.P001.isLimitPolicy_relabel hQ e
    · exact isLimitPolicy_rescaleUnit hQ t.property
  have hgF : ∀ i, ∀ p ∈ F, g i p ∈ F := fun i p hp k k' hkk a b hab hlt ↦ by
    rcases i with _ | t
    · exact hp (e k) (e k') (e.injective.ne hkk) a b hab hlt
    · have ht : 0 < ((t : I) : ℝ) := unitInterval.coe_pos.2 t.property
      have hs : 0 < (√((t : I) : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ht)
      refine congrArg (fun x ↦ ((t : I) : ℝ)⁻¹ * x) (hp k k' hkk (t * a) (t * b)
        (mul_le_mul_right hab _) fun s hs' ↦ ?_)
      have h1 : ((t : I) : ℝ) * a ≤ s := hs'.1
      have h2 : (s : ℝ) ≤ ((t : I) : ℝ) * b := hs'.2
      have h3 : (s : ℝ) / ((t : I) : ℝ) ≤ b := (div_le_iff₀' ht).2 h2
      let r : I := ⟨s / ((t : I) : ℝ), div_nonneg s.property.1 ht.le, h3.trans b.property.2⟩
      have hr : unitDilation t r = s := Subtype.ext (mul_div_cancel₀ (s : ℝ) ht.ne')
      have h4 : (√((t : I) : ℝ))⁻¹ * p.1 (unitDilation t r) k <
          (√((t : I) : ℝ))⁻¹ * p.1 (unitDilation t r) k' :=
        hlt r ⟨(le_div_iff₀' ht).2 h1, h3⟩
      rw [hr] at h4
      exact lt_of_mul_lt_mul_left h4 hs.le
  have hcomm : ∀ i j, g i ∘ g j = g j ∘ g i := fun i j ↦ by
    rcases i with _ | t <;> rcases j with _ | u
    · rfl
    · rfl
    · rfl
    · funext p
      change rescaleMap _ _ (rescaleMap _ _ p) = rescaleMap _ _ (rescaleMap _ _ p)
      rw [rescaleMap_rescaleMap _ (u : I).property.1, rescaleMap_rescaleMap _ (t : I).property.1,
        mul_comm]
      congr 1
      ext s
      exact mul_left_comm ((u : I) : ℝ) ((t : I) : ℝ) (s : ℝ)
  -- the set of the policies that follow the leader
  let W : Set (ProbabilityMeasure (Omega (Fin 2))) :=
    {P | IsLimitPolicy (Fin 2) (P : Measure (Omega (Fin 2))) ∧
      ∀ᵐ p ∂(P : Measure (Omega (Fin 2))), p ∈ F}
  have hWc : IsCompact W := by
    refine (Incognita.P001.limitPolicies_convex_compact (α := Fin 2)).2.of_isClosed_subset
      (IsSeqClosed.isClosed fun Ps P hPs hlim ↦
        ⟨Incognita.P001.isLimitPolicy_of_tendsto hlim fun n ↦ (hPs n).1, ?_⟩) fun P hP ↦ hP.1
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hFc.isOpen_compl
    have h0 : ∀ n, (Ps n : Measure (Omega (Fin 2))) Fᶜ = 0 := fun n ↦ ae_iff.1 (hPs n).2
    simp only [h0, liminf_const] at hle
    exact ae_iff.2 (le_antisymm hle bot_le)
  obtain ⟨Q, hQ, hQF⟩ := exists_isLimitPolicy_leader
  obtain ⟨R, hR, hfix⟩ := ProbabilityMeasure.exists_forall_map_eq_of_commute hWc
    ⟨⟨Q, hQ.isProbabilityMeasure⟩, hQ, hQF.mono fun p hp k k' hkk a b hab h ↦
      (hp k k' hkk a b hab h).2⟩
    (fun P hP P' hP' l hl ↦ by
      have h := Incognita.P001.isLimitPolicy_convexComb hP.1 hP'.1 hl
      exact ⟨⟨_, h.isProbabilityMeasure⟩, ⟨h, ae_add_measure_iff.2
        ⟨Measure.ae_smul_measure hP.2 _, Measure.ae_smul_measure hP'.2 _⟩⟩, rfl⟩)
    (fun i ↦ Measure.map (g i))
    (fun i P hP ↦ by
      have h := hgW i _ hP.1
      exact ⟨⟨_, h.isProbabilityMeasure⟩, ⟨h, (ae_map_iff (hg i).measurable.aemeasurable
        hFc.measurableSet).2 (hP.2.mono (hgF i))⟩, rfl⟩)
    (fun i Ps _ P _ hlim φ ↦ ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ P hlim (hg i)) φ)
    (fun i P _ P' _ l _ ↦ by
      rw [Measure.map_add _ _ (hg i).measurable,
        Measure.map_smul _ (hg i).measurable.aemeasurable,
        Measure.map_smul _ (hg i).measurable.aemeasurable])
    fun i j P _ ↦ by
      rw [Measure.map_map (hg i).measurable (hg j).measurable,
        Measure.map_map (hg j).measurable (hg i).measurable, hcomm]
  exact ⟨R, hR.1, hR.2, hfix none, fun t ht ↦ hfix (some ⟨t, ht⟩)⟩

/-! ### The sum of the two risks -/

/-- The sum of the risks of `(d, -d)` and `(-d, d)`, for `d ≥ 0`: in both instances the gap of the
bad arm is `2 d`, and the likelihood is integrated against its clock. -/
lemma risk_add_risk_eq {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R) {d : ℝ}
    (hd : 0 ≤ d) :
    risk (Fin 2) R ![d, -d] + risk (Fin 2) R ![-d, d] = ENNReal.ofReal (2 * d) *
      ∫⁻ p, (∫⁻ s, ENNReal.ofReal (likelihoodAt ![d, -d] s p) ∂clockMeasure p.2 1 +
        ∫⁻ s, ENNReal.ofReal (likelihoodAt ![-d, d] s p) ∂clockMeasure p.2 0) ∂R := by
  have h1 := lintegral_likelihood_mul_clock hR ![d, -d] 1
  have h0 := lintegral_likelihood_mul_clock hR ![-d, d] 0
  have hsup1 : ⨆ i, (![d, -d] : Fin 2 → ℝ) i = d :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [hd])
      (le_ciSup (f := (![d, -d] : Fin 2 → ℝ)) (Set.finite_range _).bddAbove 0)
  have hsup0 : ⨆ i, (![-d, d] : Fin 2 → ℝ) i = d :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [hd])
      (le_ciSup (f := (![-d, d] : Fin 2 → ℝ)) (Set.finite_range _).bddAbove 1)
  have hd2 : 0 ≤ 2 * d := by positivity
  rw [lintegral_add_left' h1.1, ← h1.2, ← h0.2, mul_add,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1 <;> refine lintegral_congr fun p ↦ ?_
  · rw [← ENNReal.ofReal_mul (by exact Real.exp_nonneg _), ← ENNReal.ofReal_mul hd2]
    congr 1
    simp only [loss, hsup1, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [← ENNReal.ofReal_mul (by exact Real.exp_nonneg _), ← ENNReal.ofReal_mul hd2]
    congr 1
    simp only [loss, hsup0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **The bound of the two risks** [INC-P017, proof of Proposition `prop:known-average`, Steps 2
and 3]: for `d ≥ 0`, the sum of the risks of `(d, -d)` and `(-d, d)` is at least a number `Ψ(d)`
that does not depend on the policy, with equality when the arm behind is never pulled. -/
lemma exists_le_risk_add_risk : ∃ Ψ : ℝ → ℝ≥0∞, ∀ R : Measure (Omega (Fin 2)),
    IsLimitPolicy (Fin 2) R → ∀ d : ℝ, 0 ≤ d →
      Ψ d ≤ risk (Fin 2) R ![d, -d] + risk (Fin 2) R ![-d, d] ∧
      ((∀ᵐ p ∂R, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
        (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k) →
        risk (Fin 2) R ![d, -d] + risk (Fin 2) R ![-d, d] = Ψ d) := by
  refine ⟨fun d ↦ ENNReal.ofReal (2 * d) * ∫⁻ s : I, ∫⁻ x,
    ENNReal.ofReal (Real.exp (-(d * |x|) - d ^ 2 * s / 2)) ∂gaussianReal 0 (Real.toNNReal s),
    fun R hR d hd ↦ ?_⟩
  have := hR.isProbabilityMeasure
  have hX : ∀ s : I, Measurable fun p : Omega (Fin 2) ↦ p.1 s 0 - p.1 s 1 := fun s ↦ by
    have h := (measurable_coord (Fin 2) s).fst
    exact ((measurable_pi_apply 0).comp h).sub ((measurable_pi_apply 1).comp h)
  -- the number `Ψ(d)`, with the paths of `R`
  have hΨ : ∫⁻ s : I, ∫⁻ x, ENNReal.ofReal (Real.exp (-(d * |x|) - d ^ 2 * s / 2))
        ∂gaussianReal 0 (Real.toNNReal s) =
      ∫⁻ p, (∫⁻ s : I, ENNReal.ofReal
        (Real.exp (-(d * |p.1 s 0 - p.1 s 1|) - d ^ 2 * s / 2)) ∂clockMeasure p.2 1 +
        ∫⁻ s : I, ENNReal.ofReal
        (Real.exp (-(d * |p.1 s 0 - p.1 s 1|) - d ^ 2 * s / 2)) ∂clockMeasure p.2 0) ∂R := by
    calc _ = ∫⁻ s : I, ∫⁻ p, ENNReal.ofReal
          (Real.exp (-(d * |p.1 s 0 - p.1 s 1|) - d ^ 2 * s / 2)) ∂R := by
          refine lintegral_congr fun s ↦ ?_
          rw [← map_sub_eq_gaussianReal hR s, lintegral_map (by fun_prop) (hX s)]
      _ = ∫⁻ p, (∫⁻ s : I, ENNReal.ofReal
          (Real.exp (-(d * |p.1 s 0 - p.1 s 1|) - d ^ 2 * s / 2))) ∂R := by
          refine lintegral_lintegral_swap (Continuous.measurable ?_).aemeasurable
          exact ENNReal.continuous_ofReal.comp (by fun_prop)
      _ = _ := by
          refine lintegral_congr_ae (hR.ae_mem.mono fun p hp ↦ ?_)
          dsimp only
          rw [← lintegral_add_measure, add_comm, ← Fin.sum_univ_two (clockMeasure p.2),
            sum_clockMeasure hp.2]
  -- the two likelihoods on the clocks
  have hlik : ∀ p : Omega (Fin 2), p.2 ∈ allocations (Fin 2) → ∀ s,
      likelihoodAt ![d, -d] s p = Real.exp (d * (p.1 s 0 - p.1 s 1) - d ^ 2 * s / 2) ∧
      likelihoodAt ![-d, d] s p = Real.exp (-(d * (p.1 s 0 - p.1 s 1)) - d ^ 2 * s / 2) :=
    fun p hp s ↦ by
      have h := hp.2.2 s
      rw [Fin.sum_univ_two] at h
      constructor <;>
      · simp only [likelihoodAt, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← h]
        congr 1
        ring
  dsimp only
  rw [risk_add_risk_eq hR hd, hΨ]
  refine ⟨?_, fun hlead ↦ ?_⟩
  · refine mul_le_mul_right (lintegral_mono_ae (hR.ae_mem.mono fun p hp ↦ ?_)) _
    refine add_le_add (lintegral_mono fun s ↦ ?_) (lintegral_mono fun s ↦ ?_)
    · rw [(hlik p hp.2 s).1]
      gcongr
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hd
    · rw [(hlik p hp.2 s).2]
      gcongr
      exact le_abs_self _
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hR.ae_mem, hlead] with p hp hl
    have h1 := clockMeasure_behind hp.2 (k := 1) (k' := 0) (hl 1 0 (by decide))
    have h0 := clockMeasure_behind hp.2 (k := 0) (k' := 1) (hl 0 1 (by decide))
    congr 1
    · refine lintegral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with s hs
      rw [(hlik p hp.2 s).1, abs_of_nonpos (sub_nonpos.2 (not_lt.1 hs)), mul_neg, neg_neg]
    · refine lintegral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
      rw [(hlik p hp.2 s).2, abs_of_nonneg (sub_nonneg.2 (not_lt.1 hs))]

/-- A policy that never pulls the arm behind and is invariant by the exchange of the arms is at
least as good as every other policy, for the larger of the two risks. -/
lemma risk_le_max_risk {R : Measure (Omega (Fin 2))} (hR : IsLimitPolicy (Fin 2) R)
    (hlead : ∀ᵐ p ∂R, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
      (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k)
    (hswap : relabel (Fin 2) (Equiv.swap 0 1) R = R) {Q : Measure (Omega (Fin 2))}
    (hQ : IsLimitPolicy (Fin 2) Q) (d : ℝ) :
    risk (Fin 2) R ![d, -d] ≤ max (risk (Fin 2) Q ![d, -d]) (risk (Fin 2) Q ![-d, d]) := by
  have hsymm : ∀ d : ℝ, risk (Fin 2) R ![-d, d] = risk (Fin 2) R ![d, -d] := fun d ↦ by
    conv_lhs => rw [← hswap, risk_relabel]
    congr 1
    funext i
    fin_cases i <;> simp
  wlog hd : 0 ≤ d generalizing d
  · have h := this (-d) (by linarith)
    rw [neg_neg] at h
    rw [← hsymm, max_comm]
    exact h
  obtain ⟨Ψ, hΨ⟩ := exists_le_risk_add_risk
  have h1 := (hΨ R hR d hd).2 hlead
  have h2 := (hΨ Q hQ d hd).1
  rw [hsymm] at h1
  by_contra! hlt
  refine (h2.trans (add_le_add (le_max_left _ (risk (Fin 2) Q ![-d, d]))
    (le_max_right (risk (Fin 2) Q ![d, -d]) _))).not_gt ?_
  rw [← h1]
  exact ENNReal.add_lt_add hlt hlt

/-- [INC-P017, Proposition `prop:known-average`] Let `K = 2`. There is a policy `Q^m ∈ 𝒲_∞`, the
myopic policy, that pulls the arm 1 when `X_1 > X_2` and the arm 2 when `X_1 < X_2`. For every `t >
0`, every `d ∈ ℝ` and every `Q ∈ 𝒲_∞`, `r_t(Q^m, (d, -d)) ≤ max {r_t(Q, (d, -d)), r_t(Q, (-d, d))}`.
Consequently, when the suprema over `h ∈ ℝ²` in the definitions of `V_2` and `W_2` are restricted to
the instances `(d, -d)`, `d ∈ ℝ`, the two values are finite and equal, and `Q^m` attains both. -/
theorem known_average :
    ∃ Qm : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine (Fin 2)),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy (Fin 2) Qm ∧
      (∀ᵐ ω ∂Qm, ∀ s t : NNReal, s ≤ t →
        ((∀ r ∈ Set.Ioo s t, ω.1 r 1 < ω.1 r 0) → ω.2 s 1 = ω.2 t 1) ∧
        ((∀ r ∈ Set.Ioo s t, ω.1 r 0 < ω.1 r 1) → ω.2 s 0 = ω.2 t 0)) ∧
      (∀ t : NNReal, 0 < t → ∀ (d : ℝ)
        (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine (Fin 2))),
        Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy (Fin 2) Q →
        Incognita.StochasticBandits.LimitGame.riskAt Qm ![d, -d] t ≤
          max (Incognita.StochasticBandits.LimitGame.riskAt Q ![d, -d] t)
            (Incognita.StochasticBandits.LimitGame.riskAt Q ![-d, d] t)) ∧
      Incognita.StochasticBandits.LimitGame.valueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) < ⊤ ∧
      Incognita.StochasticBandits.LimitGame.anytimeValueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) =
        Incognita.StochasticBandits.LimitGame.valueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) ∧
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h ∈ Set.range fun d : ℝ ↦ ![d, -d],
          Incognita.StochasticBandits.LimitGame.riskAt Qm h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) ∧
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy (Fin 2)
        (Incognita.StochasticBandits.LimitGame.rescaleHalfLine (Fin 2) 1 Qm) ∧
      ⨆ h ∈ Set.range fun d : ℝ ↦ ![d, -d],
          Incognita.StochasticBandits.LimitGame.risk (Fin 2)
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine (Fin 2) 1 Qm) h =
        Incognita.StochasticBandits.LimitGame.valueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) := by
  obtain ⟨R, hR, hlead, hswap, hunit⟩ := exists_leader_invariant
  obtain ⟨Qm, hQm, hQmR⟩ := exists_forall_rescaleHalfLine_eq hR hunit
  set H : Set (Fin 2 → ℝ) := Set.range fun d : ℝ ↦ ![d, -d] with hH
  have hsmul : ∀ c d : ℝ, c • (![d, -d] : Fin 2 → ℝ) = ![c * d, -(c * d)] := fun c d ↦ by simp
  have hsmul' : ∀ c d : ℝ, c • (![-d, d] : Fin 2 → ℝ) = ![-(c * d), c * d] := fun c d ↦ by simp
  have hmax : ∀ t : ℝ≥0, 0 < t → ∀ (d : ℝ) (Q : Measure (OmegaHalfLine (Fin 2))),
      IsHalfLinePolicy (Fin 2) Q →
      riskAt Qm ![d, -d] t ≤ max (riskAt Q ![d, -d] t) (riskAt Q ![-d, d] t) := by
    intro t ht d Q hQ
    simp only [riskAt_eq_mul_risk_rescaleHalfLine ht, hQmR t ht, hsmul, hsmul']
    rcases le_max_iff.1 (risk_le_max_risk hR hlead hswap (isLimitPolicy_rescaleHalfLine hQ ht)
      (√(t : ℝ) * d)) with h | h
    · exact le_max_of_le_left (mul_le_mul_right h _)
    · exact le_max_of_le_right (mul_le_mul_right h _)
  have hneg : ∀ d : ℝ, ![-d, d] ∈ H := fun d ↦ ⟨-d, by simp⟩
  -- the known horizon
  have hval : ⨆ h ∈ H, risk (Fin 2) R h = valueOn (Fin 2) H := by
    refine le_antisymm (le_iInf₂ fun Q hQ ↦ iSup₂_le ?_)
      (iInf₂_le (f := fun (Q : Measure (Omega (Fin 2))) (_ : IsLimitPolicy (Fin 2) Q) ↦
        ⨆ h ∈ H, risk (Fin 2) Q h) R hR)
    rintro _ ⟨d, rfl⟩
    exact (risk_le_max_risk hR hlead hswap hQ d).trans (max_le
      (le_iSup₂ (f := fun h (_ : h ∈ H) ↦ risk (Fin 2) Q h) _ ⟨d, rfl⟩)
      (le_iSup₂ (f := fun h (_ : h ∈ H) ↦ risk (Fin 2) Q h) _ (hneg d)))
  -- the ratio at time `t`
  have hratio : ∀ t : ℝ≥0, 0 < t → ∀ h : Fin 2 → ℝ,
      riskAt Qm h t / ENNReal.ofReal √(t : ℝ) = risk (Fin 2) R (√(t : ℝ) • h) := fun t ht h ↦ by
    have hs : ENNReal.ofReal √(t : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 ht))).ne'
    rw [riskAt_eq_mul_risk_rescaleHalfLine ht, hQmR t ht, mul_comm,
      ENNReal.mul_div_cancel_right hs ENNReal.ofReal_ne_top]
  have hsup : ⨆ (t : ℝ≥0) (_ : 0 < t), ⨆ h ∈ H, riskAt Qm h t / ENNReal.ofReal √(t : ℝ) =
      valueOn (Fin 2) H := by
    rw [← hval]
    refine le_antisymm (iSup₂_le fun t ht ↦ iSup₂_le ?_) (iSup₂_le fun h hh ↦ ?_)
    · rintro _ ⟨d, rfl⟩
      rw [hratio t ht, hsmul]
      exact le_iSup₂ (f := fun h (_ : h ∈ H) ↦ risk (Fin 2) R h) _ ⟨_, rfl⟩
    · have h1 := hratio 1 one_pos h
      rw [NNReal.coe_one, Real.sqrt_one, one_smul] at h1
      rw [← h1]
      refine le_iSup₂_of_le 1 one_pos (le_iSup₂_of_le h hh ?_)
      rw [NNReal.coe_one, Real.sqrt_one]
  have hany : anytimeValueOn (Fin 2) H = valueOn (Fin 2) H := by
    refine le_antisymm (hsup ▸ iInf₂_le (f := fun (Q : Measure (OmegaHalfLine (Fin 2)))
      (_ : IsHalfLinePolicy (Fin 2) Q) ↦ ⨆ (t : ℝ≥0) (_ : 0 < t), ⨆ h ∈ H,
        riskAt Q h t / ENNReal.ofReal √(t : ℝ)) Qm hQm) (le_iInf₂ fun Q hQ ↦ ?_)
    refine le_iSup₂_of_le 1 one_pos ?_
    have h1 : ∀ h, riskAt Q h 1 / ENNReal.ofReal √((1 : ℝ≥0) : ℝ) =
        risk (Fin 2) (rescaleHalfLine (Fin 2) 1 Q) h := fun h ↦ by
      rw [riskAt_eq_mul_risk_rescaleHalfLine one_pos]
      simp
    simp only [h1]
    exact iInf₂_le (f := fun (Q : Measure (Omega (Fin 2))) (_ : IsLimitPolicy (Fin 2) Q) ↦
      ⨆ h ∈ H, risk (Fin 2) Q h) _ (isLimitPolicy_rescaleHalfLine hQ one_pos)
  have hfin : valueOn (Fin 2) H < ⊤ := by
    obtain ⟨-, h1, h2, h3, -⟩ := value_bounds (α := Fin 2)
    exact ((valueOn_mono (Fin 2) (Set.subset_univ H)).trans_eq
      (value_eq_valueOn_univ (Fin 2)).symm).trans_lt ((h1.trans h2).trans_lt h3)
  refine ⟨Qm, hQm, ?_, hmax, hfin, hany, hsup.trans hany.symm, ?_, ?_⟩
  · -- the clock of the arm behind stops, on every `[0, n]`, then on the closed intervals
    have hn : ∀ᵐ ω ∂Qm, ∀ n : ℕ, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
        (∀ s ∈ Set.Icc a b, ω.1 (unitToHalfLine (n + 1) s) k < ω.1 (unitToHalfLine (n + 1) s) k') →
        ω.2 (unitToHalfLine (n + 1) a) k = ω.2 (unitToHalfLine (n + 1) b) k := by
      refine ae_all_iff.2 fun n ↦ ?_
      have hpos : (0 : ℝ≥0) < n + 1 := by positivity
      have hpos' : (0 : ℝ) < ((n + 1 : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hpos
      have h := hlead
      rw [← hQmR _ hpos, rescaleHalfLine] at h
      refine (ae_of_ae_map (measurable_rescaleMap _ _).aemeasurable h).mono
        fun ω hω k k' hkk a b hab hlt ↦ ?_
      exact mul_left_cancel₀ (inv_pos.2 hpos').ne' (hω k k' hkk a b hab fun s hs ↦
        mul_lt_mul_of_pos_left (hlt s hs) (inv_pos.2 (Real.sqrt_pos.2 hpos')))
    refine hn.mono fun ω hω s t hst ↦ ?_
    suffices h : ∀ k k' : Fin 2, k ≠ k' → (∀ r ∈ Set.Ioo s t, ω.1 r k < ω.1 r k') →
        ω.2 s k = ω.2 t k from ⟨h 1 0 (by decide), h 0 1 (by decide)⟩
    intro k k' hkk hlt
    rcases hst.eq_or_lt with rfl | hst'
    · rfl
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hpos : (0 : ℝ≥0) < n + 1 := by positivity
    -- the clock is constant on the open interval
    have hconst : ∀ u ∈ Set.Ioo s t, ∀ v ∈ Set.Ioo s t, u ≤ v → ω.2 u k = ω.2 v k := by
      intro u hu v hv huv
      have hle : ∀ r ∈ Set.Ioo s t, r ≤ (n + 1 : ℝ≥0) := fun r hr ↦
        hr.2.le.trans (hn.trans (le_add_of_nonneg_right zero_le_one))
      obtain ⟨a, ha⟩ := exists_unitToHalfLine_eq hpos (hle u hu)
      obtain ⟨b, hb⟩ := exists_unitToHalfLine_eq hpos (hle v hv)
      have hmono : ∀ x y : I, x ≤ y →
          unitToHalfLine (n + 1 : ℝ≥0) x ≤ unitToHalfLine (n + 1 : ℝ≥0) y := fun x y hxy ↦
        mul_le_mul_right (show (⟨x, x.property.1⟩ : ℝ≥0) ≤ ⟨y, y.property.1⟩ from hxy) _
      have hab : a ≤ b := by
        by_contra! hba
        have h1 : (⟨b, b.property.1⟩ : ℝ≥0) < ⟨a, a.property.1⟩ := hba
        have h2 : unitToHalfLine (n + 1 : ℝ≥0) b < unitToHalfLine (n + 1 : ℝ≥0) a :=
          mul_lt_mul_of_pos_left h1 hpos
        rw [ha, hb] at h2
        exact h2.not_ge huv
      rw [← ha, ← hb]
      refine hω n k k' hkk a b hab fun r hr ↦ hlt _ ⟨?_, ?_⟩
      · exact hu.1.trans_le (ha.symm.trans_le (hmono a r hr.1))
      · exact ((hmono r b hr.2).trans_eq hb).trans_lt hv.2
    obtain ⟨m, hm⟩ := exists_between hst'
    have hsub : Set.Icc s t ⊆ {r | ω.2 r k = ω.2 m k} := by
      rw [← closure_Ioo hst'.ne]
      refine closure_minimal (fun r hr ↦ ?_) (isClosed_eq (by fun_prop) continuous_const)
      rcases le_total r m with h | h
      · exact hconst r hr m hm h
      · exact (hconst m hm r hr h).symm
    exact (hsub (Set.left_mem_Icc.2 hst)).trans (hsub (Set.right_mem_Icc.2 hst)).symm
  · rw [hQmR 1 one_pos]
    exact hR
  · rw [hQmR 1 one_pos]
    exact hval

end Incognita.P017
