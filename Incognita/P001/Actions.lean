/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourMono
public import Incognita.P001.IsLimitPolicyIff
public import Incognita.StochasticBandits.LimitGameDuplication
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Integral.Bind

/-! # P001, `lem:g-act`(ii)–(iv): relabelling, duplication and mixtures of limit policies

The proofs of three frozen statements of [INC-P001, Lemma `lem:g-act`]:

* `Incognita.P001.act_relabel` (ii): the relabelling `𝒫_e Q = (R_e)_# Q` of a limit policy is a
  limit policy, `r(𝒫_e Q, h) = r(Q, h ∘ e⁻¹)`, `𝒫_e' ∘ 𝒫_e = 𝒫_{ee'}`, and `𝒫_e` commutes with
  the translations `𝒯_c`.
* `Incognita.P001.act_dup` (iii): the duplication `J_# Q'` of a limit policy on `K + 1` arms is a
  limit policy on `K` arms with the risks of `Q'`; it is the pair of lemmas
  `isLimitPolicy_map_dup`, `risk_map_dup` of `Incognita.P001.FourMono` applied to
  `LimitGame.dupMap`.
* `Incognita.P001.act_mixture` (iv): a mixture `∫ Q_θ λ(dθ)` (Mathlib's `Measure.bind`) of a
  measurable family of limit policies is a limit policy, with risk `∫ r(Q_θ, h) λ(dθ)`.

For (iv), the martingales of the mixture are those of `isLimitPolicy_iff`: for `u ≤ t` and a
bounded `𝓕_u`-measurable `Z`, `E[(M_t - M_u) Z]` is the `λ`-average of the same expectations under
the `Q_θ`, which vanish. The processes are integrable under the mixture because their absolute
values are bounded by `1 + ∑_k X_k(t)²` on the allocations, whose expectation under every limit
policy is `1 + ∑_k E[τ_k(t)] ≤ 1 + K` (Wald's identity `IsLimitPolicy.integral_sq_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Relabel

variable {α : Type*} [Fintype α]

/-- The relabelling `R_e` reads the coordinates up to time `s` from those up to time `s`. -/
lemma measurable_coord_relabelMap (e : Equiv.Perm α) (r s : I) (hrs : r ≤ s) :
    Measurable[filtration α s] fun ω ↦ ((relabelMap α e ω).1 r, (relabelMap α e ω).2 r) := by
  have hr : Measurable[filtration α r] fun ω : Omega α ↦ (ω.1 r, ω.2 r) :=
    (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord α t).stronglyMeasurable) r).measurable
  have hg : Continuous fun p : (α → ℝ) × (α → ℝ) ↦ ((fun k ↦ p.1 (e k)), fun k ↦ p.2 (e k)) := by
    fun_prop
  exact hg.measurable.comp (hr.mono ((filtration α).mono hrs) le_rfl)

/-- `R_e` sends a pair `(X(0) = 0, τ ∈ 𝒜)` to such a pair. -/
lemma relabelMap_mem_allocations (e : Equiv.Perm α) {ω : Omega α}
    (hω : ω.1 0 = 0 ∧ ω.2 ∈ allocations α) :
    (relabelMap α e ω).1 0 = 0 ∧ (relabelMap α e ω).2 ∈ allocations α := by
  obtain ⟨hx, hmono, h0, hsum⟩ := hω
  refine ⟨funext fun k ↦ ?_, fun k ↦ hmono (e k), funext fun k ↦ ?_, fun t ↦ ?_⟩
  · simp [relabelMap, relabelPath, hx]
  · simp [relabelMap, relabelPath, h0]
  · simp only [relabelMap, relabelPath, ContinuousMap.coe_mk]
    rw [Equiv.sum_comp e (fun k ↦ ω.2 t k), hsum t]

variable [DecidableEq α]

/-- [INC-P001, Lemma `lem:g-act`(ii), first claim] The relabelling `𝒫_e Q` of a limit policy is a
limit policy. -/
lemma isLimitPolicy_relabel {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (e : Equiv.Perm α) : IsLimitPolicy α (relabel α e Q) := by
  have hR := measurable_relabelMap α e
  have := hQ.isProbabilityMeasure
  have hF := measurable_coord_relabelMap (α := α) e
  refine ⟨by rw [relabel]; infer_instance, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · exact (ae_map_iff hR.aemeasurable (measurableSet_setOf_mem_allocations α)).2
      (hQ.ae_mem.mono fun ω hω ↦ relabelMap_mem_allocations e hω)
  · exact martingale_map_of_martingale_comp hR hF
      (fun t ↦ stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop) t)
      (hQ.martingale (e k))
  · refine martingale_map_of_martingale_comp hR hF (fun t ↦ ?_) ?_
    · by_cases hkj : k = j
      · simpa [hkj] using
          stronglyMeasurable_comp_coord (g := fun p ↦ p.1 j * p.1 j - p.2 j) (by fun_prop) t
      · simpa [hkj] using
          stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k * p.1 j) (by fun_prop) t
    · convert hQ.martingale_mul (e k) (e j) using 1
      funext t ω
      simp [relabelMap, relabelPath, e.apply_eq_iff_eq]

omit [Fintype α] [DecidableEq α] in
/-- `R_e' ∘ R_e = R_{ee'}`. -/
lemma relabelMap_comp (e e' : Equiv.Perm α) :
    relabelMap α e' ∘ relabelMap α e = relabelMap α (e * e') := by
  funext ω
  ext <;> simp [relabelMap, relabelPath]

omit [DecidableEq α] in
/-- The likelihood of a constant instance `c𝟙` is invariant by relabelling. -/
lemma likelihood_const_relabelMap (e : Equiv.Perm α) (c : ℝ) (ω : Omega α) :
    likelihood α (fun _ ↦ c) (relabelMap α e ω) = likelihood α (fun _ ↦ c) ω := by
  simp only [likelihood, relabelMap, relabelPath, ContinuousMap.coe_mk]
  rw [Equiv.sum_comp e (fun k ↦ c * ω.1 1 k), Equiv.sum_comp e (fun k ↦ c ^ 2 * ω.2 1 k)]

omit [Fintype α] [DecidableEq α] in
/-- `Φ_c ∘ R_e = R_e ∘ Φ_c`. -/
lemma shiftMap_comp_relabelMap (e : Equiv.Perm α) (c : ℝ) :
    shiftMap α c ∘ relabelMap α e = relabelMap α e ∘ shiftMap α c := by
  funext ω
  ext <;> simp [relabelMap, relabelPath, shiftMap]

omit [DecidableEq α] in
/-- [INC-P001, Lemma `lem:g-act`(ii), last claim] The relabellings commute with the translations:
`𝒫_e 𝒯_c Q = 𝒯_c 𝒫_e Q`. -/
lemma relabel_translate (e : Equiv.Perm α) (c : ℝ) (Q : Measure (Omega α)) :
    relabel α e (translate α c Q) = translate α c (relabel α e Q) := by
  have hR := measurable_relabelMap α e
  have hS := measurable_shiftMap α c
  have hd : Measurable fun ω : Omega α ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold likelihood; fun_prop))
  have hdR : ((fun ω ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω)) ∘ relabelMap α e) =
      fun ω ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω) :=
    funext fun ω ↦ by simp only [Function.comp_apply, likelihood_const_relabelMap]
  rw [relabel, translate, translate, relabel, ← map_withDensity_comp hR hd, hdR,
    Measure.map_map hR hS, Measure.map_map hS hR, shiftMap_comp_relabelMap]


end Relabel

section Mixture

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The bound `1 + ∑_k X_k(t)²` of the processes of a limit policy. -/
lemma lintegral_bound_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (t : I) :
    ∫⁻ ω, ENNReal.ofReal (1 + ∑ k, ω.1 t k ^ 2) ∂Q ≤ 1 + Fintype.card α := by
  have := hQ.isProbabilityMeasure
  have hτ : ∀ k, Integrable (fun ω : Omega α ↦ ω.2 t k) Q := fun k ↦
    Integrable.of_mem_Icc 0 1 (by fun_prop)
      (hQ.ae_mem.mono fun ω hω ↦ mem_Icc_of_mem_allocations α hω.2 t k)
  have hsq : ∀ k, Integrable (fun ω : Omega α ↦ ω.1 t k ^ 2) Q := fun k ↦ by
    have hM : Integrable (fun ω : Omega α ↦ ω.1 t k * ω.1 t k - ω.2 t k) Q := by
      simpa using (hQ.martingale_mul k k).integrable t
    refine (hM.add (hτ k)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hτ1 : ∀ k, ∫ ω, ω.2 t k ∂Q ≤ 1 := fun k ↦ by
    refine (integral_mono_ae (hτ k) (integrable_const 1)
      (hQ.ae_mem.mono fun ω hω ↦ (mem_Icc_of_mem_allocations α hω.2 t k).2)).trans ?_
    simp
  have hS : Integrable (fun ω : Omega α ↦ ∑ k, ω.1 t k ^ 2) Q :=
    integrable_finsetSum _ fun k _ ↦ hsq k
  have h1S : Integrable (fun ω : Omega α ↦ 1 + ∑ k, ω.1 t k ^ 2) Q := (integrable_const 1).add hS
  rw [← ofReal_integral_eq_lintegral_ofReal h1S (ae_of_all _ fun ω ↦ by positivity),
    integral_add (integrable_const 1) hS,
    integral_finsetSum _ fun k _ ↦ hsq k]
  simp_rw [hQ.integral_sq_eq]
  calc ENNReal.ofReal (∫ _, (1 : ℝ) ∂Q + ∑ k, ∫ ω, ω.2 t k ∂Q)
      ≤ ENNReal.ofReal (1 + Fintype.card α) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        gcongr
        calc ∑ k, ∫ ω, ω.2 t k ∂Q ≤ ∑ _k : α, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hτ1 k
          _ = Fintype.card α := by simp
    _ = 1 + Fintype.card α := by
        rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _)]
        simp

omit [DecidableEq α] in
/-- A process of the canonical space which is a martingale under every measure `Q_θ` of a
measurable family of probabilities is a martingale under their mixture `∫ Q_θ λ(dθ)`, as soon as
`E_{Q_θ}|f_t|` is bounded uniformly in `θ` and `t`. -/
lemma martingale_bind {Θ : Type*} [MeasurableSpace Θ] {Qθ : Θ → Measure (Omega α)}
    (hm : Measurable Qθ) (hP : ∀ θ, IsProbabilityMeasure (Qθ θ)) {lam : Measure Θ}
    [IsProbabilityMeasure lam] {f : I → Omega α → ℝ} (hf : StronglyAdapted (filtration α) f)
    (hM : ∀ θ, Martingale f (filtration α) (Qθ θ)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ t θ, ∫⁻ ω, ‖f t ω‖ₑ ∂Qθ θ ≤ C) :
    Martingale f (filtration α) (lam.bind Qθ) := by
  have : IsProbabilityMeasure (lam.bind Qθ) :=
    isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ hP)
  have hmeas : ∀ t, StronglyMeasurable (f t) := fun t ↦ (hf t).mono ((filtration α).le t)
  have hint : ∀ t, Integrable (f t) (lam.bind Qθ) := fun t ↦ by
    refine ⟨(hmeas t).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.lintegral_bind hm.aemeasurable
      (hmeas t).measurable.eNorm.aemeasurable]
    exact ((lintegral_mono fun θ ↦ hb t θ).trans (by simp)).trans_lt hC.lt_top
  refine (martingale_iff_forall_integral hf).2 fun u t hut Z hZ ⟨c, hc⟩ ↦ ⟨hint t, ?_⟩
  have hZm : StronglyMeasurable Z := (hZ.mono ((filtration α).le u) le_rfl).stronglyMeasurable
  have hI : Integrable (fun ω ↦ (f t ω - f u ω) * Z ω) (lam.bind Qθ) :=
    ((hint t).sub (hint u)).mul_bdd hZm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hc ω)
  rw [Measure.integral_bind hm.aemeasurable hI]
  refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_)
  have := hP θ
  exact ((martingale_iff_forall_integral hf).1 (hM θ) u t hut Z hZ ⟨c, hc⟩).2

omit [DecidableEq α] in
/-- `|X_k(t)| ≤ 1 + ∑_j X_j(t)²`. -/
lemma abs_coord_le (ω : Omega α) (t : I) (k : α) : |ω.1 t k| ≤ 1 + ∑ j, ω.1 t j ^ 2 := by
  have h1 : ω.1 t k ^ 2 ≤ ∑ j, ω.1 t j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ω.1 t j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h2 : |ω.1 t k| ≤ 1 + ω.1 t k ^ 2 := by
    rcases le_total |ω.1 t k| 1 with h | h
    · nlinarith [sq_nonneg (ω.1 t k)]
    · nlinarith [sq_abs (ω.1 t k), abs_nonneg (ω.1 t k)]
  linarith

/-- On the allocations, `|X_k(t) X_j(t) - 1{k = j} τ_k(t)| ≤ 1 + ∑_i X_i(t)²`. -/
lemma abs_coord_mul_le {ω : Omega α} (hω : ω.2 ∈ allocations α) (t : I) (k j : α) :
    |ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0| ≤ 1 + ∑ i, ω.1 t i ^ 2 := by
  have hs : ∀ i, ω.1 t i ^ 2 ≤ ∑ i, ω.1 t i ^ 2 := fun i ↦
    Finset.single_le_sum (f := fun i ↦ ω.1 t i ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hkj : |ω.1 t k * ω.1 t j| ≤ ∑ i, ω.1 t i ^ 2 := by
    rw [abs_mul]
    nlinarith [hs k, hs j, sq_abs (ω.1 t k), sq_abs (ω.1 t j),
      sq_nonneg (|ω.1 t k| - |ω.1 t j|)]
  have hτ : |if k = j then ω.2 t k else 0| ≤ 1 := by
    split_ifs
    · exact abs_le.2 ⟨by linarith [(mem_Icc_of_mem_allocations α hω t k).1],
        (mem_Icc_of_mem_allocations α hω t k).2⟩
    · simp
  exact (abs_sub _ _).trans (by linarith)

/-- `E_Q|f| ≤ 1 + K` for a limit policy `Q` and a function `f` bounded by `1 + ∑_k X_k(t)²` on the
allocations. -/
lemma lintegral_enorm_le_of_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (t : I)
    {f : Omega α → ℝ} (hf : ∀ ω, ω.2 ∈ allocations α → |f ω| ≤ 1 + ∑ k, ω.1 t k ^ 2) :
    ∫⁻ ω, ‖f ω‖ₑ ∂Q ≤ 1 + Fintype.card α := by
  refine (lintegral_mono_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)).trans (lintegral_bound_le hQ t)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hf ω hω.2)

end Mixture

/-- [INC-P001, Lemma `lem:g-act`(iv)] A mixture `∫ Q_θ λ(dθ)` (`lam.bind Qθ`) of a measurable
family of limit policies is a limit policy, and `r(∫ Q_θ λ(dθ), h) = ∫ r(Q_θ, h) λ(dθ)`. The
martingales of the mixture are those of `martingale_bind`, with the bound `1 + K` of
`lintegral_enorm_le_of_le`. The hypothesis `[Nontrivial α]` of the frozen statement (`K ≥ 2`) is
not used (`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem act_mixture
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Θ : Type*} [MeasurableSpace Θ]
    (Qθ : Θ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : ∀ θ, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Qθ θ))
    (hmeas : ∀ A : Set (Incognita.StochasticBandits.LimitGame.Omega α), MeasurableSet A →
      Measurable fun θ ↦ Qθ θ A)
    (lam : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure lam] :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (lam.bind Qθ) ∧
    ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α (lam.bind Qθ) h =
      ∫⁻ θ, Incognita.StochasticBandits.LimitGame.risk α (Qθ θ) h ∂lam := by
  have hm : Measurable Qθ := Measure.measurable_of_measurable_coe _ hmeas
  have hP : ∀ θ, IsProbabilityMeasure (Qθ θ) := fun θ ↦ (hQ θ).isProbabilityMeasure
  have hC : (1 + Fintype.card α : ℝ≥0∞) ≠ ⊤ := by simp
  refine ⟨⟨isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ hP), ?_, fun k ↦ ?_,
    fun k j ↦ ?_⟩, fun h ↦ ?_⟩
  · have hs : MeasurableSet {ω : Omega α | ¬(ω.1 0 = 0 ∧ ω.2 ∈ allocations α)} :=
      (measurableSet_setOf_mem_allocations α).compl
    rw [ae_iff, Measure.bind_apply hs hm.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun θ ↦ ae_iff.1 (hQ θ).ae_mem)
  · exact martingale_bind hm hP
      (fun t ↦ stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop) t)
      (fun θ ↦ (hQ θ).martingale k) hC fun t θ ↦
        lintegral_enorm_le_of_le (hQ θ) t fun ω _ ↦ abs_coord_le ω t k
  · refine martingale_bind hm hP (fun t ↦ ?_) (fun θ ↦ (hQ θ).martingale_mul k j) hC
      fun t θ ↦ lintegral_enorm_le_of_le (hQ θ) t fun ω hω ↦ abs_coord_mul_le hω t k j
    by_cases hkj : k = j
    · simpa [hkj] using
        stronglyMeasurable_comp_coord (g := fun p ↦ p.1 j * p.1 j - p.2 j) (by fun_prop) t
    · simpa [hkj] using
        stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k * p.1 j) (by fun_prop) t
  · exact Measure.lintegral_bind hm.aemeasurable (measurable_likelihood_mul_loss h).aemeasurable

/-- [INC-P001, Lemma `lem:g-act`(ii)] For a limit policy `Q` and permutations `e, e'` of the arms,
`𝒫_e Q` is a limit policy, `r(𝒫_e Q, h) = r(Q, h ∘ e⁻¹)`, `𝒫_{e'} 𝒫_e Q = 𝒫_{e e'} Q`, and
`𝒫_e 𝒯_c Q = 𝒯_c 𝒫_e Q` for every `c`. The hypothesis `[Nontrivial α]` of the frozen statement
(`K ≥ 2`) is not used (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem act_relabel
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (e e' : Equiv.Perm α) :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
      (Incognita.StochasticBandits.LimitGame.relabel α e Q) ∧
    (∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α
        (Incognita.StochasticBandits.LimitGame.relabel α e Q) h =
      Incognita.StochasticBandits.LimitGame.risk α Q (h ∘ e.symm)) ∧
    Incognita.StochasticBandits.LimitGame.relabel α e'
        (Incognita.StochasticBandits.LimitGame.relabel α e Q) =
      Incognita.StochasticBandits.LimitGame.relabel α (e * e') Q ∧
    ∀ c : ℝ, Incognita.StochasticBandits.LimitGame.relabel α e
        (Incognita.StochasticBandits.LimitGame.translate α c Q) =
      Incognita.StochasticBandits.LimitGame.translate α c
        (Incognita.StochasticBandits.LimitGame.relabel α e Q) := by
  refine ⟨isLimitPolicy_relabel hQ e, fun h ↦ risk_relabel α e Q h, ?_,
    fun c ↦ relabel_translate e c Q⟩
  rw [relabel, relabel, relabel, Measure.map_map (measurable_relabelMap α e')
    (measurable_relabelMap α e), relabelMap_comp]

/-- [INC-P001, Lemma `lem:g-act`(iii)] For a limit policy `Q'` on the `K + 1` arms `Option α`,
`J_# Q'` is a limit policy on the `K` arms `α` and `r^{(K)}(J_# Q', h) = r^{(K+1)}(Q', h')` with
`h'_{some k} = h_k`, `h'_{none} = h_{k₀}`: the lemmas `isLimitPolicy_map_dup` and `risk_map_dup`
for the map `J = LimitGame.dupMap α k₀`. -/
theorem act_dup
    {α : Type*} [Fintype α] [DecidableEq α] (k₀ : α)
    (Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega (Option α)))
    (hQ' : Incognita.StochasticBandits.LimitGame.IsLimitPolicy (Option α) Q') :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
      (Q'.map (Incognita.StochasticBandits.LimitGame.dupMap α k₀)) ∧
    ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α
        (Q'.map (Incognita.StochasticBandits.LimitGame.dupMap α k₀)) h =
      Incognita.StochasticBandits.LimitGame.risk (Option α) Q' (fun o ↦ o.elim (h k₀) h) :=
  ⟨isLimitPolicy_map_dup hQ' (dupMap_fst_apply α k₀) (dupMap_snd_apply α k₀),
    fun h ↦ risk_map_dup Q' (dupMap_fst_apply α k₀) (dupMap_snd_apply α k₀) h⟩

end Incognita.P001
