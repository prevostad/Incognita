/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Ghosts
public import Incognita.P009.MixtureBandit

/-! # P009, `lem:explosion`: the explosion of the second stage

Proof of the frozen statement `explosion` [INC-P009, Lemma `lem:explosion`], with exactly its type.
The count of the arm `2`, truncated at `n̄₃`, has a cost at most `λ_σ = max {λ̃ + 1, log T / 2}` on
the instances `ν_x` (`integral_truncated_count_le`); `lem:mixture`(i) for the counts of a bandit
(`mixture_lower_count`) bounds below the probability that it is at most `n₂` on `ν'`; on this event
the other arms get at least `T / 2` rounds.

* `le_and_two_mul_sqrt_le_of_sInf_le`: the number `ℓ_r` is attained.
* `iteratedDeriv_two_cgf_mem_Icc`: `v₋ ≤ ψ'' ≤ v₊` on the segment.
* `pullCount_add_pullCount_add_sum`: every round pulls the arm `1`, the arm `2` or a ghost.
* `explosion_arith`: the arithmetic of Step 3.
-/

@[expose] public section

open MeasureTheory Learning Bandits Set

namespace Incognita.P009

open StochasticBandits

/-- The number `ℓ_r = min {y₀ ≥ 4r | ∀ y ≥ y₀, 2 √y ≤ e^{y/(8r)}}` of [INC-P009, Appendix
`sec:pf-lower`] exists: every `y ≥ ℓ_r` satisfies `4r ≤ y` and `2 √y ≤ e^{y/(8r)}`. -/
lemma le_and_two_mul_sqrt_le_of_sInf_le {r y : ℝ} (hr : 0 < r)
    (hy : sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤ y) :
    4 * r ≤ y ∧ 2 * √y ≤ Real.exp (y / (8 * r)) := by
  set S := {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} with hS
  -- `S` is not empty: `4 y ≤ e^{y/(4r)}` for `y ≥ 128 r²` and `y ≥ 4r`
  have hne : S.Nonempty := by
    refine ⟨max (4 * r) (128 * r ^ 2), le_max_left _ _, fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ y := le_trans (by positivity) hy
    have hy2 : 128 * r ^ 2 ≤ y := (le_max_right _ _).trans hy
    have h := Real.quadratic_le_exp_of_nonneg (x := y / (4 * r)) (by positivity)
    have h2 : 4 * y ≤ Real.exp (y / (4 * r)) := by
      have h3 : 4 * y ≤ (y / (4 * r)) ^ 2 / 2 := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        nlinarith
      have : 0 ≤ y / (4 * r) := by positivity
      linarith
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [mul_pow, Real.sq_sqrt hy0, ← Real.exp_natCast_mul]
    refine (by linarith : (2 : ℝ) ^ 2 * y ≤ 4 * y).trans (h2.trans_eq ?_)
    congr 1
    push_cast
    field_simp
    ring
  have h4 : 4 * r ≤ sInf S := le_csInf hne fun _ h ↦ h.1
  refine ⟨h4.trans hy, ?_⟩
  have hcl : IsClosed {y : ℝ | 2 * √y ≤ Real.exp (y / (8 * r))} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Ioi (sInf S) ⊆ {y : ℝ | 2 * √y ≤ Real.exp (y / (8 * r))} := fun z hz ↦ by
    obtain ⟨s, hs, hsz⟩ := exists_lt_of_csInf_lt hne hz
    exact hs.2 z hsz.le
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioi] at this
  exact this hy

/-- `v₋ ≤ ψ'' ≤ v₊` on a segment of the interior of the natural parameters, `v₋` and `v₊` the
infimum and the supremum of `ψ''` there. -/
lemma iteratedDeriv_two_cgf_mem_Icc {𝔪 : Measure ℝ} {a b vm vp : ℝ}
    (hJ : Icc a b ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) '' Icc a b) = vm)
    (hvp : sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) '' Icc a b) = vp) {t : ℝ}
    (ht : t ∈ Icc a b) : iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ∈ Icc vm vp := by
  have han : AnalyticOnNhd ℝ (ProbabilityTheory.cgf id 𝔪) (Icc a b) :=
    ProbabilityTheory.analyticOnNhd_cgf.mono hJ
  have hcomp : IsCompact (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (han.iterated_deriv 2 |>.continuousOn.congr fun x _ ↦ by
      rw [iteratedDeriv_eq_iterate])
  exact ⟨hvm ▸ csInf_le hcomp.bddBelow (mem_image_of_mem _ ht),
    hvp ▸ le_csSup hcomp.bddAbove (mem_image_of_mem _ ht)⟩

/-- Every round pulls the arm `i₁`, the arm `i₂` or another arm. -/
lemma pullCount_add_pullCount_add_sum {α Ω : Type*} [Fintype α] [DecidableEq α] {i₁ i₂ : α}
    (hi : i₁ ≠ i₂) (A : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    (pullCount A i₁ t ω : ℝ) + pullCount A i₂ t ω +
      ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount A j t ω : ℝ) = t := by
  have h : ∑ j, (pullCount A j t ω : ℝ) = t := by
    exact_mod_cast sum_pullCount (A := A) (t := t) (ω := ω)
  rw [← h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ≠ i₁ ∧ j ≠ i₂), add_comm,
    ← Finset.sum_pair (f := fun j ↦ (pullCount A j t ω : ℝ)) hi]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- [INC-P009, proof of Lemma `lem:explosion`, Step 1] The mean of a truncated count:
`E[N ∧ M] ≤ E[N 1_{E^c}] + M P(E)`. -/
lemma integral_truncated_count_le {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (alg : Algorithm Unit α ℝ) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (k : α) (T M : ℕ) {E : Set (ℕ → Round Unit α ℝ)}
    (hE : MeasurableSet E) :
    ∫ ω, ((min (pullCount IT.action k T ω) M : ℕ) : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
      ∫ ω in Eᶜ, (pullCount IT.action k T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) +
        M * (trajMeasure alg (Environment.bandit ν)).real E := by
  have hi := integrable_truncated_count alg k T M ν
  rw [← integral_add_compl hE hi, add_comm]
  refine add_le_add ?_ ?_
  · exact integral_mono hi.integrableOn
      (integrable_pullCount IT.measurable_action k T).integrableOn
      fun ω ↦ by exact_mod_cast min_le_left _ _
  · refine (integral_mono hi.integrableOn (integrable_const (M : ℝ))
      fun ω ↦ by exact_mod_cast min_le_right _ _).trans_eq ?_
    simp [mul_comm]

/-- [INC-P009, proof of Lemma `lem:explosion`, Step 3] The arithmetic: `L = log T`,
`λ_σ = max {λ̃ + 1, L / 2}`, `Q = ϖ(n₂) ≥ P = ϖ(n*)`, `I = I(ϑ₀, ϑ₀ + δ')` and `p` the probability
of Step 2. -/
lemma explosion_arith {L v w cE P Q T lam I p : ℝ} (hL : 1 ≤ L) (hv : 0 < v) (hcE : 0 ≤ cE)
    (hP : 0 < P) (hPQ : P ≤ Q) (hT : 0 < T) (hLT : L = Real.log T)
    (hI : v * (w / (4 * Real.exp 2 * L ^ 2)) ^ 2 / 2 ≤ I)
    (hp : cE / P * √(max (lam + 1) (L / 2)) * Real.exp (-max (lam + 1) (L / 2)) ≤ p) :
    v * w ^ 2 * cE / (64 * √2 * Real.exp 4) / Q * L ^ (-7 / 2 : ℝ) *
      min (T * Real.exp (-lam - 1)) √T ≤ I * (T / 2 * p) := by
  have hL0 : 0 < L := by linarith
  have hI0 : 0 ≤ I := le_trans (by positivity) hI
  have hQ : 0 < Q := hP.trans_le hPQ
  set s := max (lam + 1) (L / 2) with hs
  have hmin : min (T * Real.exp (-lam - 1)) √T ≤ T * Real.exp (-s) := by
    rcases max_choice (lam + 1) (L / 2) with h | h
    · refine (min_le_left _ _).trans_eq ?_
      rw [hs, h]; congr 2; ring
    · refine (min_le_right _ _).trans_eq ?_
      rw [hs, h, hLT, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT]
      nth_rewrite 2 [← Real.exp_log hT]
      rw [← Real.exp_add]; congr 1; ring
  have hpow : L ^ (-7 / 2 : ℝ) = √L / L ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hL0]; norm_num
  have hsq : √L / √2 ≤ √s := by
    rw [← Real.sqrt_div hL0.le]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 : cE / Q * (√L / √2) * Real.exp (-s) ≤ p := by
    refine le_trans ?_ hp
    gcongr
  calc v * w ^ 2 * cE / (64 * √2 * Real.exp 4) / Q * L ^ (-7 / 2 : ℝ) *
        min (T * Real.exp (-lam - 1)) √T
      ≤ v * w ^ 2 * cE / (64 * √2 * Real.exp 4) / Q * L ^ (-7 / 2 : ℝ) *
        (T * Real.exp (-s)) := by gcongr
    _ = v * (w / (4 * Real.exp 2 * L ^ 2)) ^ 2 / 2 *
        (T / 2 * (cE / Q * (√L / √2) * Real.exp (-s))) := by
      rw [hpow, h4]; field_simp; ring
    _ ≤ I * (T / 2 * p) := by gcongr

end Incognita.P009

/-- [INC-P009, Lemma `lem:explosion`] Proof of the frozen statement
`Incognita.Statements.P009.explosion`: if the arm `2` keeps the budget `λ̃` on the instances `ν_x`,
then the arm `1` costs at least `(c_X / ϖ(n₂)) (log T)^{-7/2} min {T e^{-λ̃-1}, √T}`, minus the cost
of the ghosts, on `ν'`. `[Nontrivial α]` follows from `i₁ ≠ i₂` and is not used. -/
@[nolint unusedArguments]
theorem Incognita.P009.explosion (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) {ϑ₀ w₀ vm vp : ℝ}
    (hw₀ : 0 < w₀) (hseg : Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    (hvm : sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
    (hvp : sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {i₁ i₂ : α} (hi : i₁ ≠ i₂) {T : ℕ} (hT : 3 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) {lam : ℝ} (hlam : lam ≤ Real.log T - 1)
    (E : ℝ → Set (ℕ → Learning.Round Unit α ℝ)) :
    let r := vp / vm
    let XT := Set.Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T))
    let δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2)
    let n₁ : ℝ := 4 * Real.exp 4 * Real.log T ^ 2 / (vm * w₀ ^ 2)
    let n₂ : ℝ := 16 * Real.exp 4 * Real.log T ^ 4 / (vm * w₀ ^ 2)
    let n₃ : ℝ := ⌊n₂⌋₊ + 1
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    let cX := vm * w₀ ^ 2 * cE / (64 * √2 * Real.exp 4)
    let ϖ : ℝ → ℝ := fun n ↦ 16 * Real.exp 4 * ((⌊Real.logb 2 n⌋₊ : ℝ) + 1) ^ 4
    let lr := sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))}
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let inst : ℝ → α → ℝ := fun y k ↦ if k = i₁ then ϑ₀ else if k = i₂ then y else ϑ₀ - 4 * w₀
    let ν : ℝ → ProbabilityTheory.Kernel α ℝ :=
      fun y ↦ Incognita.StochasticBandits.expFamilyBandit 𝔪 (inst y)
    let N : α → (ℕ → Learning.Round Unit α ℝ) → ℝ :=
      fun k ω ↦ Learning.pullCount Learning.IT.action k T ω
    lr ≤ Real.log T / 2 → 1 ≤ n₁ → n₂ + 1 ≤ T / 2 →
      (∀ x ∈ XT, MeasurableSet (E x)) →
      (∀ x ∈ XT, ∀ [ProbabilityTheory.IsMarkovKernel (ν (ϑ₀ - x))],
        I (ϑ₀ - x) ϑ₀ * ∫ ω in (E x)ᶜ, N i₂ ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ - x)))) ≤ lam) →
      (∀ x ∈ XT, ∀ [ProbabilityTheory.IsMarkovKernel (ν (ϑ₀ - x))],
        I (ϑ₀ - x) ϑ₀ * n₃ *
          (Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ - x)))).real (E x) ≤ 1) →
      ∀ [ProbabilityTheory.IsMarkovKernel (ν (ϑ₀ + δ'))],
        cX / ϖ n₂ * Real.log T ^ (-7 / 2 : ℝ) * min (T * Real.exp (-lam - 1)) √(T : ℝ) -
            I ϑ₀ (ϑ₀ + δ') * ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ + δ')))) ≤
          I ϑ₀ (ϑ₀ + δ') * ∫ ω, N i₁ ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ + δ')))) := by
  intro r XT δ' n₁ n₂ n₃ κ₀ cE cX ϖ lr I inst ν N hlr hn₁ hn₂ hEm hX1 hX2 _
  set L := Real.log T with hLdef
  have hT0 : (0 : ℝ) < T := by positivity
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hT0]
    have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < L := by linarith
  have hJ : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆
      interior (ProbabilityTheory.integrableExpSet id 𝔪) := hseg.trans hA.subset_interior
  obtain ⟨hvm0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪
    (by linarith : ϑ₀ - 4 * w₀ ≤ ϑ₀ + w₀) hJ hvm hvp
  have hψ := fun t (ht : t ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) ↦
    iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp ht
  have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  have hr1 : 1 ≤ r := (one_le_div hvm0).2 ((hψ ϑ₀ hϑ).1.trans (hψ ϑ₀ hϑ).2)
  have hr0 : 0 < r := by linarith
  -- `E = e²`, `u₀ = w₀ / (2e² L)`, `u₁ = w₀ / (2e L)`
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hE2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
  have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  set u₀ := w₀ / (2 * Real.exp 2 * L) with hu₀
  set u₁ := w₀ / (2 * Real.exp 1 * L) with hu₁
  have hu₀0 : 0 < u₀ := by positivity
  have hu₀₁ : u₀ < u₁ := by
    have : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 one_lt_two
    rw [hu₀, hu₁]
    gcongr
  have hlog : Real.log (u₁ / u₀) = 1 := by
    rw [show u₁ / u₀ = Real.exp 2 / Real.exp 1 by rw [hu₀, hu₁]; field_simp, ← Real.exp_sub,
      Real.log_exp]
    norm_num
  have hu₁w : u₁ ≤ w₀ / 2 := by
    rw [hu₁]
    gcongr
    nlinarith
  have hδ0 : 0 < δ' := by positivity
  have hδu : δ' = u₀ / (2 * L) := by
    change w₀ / (4 * Real.exp 2 * L ^ 2) = _
    rw [hu₀]; field_simp; norm_num
  have hδw : δ' ≤ w₀ := div_le_self hw₀.le (by nlinarith [one_le_pow₀ hL (n := 2)])
  have hWseg : Icc (ϑ₀ - 2 * u₁) (ϑ₀ + δ') ⊆ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hinst : ∀ y ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀), ProbabilityTheory.IsMarkovKernel (ν y) :=
    fun y hy ↦ StochasticBandits.isMarkovKernel_expFamilyBandit fun k ↦ by
      refine interior_subset (hJ ?_)
      simp only [inst]
      split_ifs
      exacts [hϑ, hy, ⟨le_rfl, by linarith⟩]
  -- the cost `λ_σ`
  set s := max (lam + 1) (L / 2) with hs
  have hsL : s ≤ L := max_le (by linarith) (by linarith)
  have hs2 : L / 2 ≤ s := le_max_right _ _
  have hs0 : 0 < s := by linarith
  obtain ⟨hs4, hsexp⟩ := le_and_two_mul_sqrt_le_of_sInf_le hr0 (hlr.trans hs2)
  have hn₂0 : 0 ≤ n₂ := by positivity
  -- the threshold `n* = 4 λ_σ² / (v₋ u₀²)` is between `1` and `n₂`
  have hn : 4 * s ^ 2 / (vm * u₀ ^ 2) = 16 * Real.exp 4 * L ^ 2 * s ^ 2 / (vm * w₀ ^ 2) := by
    rw [h4, hu₀]; field_simp; norm_num
  have hnn₂ : 4 * s ^ 2 / (vm * u₀ ^ 2) ≤ n₂ := by
    rw [hn]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc 16 * Real.exp 4 * L ^ 2 * s ^ 2 ≤ 16 * Real.exp 4 * L ^ 2 * L ^ 2 := by gcongr
      _ = 16 * Real.exp 4 * L ^ 4 := by ring
  have hn1 : 1 ≤ 4 * s ^ 2 / (vm * u₀ ^ 2) := by
    refine hn₁.trans ?_
    rw [hn]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    change 4 * Real.exp 4 * L ^ 2 ≤ _
    have h1 : 1 ≤ s ^ 2 * 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.exp 4 * L ^ 2)]
  -- Step 2: `lem:mixture`(i) for the count of `i₂` truncated at `n̄₃`
  have hmix := mixture_lower_count 𝔪 h𝔪 (ϑ := ϑ₀) (u₀ := u₀) (u₁ := u₁) (L := s) (δ := δ')
    hu₀0 hu₀₁ hs0 ⟨hδ0.le, by rw [hδu]; gcongr; linarith⟩ (hWseg.trans hJ) hvm0
    (fun t ht ↦ (hψ t (hWseg ht)).1) (fun t ht ↦ (hψ t (hWseg ht)).2) hn1 (r := r) rfl hr1 hs4
    (by rw [hlog, one_mul]; linarith [Real.sqrt_nonneg s]) alg i₂ T (⌊n₂⌋₊ + 1) (θ := inst)
    (fun t ↦ by simp [inst, hi.symm]) (fun t t' j hj ↦ by simp [inst, hj])
    (fun t ht ↦ hinst t (hWseg ht)) (fun u hu _ ↦ by
      -- Step 1
      have h0 : 0 ≤ I (ϑ₀ - u) ϑ₀ := ENNReal.toReal_nonneg
      have h1 := integral_truncated_count_le alg (ν (ϑ₀ - u)) i₂ T (⌊n₂⌋₊ + 1) (hEm u hu)
      have h2 := hX1 u hu
      have h3 := hX2 u hu
      refine (mul_le_mul_of_nonneg_left h1 h0).trans (le_trans ?_ (le_max_left _ _))
      rw [mul_add, ← mul_assoc]
      push_cast
      exact add_le_add h2 h3)
  rw [hlog, mul_one] at hmix
  -- Step 3: the rounds left to the other arms
  set P := trajMeasure alg (Environment.bandit (ν (ϑ₀ + δ'))) with hP
  set G : (ℕ → Round Unit α ℝ) → ℝ := fun ω ↦ ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω with hG
  have hNi : ∀ j, Integrable (N j) P := fun j ↦ integrable_pullCount IT.measurable_action j T
  have hGi : Integrable G P := integrable_finsetSum _ fun j _ ↦ hNi j
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω ↦ Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
  have hmk : T / 2 * P.real {ω | ((min (pullCount IT.action i₂ T ω) (⌊n₂⌋₊ + 1) : ℕ) : ℝ) ≤
      4 * s ^ 2 / (vm * u₀ ^ 2)} ≤ ∫ ω, N i₁ ω ∂P + ∫ ω, G ω ∂P := by
    rw [← integral_add (hNi i₁) hGi]
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ add_nonneg (Nat.cast_nonneg _) (hG0 ω)) ((hNi i₁).add hGi) (T / 2 : ℝ))
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) (by positivity)
    have h1 : ((min (pullCount IT.action i₂ T ω) (⌊n₂⌋₊ + 1) : ℕ) : ℝ) ≤ n₂ := hω.trans hnn₂
    have h2 : min (pullCount IT.action i₂ T ω) (⌊n₂⌋₊ + 1) ≤ ⌊n₂⌋₊ := Nat.le_floor h1
    have h3 : pullCount IT.action i₂ T ω ≤ ⌊n₂⌋₊ := by omega
    have h4 : N i₂ ω ≤ n₂ := (Nat.cast_le.2 h3).trans (Nat.floor_le hn₂0)
    have h5 := pullCount_add_pullCount_add_sum hi IT.action T ω
    change N i₁ ω + N i₂ ω + G ω = T at h5
    change (T : ℝ) / 2 ≤ N i₁ ω + G ω
    linarith
  have hfl : (⌊Real.logb 2 (4 * s ^ 2 / (vm * u₀ ^ 2))⌋₊ : ℝ) ≤ ⌊Real.logb 2 n₂⌋₊ := by
    gcongr
    exact one_lt_two
  have hI := (hquad ϑ₀ hϑ (ϑ₀ + δ') ⟨by linarith, by linarith⟩).1
  rw [add_sub_cancel_left] at hI
  have harith := explosion_arith (v := vm) (w := w₀) (cE := cE) (Q := ϖ n₂) (lam := lam)
    (I := I ϑ₀ (ϑ₀ + δ')) hL hvm0 (by positivity) (by positivity)
    (by simp only [ϖ]; gcongr) hT0 hLdef hI hmix
  have h := mul_le_mul_of_nonneg_left hmk (ENNReal.toReal_nonneg : 0 ≤ I ϑ₀ (ϑ₀ + δ'))
  rw [mul_add] at h
  exact sub_le_iff_le_add.2 (harith.trans h)
