/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.GoodBatch
public import Incognita.P014.Typical

/-! # P014, Theorem `thm:short`: skipping the short batches

Proofs of the frozen statements `Incognita.Statements.P014.skip_short_batches`
[INC-P014, Theorem `thm:short`] and `Incognita.Statements.P014.dichotomy_lower`
[INC-P014, Theorem `thm:dichotomy`(i)], with exactly their types (up to the names of unused
binders).

* `mem_unitBandits_of_update`: the instance `ν` with the law of `a` replaced, and its gaps;
* `tiltedMeasure_real_inter_le` (Step 3 of the paper's proof, one instance `ν^ρ`): an event `W` of
  the counts on which the threshold of `lem:typical` is at most `B` satisfies
  `𝐐(W ∩ F) ≤ e^{-8εz/D²} + e^B P_{ν^ρ}(F)`;
* `measureReal_le_of_tilt` (Step 3): the same event under `P_ν`, with the two instances `ν^{ρ⁻}` and
  `ν^{ρ⁺}`;
* `lt_of_expectation_le`: the arithmetic of Step 4.

The paper splits on the pulls of `a` in batch `q + 1`, after a separate case for
`log t_{q+1} ∼ log t_{ℓ+1}`. Here the split is on `t_{q+1} ≤ 2 N_a(t_{q+1})`, as in
`Incognita.P000.two_batches_ahead`: the length of the batch does not enter, and there is one case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P014

section Aux

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] in
/-- Let `κ` be the instance `ν ∈ 𝒫` with the law of the sub-optimal arm `a` replaced by a law on
`[0, 1]` of mean `< 1`. Then `κ ∈ 𝒫`; `a` is sub-optimal in `κ` if the new mean is below `m⋆`, and
every other arm is if it is above. -/
lemma mem_unitBandits_of_update [Finite α] {ν κ : Kernel α ℝ} (hν : ν ∈ unitBandits α) {a : α}
    (ha : 0 < gap ν a) (hκ : ∀ c ≠ a, κ c = ν c) (hκa : κ a ∈ unitLaws) (hκ1 : (κ a)[id] < 1) :
    κ ∈ unitBandits α ∧ ((κ a)[id] < (⨆ b, (ν b)[id]) → 0 < gap κ a) ∧
      ((⨆ b, (ν b)[id]) < (κ a)[id] → ∀ c ≠ a, 0 < gap κ c) := by
  have hle : ∀ c, (ν c)[id] ≤ ⨆ b, (ν b)[id] := fun c ↦
    le_ciSup (f := fun c ↦ (ν c)[id]) (Set.finite_range _).bddAbove c
  have : Nonempty α := ⟨a⟩
  refine ⟨⟨fun c ↦ ?_, ?_⟩, fun h ↦ ?_, fun h c hc ↦ ?_⟩
  · rcases eq_or_ne c a with rfl | hc
    · exact hκa
    · rw [hκ c hc]
      exact hν.1 c
  · obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite (f := fun c ↦ (κ c)[id])
    rw [← hc]
    rcases eq_or_ne c a with rfl | hca
    · exact hκ1
    · rw [hκ c hca]
      exact (hle c).trans_lt hν.2
  · obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun c ↦ (ν c)[id])
    have hba : b ≠ a := by
      rintro rfl
      rw [gap, hb] at ha
      linarith
    have h1 := LMLExplore.Bandits.sub_le_gap κ a b
    rw [hκ b hba, hb] at h1
    linarith
  · have h1 := LMLExplore.Bandits.sub_le_gap κ c a
    rw [hκ c hc] at h1
    linarith [hle c]

section Setting

variable (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) (alg : Algorithm Unit α ℝ)
  (hb : IsBatched alg g) (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α}
  (ha : 0 < gap ν a) (G : Measure ℝ) (hG : G ∈ unitLaws)
  (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
  (hGtilt : ∃ (f : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable f ∧
    G = (ν a).withDensity f + cG • Measure.dirac 1 ∧
    ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ f y ∧ f y ≤ ENNReal.ofReal (Real.exp C))
  {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : ℓ < q)
  (νG : Kernel α ℝ) [IsMarkovKernel νG]
  (hνG : νG = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G))

include hK hb hν ha hG hGmean hGtilt hs hℓ hq hνG

/-- **The change of measure at a bounded threshold** [INC-P014, proof of Theorem `thm:short`,
Step 3]. Let `W` and `F` be events of the actions up to `t_{q+1}`, and let the threshold of Lemma
`lem:typical` be at most `B` on `W`. Then `𝐐(W ∩ F) ≤ e^{-8εz/D²} + e^B P_{ν^ρ}(F)`. -/
lemma tiltedMeasure_real_inter_le (ρ : Measure ℝ)
    (hρ : ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
      ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1)
    (νρ : Kernel α ℝ) [IsMarkovKernel νρ]
    (hνρ : νρ = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ)) {D : ℝ} (hD : 0 < D)
    (hDν : ∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    (hDG : ∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    {ε z B : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) {W F : Set (ℕ → Round Unit α ℝ)}
    (hW : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (g.t (q + 1))) ↦ IT.action i ω) inferInstance] W)
    (hF : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (g.t (q + 1))) ↦ IT.action i ω) inferInstance] F)
    (hWB : ∀ ω ∈ W, (pullCount IT.action a (g.t ℓ) ω : ℝ) * ((klDiv (ν a) ρ).toReal + ε) +
      ((pullCount IT.action a (g.t q) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
        ((klDiv G ρ).toReal + ε) + z ≤ B) :
    (tiltedMeasure alg g (ℓ + 1) ν νG).real (W ∩ F) ≤
      Real.exp (-(8 * ε * z) / D ^ 2) +
        Real.exp B * (trajMeasure alg (Environment.bandit νρ)).real F := by
  set Q := tiltedMeasure alg g (ℓ + 1) ν νG
  have htyp := likelihood_ratio_typical hK g alg hb ν hν ha G hG hGmean hGtilt hs hℓ hq νG hνG ρ hρ
    rfl hD hDν hDG hε hz
  have hcom := (change_of_measure hK g alg hb ν hν ha G hG hGmean hGtilt hs hℓ hq νG hνG ρ hρ νρ hνρ
    rfl).1 (W ∩ F) (hW.inter hF)
  set Λ : (ℕ → Round Unit α ℝ) → EReal := fun ω ↦
    logLikelihoodRatio IT.action IT.feedback
      (Function.update (fun _ _ ↦ 1) a fun y ↦ ((ν a).rnDeriv ρ y).toNNReal)
      (Finset.range (g.t ℓ)) ω +
    logLikelihoodRatio IT.action IT.feedback
      (Function.update (fun _ _ ↦ 1) a fun y ↦ (G.rnDeriv ρ y).toNNReal)
      (Finset.Ico (g.t ℓ) (g.t q)) ω with hΛ
  have hΛm : Measurable Λ :=
    ((P012.measurable_comap_logLikelihoodRatio (measurable_update_rnDeriv a (ν a) ρ)
      (fun u hu ↦ (Finset.mem_range.1 hu).trans_le (g.strictMono.monotone hq.le)) (g.t q)).add
      (P012.measurable_comap_logLikelihoodRatio (measurable_update_rnDeriv a G ρ)
        (fun u hu ↦ (Finset.mem_Ico.1 hu).2) (g.t q))).mono
          (measurable_batchObs _ _).comap_le le_rfl
  set T := {ω | (((pullCount IT.action a (g.t ℓ) ω : ℝ) * ((klDiv (ν a) ρ).toReal + ε) +
    ((pullCount IT.action a (g.t q) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
      ((klDiv G ρ).toReal + ε) + z : ℝ) : EReal) ≤ Λ ω}
  -- the part of `W ∩ F` where the likelihood ratio is below the threshold
  have hmk : ENNReal.ofReal (Real.exp (-B)) * Q (Tᶜ ∩ (W ∩ F)) ≤
      trajMeasure alg (Environment.bandit νρ) F := by
    have hsub : Tᶜ ∩ (W ∩ F) ⊆
        {ω | ENNReal.ofReal (Real.exp (-B)) ≤ EReal.exp (-Λ ω)} ∩ (W ∩ F) := fun ω hω ↦ by
      refine ⟨?_, hω.2⟩
      change _ ≤ EReal.exp (-Λ ω)
      rw [← EReal.exp_coe, EReal.coe_neg]
      refine EReal.exp_monotone (EReal.neg_le_neg_iff.2 ?_)
      exact (not_le.1 hω.1).le.trans (EReal.coe_le_coe_iff.2 (hWB ω hω.2.1))
    refine (mul_le_mul_right ((measure_mono hsub).trans (Measure.le_restrict_apply _ _)) _).trans
      ((mul_meas_ge_le_lintegral₀ (EReal.measurable_exp.comp hΛm.neg).aemeasurable _).trans
        (hcom.trans (measure_mono Set.inter_subset_right)))
  have h1 : Q.real (Tᶜ ∩ (W ∩ F)) ≤
      Real.exp B * (trajMeasure alg (Environment.bandit νρ)).real F := by
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) hmk
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos B)] at h2
  have h2 : Q.real T ≤ Real.exp (-(8 * ε * z) / D ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le htyp
  refine (measureReal_mono (s₂ := T ∪ Tᶜ ∩ (W ∩ F)) fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h2 h1))
  by_cases hT : ω ∈ T
  · exact Or.inl hT
  · exact Or.inr ⟨hT, hω⟩

/-- **An event of small counts is unlikely** [INC-P014, proof of Theorem `thm:short`, Step 3]. Let
`KL(ν_a, ρ) + ε ≤ k₁` and `KL(G, ρ) + ε ≤ k₂` for `ρ ∈ {ρ⁻, ρ⁺}`, let `t_q - t_{ℓ+1} ≤ b` and let
`M = t_{q+1}`. The probability under `P_ν` that `k₁ N_a(t_ℓ) + k₂ (N_a(t_{ℓ+1}) + b) + z ≤ B` is at
most `2 e^{-8εz/D²} + e^B (P_{ν⁻}(2 N_a(M) ≥ M) + P_{ν⁺}(2 N_a(M) < M))`. -/
lemma measureReal_le_of_tilt (νm νp : Kernel α ℝ) [IsMarkovKernel νm] [IsMarkovKernel νp]
    {ρm ρp : Measure ℝ}
    (hρm : ρm = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0)
    (hρp : ρp = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1)
    (hνm : νm = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρm))
    (hνp : νp = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρp)) {D : ℝ} (hD : 0 < D)
    (hDρ : ∀ ρ, (ρ = ρm ∨ ρ = ρp) →
      (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      ∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    {ε z B k₁ k₂ b : ℝ} (hε : 0 < ε) (hz : 0 ≤ z)
    (hk : ∀ ρ, (ρ = ρm ∨ ρ = ρp) →
      (klDiv (ν a) ρ).toReal + ε ≤ k₁ ∧ (klDiv G ρ).toReal + ε ≤ k₂)
    (hshort : (g.t q : ℝ) - g.t (ℓ + 1) ≤ b) :
    (trajMeasure alg (Environment.bandit ν)).real
        {ω | k₁ * (pullCount IT.action a (g.t ℓ) ω : ℝ) +
          k₂ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) + b) + z ≤ B} ≤
      2 * Real.exp (-(8 * ε * z) / D ^ 2) + Real.exp B *
        ((trajMeasure alg (Environment.bandit νm)).real
            {ω | (g.t (q + 1) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (q + 1)) ω : ℝ)} +
          (trajMeasure alg (Environment.bandit νp)).real
            {ω | (g.t (q + 1) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (q + 1)) ω : ℝ)}ᶜ) := by
  set Q := tiltedMeasure alg g (ℓ + 1) ν νG
  set E := {ω : ℕ → Round Unit α ℝ |
    (g.t (q + 1) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (q + 1)) ω : ℝ)}
  set S : Set (ℕ × ℕ) := {p | k₁ * (p.1 : ℝ) + k₂ * ((p.2 : ℝ) + b) + z ≤ B}
  have h01 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
  have h1q : g.t (ℓ + 1) ≤ g.t q := g.strictMono.monotone hq
  have hqM : g.t q ≤ g.t (q + 1) := g.strictMono.monotone (Nat.le_succ q)
  have hpair := (measurable_comap_action_pullCount (α := α) a (h01.trans (h1q.trans hqM))).prodMk
    (measurable_comap_action_pullCount a (h1q.trans hqM))
  have hS : MeasurableSet S := S.to_countable.measurableSet
  set W := (fun ω : ℕ → Round Unit α ℝ ↦
    (pullCount IT.action a (g.t ℓ) ω, pullCount IT.action a (g.t (ℓ + 1)) ω)) ⁻¹' S with hWdef
  have hW : MeasurableSet[MeasurableSpace.comap
      (fun (ω : ℕ → Round Unit α ℝ) (i : Fin (g.t (q + 1))) ↦ IT.action i ω) inferInstance] W :=
    hpair hS
  have hE : MeasurableSet[MeasurableSpace.comap
      (fun (ω : ℕ → Round Unit α ℝ) (i : Fin (g.t (q + 1))) ↦ IT.action i ω) inferInstance] E :=
    measurable_comap_action_pullCount a le_rfl
      (MeasurableSet.of_discrete (s := {n : ℕ | (g.t (q + 1) : ℝ) ≤ 2 * (n : ℝ)}))
  -- `P_ν(W) = 𝐐(W)`
  have hpm : Measurable fun ω : ℕ → Round Unit α ℝ ↦
      (pullCount IT.action a (g.t ℓ) ω, pullCount IT.action a (g.t (ℓ + 1)) ω) :=
    (measurable_pullCount IT.measurable_action a _).prodMk
      (measurable_pullCount IT.measurable_action a _)
  have hPQ : (trajMeasure alg (Environment.bandit ν)).real W = Q.real W := by
    have hρm' : IsProbabilityMeasure ρm := by
      have h : νm a = ρm := by simp [hνm]
      exact h ▸ inferInstance
    have hlaw := (change_of_measure hK g alg hb ν hν ha G hG hGmean hGtilt hs hℓ hq νG hνG ρm
      (Or.inl hρm) νm hνm rfl).2
    rw [hWdef, ← map_measureReal_apply hpm hS, ← map_measureReal_apply hpm hS, hlaw]
  -- the threshold on `W`
  have hWB : ∀ ρ, (ρ = ρm ∨ ρ = ρp) → ∀ ω ∈ W,
      (pullCount IT.action a (g.t ℓ) ω : ℝ) * ((klDiv (ν a) ρ).toReal + ε) +
        ((pullCount IT.action a (g.t q) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
          ((klDiv G ρ).toReal + ε) + z ≤ B := fun ρ hρ ω hω ↦ by
    change k₁ * (pullCount IT.action a (g.t ℓ) ω : ℝ) +
      k₂ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) + b) + z ≤ B at hω
    obtain ⟨hk1, hk2⟩ := hk ρ hρ
    have hN0 : (0 : ℝ) ≤ pullCount IT.action a (g.t ℓ) ω := Nat.cast_nonneg _
    have hNq : (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ pullCount IT.action a (g.t q) ω := by
      exact_mod_cast pullCount_mono a (h01.trans h1q) ω
    have hinc : (pullCount IT.action a (g.t q) ω : ℝ) ≤
        pullCount IT.action a (g.t (ℓ + 1)) ω + ((g.t q : ℝ) - g.t (ℓ + 1)) := by
      rw [← Nat.cast_sub h1q]
      exact_mod_cast pullCount_le_add_sub (A := IT.action) (ω := ω) a h1q
    have hk20 : 0 ≤ k₂ := by linarith [ENNReal.toReal_nonneg (a := klDiv G ρ)]
    have e1 := mul_le_mul_of_nonneg_left hk1 hN0
    have e2 := mul_le_mul_of_nonneg_left hk2 (sub_nonneg.2 hNq)
    have e3 := mul_le_mul_of_nonneg_left (show (pullCount IT.action a (g.t q) ω : ℝ) -
      pullCount IT.action a (g.t ℓ) ω ≤ pullCount IT.action a (g.t (ℓ + 1)) ω + b by linarith) hk20
    linarith
  have hm := tiltedMeasure_real_inter_le hK g alg hb ν hν ha G hG hGmean hGtilt hs hℓ hq νG hνG ρm
    (Or.inl hρm) νm hνm hD (hDρ ρm (Or.inl rfl)).1 (hDρ ρm (Or.inl rfl)).2 hε hz hW hE
    (hWB ρm (Or.inl rfl))
  have hp := tiltedMeasure_real_inter_le hK g alg hb ν hν ha G hG hGmean hGtilt hs hℓ hq νG hνG ρp
    (Or.inr hρp) νp hνp hD (hDρ ρp (Or.inr rfl)).1 (hDρ ρp (Or.inr rfl)).2 hε hz hW hE.compl
    (hWB ρp (Or.inr rfl))
  change (trajMeasure alg (Environment.bandit ν)).real W ≤ _
  rw [hPQ]
  have hcover : W ⊆ W ∩ E ∪ W ∩ Eᶜ := (Set.inter_union_compl W E).ge
  linarith [(measureReal_mono (μ := Q) hcover).trans (measureReal_union_le _ _)]

end Setting

end Aux

/-- The arithmetic of Step 4 of [INC-P014, proof of Theorem `thm:short`]: if
`(1 - 3α) L (1 - p) ≤ (K + 2ε) T₀ + 2ε (T₁ + C L)` with `T₁ ≤ C L`, `p ≤ η/4`, `3α = η/4`,
`8ε (c + 2C + 1) = η` and `c K = 1 - η`, then `c L < T₀`. -/
lemma lt_of_expectation_le {c K η ε C L T₀ T₁ p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hK : 0 ≤ K) (hε : 0 < ε) (hL : 0 < L) (hcK : c * K = 1 - η)
    (hεη : 8 * ε * (c + 2 * C + 1) = η) (hp : p ≤ η / 4) (hT₁ : T₁ ≤ C * L)
    (h : (1 - 3 * (η / 12)) * L * (1 - p) ≤ (K + 2 * ε) * T₀ + 2 * ε * (T₁ + C * L)) :
    c * L < T₀ := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : (K + 2 * ε) * T₀ ≤ (K + 2 * ε) * (c * L) :=
    mul_le_mul_of_nonneg_left hcon (by linarith)
  have h2 : 2 * ε * (T₁ + C * L) ≤ 2 * ε * (2 * C * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (K + 2 * ε) * (c * L) + 2 * ε * (2 * C * L) =
      (c * K + (8 * ε * (c + 2 * C + 1)) / 4 - 2 * ε) * L := by ring
  have h4 : (1 - 3 * (η / 12)) * L * (1 - η / 4) ≤ (1 - 3 * (η / 12)) * L * (1 - p) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hL.le)
  have h5 : (1 - 3 * (η / 12)) * L * (1 - η / 4) = (1 - η / 2 + η ^ 2 / 16) * L := by ring
  rw [hcK, hεη] at h3
  have h6 : (1 - η / 2 + η ^ 2 / 16) * L ≤ (1 - η + η / 4 - 2 * ε) * L := by linarith
  have h7 := le_of_mul_le_mul_right h6 hL
  nlinarith [sq_nonneg η]

/-- [INC-P014, Theorem `thm:short`] Let a learner be batched on `g` and consistent at its batch
ends, `ν ∈ 𝒫` and `a` a sub-optimal arm. If `t_{q_ℓ} - t_{ℓ+1} = O(log t_{q_ℓ+1})` and
`E_ν[N_a(t_{ℓ+1})] = O(log t_{q_ℓ+1})` as `ℓ → ∞` in `I`, with `q_ℓ ≥ ℓ + 1`, then
`liminf_{ℓ ∈ I} E_ν[N_a(t_ℓ)] / log t_{q_ℓ+1} ≥ 1 / 𝒦_a`. That `I` is infinite is not used. -/
@[nolint unusedArguments]
theorem skip_short_batches {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {I : Set ℕ} (_hI : I.Infinite) (hI1 : ∀ ℓ ∈ I, 1 ≤ ℓ) {q : ℕ → ℕ}
    (hq : ∀ ℓ ∈ I, ℓ + 1 ≤ q ℓ)
    (hshort : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
      (g.t (q ℓ) : ℝ) - g.t (ℓ + 1) ≤ C * Real.log (g.t (q ℓ + 1)))
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
      ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.t (q ℓ + 1))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, ℓ ∈ I →
        c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (q ℓ + 1)) := by
  intro c' hc'
  obtain ⟨C₁, hC₁⟩ := hshort
  obtain ⟨C₂, hC₂⟩ := hlog
  set C := max (max C₁ C₂) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  set m := ⨆ b, ∫ y, id y ∂(ν b)
  set d := (LMLExplore.Bandits.dInf unitLaws (ν a) m).toReal with hd
  have hfin : LMLExplore.Bandits.dInf unitLaws (ν a) m ≠ ∞ := dInf_unitLaws_ne_top (hν.1 a) hν.2
  obtain ⟨hinf, -, hpos⟩ := P000.boundary_tilts_kl hK ν hν ha
  have hd0 : 0 < d := ENNReal.toReal_pos hpos.ne' hfin
  -- a level `c > 0` between `c'` and `1 / 𝒦_a`, and a boundary tilt `G` with `c KL(ν_a, G) < 1`
  obtain ⟨c, hcc, hcd⟩ := exists_between (max_lt hc' (one_div_pos.2 hd0))
  have hc0 : 0 < c := (le_max_right _ _).trans_lt hcc
  have hdc : d < 1 / c := (lt_one_div hc0 hd0).1 hcd
  obtain ⟨G, ⟨hG, hGmean, hGtilt⟩, hGkl⟩ : ∃ G ∈ {G : Measure ℝ | G ∈ unitLaws ∧ ∫ x, x ∂G = m ∧
      ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
        G = (ν a).withDensity h + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)},
      klDiv (ν a) G < ENNReal.ofReal (1 / c) := by
    by_contra h
    push Not at h
    refine absurd (le_iInf₂ fun G hG ↦ h G hG) (not_le.2 ?_)
    rw [hinf, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hc0)).2 hdc
  have hGne : klDiv (ν a) G ≠ ∞ := ne_top_of_lt hGkl
  set KG := (klDiv (ν a) G).toReal
  have hKG0 : 0 ≤ KG := ENNReal.toReal_nonneg
  have hcKG : c * KG < 1 := by
    have := ENNReal.toReal_lt_of_lt_ofReal hGkl
    rwa [lt_div_iff₀ hc0, mul_comm] at this
  -- the constants
  set η := 1 - c * KG with hη
  have hη0 : 0 < η := by linarith
  have hη1 : η ≤ 1 := by linarith [mul_nonneg hc0.le hKG0]
  set ε := η / (8 * (c + 2 * C + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεη : 8 * ε * (c + 2 * C + 1) = η := by
    rw [hε]
    field_simp
  set p := η / 12 with hp
  have hp0 : 0 < p := by positivity
  set s := 1 - Real.exp (-ε) with hsdef
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [Real.exp_lt_one_iff.2 (show -ε < 0 by linarith)], by linarith [Real.exp_pos (-ε)]⟩
  have hlogs : Real.log (1 / (1 - s)) = ε := by
    rw [show 1 - s = Real.exp (-ε) by ring, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  -- the two instances
  obtain ⟨⟨hmlt, hpgt, hplt⟩, ⟨D₀, hD₀⟩, hkl⟩ :=
    P000.boundary_tilts_mix hK ν hν ha G hG hGmean hGtilt hs
  set ρm := ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac (0 : ℝ) with hρm
  set ρp := ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac (1 : ℝ) with hρp
  have hρmu : ρm ∈ unitLaws :=
    (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hs.1.le hs.2.le).1
  have hρpu : ρp ∈ unitLaws :=
    (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hs.1.le hs.2.le).1
  have hupd : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
      ∀ c, IsProbabilityMeasure (Function.update (fun c ↦ ν c) a ρ c) := fun ρ hρ c ↦ by
    rcases eq_or_ne c a with rfl | hc
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hc]
      infer_instance
  have := hupd G hG.1
  have := hupd ρm hρmu.1
  have := hupd ρp hρpu.1
  set νG := Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G) with hνG
  set νm := Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρm) with hνm
  set νp := Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρp) with hνp
  have hνma : νm a = ρm := by simp [νm]
  have hνpa : νp a = ρp := by simp [νp]
  obtain ⟨hνmP, hgapm, -⟩ := mem_unitBandits_of_update (κ := νm) hν ha
    (fun c hc ↦ by simp [νm, Function.update_of_ne hc]) (hνma ▸ hρmu)
    (by rw [hνma]; exact hmlt.trans hν.2)
  obtain ⟨hνpP, -, hgapp⟩ := mem_unitBandits_of_update (κ := νp) hν ha
    (fun c hc ↦ by simp [νp, Function.update_of_ne hc]) (hνpa ▸ hρpu) (by rw [hνpa]; exact hplt)
  replace hgapm := hgapm (by rw [hνma]; exact hmlt)
  replace hgapp := hgapp (by rw [hνpa]; exact hpgt)
  -- the intervals of the log-densities and the divergences
  set D := max D₀ 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDρ : ∀ ρ, (ρ = ρm ∨ ρ = ρp) →
      (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      ∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D) := fun ρ hρ ↦ by
    obtain ⟨-, -, ⟨l₁, h₁⟩, l₂, h₂⟩ := hD₀ ρ hρ
    have hle : D₀ ≤ D := le_max_left _ _
    exact ⟨⟨l₁, h₁.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩⟩,
      l₂, h₂.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩⟩
  have hk : ∀ ρ, (ρ = ρm ∨ ρ = ρp) →
      (klDiv (ν a) ρ).toReal + ε ≤ KG + 2 * ε ∧ (klDiv G ρ).toReal + ε ≤ 2 * ε := fun ρ hρ ↦ by
    obtain ⟨h1, h2⟩ := hkl ρ hρ
    rw [hlogs] at h1 h2
    have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hGne, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add hGne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε0.le] at h1'
    have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal hε0.le] at h2'
    exact ⟨by linarith, by linarith⟩
  -- what holds at every large rank `n = q_ℓ + 1`
  have hKα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  set δ := 1 / (8 * (Fintype.card α : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : (Fintype.card α : ℝ) * δ ≤ 1 / 8 := le_of_eq (by rw [hδ]; field_simp)
  have hA := (tendsto_order.1 (hc νm hνmP a hgapm p hp0)).2 δ hδ0
  have hB : ∀ᶠ n in atTop, ∀ b, b ≠ a → (∫ ω, (pullCount IT.action b (g.t n) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit νp))) / (g.t n : ℝ) ^ p < δ :=
    eventually_all.2 fun b ↦ by
      by_cases hba : b = a
      · exact Eventually.of_forall fun _ h ↦ absurd hba h
      · exact ((tendsto_order.1 (hc νp hνpP b (hgapp b hba) p hp0)).2 δ hδ0).mono fun _ h _ ↦ h
  have hE1 := (tendsto_order.1 (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (g.tendsto_logEnd_atTop.const_mul_atTop (show 0 < 8 * ε * p / D ^ 2 by positivity)))).2 (η / 16)
      (by positivity)
  have hE2 := (tendsto_order.1 (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (g.tendsto_logEnd_atTop.const_mul_atTop hp0))).2 (η / 8) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hA.and (hB.and (hE1.and hE2)))
  filter_upwards [hC₁, hC₂, eventually_ge_atTop n₀] with ℓ hℓ₁ hℓ₂ hℓn hℓI
  have hqℓ := hq ℓ hℓI
  obtain ⟨hAℓ, hBℓ, hE1ℓ, hE2ℓ⟩ := hn₀ (q ℓ + 1) (by omega)
  simp only [Function.comp_apply] at hE1ℓ hE2ℓ
  set M := g.t (q ℓ + 1)
  set L := Real.log M with hLdef
  have hL : 0 < L := g.logEnd_pos (ℓ := q ℓ + 1) (by omega)
  have hLe : g.logEnd (q ℓ + 1) = L := rfl
  rw [hLe] at hE1ℓ hE2ℓ
  have hM : 0 < M := lt_of_lt_of_le two_pos (g.two_le_t (by omega))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set P := trajMeasure alg (Environment.bandit ν)
  -- the event of small counts is unlikely
  have hbad := measureReal_le_of_tilt hK g alg hb ν hν ha G hG hGmean hGtilt hs (hI1 ℓ hℓI) hqℓ νG
    hνG νm νp hρm hρp hνm hνp hD hDρ (z := p * L) (B := (1 - 2 * p) * L) (b := C * L) hε0
    (by positivity) hk ((hℓ₁ hℓI).trans (mul_le_mul_of_nonneg_right hC1 hL.le))
  set W := {ω : ℕ → Round Unit α ℝ | (KG + 2 * ε) * (pullCount IT.action a (g.t ℓ) ω : ℝ) +
    2 * ε * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) + C * L) + p * L ≤ (1 - 2 * p) * L}
  have hW : P.real W ≤ η / 4 := by
    have hG' := (add_le_add
      (measureReal_le_two_mul_integral_pullCount_div alg (Environment.bandit νm) a hM)
      (measureReal_compl_le_two_mul_sub_integral_pullCount_div alg (Environment.bandit νp) a
        hM)).trans (two_mul_integral_pullCount_div_add_le_rpow_div alg νm νp a hM hδ0.le hδK
          ((div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).1 hAℓ).le
          fun b hba ↦ ((div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).1 (hBℓ b hba)).le)
    have hexp : Real.exp ((1 - 2 * p) * L) * ((M : ℝ) ^ p / M / 2) = Real.exp (-(p * L)) / 2 := by
      have h1 : (M : ℝ) ^ p / M = Real.exp (L * p - L) := by
        rw [Real.exp_sub, Real.exp_log hMpos, Real.rpow_def_of_pos hMpos]
      rw [h1, mul_div_assoc', ← Real.exp_add]
      congr 2
      ring
    have h3 := (mul_le_mul_of_nonneg_left hG' (Real.exp_pos ((1 - 2 * p) * L)).le).trans_eq hexp
    have h4 : -(8 * ε * (p * L)) / D ^ 2 = -(8 * ε * p / D ^ 2 * L) := by ring
    rw [h4] at hbad
    linarith
  -- expectations on the complement
  set X : (ℕ → Round Unit α ℝ) → ℝ := fun ω ↦
    (KG + 2 * ε) * (pullCount IT.action a (g.t ℓ) ω : ℝ) +
      2 * ε * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) + C * L)
  have hNi : ∀ t, Integrable (fun ω ↦ (pullCount IT.action a t ω : ℝ)) P := fun t ↦
    integrable_pullCount IT.measurable_action a t
  have hX1 := (hNi (g.t ℓ)).const_mul (KG + 2 * ε)
  have hX2 := ((hNi (g.t (ℓ + 1))).add (integrable_const (C * L))).const_mul (2 * ε)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := X)
    (ae_of_all _ fun ω ↦ by positivity) (hX1.add hX2) ((1 - 3 * p) * L)
  have hEX : ∫ ω, X ω ∂P = (KG + 2 * ε) * ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂P +
      2 * ε * (∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ∂P + C * L) := by
    refine (integral_add hX1 hX2).trans ?_
    rw [integral_const_mul, integral_const_mul]
    congr 2
    refine (integral_add (hNi _) (integrable_const _)).trans ?_
    simp
  have hcover : 1 - P.real W ≤ P.real {ω | (1 - 3 * p) * L ≤ X ω} := by
    have h1 : (1 : ℝ) ≤ P.real W + P.real {ω | (1 - 3 * p) * L ≤ X ω} := by
      refine (probReal_univ (μ := P)).ge.trans
        ((measureReal_mono fun ω _ ↦ ?_).trans (measureReal_union_le _ _))
      rcases le_total ((1 - 3 * p) * L) (X ω) with h | h
      · exact Or.inr h
      · refine Or.inl ?_
        change X ω + p * L ≤ (1 - 2 * p) * L
        linarith
    linarith
  have hfinal : c * L < ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂P := by
    refine lt_of_expectation_le hη0 hη1 hKG0 hε0 hL (by rw [hη]; ring) hεη hW
      ((hℓ₂ hℓI).trans (mul_le_mul_of_nonneg_right hC2 hL.le)) ?_
    rw [← hEX]
    refine le_trans (mul_le_mul_of_nonneg_left hcover ?_) hmk
    exact mul_nonneg (by linarith) hL.le
  rw [lt_div_iff₀ hL]
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hcc.le) hL.le).trans_lt hfinal

/-- [INC-P014, Theorem `thm:dichotomy`(i)] Let a learner be batched on `g` and consistent at its
batch ends, `ν ∈ 𝒫` and `a` a sub-optimal arm. If `E_ν[N_a(t_{ℓ+1})] = O(log t_{ℓ+2})` as `ℓ → ∞` in
an infinite set `J` of positive integers, then
`liminf_{ℓ ∈ J} E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`: this is `skip_short_batches` with
`q_ℓ = ℓ + 1`. -/
theorem dichotomy_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {J : Set ℕ} (hJ : J.Infinite) (hJ1 : ∀ ℓ ∈ J, 1 ≤ ℓ)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J →
      ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.t (ℓ + 2))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, ℓ ∈ J →
        c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) :=
  skip_short_batches hK g alg hb hc ν hν ha hJ hJ1 (q := fun ℓ ↦ ℓ + 1) (fun _ _ ↦ le_rfl)
    ⟨0, Eventually.of_forall fun ℓ _ ↦ by simp⟩ hlog

end Incognita.P014
