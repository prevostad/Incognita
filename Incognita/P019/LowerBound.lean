/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.CommonMinorant
public import Incognita.P015.PathMeasure

/-! # P019, `thm:lower`: the batched lower bound at a regular pair

The arm `a` is sub-optimal in the instance `ν`, and `(ν_a, m⋆)` is a regular pair of the class.
Let `t_ℓ ≤ t_{ℓ+1} ≤ t_{ℓ+2}` be three consecutive batch ends, `P^±` the two close laws and `G` the
law close to both. The proof compares three laws of the rewards of `a`:

* under `ν`, they have the law `ν_a`;
* in the switched run, they have the law `ν_a` before `t_ℓ` and `G` from `t_ℓ` on. The learner does
  not see the switch before `t_{ℓ+1}`, so the counts up to `t_{ℓ+1}` have the same law;
* under `ν^±`, the instance `ν` with the law `P^±` for `a`. In `ν⁻` the arm `a` is sub-optimal, in
  `ν⁺` all the other arms are.

If `N_a(t_ℓ) ≤ c log t_{ℓ+2}` with `c 𝒦_a < 1`, and `N_a(t_{ℓ+1})` is of order `log t_{ℓ+2}`, the
log-likelihood ratios of the switched run against `ν^±` are both at most `θ log t_{ℓ+2}` with
`θ < 1` (`exists_tendsto_measureReal_lt_sum_llr`), and the learner, which chooses the batch `ℓ + 2`
without new rewards, is wrong for `ν⁻` or for `ν⁺` (`exists_tendsto_measureReal_counts_le`). By
consistency this has a small probability (`eventually_measureReal_count_le`).

The paper distinguishes whether `t_{ℓ+2} ≥ 2 t_{ℓ+1}`. Here the split is on
`t_{ℓ+2} ≤ 2 N_a(t_{ℓ+2})`, as in `Incognita.P012.two_batches_ahead`, so the length of the batch
does not enter.

The error terms of the change of measure depend neither on the grid nor on the learner
(`exists_tendsto_forall_measureReal_counts_le`). The proof of `thm:exact`(iii), which changes the
grid at each stage, uses this (`Incognita/P019/FragileStage.lean`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

section Setting

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Typical values of the log-likelihood ratio of the switched run** [INC-P019, proof of Theorem
`thm:lower`, with Lemma `lem:lln`]. The rewards of the arm `a` have the law `ν_a` before the round
`r₀` and `ν'_a` from `r₀` on. The probability that their log-likelihood ratio against `R` over the
first `r` rounds exceeds
`N_a(r₀) (KL(ν_a, R) + ζ) + (N_a(r) - N_a(r₀)) (KL(ν'_a, R) + ζ) + 2 β` is at most `p β`, with
`p → 0` that depends neither on the learner nor on the rounds. -/
lemma exists_tendsto_measureReal_lt_sum_llr (ν ν' : Kernel α ℝ) [IsMarkovKernel ν]
    [IsMarkovKernel ν'] (a : α) (R : Measure ℝ) [IsProbabilityMeasure R]
    (h : klDiv (ν a) R ≠ ∞) (h' : klDiv (ν' a) R ≠ ∞) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 0) ∧ ∀ (alg : Algorithm Unit α ℝ) {r₀ r : ℕ}, r₀ ≤ r →
      ∀ β : ℝ, (trajMeasure alg (Environment.banditSeq fun n ↦ if n < r₀ then ν else ν')).real
        {ω | (pullCount IT.action a r₀ ω : ℝ) * ((klDiv (ν a) R).toReal + ζ) +
            ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) *
              ((klDiv (ν' a) R).toReal + ζ) + 2 * β <
          ∑ n ∈ Finset.range r, if IT.action n ω = a then
            llr (if n < r₀ then ν a else ν' a) R (IT.feedback n ω) else 0} ≤ p β := by
  have : Nonempty α := ⟨a⟩
  -- the probability of a large deviation on one stack
  let D : Measure ℝ → ℝ → ℝ≥0∞ := fun μ β ↦ Measure.infinitePi (fun _ : ℕ ↦ μ)
    {y | ∃ n : ℕ, n * ((klDiv μ R).toReal + ζ) + β < ∑ k ∈ Finset.range n, llr μ R (y k)}
  have hD : Tendsto (fun β ↦ D (ν a) β + D (ν' a) β) atTop (𝓝 0) := by
    simpa using (tendsto_infinitePi_exists_lt_sum_llr (ν a) R h hζ).add
      (tendsto_infinitePi_exists_lt_sum_llr (ν' a) R h' hζ)
  refine ⟨fun β ↦ (D (ν a) β + D (ν' a) β).toReal,
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD, fun alg r₀ r hr β ↦ ?_⟩
  -- the run on the stacks
  obtain ⟨Ω, _, P, _, Z, A, Y, hind, hZ, hZ', hseq, hY⟩ :=
    Incognita.P012.exists_isAlgEnvSeq_markedStacks alg ν ν' r₀
  have hN (t : ℕ) : Measurable fun ω : ℕ → Round Unit α ℝ ↦ (pullCount IT.action a t ω : ℝ) :=
    measurable_from_top.comp (measurable_pullCount IT.measurable_action a t)
  have hS : Measurable fun ω : ℕ → Round Unit α ℝ ↦ ∑ n ∈ Finset.range r,
      if IT.action n ω = a then llr (if n < r₀ then ν a else ν' a) R (IT.feedback n ω) else 0 :=
    Finset.measurable_fun_sum _ fun n _ ↦ Measurable.ite
      (IT.measurable_action n (measurableSet_singleton a))
      ((measurable_llr _ _).comp (IT.measurable_feedback n)) measurable_const
  have hm := hseq.measurable_trajectory
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) ?_
  rw [← hseq.map_trajectory, Measure.map_apply hm (measurableSet_lt (by fun_prop) hS)]
  -- the two events of large deviation
  have hE : P {ω | ∃ n : ℕ, n * ((klDiv (ν a) R).toReal + ζ) + β <
      ∑ k ∈ Finset.range n, llr (ν a) R (Z (a, false) k ω)} = D (ν a) β :=
    Incognita.P012.measure_exists_lt_sum_llr_eq
      (hind.precomp (g := fun k ↦ ((a, false), k)) fun k k' h ↦ by simpa using h) (hZ a) _ _ _
  have hE' : P {ω | ∃ n : ℕ, n * ((klDiv (ν' a) R).toReal + ζ) + β <
      ∑ k ∈ Finset.range n, llr (ν' a) R (Z (a, true) k ω)} = D (ν' a) β :=
    Incognita.P012.measure_exists_lt_sum_llr_eq
      (hind.precomp (g := fun k ↦ ((a, true), k)) fun k k' h ↦ by simpa using h) (hZ' a) _ _ _
  rw [← hE, ← hE']
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  -- the log-likelihood ratio, read on the two stacks of `a`
  set B : ℕ → Ω → α × Bool := fun n ω ↦ (A n ω, decide (r₀ ≤ n)) with hB
  have h1 : ∑ n ∈ Finset.range r₀, (if A n ω = a then
      llr (if n < r₀ then ν a else ν' a) R (Y n ω) else 0) =
        ∑ k ∈ Finset.range (pullCount A a r₀ ω), llr (ν a) R (Z (a, false) k ω) := by
    rw [← Incognita.P012.pullCount_marked_false a le_rfl ω,
      ← Incognita.P000.sum_filter_eq_sum_range_pullCount (A := B) (Y := Y)
        (fun p k ↦ Z p k ω) (hY ω) (llr (ν a) R) (a, false) r₀, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    simp [hB, hn', hn'.not_ge]
  have h2 : ∑ n ∈ Finset.Ico r₀ r, (if A n ω = a then
      llr (if n < r₀ then ν a else ν' a) R (Y n ω) else 0) =
        ∑ k ∈ Finset.range (pullCount A a r ω - pullCount A a r₀ ω),
          llr (ν' a) R (Z (a, true) k ω) := by
    rw [← Incognita.P012.pullCount_marked_true a hr ω,
      ← Incognita.P000.sum_filter_eq_sum_range_pullCount (A := B) (Y := Y)
        (fun p k ↦ Z p k ω) (hY ω) (llr (ν' a) R) (a, true) r, Finset.sum_filter,
      ← Finset.sum_range_add_sum_Ico _ hr, Finset.sum_eq_zero (s := Finset.range r₀), zero_add]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := (Finset.mem_Ico.1 hn).1
      simp [hB, hn', hn'.not_gt]
    · intro n hn
      have hn' := Finset.mem_range.1 hn
      simp [hB, hn'.not_ge]
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
  have h3 := hnot.1 (pullCount A a r₀ ω)
  have h4 := hnot.2 (pullCount A a r ω - pullCount A a r₀ ω)
  rw [← h1] at h3
  rw [← h2, Nat.cast_sub (pullCount_mono a hr ω)] at h4
  have h5 : (pullCount A a r₀ ω : ℝ) * ((klDiv (ν a) R).toReal + ζ) +
      ((pullCount A a r ω : ℝ) - pullCount A a r₀ ω) * ((klDiv (ν' a) R).toReal + ζ) + 2 * β <
        ∑ n ∈ Finset.range r, if A n ω = a then
          llr (if n < r₀ then ν a else ν' a) R (Y n ω) else 0 := hω
  rw [← Finset.sum_range_add_sum_Ico _ hr] at h5
  linarith

/-- **The change of measure of the switched run.** Let `κ` differ from `ν` at the arm `a` only, let
`KL(ν_a, κ_a) ≤ k₁` and `KL(ν'_a, κ_a) ≤ k₂`, and let `Q` be the law of the run whose rewards have
the laws `ν` before `t_ℓ` and `ν'` from `t_ℓ` on. For an event `E` seen before the batch `ℓ + 2`,
`Q(N_a(t_ℓ) ≤ x, N_a(t_{ℓ+1}) ≤ y, E) ≤ p β + e^{x (k₁ + ζ) + y (k₂ + ζ) + 2 β} P_κ(E)`, with
`p → 0` that depends neither on `ℓ` nor on the grid and the learner. -/
lemma exists_tendsto_forall_measureReal_inter_le (ν ν' κ : Kernel α ℝ) [IsMarkovKernel ν]
    [IsMarkovKernel ν'] [IsMarkovKernel κ] (a : α) (hν' : ∀ c, c ≠ a → ν' c = ν c)
    (hκ : ∀ c, c ≠ a → κ c = ν c)
    (h : klDiv (ν a) (κ a) ≠ ∞) (h' : klDiv (ν' a) (κ a) ≠ ∞) {k₁ k₂ ζ : ℝ} (hζ : 0 < ζ)
    (hk₁ : (klDiv (ν a) (κ a)).toReal ≤ k₁) (hk₂ : (klDiv (ν' a) (κ a)).toReal ≤ k₂) :
    ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 0) ∧ ∀ {K : ℕ} (g : Grid K) {π : Algorithm Unit α ℝ},
      IsBatched π g → ∀ (ℓ : ℕ) (β x y : ℝ) {E : Set (ℕ → Round Unit α ℝ)},
      MeasurableSet[MeasurableSpace.comap
        (batchObs IT.action IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] E →
      (trajMeasure π (Environment.banditSeq fun n ↦ if n < g.t ℓ then ν else ν')).real
          ({ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ x ∧
            (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ y} ∩ E) ≤
        p β + Real.exp (x * (k₁ + ζ) + y * (k₂ + ζ) + 2 * β) *
          (trajMeasure π (Environment.bandit κ)).real E := by
  obtain ⟨p, hp, hle⟩ := exists_tendsto_measureReal_lt_sum_llr ν ν' a (κ a) h h' hζ
  refine ⟨p, hp, fun g π hb ℓ β x y E hE ↦ ?_⟩
  have h01 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone ℓ.le_succ
  have h12 : g.t (ℓ + 1) ≤ g.t (ℓ + 2) := g.strictMono.monotone (ℓ + 1).le_succ
  let L : ℕ → α → ℝ → ℝ := fun n c z ↦
    if c = a then llr (if n < g.t ℓ then ν a else ν' a) (κ a) z else 0
  have key := Incognita.P015.measureReal_inter_sum_le_le_exp_mul π
    (ν := fun n ↦ if n < g.t ℓ then ν else ν') (ν' := fun _ ↦ κ) h12
    (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn) (L := L) (fun n c ↦ ?_) (fun n _ c ↦ ?_) hE
    (x * (k₁ + ζ) + y * (k₂ + ζ) + 2 * β)
  · rw [← Environment.bandit_eq_banditSeq] at key
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add (hle π h01 β) key))
    rw [Set.mem_union, or_iff_not_imp_left]
    intro hnot
    rw [Set.mem_ofPred_eq, not_lt] at hnot
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨hω.2, hnot.trans ?_⟩
    have h1 : (0 : ℝ) ≤ pullCount IT.action a (g.t ℓ) ω := Nat.cast_nonneg _
    have h2 : (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ pullCount IT.action a (g.t (ℓ + 1)) ω :=
      Nat.cast_le.2 (pullCount_mono a h01 ω)
    have h3 : 0 ≤ (klDiv (ν a) (κ a)).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (klDiv (ν' a) (κ a)).toReal := ENNReal.toReal_nonneg
    gcongr
    · exact h1.trans hω.1.1
    · exact hω.1.1
    · linarith [hω.1.2]
    · linarith [hω.1.2]
  · by_cases hc : c = a
    · simp only [L, hc, ↓reduceIte]
      exact measurable_llr _ _
    · simp only [L, hc, ↓reduceIte]
      exact measurable_const
  · by_cases hc : c = a
    · subst hc
      by_cases hn : n < g.t ℓ
      · simp only [L, hn, ↓reduceIte]
        exact withDensity_exp_neg_llr_le (klDiv_ne_top_iff.1 h).1
      · simp only [L, hn, ↓reduceIte]
        exact withDensity_exp_neg_llr_le (klDiv_ne_top_iff.1 h').1
    · have h1 : (if n < g.t ℓ then ν else ν') c = κ c := by
        split_ifs
        exacts [(hκ c hc).symm, (hν' c hc).trans (hκ c hc).symm]
      simp only [L, hc, ↓reduceIte, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
      rw [h1]
      exact withDensity_one.le

/-- `exists_tendsto_forall_measureReal_inter_le` for one learner. -/
lemma exists_tendsto_measureReal_inter_le {K : ℕ} (g : Grid K) {π : Algorithm Unit α ℝ}
    (hb : IsBatched π g) (ν ν' κ : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel ν']
    [IsMarkovKernel κ] (a : α) (hν' : ∀ c, c ≠ a → ν' c = ν c) (hκ : ∀ c, c ≠ a → κ c = ν c)
    (h : klDiv (ν a) (κ a) ≠ ∞) (h' : klDiv (ν' a) (κ a) ≠ ∞) {k₁ k₂ ζ : ℝ} (hζ : 0 < ζ)
    (hk₁ : (klDiv (ν a) (κ a)).toReal ≤ k₁) (hk₂ : (klDiv (ν' a) (κ a)).toReal ≤ k₂) :
    ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 0) ∧ ∀ (ℓ : ℕ) (β x y : ℝ) {E : Set (ℕ → Round Unit α ℝ)},
      MeasurableSet[MeasurableSpace.comap
        (batchObs IT.action IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] E →
      (trajMeasure π (Environment.banditSeq fun n ↦ if n < g.t ℓ then ν else ν')).real
          ({ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ x ∧
            (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ y} ∩ E) ≤
        p β + Real.exp (x * (k₁ + ζ) + y * (k₂ + ζ) + 2 * β) *
          (trajMeasure π (Environment.bandit κ)).real E := by
  obtain ⟨p, hp, h⟩ := exists_tendsto_forall_measureReal_inter_le ν ν' κ a hν' hκ h h' hζ hk₁ hk₂
  exact ⟨p, hp, h g hb⟩

/-- **The learner is wrong for one of two instances** [INC-P019, proof of Theorem `thm:lower`]. Let
`κ⁻` and `κ⁺` differ from `ν` at the arm `a` only, and let `G` be a law such that
`KL(ν_a, κ^±_a) ≤ k₁` and `KL(G, κ^±_a) ≤ k₂`. For the event `E = {t_{ℓ+2} ≤ 2 N_a(t_{ℓ+2})}`,
`P_ν(N_a(t_ℓ) ≤ x, N_a(t_{ℓ+1}) ≤ y) ≤
  p β + e^{x (k₁ + ζ) + y (k₂ + ζ) + 2 β} (P_{κ⁻}(E) + P_{κ⁺}(Eᶜ))`,
with `p → 0` that depends neither on `ℓ` nor on the grid and the learner. -/
lemma exists_tendsto_forall_measureReal_counts_le (ν κm κp : Kernel α ℝ) [IsMarkovKernel ν]
    [IsMarkovKernel κm] [IsMarkovKernel κp] (a : α) (hκm : ∀ c, c ≠ a → κm c = ν c)
    (hκp : ∀ c, c ≠ a → κp c = ν c)
    (G : Measure ℝ) [IsProbabilityMeasure G] {k₁ k₂ : ℝ≥0} {ζ : ℝ} (hζ : 0 < ζ)
    (hm : klDiv (ν a) (κm a) ≤ k₁) (hp : klDiv (ν a) (κp a) ≤ k₁) (hGm : klDiv G (κm a) ≤ k₂)
    (hGp : klDiv G (κp a) ≤ k₂) :
    ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 0) ∧ ∀ {K : ℕ} (g : Grid K) {π : Algorithm Unit α ℝ},
      IsBatched π g → ∀ (ℓ : ℕ) (β x y : ℝ),
      (trajMeasure π (Environment.bandit ν)).real
          {ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ x ∧
            (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ y} ≤
        p β + Real.exp (x * (k₁ + ζ) + y * (k₂ + ζ) + 2 * β) *
          ((trajMeasure π (Environment.bandit κm)).real
              {ω | (g.t (ℓ + 2) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)} +
            (trajMeasure π (Environment.bandit κp)).real
              {ω | (g.t (ℓ + 2) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)}ᶜ) := by
  -- the instance of the switched run from `t_ℓ` on
  let ν' : Kernel α ℝ := Kernel.ofFunOfCountable (Function.update ν a G)
  have hν'a : ν' a = G := by simp [ν', Kernel.ofFunOfCountable]
  have hν' (c : α) (hc : c ≠ a) : ν' c = ν c := by
    simp [ν', Kernel.ofFunOfCountable, hc]
  have : IsMarkovKernel ν' := ⟨fun c ↦ by
    by_cases hc : c = a
    · rw [hc, hν'a]; infer_instance
    · rw [hν' c hc]; infer_instance⟩
  have hreal {x : ℝ≥0∞} {k : ℝ≥0} (hx : x ≤ k) : x.toReal ≤ k :=
    ENNReal.toReal_le_coe_of_le_coe hx
  have hfin {x : ℝ≥0∞} {k : ℝ≥0} (hx : x ≤ k) : x ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  rw [← hν'a] at hGm hGp
  obtain ⟨pm, hpm, hlem⟩ := exists_tendsto_forall_measureReal_inter_le ν ν' κm a hν' hκm (hfin hm)
    (hfin hGm) hζ (hreal hm) (hreal hGm)
  obtain ⟨pp, hpp, hlep⟩ := exists_tendsto_forall_measureReal_inter_le ν ν' κp a hν' hκp (hfin hp)
    (hfin hGp) hζ (hreal hp) (hreal hGp)
  refine ⟨fun β ↦ pm β + pp β, by simpa using hpm.add hpp, fun g π hb ℓ β x y ↦ ?_⟩
  have h01 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone ℓ.le_succ
  set U := {ω : ℕ → Round Unit α ℝ | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ x ∧
    (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ y}
  set E := {ω : ℕ → Round Unit α ℝ |
    (g.t (ℓ + 2) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)}
  set Q := trajMeasure π (Environment.banditSeq fun n ↦ if n < g.t ℓ then ν else ν')
  -- the counts up to `t_{ℓ+1}` have the same law under `ν` and in the switched run
  have hUQ : (trajMeasure π (Environment.bandit ν)).real U = Q.real U := by
    have hO : Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback
        (g.t ℓ) (g.t (ℓ + 1))) := by
      unfold batchObs
      fun_prop
    have hU : MeasurableSet[MeasurableSpace.comap (batchObs (IT.action (𝓞 := Unit) (𝓐 := α)
        (𝓨 := ℝ)) IT.feedback (g.t ℓ) (g.t (ℓ + 1))) inferInstance] U :=
      .inter (Incognita.P012.measurable_comap_pullCount_of_le (Y := IT.feedback) a (g.t ℓ) h01
          (MeasurableSet.of_discrete (s := {n : ℕ | (n : ℝ) ≤ x})))
        (Incognita.P012.measurable_comap_pullCount_of_le (Y := IT.feedback) a (g.t ℓ) le_rfl
          (MeasurableSet.of_discrete (s := {n : ℕ | (n : ℝ) ≤ y})))
    obtain ⟨V, hV, hVU⟩ := hU
    have hlaw := Incognita.P012.map_batchObs_eq π (env := Environment.bandit ν)
      (env' := Environment.banditSeq fun n ↦ if n < g.t ℓ then ν else ν') h01
      (fun n hn ↦ by simp [hn]) (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn)
    rw [← hVU, ← map_measureReal_apply hO hV, hlaw, map_measureReal_apply hO hV]
  have hE : MeasurableSet[MeasurableSpace.comap (batchObs (IT.action (𝓞 := Unit) (𝓐 := α)
      (𝓨 := ℝ)) IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] E :=
    Incognita.P012.measurable_comap_pullCount_of_le (Y := IT.feedback) a (g.t (ℓ + 1)) le_rfl
      (MeasurableSet.of_discrete (s := {n : ℕ | (g.t (ℓ + 2) : ℝ) ≤ 2 * (n : ℝ)}))
  have hcover : U ⊆ U ∩ E ∪ U ∩ Eᶜ := by rw [Set.inter_union_compl]
  rw [hUQ]
  refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := hlem g hb ℓ β x y hE
  have h2 := hlep g hb ℓ β x y hE.compl
  rw [mul_add]
  linarith

/-- `exists_tendsto_forall_measureReal_counts_le` for one learner. -/
lemma exists_tendsto_measureReal_counts_le {K : ℕ} (g : Grid K) {π : Algorithm Unit α ℝ}
    (hb : IsBatched π g) (ν κm κp : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel κm]
    [IsMarkovKernel κp] (a : α) (hκm : ∀ c, c ≠ a → κm c = ν c) (hκp : ∀ c, c ≠ a → κp c = ν c)
    (G : Measure ℝ) [IsProbabilityMeasure G] {k₁ k₂ : ℝ≥0} {ζ : ℝ} (hζ : 0 < ζ)
    (hm : klDiv (ν a) (κm a) ≤ k₁) (hp : klDiv (ν a) (κp a) ≤ k₁) (hGm : klDiv G (κm a) ≤ k₂)
    (hGp : klDiv G (κp a) ≤ k₂) :
    ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 0) ∧ ∀ (ℓ : ℕ) (β x y : ℝ),
      (trajMeasure π (Environment.bandit ν)).real
          {ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ x ∧
            (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ y} ≤
        p β + Real.exp (x * (k₁ + ζ) + y * (k₂ + ζ) + 2 * β) *
          ((trajMeasure π (Environment.bandit κm)).real
              {ω | (g.t (ℓ + 2) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)} +
            (trajMeasure π (Environment.bandit κp)).real
              {ω | (g.t (ℓ + 2) : ℝ) ≤ 2 * (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)}ᶜ) := by
  obtain ⟨p, hp', h⟩ := exists_tendsto_forall_measureReal_counts_le ν κm κp a hκm hκp G hζ hm hp hGm
    hGp
  exact ⟨p, hp', h g hb⟩

end Setting

/-- The instance `ν` of elements of `F` with the law `R ∈ F` instead of `ν_a` for the arm `a`. -/
lemma exists_kernel_update {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {F : Set (Measure ℝ)} (hF : IsLawClass F) {ν : Kernel α ℝ} (hν : ν ∈ productClass (fun _ ↦ F))
    (a : α) {R : Measure ℝ} (hR : R ∈ F) : ∃ κ : Kernel α ℝ, IsMarkovKernel κ ∧
      κ ∈ productClass (fun _ ↦ F) ∧ κ a = R ∧ ∀ c, c ≠ a → κ c = ν c := by
  classical
  have h1 : (Kernel.ofFunOfCountable (Function.update ν a R) : Kernel α ℝ) a = R := by
    simp [Kernel.ofFunOfCountable]
  have h2 (c : α) (hc : c ≠ a) :
      (Kernel.ofFunOfCountable (Function.update ν a R) : Kernel α ℝ) c = ν c := by
    simp [Kernel.ofFunOfCountable, hc]
  have h3 (c : α) : (Kernel.ofFunOfCountable (Function.update ν a R) : Kernel α ℝ) c ∈ F := by
    by_cases hc : c = a
    · rw [hc, h1]; exact hR
    · rw [h2 c hc]; exact hν c
  exact ⟨_, ⟨fun c ↦ hF.isProbabilityMeasure _ (h3 c)⟩, h3, h1, h2⟩

/-- **The count at `t_ℓ` is at least `c log t_{ℓ+2}` in probability** [INC-P019, proof of Theorem
`thm:lower`(i)]. Under the hypotheses of the theorem, if `c 𝒦_a < 1`, then
`P_ν(N_a(t_ℓ) ≤ c log t_{ℓ+2}) → 0`. -/
lemma eventually_measureReal_count_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {F : Set (Measure ℝ)} (hF : IsLawClass F)
    (g : Grid (Fintype.card α)) {π : Algorithm Unit α ℝ} (hb : IsBatched π g)
    (hc : IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F))) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α} (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hlog : (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun ℓ ↦ Real.log (g.t (ℓ + 2)))
    {c δ : ℝ} (hc0 : 0 ≤ c)
    (hcK : c * (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])).toReal < 1) (hδ : 0 < δ) :
    ∀ᶠ ℓ in atTop, (trajMeasure π (Environment.bandit ν)).real
      {ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ c * Real.log (g.t (ℓ + 2))} ≤ δ := by
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  -- the constants
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (k : ℝ≥0∞) =
      LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) :=
    ⟨_, ENNReal.coe_toNNReal hreg.dInf_ne_top⟩
  rw [← hk, ENNReal.coe_toReal] at hcK
  obtain ⟨C₀, hC₀, hC₀'⟩ := hlog.exists_pos
  set C := 4 * C₀ / δ with hC_def
  have hC : 0 < C := by positivity
  set d := 1 - c * k with hd_def
  have hd : 0 < d := sub_pos.2 hcK
  obtain ⟨ζ, hζ, hζd⟩ : ∃ ζ : ℝ≥0, 0 < ζ ∧ 2 * (c + C) * ζ = d / 2 := by
    have h1 : 0 < d / (4 * (c + C)) := by positivity
    refine ⟨(d / (4 * (c + C))).toNNReal, Real.toNNReal_pos.2 h1, ?_⟩
    rw [Real.coe_toNNReal _ h1.le]
    field_simp
    norm_num
  -- the two alternatives, and the law close to both
  obtain ⟨Pm, hPm, Pp, hPp, G, hG, hPmu, hPpu, hm, hp, hGm, hGp⟩ := hreg.exists_close ζ hζ
  rw [← hk, ← ENNReal.coe_add] at hm hp
  obtain ⟨κm, _, hκmF, hκma, hκm⟩ := exists_kernel_update hF hν a hPm
  obtain ⟨κp, _, hκpF, hκpa, hκp⟩ := exists_kernel_update hF hν a hPp
  have hgap {κ : Kernel α ℝ} {b b' : α} (h : (κ b)[id] < (κ b')[id]) : 0 < gap κ b :=
    sub_pos.2 (h.trans_le (le_ciSup (f := fun c ↦ (κ c)[id]) (Finite.bddAbove_range _) b'))
  -- `a` is sub-optimal for `κ⁻`, the other arms are sub-optimal for `κ⁺`
  have hgm : 0 < gap κm a := by
    obtain ⟨b, hba, hbu⟩ := Incognita.P015.exists_ne_eq_iSup (f := fun c ↦ (ν c)[id])
      (sub_pos.1 ha)
    refine hgap (b' := b) ?_
    rw [hκma, hκm b hba]
    exact hPmu.trans_eq hbu.symm
  have hgp (b : α) (hb : b ≠ a) : 0 < gap κp b := by
    refine hgap (b' := a) ?_
    rw [hκpa, hκp b hb]
    exact (le_ciSup (f := fun c ↦ (ν c)[id]) (Finite.bddAbove_range _) b).trans_lt hPpu
  rw [← hκma] at hm hGm
  rw [← hκpa] at hp hGp
  obtain ⟨p, hp0, hle⟩ := exists_tendsto_measureReal_counts_le g hb ν κm κp a hκm hκp G
    (NNReal.coe_pos.2 hζ) hm hp hGm hGp
  obtain ⟨β, hβ⟩ := ((tendsto_order.1 hp0).2 (δ / 4) (by positivity)).exists
  -- consistency for the two alternatives
  set δc := 1 / (8 * (Fintype.card α : ℝ)) with hδc_def
  have hδc : 0 < δc := by positivity
  have hδcK : (Fintype.card α : ℝ) * δc ≤ 1 / 8 := by
    rw [hδc_def]
    exact le_of_eq (by field_simp)
  have hd4 : 0 < d / 4 := by positivity
  have hA := (tendsto_order.1 ((hc κm hκmF a hgm (d / 4) hd4).comp
    (tendsto_add_atTop_nat 2))).2 δc hδc
  have hB : ∀ᶠ ℓ in atTop, ∀ b, b ≠ a → (∫ ω, (pullCount IT.action b (g.t (ℓ + 2)) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit κp))) / (g.t (ℓ + 2) : ℝ) ^ (d / 4) < δc := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hba : b = a
    · exact .of_forall fun _ h ↦ absurd hba h
    · exact ((tendsto_order.1 ((hc κp hκpF b (hgp b hba) (d / 4) hd4).comp
        (tendsto_add_atTop_nat 2))).2 δc hδc).mono fun _ h _ ↦ h
  have hsmall : ∀ᶠ ℓ in atTop,
      Real.exp (2 * β) * Real.exp (-(d / 4 * Real.log (g.t (ℓ + 2)))) < δ / 4 := by
    have h1 : Tendsto (fun ℓ ↦ d / 4 * Real.log (g.t (ℓ + 2))) atTop atTop :=
      (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop hd4
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (Real.exp (2 * β))
    rw [mul_zero] at h2
    exact (tendsto_order.1 h2).2 (δ / 4) (by positivity)
  filter_upwards [hA, hB, hsmall, hC₀'.bound] with ℓ hAℓ hBℓ hsmallℓ hCℓ
  set M := g.t (ℓ + 2) with hM_def
  have hM : 0 < M := two_pos.trans_le (g.two_le_t (by omega))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hL : 0 < Real.log M := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  set P := trajMeasure π (Environment.bandit ν)
  -- the count at `t_{ℓ+1}` is `O(log t_{ℓ+2})` in probability (Markov's inequality)
  have hN : P.real {ω | C * Real.log M ≤ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)} ≤ δ / 4 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω ↦ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ))
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) (integrable_pullCount IT.measurable_action a _)
      (C * Real.log M)
    rw [Real.norm_of_nonneg hL.le] at hCℓ
    have hCC : C₀ * Real.log M = C * Real.log M * (δ / 4) := by
      rw [hC_def]
      field_simp
    exact le_of_mul_le_mul_left (hmk.trans (((le_abs_self _).trans hCℓ).trans_eq hCC))
      (by positivity)
  -- the wrong decisions on the batch `ℓ + 2` are rare
  have hE := (add_le_add
    (measureReal_le_two_mul_integral_pullCount_div π (Environment.bandit κm) a hM)
    (measureReal_compl_le_two_mul_sub_integral_pullCount_div π (Environment.bandit κp) a hM)).trans
    (two_mul_integral_pullCount_div_add_le_rpow_div π κm κp a hM hδc.le hδcK
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).1 hAℓ).le
      fun b hba ↦ ((div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).1 (hBℓ b hba)).le)
  have hs : c * Real.log M * ((k + ζ : ℝ≥0) + ζ) + C * Real.log M * (ζ + ζ) + 2 * β =
      (1 - d / 2) * Real.log M + 2 * β := by
    have h1 : c * k = 1 - d := by rw [hd_def]; ring
    rw [NNReal.coe_add]
    linear_combination Real.log M * h1 + Real.log M * hζd
  have hexp : Real.exp ((1 - d / 2) * Real.log M + 2 * β) * ((M : ℝ) ^ (d / 4) / M / 2) =
      Real.exp (2 * β) * Real.exp (-(d / 4 * Real.log M)) / 2 := by
    have h1 : (M : ℝ) ^ (d / 4) / M = Real.exp (Real.log M * (d / 4) - Real.log M) := by
      rw [Real.exp_sub, Real.exp_log hMpos, Real.rpow_def_of_pos hMpos]
    rw [h1, mul_div_assoc', ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hU := hle ℓ β (c * Real.log M) (C * Real.log M)
  rw [hs] at hU
  have h3 := (mul_le_mul_of_nonneg_left hE
    (Real.exp_pos ((1 - d / 2) * Real.log M + 2 * β)).le).trans_eq hexp
  have h4 : 0 < Real.exp (2 * β) * Real.exp (-(d / 4 * Real.log M)) := by positivity
  refine (measureReal_mono (s₂ := {ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ c * Real.log M ∧
    (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ C * Real.log M} ∪
      {ω | C * Real.log M ≤ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)}) fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · rcases le_total (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) (C * Real.log M) with h | h
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr h
  · linarith

/-- [INC-P019, Theorem `thm:lower`(i)] Let `F` be a class, `g` a grid, and `π` a learner batched on
`g` and consistent at the batch ends of `g` on `F`. Let `ν` be an instance of elements of `F` and
`a` a sub-optimal arm such that `(ν_a, m⋆)` is regular in `F`. If
`E_{ν,π}[N_a(t_{ℓ+1})] = O(log t_{ℓ+2})` as `ℓ → ∞`, then
`liminf_ℓ E_{ν,π}[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`. The hypothesis `K ≥ 2` is not used: it follows
from the existence of a sub-optimal arm. -/
theorem lower_liminf
    {F : Set (Measure ℝ)} (hF : IsLawClass F) {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (g : Grid (Fintype.card α)) (π : Algorithm Unit α ℝ) (hb : IsBatched π g)
    (hc : IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F))) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α} (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hlog : (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun ℓ ↦ Real.log (g.t (ℓ + 2))) :
    (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
      liminf (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop := by
  refine le_of_forall_lt fun x hx ↦ ?_
  -- `x < x' < y < 1 / 𝒦_a`: the count is at least `y log t_{ℓ+2}` with probability `≥ x' / y`
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  obtain ⟨x', hxx', hx'y⟩ := exists_between hxy
  have hytop : y ≠ ∞ := hy.ne_top
  have hx'top : x' ≠ ∞ := hx'y.ne_top
  have hr : x'.toReal < y.toReal := (ENNReal.toReal_lt_toReal hx'top hytop).2 hx'y
  have hy0 : 0 < y.toReal := ENNReal.toReal_nonneg.trans_lt hr
  have hyK : y.toReal * (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id])).toReal < 1 := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_one]
    refine (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hytop hreg.dInf_ne_top)
      ENNReal.one_ne_top).2 ?_
    rw [mul_comm]
    exact ENNReal.mul_lt_of_lt_div' (by rwa [one_div])
  have hev := eventually_measureReal_count_le hF g hb hc ν hν ha hreg hlog hy0.le hyK
    (δ := 1 - x'.toReal / y.toReal) (sub_pos.2 ((div_lt_one hy0).2 hr))
  refine hxx'.trans_le (le_liminf_of_le (by isBoundedDefault) (hev.mono fun ℓ hℓ ↦ ?_))
  have hL : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  rw [← ENNReal.ofReal_toReal hx'top]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hL).2 ?_)
  set P := trajMeasure π (Environment.bandit ν)
  set z := y.toReal * Real.log (g.t (ℓ + 2)) with hz
  have hm : MeasurableSet {ω : ℕ → Round Unit α ℝ | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ z} :=
    measurableSet_le (measurable_from_top.comp (measurable_pullCount IT.measurable_action a _))
      measurable_const
  have h1 : x'.toReal / y.toReal ≤ P.real {ω | z ≤ (pullCount IT.action a (g.t ℓ) ω : ℝ)} := by
    have h2 := probReal_compl_eq_one_sub (μ := P) hm
    have h3 : P.real {ω | (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ z}ᶜ ≤
        P.real {ω | z ≤ (pullCount IT.action a (g.t ℓ) ω : ℝ)} :=
      measureReal_mono fun ω hω ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        exact hω.le
    linarith
  calc x'.toReal * Real.log (g.t (ℓ + 2)) = z * (x'.toReal / y.toReal) := by
        rw [hz]
        field_simp
    _ ≤ z * P.real {ω | z ≤ (pullCount IT.action a (g.t ℓ) ω : ℝ)} := by gcongr
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        (integrable_pullCount IT.measurable_action a _) z

/-- [INC-P019, Theorem `thm:lower`(ii)] Let `F` be a class, `g` a grid, and `π` a learner batched on
`g` and consistent at the batch ends of `g` on `F`. Let `ν` be an instance of elements of `F` and
`a` a sub-optimal arm such that `(ν_a, m⋆)` is regular in `F`. If `g` has bounded ratios, then
`limsup_ℓ E_{ν,π}[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`: otherwise the counts are logarithmic, and (i)
applies. -/
theorem lower_limsup
    {F : Set (Measure ℝ)} (hF : IsLawClass F) {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (g : Grid (Fintype.card α)) (π : Algorithm Unit α ℝ) (hb : IsBatched π g)
    (hc : IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F))) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α} (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) :
    (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
      limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop := by
  by_contra! hlt
  obtain ⟨C, hC, hC'⟩ := exists_between hlt
  obtain ⟨X, hX⟩ := hratio
  refine (lower_liminf hF hK g π hb hc ν hν ha hreg ?_).not_gt
    ((liminf_le_limsup).trans_lt hlt)
  -- the counts are logarithmic
  have h1 := (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hC)
  refine Asymptotics.IsBigO.of_bound (C.toReal * X) ?_
  filter_upwards [h1, (tendsto_add_atTop_nat 3).eventually hX] with ℓ hℓ hXℓ
  have hL2 : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  have hL3 : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (ℓ := ℓ + 3) (by omega)
  have h2 : Real.log (g.t (ℓ + 3)) ≤ X * Real.log (g.t (ℓ + 2)) :=
    (g.logEnd_succ_eq (j := ℓ + 2) (by omega)).trans_le (mul_le_mul_of_nonneg_right hXℓ hL2.le)
  have h3 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hC'.ne_top).1 hℓ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg hL2.le]
  calc _ ≤ C.toReal * Real.log (g.t (ℓ + 3)) := ((div_lt_iff₀ hL3).1 h3).le
    _ ≤ C.toReal * (X * Real.log (g.t (ℓ + 2))) := by gcongr
    _ = _ := by ring

end Incognita.P019
