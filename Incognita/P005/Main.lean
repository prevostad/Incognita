/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.LowerDeviation
public import Incognita.P005.TermA
public import Incognita.P005.TermB

/-! # P005, Theorem `thm:main`(i): the finite-time bound on the pulls of a suboptimal arm

Proof of the frozen statement `Incognita.Statements.P005.klucbKurt_pullCount_le` ([INC-P005,
Theorem `thm:main`(i)]), as in the paper: the constants `(δ, J, η)` of `thm:deviation`(ii) at
`(ν_a, m⋆, ε)` (`kinf_lower_deviation`) give `C_a(ε) = 2J / (e^{2η²} - 1)`, chosen before the arms;
in LML's array model, almost surely `N_a(T) ≤ 1 + A + B ≤ 1 + A + n_T(ε) + C`
(`klucbKurt_decomp`, `klucbKurt_termB`), and `E[A] ≤ 3/2`, `E[C] ≤ C_a(ε)` (`klucbKurt_termA`,
`klucbKurt_termC`); the expected count is the same under `trajMeasure` (LMLExplore's
`Learning.IsAlgEnvSeq.lintegral_pullCount_eq_arrayMeasure`). The second inequality is the bound on
`n_T(ε)` of `lem:termB`.
-/

@[expose] public section

open MeasureTheory Finset Real Learning Bandits Bandits.ArrayModel

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- The term `C = #{s ≥ 1 : 𝒦(P̂_{a,s}, μ) + ε ≤ K}` of `lem:termB` is a measurable function on
the array space: a sum of indicators of measurable events (`lem:index`(i), through
`measurable_dInf_empirical_range`). -/
lemma measurable_encard_dInf_add_le {α : Type*} {κ : ℝ} (hκ : 1 < κ)
    (a : α) (μ ε : ℝ) (K : ℝ≥0∞) :
    Measurable fun ω : ProbSpace α ℝ ↦ (({s : ℕ | 1 ≤ s ∧
      LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l a)) μ + ENNReal.ofReal ε ≤
          K}.encard : ℕ∞) : ℝ≥0∞) := by
  set d : ℕ → ProbSpace α ℝ → ℝ≥0∞ := fun s ω ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
    ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l a)) μ
  set E : ℕ → Set (ProbSpace α ℝ) := fun s ↦ {ω | 1 ≤ s ∧ d s ω + ENNReal.ofReal ε ≤ K}
  have hpt : (fun ω : ProbSpace α ℝ ↦ ((({s : ℕ | 1 ≤ s ∧ d s ω + ENNReal.ofReal ε ≤ K}.encard :
      ℕ∞)) : ℝ≥0∞)) = fun ω ↦ ∑' s, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := funext fun ω ↦ by
    rw [← ENNReal.tsum_set_one, _root_.tsum_subtype _ (fun _ ↦ (1 : ℝ≥0∞))]
    congr 1
  refine hpt.symm ▸ Measurable.tsum fun s ↦ measurable_const.indicator ?_
  by_cases hs : 1 ≤ s
  · have hd : Measurable (d s) :=
      (measurable_dInf_empirical_range hκ hs μ).comp
        (show Measurable fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l a by fun_prop)
    have hEs : E s = {ω | d s ω + ENNReal.ofReal ε ≤ K} := by ext ω; simp [E, hs]
    rw [hEs]
    exact measurableSet_le (hd.add_const _) measurable_const
  · have hEs : E s = ∅ := by ext ω; simp [E, hs]
    rw [hEs]
    exact MeasurableSet.empty

/-- [INC-P005, Theorem `thm:main`(i)] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm,
`𝒦_a = 𝒦(ν_a, m⋆)` and `ε ∈ (0, 𝒦_a)`. There is a constant `C_a(ε) ∈ [0, ∞)`, depending only on
`ν_a`, `m⋆`, `ε` and `κ`, such that for every `T ≥ 3` `KL-UCB-Kurt` satisfies, with
`k_ε = 𝒦_a - ε`, `L_T = log T + 2 log log T + 1` and
`n_T(ε) = max {n ≥ 0 : n (𝒦_a - ε) ≤ g(T, n)}`,
`E N_a(T) ≤ n_T(ε) + 5/2 + C_a(ε)
  ≤ (L_T + 2 log (1 + 2 (L_T + 2 log (4/k_ε))/k_ε))/k_ε + 5/2 + C_a(ε)`.
As in the paper, with `C_a(ε) = 2J / (e^{2η²} - 1)` for the `(δ, J, η)` of `kinf_lower_deviation`
at `(ν_a, m⋆, ε)`; the optimal arm of `lem:decomp` and `lem:termA` is LML's `bestArm ν`. -/
theorem klucbKurt_pullCount_le.{u} {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {m : ℝ} (hm : ∫ x, id x ∂P < m) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε < (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type u) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α] (ν : ProbabilityTheory.Kernel α ℝ)
        [ProbabilityTheory.IsMarkovKernel ν],
        ν ∈ Incognita.StochasticBandits.productClass
            (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ) →
        ∀ a : α, ν a = P → (⨆ b, ∫ x, id x ∂(ν b)) = m →
        ∀ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsKLUCBKurt κ alg →
        ∀ T : ℕ, 3 ≤ T →
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤
            (sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε) ≤
                Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) + 5 / 2 + C ∧
          ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε) ≤
                Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℝ) + 5 / 2 + C ≤
            (Real.log T + 2 * Real.log (Real.log T) + 1 +
                2 * Real.log (1 + 2 * (Real.log T + 2 * Real.log (Real.log T) + 1 +
                  2 * Real.log (4 / ((LMLExplore.Bandits.dInf
                    (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε))) /
                  ((LMLExplore.Bandits.dInf
                    (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε))) /
              ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) P m).toReal - ε) + 5 / 2 + C := by
  obtain ⟨δ, hδ, J, η, hη, hdev⟩ := kinf_lower_deviation.{u} hκ hP m ε hε
  set C : ℝ := 2 * J / (exp (2 * η ^ 2) - 1) with hC
  have hE1 : 1 < exp (2 * η ^ 2) := one_lt_exp_iff.2 (by positivity)
  have hC0 : 0 ≤ C := div_nonneg (by positivity) (sub_pos.2 hE1).le
  refine ⟨C, hC0, fun α _ _ _ _ _ ν _ hν a hνa hmstar alg halg T hT ↦ ?_⟩
  subst hνa hmstar
  have : StandardBorelSpace α := inferInstance
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  have ha : 0 < Bandits.gap ν a := by rw [Bandits.gap]; linarith
  set nT : ℕ := sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) m).toReal
    - ε) ≤ klucbKurtThreshold T n}
  obtain ⟨hB, hnT, -⟩ := klucbKurt_termB hκ hν ha hε hεK
  -- the pointwise bound `N_a(T) ≤ 1 + A + n_T + C`, almost surely in the array model
  set A : ProbSpace α ℝ → ℝ≥0∞ := fun ω ↦ ((((Ico (Fintype.card α) T).filter fun t ↦
    klucbKurtIndex κ t (hist alg ω t) (bestArm ν) < (m : EReal)).card : ℕ) : ℝ≥0∞)
  set Cs : ProbSpace α ℝ → ℝ≥0∞ := fun ω ↦ (({s : ℕ | 1 ≤ s ∧
    LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l a)) (m - δ) + ENNReal.ofReal ε ≤
        LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) m}.encard : ℕ∞) : ℝ≥0∞)
  have hae : ∀ᵐ ω ∂(arrayMeasure ν),
      (pullCount (action alg) a T ω : ℝ≥0∞) ≤ 1 + A ω + (nT : ℝ≥0∞) + Cs ω := by
    filter_upwards [klucbKurt_decomp hκ hν ha gap_bestArm hδ hT halg] with ω hω
    have h1 := hB δ hδ T hT ω
    have h2 : ((pullCount (action alg) a T ω : ℕ) : ℕ∞) ≤
        1 + ((((Ico (Fintype.card α) T).filter fun t ↦
          klucbKurtIndex κ t (hist alg ω t) (bestArm ν) < (m : EReal)).card : ℕ) : ℕ∞) +
          ((nT : ℕ∞) + {s : ℕ | 1 ≤ s ∧
            LMLExplore.Bandits.dInf (kurtosisLaws κ)
              ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (ω.2 l a)) (m - δ) +
                ENNReal.ofReal ε ≤ LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) m}.encard) := by
      refine (Nat.cast_le.2 hω).trans ?_
      push_cast
      gcongr
    have h3 := ENat.toENNReal_le.2 h2
    simp only [ENat.toENNReal_add, ENat.toENNReal_one, ENat.toENNReal_coe] at h3
    simpa only [A, Cs, add_assoc] using h3
  have hA : ∫⁻ ω, A ω ∂(arrayMeasure ν) ≤ 3 / 2 := klucbKurt_termA hκ hν gap_bestArm hT halg
  have hCs : ∫⁻ ω, Cs ω ∂(arrayMeasure ν) ≤ ENNReal.ofReal C :=
    klucbKurt_termC hκ hν ha hε hεK hδ hη hdev
  have hCs_meas : Measurable Cs := measurable_encard_dInf_add_le hκ a (m - δ) ε _
  have hlint : ∫⁻ ω, (pullCount (action alg) a T ω : ℝ≥0∞) ∂(arrayMeasure ν) ≤
      ENNReal.ofReal ((nT : ℝ) + 5 / 2 + C) := by
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_add_right' _ hCs_meas.aemeasurable,
      lintegral_add_right' _ aemeasurable_const, lintegral_add_left' aemeasurable_const,
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one,
      ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast]
    have h52 : (1 : ℝ≥0∞) + 3 / 2 = ENNReal.ofReal (5 / 2) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    calc 1 + ∫⁻ ω, A ω ∂(arrayMeasure ν) + (nT : ℝ≥0∞) + ∫⁻ ω, Cs ω ∂(arrayMeasure ν)
        ≤ 1 + 3 / 2 + (nT : ℝ≥0∞) + ENNReal.ofReal C := by gcongr
      _ = _ := by rw [h52]; ring
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  refine ⟨?_, ?_⟩
  · have hlint_traj : ∫⁻ ω, (pullCount IT.action a T ω : ℝ≥0∞)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ ENNReal.ofReal ((nT : ℝ) + 5 / 2 + C) := by
      rwa [hseq.lintegral_pullCount_eq_arrayMeasure alg ν a T]
    refine (LMLExplore.integral_pullCount_le_toReal hseq.measurable_action hlint_traj
      ENNReal.ofReal_ne_top).trans_eq ?_
    exact ENNReal.toReal_ofReal (by positivity)
  · have h := (hnT T hT).2
    linarith

/-- [INC-P005, proof of Theorem `thm:main`(ii), first claim, real form] Let `κ > 1`, `ν ∈ 𝓗_κ^α`
and `a` a suboptimal arm. For every real `c > 1/𝒦_a`, eventually `E N_a(T) ≤ c log T` under
`KL-UCB-Kurt`: with `1/𝒦_a < c' < c` and `ε ∈ (0, 𝒦_a)` such that `1/(𝒦_a - ε) < c'`, (i) and the
`limsup` of `n_T(ε)` (`lem:termB`) give `E N_a(T) ≤ c' log T + 5/2 + C_a(ε)`. -/
lemma eventually_integral_pullCount_le_mul_log {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ) {a : α} (ha : 0 < gap ν a)
    {alg : Algorithm Unit α ℝ} (halg : IsKLUCBKurt κ alg) {c : ℝ}
    (hc : 1 / (LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a)
      (⨆ b, ∫ x, id x ∂(ν b))).toReal < c) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        c * log T := by
  have : Fintype α := Fintype.ofFinite α
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  set K := (LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) m).toReal
  obtain ⟨hKpos, hKtop⟩ := kinf_best_mean_pos_lt_top hκ hν ha
  have hK : 0 < K := ENNReal.toReal_pos hKpos.ne' hKtop.ne
  have hK1 : 0 < 1 / K := one_div_pos.2 hK
  set c' := (1 / K + c) / 2
  have hc'1 : 1 / K < c' := by simp only [c']; linarith
  have hc'2 : c' < c := by simp only [c']; linarith
  have hc'0 : 0 < c' := hK1.trans hc'1
  have hKc : 1 / c' < K := (one_div_lt hc'0 hK).2 hc'1
  set ε := (K - 1 / c') / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεK : ε < K := by simp only [ε]; linarith [one_div_pos.2 hc'0]
  have hkε : 1 / (K - ε) < c' := by
    have h1 : 1 / c' < K - ε := by simp only [ε]; linarith
    exact (one_div_lt (by linarith) hc'0).2 h1
  have hm : ∫ x, id x ∂(ν a) < m := by
    have h := ha
    rw [gap] at h
    exact sub_pos.1 h
  obtain ⟨C, -, hC⟩ := klucbKurt_pullCount_le hκ (hν a) hm hε hεK
  have hnT := (klucbKurt_termB hκ hν ha hε hεK).2.2 c' hkε
  have hlog : ∀ᶠ T : ℕ in Filter.atTop, (5 / 2 + C) / (c - c') ≤ log T :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hnT, hlog, Filter.eventually_ge_atTop 3] with T hT1 hT2 hT3
  have h := (hC α ν hν a rfl rfl alg halg T hT3).1
  have h2 : 5 / 2 + C ≤ c * log T - c' * log T := by
    rw [← sub_mul]
    rwa [div_le_iff₀ (by linarith), mul_comm] at hT2
  linarith

/-- [INC-P005, Theorem `thm:main`(ii)] Let `κ > 1`, `ν ∈ 𝓗_κ^α` and `a` a suboptimal arm. Then
`KL-UCB-Kurt` satisfies `limsup_{T → ∞} E N_a(T) / log T ≤ 1 / 𝒦_a`, with `𝒦_a = 𝒦(ν_a, m⋆)`, hence
`limsup_{T → ∞} R_T / log T ≤ C⋆(ν) = ∑_{b : Δ_b > 0} Δ_b / 𝒦(ν_b, m⋆)`.
As in the paper: the first claim is `eventually_integral_pullCount_le_mul_log` (`𝒦_a` is positive
and finite, `kinf_best_mean_pos_lt_top`); for the second, with `S = ∑_b Δ_b / 𝒦_b < c`, each
suboptimal arm gets the constant `1/𝒦_b + θ`, `θ = (c - S)/(∑_b Δ_b + 1)`, and
`R_T = ∑_b Δ_b E N_b(T)` (LML's `integral_regret_le_of_forall_integral_pullCount_le`). -/
theorem klucbKurt_limsup {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsKLUCBKurt κ alg) :
    (∀ c : ℝ, (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
        (⨆ b, ∫ x, id x ∂(ν b)))⁻¹ < ENNReal.ofReal c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤ c * Real.log T) ∧
    ∀ c : ℝ, (∑ b ∈ Finset.univ.filter (fun b ↦ 0 < Bandits.gap ν b),
        ENNReal.ofReal (Bandits.gap ν b) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν b)
            (⨆ b', ∫ x, id x ∂(ν b'))) < ENNReal.ofReal c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤ c * Real.log T := by
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  set Kb : α → ℝ := fun b ↦ (LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν b) m).toReal
  have hKb : ∀ b, 0 < gap ν b →
      LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν b) m = ENNReal.ofReal (Kb b) ∧ 0 < Kb b :=
    fun b hb ↦ by
      obtain ⟨h0, htop⟩ := kinf_best_mean_pos_lt_top hκ hν hb
      exact ⟨(ENNReal.ofReal_toReal htop.ne).symm, ENNReal.toReal_pos h0.ne' htop.ne⟩
  -- the first claim, from the real form
  have hfirst : ∀ b, 0 < gap ν b → ∀ c : ℝ, 1 / Kb b < c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ∫ ω, (pullCount IT.action b T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
          c * log T :=
    fun b hb c hc ↦ eventually_integral_pullCount_le_mul_log hκ hν hb halg hc
  refine ⟨fun c hc ↦ hfirst a ha c ?_, fun c hc ↦ ?_⟩
  · obtain ⟨hKa, hKa0⟩ := hKb a ha
    rw [hKa, ← ENNReal.ofReal_inv_of_pos hKa0, ENNReal.ofReal_lt_ofReal_iff'] at hc
    rw [one_div]
    exact hc.1
  -- the second claim
  set S : ℝ := ∑ b, gap ν b / Kb b
  have hS : (∑ b ∈ Finset.univ.filter (fun b ↦ 0 < gap ν b),
      ENNReal.ofReal (gap ν b) / LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν b) m) =
      ENNReal.ofReal S := by
    have hterm : ∀ b ∈ Finset.univ.filter (fun b ↦ 0 < gap ν b),
        ENNReal.ofReal (gap ν b) / LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν b) m =
          ENNReal.ofReal (gap ν b / Kb b) := fun b hb ↦ by
      obtain ⟨hK, hK0⟩ := hKb b (mem_filter.1 hb).2
      rw [hK, ENNReal.ofReal_div_of_pos hK0]
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun b hb ↦
      div_nonneg (mem_filter.1 hb).2.le (hKb b (mem_filter.1 hb).2).2.le]
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb
    · rfl
    · rw [le_antisymm (not_lt.1 hb) gap_nonneg, zero_div]
  rw [hS, ENNReal.ofReal_lt_ofReal_iff'] at hc
  set G : ℝ := ∑ b, gap ν b
  have hG : 0 ≤ G := sum_nonneg fun b _ ↦ gap_nonneg
  set θ : ℝ := (c - S) / (G + 1)
  have hθ : 0 < θ := div_pos (by linarith [hc.1]) (by linarith)
  have hθG : θ * G ≤ c - S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [hc.1]
  have hall : ∀ᶠ T : ℕ in Filter.atTop, ∀ b, gap ν b ≠ 0 →
      ∫ ω, (pullCount IT.action b T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        (1 / Kb b + θ) * log T := by
    refine Filter.eventually_all.2 fun b ↦ ?_
    by_cases hb : 0 < gap ν b
    · exact (hfirst b hb _ (by linarith)).mono fun T hT _ ↦ hT
    · exact Filter.Eventually.of_forall fun T h ↦
        absurd (le_antisymm (not_lt.1 hb) gap_nonneg) h
  filter_upwards [hall, Filter.eventually_ge_atTop 1] with T hT hT1
  have hlogT : 0 ≤ log T := log_nonneg (by exact_mod_cast hT1)
  refine (integral_regret_le_of_forall_integral_pullCount_le IT.measurable_action hT).trans ?_
  have heq : ∑ b, gap ν b * ((1 / Kb b + θ) * log T) = (S + θ * G) * log T := by
    simp only [S, G, add_mul, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by linarith) hlogT

end Incognita.P005
