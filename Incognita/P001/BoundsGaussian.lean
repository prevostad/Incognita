/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.MinimaxConstants

/-! # P001, `thm:bounds`: the non-asymptotic Gaussian lower bound

The proof of the frozen statement `Incognita.Statements.P001.bounds_gaussian`: for `K ≥ 2` arms and
`T ≥ 2u⋆(K - 1)`, the minimax regret over the unit-variance Gaussian laws with means in `[0, 1]` is
at least `κ λ_K √((K - 1) T)` [INC-P001, Theorem `thm:bounds`, proof of the lower bound, Steps 1–5].

Fix a learner. Put one good arm `J`, uniform on the arms, with law `𝒩(δ, 1)`, and the others
`𝒩(0, 1)`; `D = δ² / 2` is the relative entropy between the two laws. The probability of finding the
good arm at round `t` is controlled by the information gathered on each arm (data processing for
the binary relative entropy, [INC-P001, cite:GMS19-Lemma1]): the mixture over the position of the
laws of the run is compared with the mixture of the run without good arm, which gives
`kl(1/K, P(A_t = J)) ≤ D t / K` and then `P(A_t ≠ J) ≥ λ_K e^{-D t / (K - 1)}`. Summing over the
rounds and choosing `δ = √(2u⋆(K - 1) / T)` gives the bound.

## Main statements

* `klDiv_map_history_action_le`: the relative entropy between the laws of the history of the
  first `t` rounds together with the action of round `t`, under two bandits that differ at the arm
  `j` only, is at most `E[N_j(t)] KL(κ j ‖ κ' j)`.
* `klBer_le_search` [INC-P001, proof of `thm:bounds`, Steps 1–2]: with one good arm at a uniform
  position, `kl(1/K, P(A_t = J)) ≤ D t / K`.
* `lambdaK_mul_exp_le_one_sub` [Step 3]: the inversion of the binary relative entropy,
  `P(A_t ≠ J) ≥ λ_K e^{-D t / (K - 1)}`.
* `Incognita.P001.bounds_gaussian` [INC-P001, Theorem `thm:bounds`, the Gaussian bound].

The paper averages the inequalities of Step 1 over the position with the joint convexity of `kl`;
the proof here applies the data processing inequality once to the joint laws of the position and of
the run (the mixtures), whose relative entropy is the average of those of Step 1 (chain rule).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Finset Real
open LMLExplore LMLExplore.Bandits Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P001

section Search

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The relative entropy between the laws of the history of the first `t` rounds, the observation
and the action of round `t`, for one learner run against two bandits `κ`, `κ'` that agree outside
the arm `j`, is at most `E_κ[N_j(t)] KL(κ j ‖ κ' j)`: the action of round `t` is drawn from the same
policy under both bandits, and the history follows the divergence decomposition. -/
lemma klDiv_map_history_action_le [Finite α] [DecidableEq α] (alg : Algorithm Unit α ℝ)
    (κ κ' : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel κ'] {j : α}
    (hκ : ∀ a ≠ j, κ a = κ' a) (t : ℕ) :
    klDiv ((trajMeasure alg (Environment.bandit κ)).map fun ω ↦
        ((history IT.obs IT.action IT.feedback t ω, IT.obs t ω), IT.action t ω))
      ((trajMeasure alg (Environment.bandit κ')).map fun ω ↦
        ((history IT.obs IT.action IT.feedback t ω, IT.obs t ω), IT.action t ω)) ≤
      (∫⁻ ω, (pullCount IT.action j t ω : ℝ≥0∞) ∂(trajMeasure alg (Environment.bandit κ))) *
        klDiv (κ j) (κ' j) := by
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit κ)
  have h' := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit κ')
  rw [(h.hasCondDistrib_action t).map_eq, (h'.hasCondDistrib_action t).map_eq,
    klDiv_compProd_left, ← h.klDiv_map_history_eq_lintegral_pullCount_mul h' hκ t]
  have hm : Measurable fun x : Hist Unit α ℝ t ↦ (x, ()) := measurable_id.prodMk measurable_const
  have e (P : Measure (ℕ → Round Unit α ℝ)) :
      P.map (fun ω ↦ (history IT.obs IT.action IT.feedback t ω, IT.obs t ω)) =
        (P.map (history IT.obs IT.action IT.feedback t)).map fun x ↦ (x, ()) := by
    rw [Measure.map_map hm (h.measurable_history t)]
    rfl
  rw [e, e]
  exact klDiv_map_le _ _ hm

/-- **Search for one good arm** [INC-P001, proof of `thm:bounds`, Steps 1–2]. Let `ν₀` be a
bandit and, for each arm `j`, `ν j` a bandit that agrees with `ν₀` outside `j`, with
`KL(ν₀ j ‖ ν j j) ≤ D`. Then for every round `t`, the probability `p̄` that the action of round `t`
is the arm `J`, for `J` uniform and the instance `ν J`, satisfies `kl(1/K, p̄) ≤ D t / K`.

The proof compares the joint laws of `(J, history, action)` with and without good arm: the first
coordinates have the same uniform law, so the relative entropy is the average over `j` of the
relative entropies of Step 1 (chain rule), at most `(D / K) ∑_j E_{ν₀}[N_j(t)] = D t / K`, and the
event `{A_t = J}` has probability `1/K` without good arm and `p̄` with it (data processing). -/
lemma klBer_le_search [Fintype α] [Nonempty α] (alg : Algorithm Unit α ℝ) (ν₀ : Kernel α ℝ)
    [IsMarkovKernel ν₀] (ν : α → Kernel α ℝ) [∀ j, IsMarkovKernel (ν j)]
    (hν : ∀ j, ∀ a ≠ j, ν₀ a = ν j a) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ j, klDiv (ν₀ j) (ν j j) ≤ ENNReal.ofReal D) (t : ℕ) :
    klBer (Fintype.card α : ℝ)⁻¹
        ((∑ j, (trajMeasure alg (Environment.bandit (ν j))).real (IT.action t ⁻¹' {j})) /
          Fintype.card α) ≤
      ENNReal.ofReal (D * t / Fintype.card α) := by
  classical
  set K := Fintype.card α with hK_def
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by simp [K, Fintype.card_ne_zero]
  have h₀ := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν₀)
  set P₀ := trajMeasure alg (Environment.bandit ν₀)
  set P : α → Measure (ℕ → Round Unit α ℝ) := fun j ↦ trajMeasure alg (Environment.bandit (ν j))
  set f : (ℕ → Round Unit α ℝ) → (Hist Unit α ℝ t × Unit) × α := fun ω ↦
    ((history IT.obs IT.action IT.feedback t ω, IT.obs t ω), IT.action t ω) with hf_def
  have hf : Measurable f :=
    ((h₀.measurable_history t).prodMk (h₀.measurable_obs t)).prodMk (h₀.measurable_action t)
  set U : Measure α := uniformOn Set.univ
  have hU (j : α) : U {j} = (K : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ, Measure.count_singleton, one_div]
  set η : Kernel α ((Hist Unit α ℝ t × Unit) × α) := Kernel.ofFunOfCountable fun j ↦ (P j).map f
  set μ₀ := U ⊗ₘ Kernel.const α (P₀.map f)
  set μ₁ := U ⊗ₘ η
  -- the event `{A_t = J}` and its probabilities
  set E : Set (α × ((Hist Unit α ℝ t × Unit) × α)) := {p | p.2.2 = p.1}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd.snd measurable_fst
  have hpre (j : α) : f ⁻¹' (Prod.mk j ⁻¹' E) = IT.action t ⁻¹' {j} := by
    ext ω
    simp [E, f]
  have hmeas (Q : Measure (ℕ → Round Unit α ℝ)) (j : α) :
      Q.map f (Prod.mk j ⁻¹' E) = Q (IT.action t ⁻¹' {j}) := by
    rw [Measure.map_apply hf (measurable_prodMk_left hE), hpre]
  have hμ₀E : μ₀ E = (K : ℝ≥0∞)⁻¹ := by
    rw [Measure.compProd_apply hE, lintegral_fintype]
    simp_rw [Kernel.const_apply, hmeas, hU, ← Finset.sum_mul]
    rw [sum_measure_preimage_singleton _ fun j _ ↦ h₀.measurable_action t
      (measurableSet_singleton j)]
    simp
  have hμ₁E : μ₁ E = (∑ j, P j (IT.action t ⁻¹' {j})) * (K : ℝ≥0∞)⁻¹ := by
    rw [Measure.compProd_apply hE, lintegral_fintype]
    simp_rw [η, Kernel.ofFunOfCountable_apply, hmeas, hU, ← Finset.sum_mul]
  -- the relative entropy between the two mixtures
  have hKL : klDiv μ₀ μ₁ ≤ ENNReal.ofReal (D * t / K) := by
    rw [klDiv_compProd_right_eq_lintegral, lintegral_fintype]
    simp_rw [Kernel.const_apply, η, Kernel.ofFunOfCountable_apply, hU]
    calc ∑ j, klDiv (P₀.map f) ((P j).map f) * (K : ℝ≥0∞)⁻¹
        ≤ ∑ j, (∫⁻ ω, (pullCount IT.action j t ω : ℝ≥0∞) ∂P₀) * ENNReal.ofReal D *
            (K : ℝ≥0∞)⁻¹ := by
          gcongr with j
          exact (klDiv_map_history_action_le alg ν₀ (ν j) (hν j) t).trans
            (mul_le_mul_right (hD j) _)
      _ = (∫⁻ ω, ∑ j, (pullCount IT.action j t ω : ℝ≥0∞) ∂P₀) * ENNReal.ofReal D *
            (K : ℝ≥0∞)⁻¹ := by
          have hN (j : α) : Measurable fun ω ↦ (pullCount IT.action j t ω : ℝ≥0∞) :=
            measurable_from_nat.comp (measurable_pullCount h₀.measurable_action j t)
          rw [← Finset.sum_mul, ← Finset.sum_mul, lintegral_finsetSum _ fun j _ ↦ hN j]
      _ = ENNReal.ofReal (D * t / K) := by
          simp_rw [← Nat.cast_sum, sum_pullCount]
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_div_of_pos (by positivity),
            ENNReal.ofReal_mul hD0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv,
            mul_comm (t : ℝ≥0∞)]
  have hreal₀ : μ₀.real E = (K : ℝ)⁻¹ := by
    rw [measureReal_def, hμ₀E, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hreal₁ : μ₁.real E = (∑ j, (P j).real (IT.action t ⁻¹' {j})) / K := by
    rw [measureReal_def, hμ₁E, ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ _,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
    rfl
  rw [← hreal₀, ← hreal₁]
  exact (klBer_measureReal_le_klDiv hE).trans hKL

end Search

/-- **Inversion of the binary relative entropy** [INC-P001, proof of `thm:bounds`, Step 3]: for
`K ≥ 2`, `p ∈ [0, 1]` and `c ≥ 0`, if `kl(1/K, p) ≤ c / K` then
`1 - p ≥ λ_K e^{-c / (K - 1)}`. It uses `kl(q, p) ≥ (1 - q) log (1 / (1 - p)) - h(q)`. -/
lemma lambdaK_mul_exp_le_one_sub {K : ℕ} (hK : 2 ≤ K) {p c : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hc : 0 ≤ c) (h : klBer (K : ℝ)⁻¹ p ≤ ENNReal.ofReal (c / K)) :
    lambdaK K * exp (-c / (K - 1)) ≤ 1 - p := by
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set q : ℝ := (K : ℝ)⁻¹ with hq_def
  have hq0 : 0 < q := inv_pos.2 hK0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hK1
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0.le, hq1.le⟩
  have hfin : klBer q p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨h0, h1⟩ := (klBer_ne_top_iff hqI hp).1 hfin
  have hp0 : 0 < p := lt_of_le_of_ne hp.1 fun e ↦ hq0.ne' (h0 e.symm)
  have hp1 : p < 1 := lt_of_le_of_ne hp.2 fun e ↦ hq1.ne (h1 e)
  have hreal : klBerReal q p ≤ c / K := by
    rw [klBer_eq_ofReal_klBerReal hqI hp hfin] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hKq : (K : ℝ) * q = 1 := mul_inv_cancel₀ hK0.ne'
  have hLp : log p ≤ 0 := log_nonpos hp0.le hp1.le
  rw [klBerReal_eq_neg_binEntropy_sub hp0.ne' hp1.ne] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal hK0.le
  rw [mul_div_cancel₀ _ hK0.ne'] at hmul
  have key : -(c + K * binEntropy q) ≤ (K - 1) * log (1 - p) := by
    linear_combination hmul + hLp + (log p - log (1 - p)) * hKq
  rw [lambdaK, one_div, ← hq_def, ← exp_add, ← exp_log (by linarith : (0 : ℝ) < 1 - p),
    exp_le_exp, ← add_div, div_le_iff₀ (by linarith : (0 : ℝ) < K - 1)]
  linarith

/-- The expected regret on a bandit whose gaps are `0` at the arm `j` and `δ` elsewhere is
`δ ∑_{s < T} P(A_s ≠ j)`. -/
lemma integral_regret_eq_of_gap {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → α}
    (hA : ∀ s, Measurable (A s)) {ν : Kernel α ℝ} {j : α} {δ : ℝ}
    (hgap : ∀ a, gap ν a = if a = j then 0 else δ) (T : ℕ) :
    ∫ ω, regret ν A T ω ∂P = δ * ∑ s ∈ range T, (1 - P.real (A s ⁻¹' {j})) := by
  have hs (s : ℕ) : MeasurableSet (A s ⁻¹' {j}) := hA s (measurableSet_singleton j)
  have hind (s : ℕ) (ω : Ω) : gap ν (A s ω) = (A s ⁻¹' {j})ᶜ.indicator (fun _ ↦ δ) ω := by
    by_cases h : A s ω = j <;> simp [hgap, h, Set.indicator]
  simp_rw [regret_eq_sum_gap, hind]
  rw [integral_finsetSum _ fun s _ ↦ (integrable_const δ).indicator (hs s).compl, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator_const _ (hs s).compl, probReal_compl_eq_one_sub (hs s), smul_eq_mul,
    mul_comm]

/-- A sum of a nonincreasing geometric sequence bounds the integral from below:
`∑_{s < T} e^{-c s} ≥ (1 - e^{-c T}) / c` for `c > 0`. -/
lemma one_sub_exp_div_le_sum_exp {c : ℝ} (hc : 0 < c) (T : ℕ) :
    (1 - exp (-(c * T))) / c ≤ ∑ s ∈ range T, exp (-(c * s)) := by
  have hr1 : exp (-c) < 1 := exp_lt_one_iff.2 (by linarith)
  have hr0 : 1 - exp (-c) ≤ c := by linarith [add_one_le_exp (-c)]
  have hpow (n : ℕ) : exp (-(c * n)) = exp (-c) ^ n := by
    rw [← exp_nat_mul]; ring_nf
  simp_rw [hpow]
  rw [geom_sum_eq hr1.ne,
    show (exp (-c) ^ T - 1) / (exp (-c) - 1) = (1 - exp (-c) ^ T) / (1 - exp (-c)) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  have hT : exp (-c) ^ T ≤ 1 := pow_le_one₀ (exp_pos _).le hr1.le
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) hr0

/-- [INC-P001, Theorem `thm:bounds`, the Gaussian bound] For every `K ≥ 2` and every
`T ≥ 2u⋆(K - 1)`, the minimax regret over the unit-variance Gaussian laws with means in
`[0, 1]` satisfies `R⋆_K(T) ≥ κ λ_K √((K - 1) T)`.

Proof of the paper (Steps 1–5): fix a learner, put the good arm `j` with mean
`δ = √(2u⋆(K - 1) / T) ≤ 1` at a uniform position, the other arms with mean `0`; the average over
`j` of the expected regrets is `δ ∑_{s < T} P(A_s ≠ J) ≥ δ λ_K ∑_{s < T} e^{-u⋆ s / T}`
(`klBer_le_search`, `lambdaK_mul_exp_le_one_sub`), which is at least `κ λ_K √((K - 1) T)`
(`one_sub_exp_div_le_sum_exp` and `kappa_eq`); some position `j` does as well as the average. -/
theorem bounds_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (T : ℕ)
    (hT : 2 * Incognita.StochasticBandits.uStar * ((Fintype.card α : ℝ) - 1) ≤ T) :
    ENNReal.ofReal (Incognita.StochasticBandits.kappa *
        Incognita.StochasticBandits.lambdaK (Fintype.card α) *
        Real.sqrt (((Fintype.card α : ℝ) - 1) * T)) ≤
      Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass
          fun _ : α ↦ {Q | ∃ m ∈ Set.Icc (0 : ℝ) 1, Q = ProbabilityTheory.gaussianReal m 1}) T := by
  classical
  set K := Fintype.card α with hK_def
  have hK2 : 2 ≤ K := Fintype.one_lt_card
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) ≤ K - 1 := by linarith
  have hu := uStar_pos
  set u := uStar
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by nlinarith) hT
  set δ := √(2 * u * (K - 1) / T) with hδ_def
  have hδ0 : 0 ≤ δ := sqrt_nonneg _
  have hδsq : δ ^ 2 = 2 * u * (K - 1) / T := sq_sqrt (by positivity)
  have hδ1 : δ ≤ 1 := by
    rw [hδ_def, sqrt_le_one]
    exact (div_le_one hTpos).2 hT
  set D := δ ^ 2 / 2 with hD_def
  -- the instances: the good arm `j` has mean `δ`, the others `0`
  set m : α → α → ℝ := fun j a ↦ if a = j then δ else 0 with hm_def
  set ν : α → Kernel α ℝ := fun j ↦ gaussianBandit (m j) 1 with hν_def
  set ν₀ : Kernel α ℝ := gaussianBandit (fun _ ↦ 0) 1 with hν₀_def
  have hmem (j : α) : ν j ∈ productClass
      fun _ : α ↦ {Q | ∃ m ∈ Set.Icc (0 : ℝ) 1, Q = ProbabilityTheory.gaussianReal m 1} :=
    gaussianBandit_mem (m j) 1 fun a ↦ by
      simp only [hm_def]
      split_ifs <;> constructor <;> linarith
  have hgap (j a : α) : gap (ν j) a = if a = j then 0 else δ := by
    have hmean (b : α) : (ν j b)[id] = m j b := by
      simp [hν_def, integral_id_gaussianReal]
    have hsup : (⨆ i, (ν j i)[id]) = δ := by
      simp_rw [hmean]
      refine le_antisymm (ciSup_le fun i ↦ ?_)
        (le_ciSup_of_le (Set.finite_range _).bddAbove j (by simp [hm_def]))
      simp only [hm_def]
      split_ifs <;> linarith
    rw [gap, hsup, hmean]
    simp only [hm_def]
    split_ifs <;> ring
  refine le_iInf fun alg ↦ ?_
  set P : α → Measure (ℕ → Round Unit α ℝ) := fun j ↦ trajMeasure alg (Environment.bandit (ν j))
    with hP_def
  set p : ℕ → ℝ := fun s ↦ (∑ j, (P j).real (IT.action s ⁻¹' {j})) / K with hp_def
  -- Steps 1–3: the probability of not finding the good arm at round `s`
  have hstep (s : ℕ) : lambdaK K * exp (-(u / T * s)) ≤ 1 - p s := by
    have hsearch := klBer_le_search alg ν₀ ν (fun j a ha ↦ by simp [hν₀_def, hν_def, hm_def, ha])
      (D := D) (by positivity) (fun j ↦ by
        simp only [hν₀_def, hν_def, gaussianBandit_apply, hm_def, ↓reduceIte]
        rw [klDiv_gaussianReal_gaussianReal_same_var one_ne_zero, hD_def]
        norm_num) s
    have hpI : p s ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hK0).2 ?_⟩
      calc ∑ j, (P j).real (IT.action s ⁻¹' {j}) ≤ ∑ _j : α, (1 : ℝ) :=
            sum_le_sum fun j _ ↦ measureReal_le_one
        _ = K := by simp [hK_def]
    have := lambdaK_mul_exp_le_one_sub hK2 hpI (c := D * s) (by positivity) hsearch
    have hK1' : (K : ℝ) - 1 ≠ 0 := by linarith
    convert this using 4
    rw [hD_def, hδsq]
    field_simp
  -- Step 4: the average over the position of the expected regrets
  set R : α → ℝ := fun j ↦ ∫ ω, regret (ν j) IT.action T ω ∂(P j) with hR_def
  have hR (j : α) : R j = δ * ∑ s ∈ range T, (1 - (P j).real (IT.action s ⁻¹' {j})) :=
    integral_regret_eq_of_gap IT.measurable_action (hgap j) T
  have havg : ∑ j, R j = K * (δ * ∑ s ∈ range T, (1 - p s)) := by
    simp_rw [hR, ← mul_sum]
    rw [sum_comm, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hp_def, ← hK_def]
    field_simp
  -- Step 5: the sum over the rounds and the choice of `δ`
  have hsum : lambdaK K * ((1 - exp (-u)) / (u / T)) ≤ ∑ s ∈ range T, (1 - p s) := by
    calc lambdaK K * ((1 - exp (-u)) / (u / T))
        = lambdaK K * ((1 - exp (-(u / T * T))) / (u / T)) := by
          rw [div_mul_cancel₀ _ hTpos.ne']
      _ ≤ lambdaK K * ∑ s ∈ range T, exp (-(u / T * s)) := by
          gcongr
          · exact (lambdaK_pos K).le
          · exact one_sub_exp_div_le_sum_exp (by positivity) T
      _ ≤ ∑ s ∈ range T, (1 - p s) := by
          rw [mul_sum]
          exact sum_le_sum fun s _ ↦ hstep s
  have e1 : √2 / √u * √((K - 1) * T) = √(2 * (K - 1) * T / u) := by
    rw [show 2 * (K - 1) * T / u = 2 / u * ((K - 1) * T) by ring,
      sqrt_mul (x := 2 / u) (by positivity), sqrt_div' _ hu.le]
  have e2 : δ * (T / u) = √(2 * (K - 1) * T / u) := by
    rw [hδ_def, ← sqrt_sq (by positivity : 0 ≤ (T : ℝ) / u), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hid : kappa * lambdaK K * √((K - 1) * T) =
      δ * (lambdaK K * ((1 - exp (-u)) / (u / T))) := by
    rw [kappa_eq]
    calc √2 * (1 - exp (-u)) / √u * lambdaK K * √((K - 1) * T)
        = (1 - exp (-u)) * lambdaK K * (√2 / √u * √((K - 1) * T)) := by ring
      _ = (1 - exp (-u)) * lambdaK K * (δ * (T / u)) := by rw [e1, e2]
      _ = δ * (lambdaK K * ((1 - exp (-u)) / (u / T))) := by
          field_simp
  have hbound : ∑ _j : α, kappa * lambdaK K * √((K - 1) * T) ≤ ∑ j, R j := by
    rw [sum_const, card_univ, nsmul_eq_mul, havg, hid]
    gcongr
  -- some position does as well as the average
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le univ_nonempty hbound
  exact le_iSup₂_of_le (ν j) (hmem j) (le_iSup_of_le inferInstance (ENNReal.ofReal_le_ofReal hj))

end Incognita.P001
