/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PrepareCount

/-! # P014, `lem:prep-path` and `thm:dichotomy`(ii): the bound on the counts of Prepare

Proofs of the frozen statements, with exactly their types (up to the names of unused binders):

* `prepare_count_le`: [INC-P014, Lemma `lem:prep-path`];
* `dichotomy_upper_prepare`: [INC-P014, Theorem `thm:dichotomy`(ii)], for the learner `Prepare`,
  with its consistency;
* `dichotomy_upper`: [INC-P014, Theorem `thm:dichotomy`(ii)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Asymptotics
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P014

namespace Prepare

/-- The expectation of a weighted sum of indicators. -/
private lemma integral_sum_indicator {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {S : ℕ → Set Ω} (hS : ∀ i, MeasurableSet (S i)) (b : ℕ → ℝ)
    (s : Finset ℕ) :
    Integrable (fun ω ↦ ∑ i ∈ s, (S i).indicator 1 ω * b i) Q ∧
      ∫ ω, ∑ i ∈ s, (S i).indicator 1 ω * b i ∂Q = ∑ i ∈ s, Q.real (S i) * b i := by
  have h (i : ℕ) : Integrable (fun ω ↦ (S i).indicator (1 : Ω → ℝ) ω * b i) Q :=
    ((integrable_const (1 : ℝ)).indicator (hS i)).mul_const _
  refine ⟨integrable_finsetSum _ fun i _ ↦ h i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ h i]
  exact sum_congr rfl fun i _ ↦ by rw [integral_mul_const, integral_indicator_one (hS i)]

/-- `C e^(-c L^(1/4)) ≤ C' / (1 + L)²` for `L ≥ 0`. -/
private lemma mul_exp_neg_le_div_sq {C c L : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hL : 0 ≤ L) :
    C * Real.exp (-(c * L ^ (1 / 4 : ℝ))) ≤
      C * (2 + 2 * (((8 : ℕ) : ℝ) / (c * Real.exp 1)) ^ 8) / (1 + L) ^ 2 := by
  have h := rpow_mul_exp_neg_mul_le (s := L ^ (1 / 4 : ℝ)) (c := c) (p := (8 : ℕ))
    (Real.rpow_nonneg hL _) hc (by norm_num)
  have h1 : (L ^ (1 / 4 : ℝ)) ^ 8 = L ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL, ← Real.rpow_natCast]
    norm_num
  rw [Real.rpow_natCast, Real.rpow_natCast, h1] at h
  have h2 : Real.exp (-(c * L ^ (1 / 4 : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h3 := Real.exp_pos (-(c * L ^ (1 / 4 : ℝ)))
  rw [le_div_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith [mul_nonneg h3.le (sq_nonneg (1 - L))]

/-- [INC-P014, proof of Lemma `lem:prep-path`, Step 5] The summation by parts: for
`u_i = 2 γ_i ψ_i` and weights `p_i ≤ C / γ_{i+1}²`, the sum of the `p_i (u_{i+1} - u_i)` is at most
a weighted sum of the increments of `ψ`, with the weights `4 C / γ_{i+1}`, plus a constant. -/
private lemma sum_mul_speed_sub_le {ψ γ p : ℕ → ℝ} {C : ℝ} {i₁ : ℕ} (hC : 0 ≤ C)
    (hψ : MonotoneOn ψ (Set.Ici i₁)) (hγ : MonotoneOn γ (Set.Ici i₁)) (hψ0 : ∀ i, i₁ ≤ i → 0 < ψ i)
    (hγ1 : ∀ i, i₁ ≤ i → 1 ≤ γ i) (hp : ∀ i, i₁ ≤ i → p i ≤ C / γ (i + 1) ^ 2) (ℓ : ℕ) :
    ∑ i ∈ Finset.Ico i₁ ℓ, p i * (2 * (γ (i + 1) * ψ (i + 1)) - 2 * (γ i * ψ i)) ≤
      4 * C * ∑ i ∈ Finset.Ico i₁ ℓ, (γ (i + 1))⁻¹ * (ψ (i + 1) - ψ i) +
        2 * C * (ψ i₁ / γ i₁) := by
  have hv (i : ℕ) (hi : i₁ ≤ i) : 0 ≤ ψ i / γ i :=
    div_nonneg (hψ0 i hi).le (zero_le_one.trans (hγ1 i hi))
  rcases Nat.lt_or_ge ℓ i₁ with h | h
  · rw [Ico_eq_empty (by omega), sum_empty, sum_empty]
    have := hv i₁ le_rfl
    positivity
  have h1 : ∑ i ∈ Finset.Ico i₁ ℓ, (ψ (i + 1) / γ (i + 1) - ψ i / γ i) ≥ -(ψ i₁ / γ i₁) := by
    rw [sum_Ico_sub (fun i ↦ ψ i / γ i) h]
    linarith [hv ℓ h]
  have h2 : ∀ i ∈ Finset.Ico i₁ ℓ, p i * (2 * (γ (i + 1) * ψ (i + 1)) - 2 * (γ i * ψ i)) ≤
      4 * C * ((γ (i + 1))⁻¹ * (ψ (i + 1) - ψ i)) -
        2 * C * (ψ (i + 1) / γ (i + 1) - ψ i / γ i) := by
    intro i hi
    have hi := (mem_Ico.mp hi).1
    have h3 := hψ0 i hi
    have h4 := hγ1 i hi
    have h5 := hγ1 (i + 1) (by omega)
    have h6 := hψ hi (Set.mem_Ici.mpr (by omega)) i.le_succ
    have h7 := hγ hi (Set.mem_Ici.mpr (by omega)) i.le_succ
    have h8 : γ i * ψ i ≤ γ (i + 1) * ψ (i + 1) := mul_le_mul h7 h6 h3.le (by linarith)
    have hγ0 : 0 < γ i := by linarith
    have hγ0' : 0 < γ (i + 1) := by linarith
    refine (mul_le_mul_of_nonneg_right (hp i hi) (by linarith)).trans (sub_nonneg.mp ?_)
    have h9 : 4 * C * ((γ (i + 1))⁻¹ * (ψ (i + 1) - ψ i)) -
        2 * C * (ψ (i + 1) / γ (i + 1) - ψ i / γ i) -
          C / γ (i + 1) ^ 2 * (2 * (γ (i + 1) * ψ (i + 1)) - 2 * (γ i * ψ i)) =
        2 * C * (ψ i / γ i) * (1 - γ i / γ (i + 1)) ^ 2 := by
      field_simp
      ring
    rw [h9]
    have := hv i hi
    positivity
  refine (sum_le_sum h2).trans ?_
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  nlinarith

end Prepare

/-- **Bound on the count** [INC-P014, Lemma `lem:prep-path`]: `Prepare.pullCount_le_add_sum` with
the bound of the requests of `Prepare.request_le` when the estimates are right, and the net
otherwise. `W_ℓ` is a constant, plus the batches of the played arm, the margins, and the increments
of `2 γ_i ψ_i` at the ranks from which a wrong estimate remains. -/
theorem prepare_count_le {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) (e : Fin (Fintype.card α) ≃ α)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hfol : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) :
    ∃ W : ℕ → (ℕ → Round Unit α ℝ) → ℝ,
      (∀ ℓ, Integrable (W ℓ) (trajMeasure alg (Environment.bandit ν))) ∧ (∀ ℓ ω, 0 ≤ W ℓ ω) ∧
      (fun ℓ ↦ ∫ ω, W ℓ ω ∂(trajMeasure alg (Environment.bandit ν))) =o[atTop] ψ ∧
      ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ ℓ, k₀ ≤ ℓ →
        (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤
          max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
              {j | k₀ < j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) + W ℓ ω := by
  obtain ⟨C₁, hC₁, hlead⟩ := prepare_leader_rare hK g hplan hk₀ hfit hP ν hν ⟨a, ha⟩
  obtain ⟨C₂, c₂, hC₂, hc₂, hwrong⟩ :=
    prepare_wrong_estimates_rare hK g hplan hk₀ hfit hP ν hν ha rfl rfl
  replace hlead := hlead e alg hb hfol
  replace hwrong := hwrong e alg hb hfol
  subst hP
  have hk := P000.toReal_dInf_pos hν ha
  have hΔ := (TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩).1
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  set Q := trajMeasure alg (Environment.bandit ν)
  have hmono : Monotone (Prepare.gridInput g ψ γ k₀).t := g.strictMono.monotone
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.mp (((Prepare.eventually_mul_le_net Fintype.card_pos hfit
    (show 0 ≤ 4 / (3 * k) by positivity)).and (eventually_ge_atTop (k₀ + 2))).and
      (g.tendsto_logEnd_atTop.eventually_ge_atTop 1))
  have hik : k₀ + 2 ≤ i₁ := (hi₁ i₁ le_rfl).1.2
  have hψm : MonotoneOn ψ (Set.Ici i₁) :=
    hplan.monotoneOn_horizon.mono (Set.Ici_subset_Ici.mpr (by omega))
  have hγm : MonotoneOn γ (Set.Ici i₁) :=
    hplan.monotoneOn_speed.mono (Set.Ici_subset_Ici.mpr (by omega))
  have hψ1 {i : ℕ} (hi : i₁ ≤ i + 1) : 1 ≤ ψ i :=
    (hi₁ (i + 1) hi).2.trans (hfit.log_le_horizon i (by omega))
  have hγ1 {i : ℕ} (hi : i₁ ≤ i) : 1 ≤ γ i := hplan.one_le_speed i (by omega)
  have hψtop : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop k₀] with ℓ hℓ using hfit.log_le_horizon ℓ hℓ
  -- the events
  let G : ℕ → Set (ℕ → Round Unit α ℝ) := fun ℓ ↦ {ω | ∃ j, ℓ ≤ j ∧
    ((Prepare.gridInput g ψ γ k₀).kinfHat e j (IT.hist (g.t j) ω) a = ⊤ ∨
      ψ j ^ (-(1 / 3 : ℝ)) * k / 4 <
        |((Prepare.gridInput g ψ γ k₀).kinfHat e j (IT.hist (g.t j) ω) a).toReal - k|)}
  let S : ℕ → Set (ℕ → Round Unit α ℝ) := fun i ↦
    {ω | (Prepare.gridInput g ψ γ k₀).played e i (IT.hist (g.t i) ω) = a}
  have hSm (i : ℕ) : MeasurableSet (S i) := measurableSet_eq_fun
    ((Prepare.Input.measurable_played _ e i).comp (IT.measurable_hist _)) measurable_const
  have hGm (ℓ : ℕ) : MeasurableSet (G ℓ) := by
    have h (j : ℕ) : Measurable fun ω : ℕ → Round Unit α ℝ ↦
        (Prepare.gridInput g ψ γ k₀).kinfHat e j (IT.hist (g.t j) ω) a :=
      (Prepare.Input.measurable_kinfHat _ e j a).comp (IT.measurable_hist _)
    have h' : G ℓ = ⋃ j, ⋃ (_ : ℓ ≤ j), ({ω | (Prepare.gridInput g ψ γ k₀).kinfHat e j
        (IT.hist (g.t j) ω) a = ⊤} ∪ {ω | ψ j ^ (-(1 / 3 : ℝ)) * k / 4 <
          |((Prepare.gridInput g ψ γ k₀).kinfHat e j (IT.hist (g.t j) ω) a).toReal - k|}) := by
      ext ω
      simp [G]
    rw [h']
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      (measurableSet_eq_fun (h j) measurable_const).union (measurableSet_lt measurable_const
        ((h j).ennreal_toReal.sub_const k).abs)
  -- the remainder
  set u : ℕ → ℝ := fun i ↦ 2 * (γ i * ψ i) with hu
  set w : ℕ → ℝ := fun i ↦ ψ i ^ (-(1 / 3 : ℝ)) with hw
  set μ : ℕ → ℝ := fun ℓ ↦ w i₁ * ψ i₁ + ∑ i ∈ Finset.Ico i₁ ℓ, w i * (ψ (i + 1) - ψ i) with hμ
  have hum : MonotoneOn u (Set.Ici i₁) := fun i hi j hj hij ↦
    mul_le_mul_of_nonneg_left (mul_le_mul (hγm hi hj hij) (hψm hi hj hij)
      (zero_le_one.trans (hψ1 (Nat.le_succ_of_le hi))) (zero_le_one.trans (hγ1 hj))) zero_le_two
  have hw0 {i : ℕ} (hi : i₁ ≤ i) : 0 ≤ w i :=
    Real.rpow_nonneg (by linarith [hψ1 (i := i) (by omega)]) _
  have hψ' {i : ℕ} (hi : i₁ ≤ i) : 0 ≤ ψ (i + 1) - ψ i :=
    sub_nonneg.mpr (hψm hi (Set.mem_Ici.mpr (by omega)) i.le_succ)
  have hu' {i : ℕ} (hi : i₁ ≤ i) : 0 ≤ u (i + 1) - u i :=
    sub_nonneg.mpr (hum hi (Set.mem_Ici.mpr (by omega)) i.le_succ)
  have hB (i : ℕ) : 0 ≤ (g.t (i + 1) : ℝ) - g.t i := sub_nonneg.mpr (g.t_le_t i.le_succ)
  have hψi₁ := hψ1 (i := i₁) (by omega)
  have hμ0 (ℓ : ℕ) : 0 ≤ μ ℓ := add_nonneg (mul_nonneg (hw0 le_rfl) (by linarith))
    (sum_nonneg fun i hi ↦ mul_nonneg (hw0 (mem_Ico.mp hi).1) (hψ' (mem_Ico.mp hi).1))
  have hu0 : 0 ≤ u i₁ := by have := hγ1 le_rfl; positivity
  have hind (s : Set (ℕ → Round Unit α ℝ)) (ω : ℕ → Round Unit α ℝ) :
      0 ≤ s.indicator (1 : (ℕ → Round Unit α ℝ) → ℝ) ω :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hX (ℓ : ℕ) := Prepare.integral_sum_indicator (Q := Q) hSm
    (fun i ↦ (g.t (i + 1) : ℝ) - g.t i) (Finset.Ico i₁ ℓ)
  have hZ (ℓ : ℕ) := Prepare.integral_sum_indicator (Q := Q) (fun i ↦ hGm (i - 1))
    (fun i ↦ u (i + 1) - u i) (Finset.Ico i₁ ℓ)
  have hX0 (ℓ : ℕ) (ω : ℕ → Round Unit α ℝ) : 0 ≤ ∑ i ∈ Finset.Ico i₁ ℓ,
      (S i).indicator 1 ω * ((g.t (i + 1) : ℝ) - g.t i) :=
    sum_nonneg fun i _ ↦ mul_nonneg (hind _ _) (hB i)
  have hZ0 (ℓ : ℕ) (ω : ℕ → Round Unit α ℝ) : 0 ≤ ∑ i ∈ Finset.Ico i₁ ℓ,
      (G (i - 1)).indicator 1 ω * (u (i + 1) - u i) :=
    sum_nonneg fun i hi ↦ mul_nonneg (hind _ _) (hu' (mem_Ico.mp hi).1)
  refine ⟨fun ℓ ω ↦ (g.t i₁ + 1 + u i₁ + 2 / k * μ ℓ) +
    ∑ i ∈ Finset.Ico i₁ ℓ, (S i).indicator 1 ω * ((g.t (i + 1) : ℝ) - g.t i) +
    ∑ i ∈ Finset.Ico i₁ ℓ, (G (i - 1)).indicator 1 ω * (u (i + 1) - u i),
    fun ℓ ↦ ((integrable_const _).add (hX ℓ).1).add (hZ ℓ).1, fun ℓ ω ↦ ?_, ?_, ?_⟩
  · have := hμ0 ℓ
    have := hX0 ℓ ω
    have := hZ0 ℓ ω
    positivity
  · -- the expectation of the remainder
    have hI (ℓ : ℕ) : ∫ ω, ((g.t i₁ + 1 + u i₁ + 2 / k * μ ℓ) +
        ∑ i ∈ Finset.Ico i₁ ℓ, (S i).indicator 1 ω * ((g.t (i + 1) : ℝ) - g.t i) +
        ∑ i ∈ Finset.Ico i₁ ℓ, (G (i - 1)).indicator 1 ω * (u (i + 1) - u i)) ∂Q =
        (g.t i₁ + 1 + u i₁ + 2 / k * μ ℓ) +
          ∑ i ∈ Finset.Ico i₁ ℓ, Q.real (S i) * ((g.t (i + 1) : ℝ) - g.t i) +
          ∑ i ∈ Finset.Ico i₁ ℓ, Q.real (G (i - 1)) * (u (i + 1) - u i) := by
      have h1 := integral_add ((integrable_const (μ := Q) (g.t i₁ + 1 + u i₁ + 2 / k * μ ℓ)).add
        (hX ℓ).1) (hZ ℓ).1
      have h2 := integral_add (integrable_const (μ := Q) (g.t i₁ + 1 + u i₁ + 2 / k * μ ℓ)) (hX ℓ).1
      rw [integral_const, probReal_univ, one_smul, (hX ℓ).2] at h2
      rw [(hZ ℓ).2] at h1
      exact h1.trans (congrArg (· + _) h2)
    simp only [hI]
    have hconst (x : ℝ) : (fun _ : ℕ ↦ x) =o[atTop] ψ :=
      isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hψtop))
    have hle {f b : ℕ → ℝ} (h0 : ∀ ℓ, 0 ≤ f ℓ) (h : ∀ ℓ, f ℓ ≤ b ℓ) (hb : b =o[atTop] ψ) :
        f =o[atTop] ψ :=
      (IsBigO.of_norm_le fun ℓ ↦ (Real.norm_of_nonneg (h0 ℓ)).trans_le (h ℓ)).trans_isLittleO hb
    refine ((((hconst _).add (((hconst _).add (Prepare.isLittleO_sum_mul_sub hψm hψtop
      ((tendsto_rpow_neg_atTop (by norm_num)).comp hψtop))).const_mul_left _)).add
        (hle (fun ℓ ↦ sum_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg (hB i)) (fun ℓ ↦ ?_)
          (hconst (C₁ * (1 / (minGap ν / 3))))))).add
        (hle (fun ℓ ↦ sum_nonneg fun i hi ↦ mul_nonneg measureReal_nonneg
          (hu' (mem_Ico.mp hi).1)) (fun ℓ ↦ Prepare.sum_mul_speed_sub_le (C := C₂ * (2 + 2 *
            (((8 : ℕ) : ℝ) / (c₂ * Real.exp 1)) ^ 8)) (by positivity) hψm hγm
            (fun i hi ↦ zero_lt_one.trans_le (hψ1 (by omega))) (fun i hi ↦ hγ1 hi)
            (fun i hi ↦ ?_) ℓ)
          (((Prepare.isLittleO_sum_mul_sub hψm hψtop (tendsto_inv_atTop_zero.comp
            (hfit.tendsto_speed.comp (tendsto_add_atTop_nat 1)))).const_mul_left _).add
              (hconst _)))
    · -- the played arm
      have h1 : ∑ i ∈ Finset.Ico i₁ ℓ, Q.real (S i) * ((g.t (i + 1) : ℝ) - g.t i) ≤
          ∑ i ∈ Finset.Ico i₁ ℓ, C₁ * (((g.t (i + 1) : ℝ) - g.t (i + 1 - 1)) *
            (g.t (i + 1) : ℝ) ^ (-(1 + minGap ν / 3))) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi := (mem_Ico.mp hi).1
        rw [Nat.add_sub_cancel, mul_left_comm, mul_comm (Q.real _)]
        refine mul_le_mul_of_nonneg_left (le_trans (measureReal_mono fun ω hω ↦ ?_)
          (hlead i (by omega)).1) (hB i)
        have hω' : (Prepare.gridInput g ψ γ k₀).played e i (IT.hist (g.t i) ω) = a := hω
        exact ha.trans_eq (congrArg (gap ν) hω').symm
      refine h1.trans ?_
      rw [← mul_sum, sum_Ico_add' (fun i ↦ ((g.t i : ℝ) - g.t (i - 1)) *
        (g.t i : ℝ) ^ (-(1 + minGap ν / 3))) i₁ ℓ 1]
      refine mul_le_mul_of_nonneg_left (((sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico
        (by omega) le_rfl) fun i _ _ ↦ ?_).trans (g.sum_mul_rpow_le (by positivity) _)).trans
          (g.rpow_neg_div_le (by positivity))) hC₁.le
      exact mul_nonneg (sub_nonneg.mpr (g.t_le_t (Nat.sub_le i 1))) (by positivity)
    · -- the wrong estimates
      have h1 := g.logEnd_nonneg (i - 1)
      have h2 := hfit.speed_le (i + 1) (by omega)
      rw [show max (i + 1 - 2) 1 = i - 1 by omega] at h2
      have h3 := hγ1 (i := i + 1) (by omega)
      refine (hwrong (i - 1) (by omega)).trans ((Prepare.mul_exp_neg_le_div_sq hC₂.le hc₂
        h1).trans ?_)
      unfold Grid.logEnd
      gcongr
  · -- along a run
    filter_upwards [hfol, ae_feedback_mem_Icc (alg := alg) hν] with ω hω hY ℓ hℓ
    set m := max (ψ ℓ / k) (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
      {j | k₀ < j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)}))
    have hm0 : 0 ≤ m :=
      (div_nonneg (hplan.horizon_pos ℓ (by omega)).le hk.le).trans (le_max_left _ _)
    have h1 := hμ0 ℓ
    have h2 := hX0 ℓ ω
    have h3 := hZ0 ℓ ω
    set Z := ∑ i ∈ Finset.Ico i₁ ℓ, (G (i - 1)).indicator 1 ω * (u (i + 1) - u i) with hZd
    have h4 : 0 ≤ 2 / k * μ ℓ := by positivity
    rcases Nat.lt_or_ge ℓ i₁ with h | h
    · have h5 : (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ g.t i₁ :=
        (Nat.cast_le.mpr (pullCount_le _ _ _)).trans (g.t_le_t h.le)
      linarith
    have h5 := Prepare.pullCount_le_add_sum (P := Prepare.gridInput g ψ γ k₀) (a := a) hω hmono
      (show k₀ ≤ i₁ by omega) (M := m + 1 + u i₁ + 2 / k * μ ℓ + Z) (by positivity) h
      fun i hi hiℓ _ ↦ ?_
    · have h6 : ((Prepare.gridInput g ψ γ k₀).t i₁ : ℝ) = g.t i₁ := rfl
      rw [h6] at h5
      refine h5.trans (le_of_eq ?_)
      change _ + _ + ∑ i ∈ Finset.Ico i₁ ℓ,
        (S i).indicator 1 ω * ((g.t (i + 1) : ℝ) - g.t i) = _
      ring
    -- the requests
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    have hψj := hψ1 hi
    have hψj1 := hψ1 (i := j + 1) (by omega)
    have hψj2 := hψ1 (i := j + 2) (by omega)
    have hγj := hγ1 (i := j + 2) (by omega)
    by_cases hG : ω ∈ G j
    · -- a wrong estimate costs at most the net
      have h6 := Prepare.mul_sub_le_sum (w := fun i ↦ (G (i - 1)).indicator 1 ω) hum hi hiℓ
        (fun i _ ↦ hind _ _) (x := 1) fun i' _ hi' ↦ by
          obtain ⟨j', hj', hbad⟩ := hG
          rw [Set.indicator_of_mem (show ω ∈ G (i' - 1) from ⟨j', by omega, hbad⟩), Pi.one_apply]
      have h7 : ((Prepare.gridInput g ψ γ k₀).net (Fintype.card α) (j + 2) : ℝ) ≤ u (j + 2) :=
        Prepare.net_le_two_mul (P := Prepare.gridInput g ψ γ k₀)
          (one_le_mul_of_one_le_of_one_le hγj hψj2)
      have h8 : ((Prepare.gridInput g ψ γ k₀).request e (j + 1) (IT.hist (g.t (j + 1)) ω) a : ℝ) ≤
          (Prepare.gridInput g ψ γ k₀).net (Fintype.card α) (j + 2) :=
        Nat.cast_le.mpr (Prepare.Input.request_le_net _ _)
      refine h8.trans (h7.trans ?_)
      rw [one_mul] at h6
      linarith
    have hgood (i : ℕ) (hi : j ≤ i) :
        (Prepare.gridInput g ψ γ k₀).kinfHat e i (IT.hist (g.t i) ω) a ≠ ⊤ ∧
          |((Prepare.gridInput g ψ γ k₀).kinfHat e i (IT.hist (g.t i) ω) a).toReal - k| ≤
            ψ i ^ (-(1 / 3 : ℝ)) / 4 * k := by
      by_contra hcon
      refine hG ⟨i, hi, ?_⟩
      by_contra! h'
      exact hcon ⟨h'.1, h'.2.trans_eq (by ring)⟩
    have hV : ψ (j + 1) ≤
        3 / 4 * k * (Prepare.gridInput g ψ γ k₀).net (Fintype.card α) (j + 1) := by
      have h6 := mul_le_mul_of_nonneg_left (hi₁ (j + 1) hi).1.1.1
        (show 0 ≤ 3 / 4 * k by positivity)
      refine le_of_eq_of_le ?_ h6
      field_simp
    rcases Prepare.request_le (P := Prepare.gridInput g ψ γ k₀) hω hmono hY
      (show k₀ ≤ j by omega) hψj (hplan.monotoneOn_horizon (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) j.le_succ) (by linarith : 0 ≤ ψ (j + 2)) hk hV
      (fun i hi ↦ hgood i (by omega)) with h6 | ⟨hh, h6⟩
    · -- the main term and the margin
      refine h6.trans ?_
      have h7 : ψ (j + 2) / k ≤ m := (div_le_div_of_nonneg_right (hψm (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr h) (by omega)) hk.le).trans (le_max_left _ _)
      have h8 : w (j + 1) * ψ (j + 2) ≤ μ ℓ := by
        have hanti {i' : ℕ} (h1 : i₁ ≤ i') (h2 : i' ≤ j + 1) : w (j + 1) ≤ w i' :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hψ1 (i := i') (by omega)])
            (hψm h1 hi h2) (by norm_num)
        have h9 := Prepare.mul_sub_le_sum (w := w) hψm hi hiℓ (fun i hi ↦ hw0 hi)
          fun i' h1 h2 ↦ hanti h1 h2
        have h10 := mul_le_mul_of_nonneg_right (hanti le_rfl hi) (zero_le_one.trans hψi₁)
        rw [mul_sub] at h9
        rw [hμ]
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 / k by positivity)
      change ψ (j + 2) / k + 2 / k * (w (j + 1) * ψ (j + 2)) + 1 ≤ _
      linarith
    · -- the net of a hurried end
      have h7 : ((Prepare.gridInput g ψ γ k₀).hurriedNet (Fintype.card α) (j + 2) : ℝ) ≤
          2 * (γ (j + 2) * Real.log (g.t (j + 2 + 1))) :=
        Prepare.hurriedNet_le_two_mul (P := Prepare.gridInput g ψ γ k₀)
          (one_le_mul_of_one_le_of_one_le hγj (hi₁ (j + 2 + 1) (by omega)).2)
      have h8 : 2 * γ (j + 2) * Real.log (g.t (j + 2 + 1)) ≤ m := by
        have hfin : {j | k₀ < j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)}.Finite :=
          (Set.finite_Iic ℓ).subset (by rintro i ⟨-, hi, -⟩; exact hi)
        refine le_trans (le_csSup (hfin.image _).bddAbove (Set.mem_image_of_mem
            (fun j ↦ 2 * γ j * Real.log (g.t (j + 1)))
              (show j + 2 ∈ {j | k₀ < j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)} from
                ⟨by omega, by omega, hh⟩))) (le_max_right _ _)
      refine (Nat.cast_le.mpr h6).trans (h7.trans ?_)
      linarith

/-- **Two ways to prepare a batch, the learner `Prepare`** [INC-P014, Theorem `thm:dichotomy`(ii)
and the two sentences on its learner]: the expectation of the bound of `prepare_count_le`, divided
by the maximum, which is at least `ψ_ℓ / 𝒦_a`. -/
theorem dichotomy_upper_prepare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) (hfit : g.PlanFits ψ γ 1) :
    (∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
      ∀ c > (1 : ℝ), ∀ᶠ ℓ in atTop,
        (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν))) /
          max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
              {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) < c) ∧
    ((∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
      ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
        max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
          (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
            {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) ≤ C * (g.t ℓ : ℝ) ^ p) →
      IsConsistentAtBatchEnds (prepare e g ψ γ) g (unitBandits α)) := by
  have hbound (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (a : α)
      (ha : 0 < gap ν a) (c : ℝ) (hc : 1 < c) : ∀ᶠ ℓ in atTop,
        0 < max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
          (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
            {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) ∧
        ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν)) <
        c * max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
          (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
            {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) := by
    obtain ⟨W, hW, -, hWo, hN⟩ := prepare_count_le hK g hplan le_rfl hfit rfl ν hν ha e
      (prepare e g ψ γ) (isBatched_prepare e g ψ γ) (ae_follows_prepare e g ψ γ ν)
    have hk := P000.toReal_dInf_pos hν ha
    set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
    filter_upwards [hWo.def (show 0 < (c - 1) / (2 * k) from div_pos (by linarith) (by positivity)),
      eventually_ge_atTop 1] with ℓ hWℓ hℓ
    have hψ := hplan.horizon_pos ℓ hℓ
    have h1 := integral_mono_ae (integrable_pullCount IT.measurable_action a (g.t ℓ))
      ((integrable_const _).add (hW ℓ)) (hN.mono fun ω h ↦ h ℓ hℓ)
    set m := max (ψ ℓ / k) (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
      {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)}))
    have hm : ψ ℓ / k ≤ m := le_max_left _ _
    have hm0 : 0 < m := (div_pos hψ hk).trans_le hm
    refine ⟨hm0, h1.trans_lt ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hW ℓ), integral_const, probReal_univ, one_smul]
    rw [Real.norm_of_nonneg hψ.le] at hWℓ
    have h2 := (le_abs_self _).trans hWℓ
    have h3 : (c - 1) / (2 * k) * ψ ℓ = (c - 1) / 2 * (ψ ℓ / k) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (c - 1) / 2 by linarith)
    change m + _ < _
    nlinarith
  refine ⟨fun ν _ hν a ha c hc ↦ ?_, fun hsmall ν hν _ a ha p hp ↦ ?_⟩
  · filter_upwards [hbound ν hν a ha c hc] with ℓ ⟨h1, h2⟩ using (div_lt_iff₀ h1).mpr h2
  · obtain ⟨C, hC⟩ := hsmall ν hν a ha (p / 2) (by linarith)
    have hlim : Tendsto (fun ℓ ↦ 2 * C * (g.t ℓ : ℝ) ^ (-(p / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < p / 2)).comp
        (tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop)).const_mul (2 * C)
    refine squeeze_zero' (Eventually.of_forall fun ℓ ↦ div_nonneg
      (integral_nonneg fun ω ↦ Nat.cast_nonneg _) (by positivity)) ?_ hlim
    filter_upwards [hbound ν hν a ha 2 one_lt_two, hC, eventually_ge_atTop 1] with ℓ ⟨_, h1⟩ h2 hℓ
    have ht := g.t_pos hℓ
    rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add ht,
      show -(p / 2) + p = p / 2 by ring]
    linarith

/-- **A learner for every plan** [INC-P014, Theorem `thm:dichotomy`(ii)]: `Prepare`, by
`dichotomy_upper_prepare`, for any numbering of the arms. -/
theorem dichotomy_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) {ψ γ : ℕ → ℝ}
    (hplan : IsPlan ψ γ) (hfit : g.PlanFits ψ γ 1) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ c > (1 : ℝ), ∀ᶠ ℓ in atTop,
          (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
            max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
              (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
                {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) < c := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact ⟨prepare (Fintype.equivFin α).symm g ψ γ, isBatched_prepare _ g ψ γ,
    (dichotomy_upper_prepare hK (Fintype.equivFin α).symm g hplan hfit).1⟩

end Incognita.P014
