/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.P019.DuelErrors
public import Incognita.P019.GuardSize
public import Incognita.P019.LiftRuns
public import Incognita.P019.LowerBound
public import Incognita.TransferBandits.SourceLaw

/-! # P019, `lem:gain`(ii) and (iii): what a guard brings

* `gain_summable` [INC-P019, Lemma `lem:gain`(ii)]: the failures `ℬ⁴_j` of the guard are rare. The
  number of samples of a right rejection is between `v j` and `V_j`, and (G1) is applied to each of
  these values (`measureReal_guardFailure_le`).
* `gain_rejection` [INC-P019, Lemma `lem:gain`(iii)]: the guard makes the wrong rejections less
  likely. The law of the stack of the rejected arm is changed at the size of the test
  (`mul_measure_iUnion_le_of_le_prod`, `mul_measure_rejection_le`); under the new law the votes of
  the rejection are wrong too (`exists_rejection_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

/-! ### The law of finitely many samples of each stack -/

section Stacks

variable {α : Type*} [MeasurableSpace α]

/-- The first `n a` samples of each stack `a` are independent, with the laws `ν a`. -/
lemma map_stacks_streamMeasure [Fintype α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (n : α → ℕ) :
    (streamMeasure ν).map (fun x a (i : Fin (n a)) ↦ x i a) =
      Measure.pi fun a ↦ Measure.pi fun _ : Fin (n a) ↦ ν a := by
  have h1 := congrArg (Measure.map Prod.snd) (TransferBandits.map_boxRestrict_sourceMeasure ν n)
  rw [Measure.map_snd_prod, measure_univ, one_smul,
    TransferBandits.sourceMeasure_eq_map_arrayMeasure,
    Measure.map_map (TransferBandits.measurable_boxRestrict n) (by fun_prop),
    Measure.map_map measurable_snd ((TransferBandits.measurable_boxRestrict n).comp
      (by fun_prop))] at h1
  rw [← h1, ← measurePreserving_snd (μ := Measure.infinitePi fun _ : ℕ ↦
    (volume : Measure unitInterval)) (ν := streamMeasure ν) |>.map_eq,
    Measure.map_map (by fun_prop) measurable_snd]
  rfl

/-- The first `m` samples of one stack `a` are independent, with the law `ν a`. -/
lemma map_stack_streamMeasure [Finite α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (m : ℕ) :
    (streamMeasure ν).map (fun x (i : Fin m) ↦ x i a) = Measure.pi fun _ : Fin m ↦ ν a := by
  have := Fintype.ofFinite α
  have h := (measurePreserving_eval (fun a ↦ Measure.pi fun _ : Fin m ↦ ν a) a).map_eq
  rw [← map_stacks_streamMeasure ν fun _ ↦ m, Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-- The probability in the condition (G1) of a guard, for the samples of two stacks. -/
lemma measureReal_stacks_lt [Finite α] (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (Ψ : TwoSampleStatistic) {c o : α} (hco : c ≠ o) (n n' : ℕ) (b : ℝ) :
    ((Lift.seedLaw α).prod (streamMeasure ν)).real
        {p | (Ψ n n' (fun i ↦ p.2 i c) (fun i ↦ p.2 i o) : ℝ) < b} =
      ((Measure.pi fun _ : Fin n ↦ ν c).prod (Measure.pi fun _ : Fin n' ↦ ν o)).real
        {y | (Ψ n n' y.1 y.2 : ℝ) < b} := by
  classical
  have hind : IndepFun (fun (x : ℕ → α → ℝ) (i : Fin n) ↦ x i c)
      (fun x (i : Fin n') ↦ x i o) (streamMeasure ν) :=
    (indepFun_eval_streamMeasure' ν hco).comp (φ := fun (y : ℕ → ℝ) (i : Fin n) ↦ y i)
      (ψ := fun (y : ℕ → ℝ) (i : Fin n') ↦ y i) (by fun_prop) (by fun_prop)
  have hm (a : α) (m : ℕ) : Measurable fun (x : ℕ → α → ℝ) (i : Fin m) ↦ x i a := by fun_prop
  have h := hind.map_prod_eq_prod_map_map (hm c n).aemeasurable (hm o n').aemeasurable
  rw [map_stack_streamMeasure, map_stack_streamMeasure] at h
  have hmeas : MeasurableSet {y : (Fin n → ℝ) × (Fin n' → ℝ) | (Ψ n n' y.1 y.2 : ℝ) < b} :=
    measurableSet_lt (measurable_coe_nnreal_real.comp (Ψ.measurable n n')) measurable_const
  rw [← h, map_measureReal_apply ((hm c n).prodMk (hm o n')) hmeas]
  exact (measurePreserving_snd (μ := Lift.seedLaw α) (ν := streamMeasure ν)).measureReal_preimage
    (((hm c n).prodMk (hm o n')) hmeas).nullMeasurableSet

end Stacks

/-! ### The failures of the guard are rare -/

/-- [INC-P019, Lemma `lem:params`] `V_j ≤ 32 e^{β₀} j²`. -/
lemma maxSamples_le_sq {β₀ : ℝ} (hβ : 1 ≤ β₀) {j : ℕ} (hj : 1 ≤ j) :
    (Lift.maxSamples β₀ j : ℝ) ≤ 32 * Real.exp β₀ * (j : ℝ) ^ 2 := by
  refine (maxSamples_le hβ hj).trans ?_
  gcongr
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj) (by norm_num)

/-- [INC-P019, proof of Lemma `lem:gain`, Step 3] The series of `V_{Aj} p_j` converges if `p_j` is
at most `C j² exp(-a j^r)` for `j` large. -/
lemma summable_maxSamples_mul {β₀ : ℝ} (hβ : 1 ≤ β₀) {A : ℕ} (hA : 1 ≤ A) {p : ℕ → ℝ} {C a r : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hp : ∀ᶠ j : ℕ in atTop, |p j| ≤ C * (j : ℝ) ^ 2 * Real.exp (-a * (j : ℝ) ^ r)) :
    Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) * p j := by
  have h1 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (4 : ℝ) *
    Real.exp (-a * (n : ℝ) ^ (1 / r⁻¹))) 1).1 (TwoAhead.summable_series 4 ha (inv_pos.2 hr))
  refine Summable.of_norm_bounded_eventually_nat
    (h1.mul_left (32 * Real.exp β₀ * (A : ℝ) ^ 2 * C)) ?_
  filter_upwards [hp, eventually_ge_atTop 1] with j hj hj1
  have h2 := maxSamples_le_sq hβ (Nat.mul_pos hA hj1)
  rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs, one_div, inv_inv,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc (Lift.maxSamples β₀ (A * j) : ℝ) * |p j|
    _ ≤ 32 * Real.exp β₀ * ((A * j : ℕ) : ℝ) ^ 2 *
        (C * (j : ℝ) ^ 2 * Real.exp (-a * (j : ℝ) ^ r)) := by gcongr
    _ = _ := by push_cast; ring

section Summable

variable {F : Set (Measure ℝ)} {α : Type*} [Finite α] [MeasurableSpace α]
  {box : Algorithm Unit (Fin 2) ℝ} {β₀ : ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

omit [Finite α] in
/-- [INC-P019, proof of Lemma `lem:gain`, Steps 1 and 3] The duels of a right rejection cost at
least `v j` samples on average, even after the subtraction of `m_j`. -/
lemma exists_mul_le_numDuels_mul (hF : IsLawClass F) (hbox : IsLogarithmicBox F box) (hβ₀ : 1 ≤ β₀)
    {c o : α} (hc : ν c ∈ F) (ho : ν o ∈ F) (hco : (ν c)[id] < (ν o)[id])
    (hK : LMLExplore.Bandits.dInf F (ν c) (ν o)[id] ≠ ∞) : ∃ v : ℝ, 0 < v ∧ ∀ᶠ j : ℕ in atTop,
      v * j ≤ Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1) := by
  obtain ⟨L, hL0, hL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.inv_pos.2 hK)
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  refine ⟨L / 2, by positivity, ?_⟩
  filter_upwards [(tendsto_beta β₀).eventually_ge_atTop (2 / L),
    eventually_mul_beta_le_expectedCost hF hbox hβ₀ ν hc ho hco hL0'
      (by rwa [ENNReal.ofReal_coe_nnreal])] with j h2 h1
  rw [div_le_iff₀ hL0'] at h2
  have h3 : (j : ℝ) ≤ Lift.numDuels β₀ j * Lift.beta β₀ j :=
    (le_numDuels_mul_beta hβ₀ j).trans' (le_mul_of_one_le_left (by positivity)
      (by linarith [(eta_mem hβ₀ j).1]))
  calc (L : ℝ) / 2 * j
    _ ≤ L / 2 * (Lift.numDuels β₀ j * Lift.beta β₀ j) := by gcongr
    _ = Lift.numDuels β₀ j * (L * Lift.beta β₀ j / 2) := by ring
    _ ≤ _ := by gcongr; linarith

/-- [INC-P019, proof of Lemma `lem:gain`, Step 3] The part of `ℬ⁴_j` that concerns two arms, `c`
being worse than `o`: the union bound over the values of `S_j(c, o)`. -/
lemma measureReal_guardFailure_le (Ψ : TwoSampleStatistic) {c o : α} (hne : c ≠ o) {b C v : ℝ}
    (hC : 0 < C) (hv : 0 ≤ v) (hdet : ∀ n n' : ℕ, 1 ≤ n → n ≤ n' →
      ((Measure.pi fun _ : Fin n ↦ ν c).prod (Measure.pi fun _ : Fin n' ↦ ν o)).real
        {x | (Ψ n n' x.1 x.2 : ℝ) < b * n} ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)))
    {j : ℕ} (hm : 0 < Lift.numDuels β₀ j)
    (hvj : v * j ≤ Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1)) :
    ((Lift.seedLaw α).prod (streamMeasure ν)).real {p |
        (Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o : ℝ) <
          Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1) ∨
        Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o ≠ 0 ∧
          (Ψ (Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o) (Lift.maxSamples β₀ j)
            (fun i ↦ p.2 i c) (fun i ↦ p.2 i o) : ℝ) <
              b * Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o} ≤
      Real.exp (-2 * Lift.numDuels β₀ j / (Lift.duelLength β₀ j : ℝ) ^ 2) +
        Lift.maxSamples β₀ j * (C * Real.exp (-(v * j) ^ (1 / C))) := by
  classical
  have hE (n : ℕ) (hn : n ∈ (Finset.Icc 1 (Lift.maxSamples β₀ j)).filter fun n : ℕ ↦ v * j ≤ n) :
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
        {p | (Ψ n (Lift.maxSamples β₀ j) (fun i ↦ p.2 i c) (fun i ↦ p.2 i o) : ℝ) < b * n} ≤
      C * Real.exp (-(v * j) ^ (1 / C)) := by
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn1, hnV⟩ := Finset.mem_Icc.1 hn1
    rw [measureReal_stacks_lt ν Ψ hne]
    refine (hdet n _ hn1 hnV).trans ?_
    gcongr
  have h2 := (measureReal_sum_duelPulls_le (box := box) (β₀ := β₀) (ν := ν) hne j hm).2
  have h3 := (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hE)
  rw [nsmul_eq_mul] at h3
  refine (measureReal_mono fun p hp ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add h2 (h3.trans ?_)))
  · by_cases h : (Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o : ℝ) <
        Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1)
    · left
      simp only [Lift.testCost, Nat.cast_sum] at h
      exact h.le
    · right
      obtain ⟨h0, h1⟩ := hp.resolve_left h
      refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_Icc.2
        ⟨Nat.one_le_iff_ne_zero.2 h0, ?_⟩, hvj.trans (not_lt.1 h)⟩, h1⟩
      refine (sum_duelPulls_le box β₀ p.1 _ j c o _).trans ?_
      exact Nat.mul_le_mul_right _ (by omega)
  · gcongr
    exact (Finset.card_filter_le _ _).trans (by simp)

end Summable

/-- [INC-P019, Lemma `lem:gain`(ii)] The failures of the guard are rare. See
`Incognita.Statements.P019.gain_summable`. The hypothesis `K ≥ 2` and the measurability of the
singletons are not used. -/
@[nolint unusedArguments]
theorem gain_summable {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (Ψ : TwoSampleStatistic) (hΨ : IsGuard F Ψ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) (b : α → α → ℝ)
    (hb : ∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
      (IsStrongGuard F Ψ →
        LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) {A : ℕ}
    (hA : 1 ≤ A) :
    Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
        {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.guardFailure box β₀ Ψ ν b j} := by
  let E (j : ℕ) (c o : α) : Set (Lift.Seed α × (ℕ → α → ℝ)) := {p | 0 < gap ν c ∧ gap ν o = 0 ∧
    ((Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o : ℝ) <
        Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1) ∨
      Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o ≠ 0 ∧
        (Ψ (Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o) (Lift.maxSamples β₀ j)
          (fun i ↦ p.2 i c) (fun i ↦ p.2 i o) : ℝ) <
            b c o * Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o)}
  have hE (c o : α) : Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      ((Lift.seedLaw α).prod (streamMeasure ν)).real (E j c o) := by
    by_cases hco : 0 < gap ν c ∧ gap ν o = 0
    · have hlt : (ν c)[id] < (ν o)[id] := (sub_lt_sub_iff_left _).1 (hco.2.trans_lt hco.1)
      obtain ⟨v, hv, hvj⟩ := exists_mul_le_numDuels_mul hF hbox hβ₀ (hν c) (hν o) hlt
        (hΨ.dInf_ne_top _ (hν c) _ (hν o) hlt)
      obtain ⟨a, ha, hexp⟩ := exists_exponents_atypical hβ₀
      obtain ⟨-, C, hC, hdet⟩ := (hb c o hco.1 hco.2).1
      have ha' : 0 < min a (v ^ (1 / C)) := lt_min ha (by positivity)
      refine summable_maxSamples_mul hβ₀ hA (C := 1 + 32 * Real.exp β₀ * C) ha'
        (lt_min (by norm_num) (by positivity) : 0 < min (3 / 8) (1 / C)) ?_
      filter_upwards [hvj, hexp, eventually_ge_atTop 1] with j hvj ⟨_, hm, _, e2, _⟩ hj
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h := measureReal_guardFailure_le Ψ (fun h ↦ hlt.ne (by rw [h])) hC hv.le hdet hm hvj
      rw [abs_of_nonneg measureReal_nonneg]
      simp only [E, hco.1, hco.2, true_and]
      have hpow {a₁ r₁ : ℝ} (ha₁ : 0 ≤ a₁) (h1 : min a (v ^ (1 / C)) ≤ a₁)
          (h2 : min (3 / 8) (1 / C) ≤ r₁) : Real.exp (-(a₁ * (j : ℝ) ^ r₁)) ≤
            Real.exp (-min a (v ^ (1 / C)) * (j : ℝ) ^ min (3 / 8) (1 / C)) := by
        rw [neg_mul]
        gcongr
      have h1 := hpow ha.le (min_le_left _ _) (min_le_left _ _)
      have h2 := hpow (by positivity) (min_le_right _ _) (min_le_right _ _)
      rw [← Real.mul_rpow hv.le (by positivity)] at h2
      rw [← neg_mul] at h1
      refine h.trans ((add_le_add ((e2.trans h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_pow₀ (n := 2) hj'))) (mul_le_mul (maxSamples_le_sq hβ₀ hj)
          (mul_le_mul_of_nonneg_left h2 hC.le) (by positivity) (by positivity))).trans_eq ?_)
      ring
    · have h0 (j : ℕ) : E j c o = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp ↦ hco ⟨hp.1, hp.2.1⟩
      simp [h0, summable_zero]
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    (summable_sum fun c _ ↦ summable_sum fun o _ ↦ hE c o :
      Summable fun j ↦ ∑ c : α, ∑ o : α, (Lift.maxSamples β₀ (A * j) : ℝ) *
        ((Lift.seedLaw α).prod (streamMeasure ν)).real (E j c o))
  simp only [← Finset.mul_sum]
  gcongr
  refine (measureReal_mono (s₂ := ⋃ c, ⋃ o, E j c o) fun p hp ↦ ?_).trans
    ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun c _ ↦ measureReal_iUnion_fintype_le _))
  obtain ⟨c, o, h⟩ := hp
  exact Set.mem_iUnion₂.2 ⟨c, o, h⟩

/-! ### The change of law of one stack -/

/-- [INC-P019, proof of Lemma `lem:gain`, Step 4] **Change of law of the stack of one arm at a
stopping size.** The instances `ν` and `ν'` differ by the law of the arm `o`, and `ν'_o = f ν_o`.
The event `H n` (the size is `n`) depends on the first `n` samples of `o` and on the first `V`
samples of the other arms. If the likelihood ratio of the `n` samples of `o` is at least `c` on
`H n`, the union of the `H n` is at least `c` times as likely under `ν'` as under `ν`. -/
lemma mul_measure_iUnion_le_of_le_prod {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    {ν ν' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν'] {o : α} {f : ℝ → ℝ}
    (hf : Measurable f) (ho : ν' o = (ν o).withDensity fun y ↦ ENNReal.ofReal (f y))
    (hne : ∀ a, a ≠ o → ν' a = ν a) (V : ℕ) {H : ℕ → Set (ℕ → α → ℝ)}
    (hH : ∀ n, MeasurableSet (H n)) (hdisj : Pairwise (Function.onFun Disjoint H))
    (hcongr : ∀ n x x', (∀ a, ∀ i < if a = o then n else V, x i a = x' i a) → x ∈ H n → x' ∈ H n)
    {c : ℝ≥0∞} (hc : ∀ n, ∀ x ∈ H n, c ≤ ∏ i : Fin n, ENNReal.ofReal (f (x i o))) :
    c * streamMeasure ν (⋃ n, H n) ≤ streamMeasure ν' (⋃ n, H n) := by
  have := Fintype.ofFinite α
  rw [measure_iUnion hdisj hH, measure_iUnion hdisj hH, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  let N (a : α) : ℕ := if a = o then n else V
  let S (y : (a : α) → Fin (N a) → ℝ) (i : ℕ) (a : α) : ℝ := if h : i < N a then y a ⟨i, h⟩ else 0
  have hS : Measurable S := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun a ↦ ?_
    simp only [S]
    split_ifs <;> fun_prop
  -- the event is read on the box of the sizes `N`
  have hbox (κ : Kernel α ℝ) [IsMarkovKernel κ] : streamMeasure κ (H n) =
      (Measure.pi fun a ↦ Measure.pi fun _ : Fin (N a) ↦ κ a) (S ⁻¹' H n) := by
    rw [← map_stacks_streamMeasure κ N, Measure.map_apply (by fun_prop) (hS (hH n))]
    congr 1
    ext x
    have h1 : ∀ a, ∀ i < N a, x i a = S (fun a (i : Fin (N a)) ↦ x i a) i a := fun a i hi ↦ by
      simp [S, hi]
    exact ⟨hcongr n _ _ h1, hcongr n _ _ fun a i hi ↦ (h1 a i hi).symm⟩
  -- the density of the box
  let g (a : α) : ℝ → ℝ≥0∞ := if a = o then fun y ↦ ENNReal.ofReal (f y) else fun _ ↦ 1
  have hg (a : α) : Measurable (g a) := by
    simp only [g]
    split_ifs
    exacts [hf.ennreal_ofReal, measurable_const]
  have hνg (a : α) : (ν a).withDensity (g a) = ν' a := by
    simp only [g]
    split_ifs with h
    exacts [h ▸ ho.symm, (hne a h).symm ▸ withDensity_one]
  have hrow (a : α) : (Measure.pi fun _ : Fin (N a) ↦ ν a).withDensity
      (fun y ↦ ∏ i, g a (y i)) = Measure.pi fun _ : Fin (N a) ↦ ν' a := by
    have : SigmaFinite ((ν a).withDensity (g a)) := by rw [hνg a]; infer_instance
    rw [← TauCeti.pi_withDensity (fun _ : Fin (N a) ↦ ν a) fun _ ↦ hg a, hνg a]
  have hden : (Measure.pi fun a ↦ Measure.pi fun _ : Fin (N a) ↦ ν' a) =
      (Measure.pi fun a ↦ Measure.pi fun _ : Fin (N a) ↦ ν a).withDensity
        fun y ↦ ∏ a, ∏ i, g a (y a i) := by
    have (a : α) : SigmaFinite ((Measure.pi fun _ : Fin (N a) ↦ ν a).withDensity
        (fun y ↦ ∏ i, g a (y i))) := by rw [hrow a]; infer_instance
    rw [← TauCeti.pi_withDensity (fun a ↦ Measure.pi fun _ : Fin (N a) ↦ ν a)
      (f := fun a y ↦ ∏ i, g a (y i)) fun a ↦ Finset.measurable_prod _ fun i _ ↦
        (hg a).comp (measurable_pi_apply i)]
    exact congrArg Measure.pi (funext fun a ↦ (hrow a).symm)
  rw [hbox ν, hbox ν', hden, withDensity_apply _ (hS (hH n)), ← setLIntegral_const]
  refine setLIntegral_mono' (hS (hH n)) fun y hy ↦ (hc n _ hy).trans_eq ?_
  rw [Finset.prod_eq_single o (fun a _ ha ↦ by simp [g, ha]) (by simp)]
  have hN : N o = n := by simp [N]
  refine Fintype.prod_equiv (finCongr hN.symm) (fun i : Fin n ↦ ENNReal.ofReal (f (S y i o)))
    (fun i ↦ g o (y o i)) ?_
  intro i
  have hi : (i : ℕ) < N o := i.isLt.trans_eq hN.symm
  simp only [g, S, ite_true, hi, dite_true]
  rfl

/-! ### The wrong rejections -/

section Rejection

variable {α : Type*} [Finite α] [MeasurableSpace α] (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ}
  (Ψ : TwoSampleStatistic)

/-- [INC-P019, proof of Lemma `lem:gain`, Step 4] The change of law for the rejection of `o` against
`d`: on the event of (G2) for the samples of `d`, it is `η e^{η φ j}` times less likely under `ν`
than the votes of this rejection under `ν'`. -/
lemma mul_measure_rejection_le {ν ν' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν'] {o d : α}
    (hod : o ≠ d) {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 < f y)
    (ho : ν' o = (ν o).withDensity fun y ↦ ENNReal.ofReal (f y)) (hne : ∀ a, a ≠ o → ν' a = ν a)
    {j : ℕ} (hj : 0 < j) {φ η : ℝ} (hφ : 0 < φ) (hη : 0 < η)
    {A : Set (Fin (Lift.maxSamples β₀ j) → ℝ)} (hA : MeasurableSet A)
    (hres : ∀ z ∈ A, ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → ℝ,
      η * Real.exp (η * Ψ n (Lift.maxSamples β₀ j) y z) ≤ ∏ i, f (y i) ∨
        Ψ n (Lift.maxSamples β₀ j) y z = 0) :
    ENNReal.ofReal (η * Real.exp (η * (φ * j))) *
      ((Lift.seedLaw α).prod (streamMeasure ν)) {p | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
        Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d (Lift.numDuels β₀ j) ∧
        Lift.testSize box β₀ Ψ p.1 (fun a i ↦ p.2 i a) j φ o d ≠ ⊤ ∧
        (fun i : Fin (Lift.maxSamples β₀ j) ↦ p.2 i d) ∈ A} ≤
      ((Lift.seedLaw α).prod (streamMeasure ν')) {p | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
        Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d (Lift.numDuels β₀ j)} := by
  classical
  let V := Lift.maxSamples β₀ j
  have hX : Measurable fun (p : Lift.Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a := by fun_prop
  -- `G n`: the size `n` is enough; it is the smallest one on `disjointed G n`
  let G (n : ℕ) : Set (Lift.Seed α × (ℕ → α → ℝ)) :=
    {p | max 1 (Lift.testCost box β₀ p.1 (fun a i ↦ p.2 i a) j o d) ≤ n ∧
      φ * j ≤ Ψ n V (fun i ↦ p.2 i o) (fun i ↦ p.2 i d)}
  let E : Set (Lift.Seed α × (ℕ → α → ℝ)) := {p | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
    Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d (Lift.numDuels β₀ j)} ∩
      {p | (fun i : Fin V ↦ p.2 i d) ∈ A}
  have hG (n : ℕ) : MeasurableSet (G n) :=
    (measurableSet_le (measurable_const.max
      (Lift.measurable_testCost box β₀ measurable_fst hX j o d)) measurable_const).inter
        (measurableSet_le measurable_const (measurable_coe_nnreal_real.comp
          ((Ψ.measurable n _).comp (Measurable.prodMk (by fun_prop) (by fun_prop)))))
  have hE : MeasurableSet E := (measurableSet_le measurable_const (measurable_from_nat.comp
    (Lift.measurable_worseVotes box β₀ measurable_fst hX j o d _))).inter
      ((by fun_prop : Measurable fun (p : Lift.Seed α × (ℕ → α → ℝ)) (i : Fin V) ↦ p.2 i d) hA)
  have hH (n : ℕ) : MeasurableSet (E ∩ disjointed G n) := hE.inter (.disjointed hG n)
  have hmem (n : ℕ) (p : Lift.Seed α × (ℕ → α → ℝ)) :
      p ∈ disjointed G n ↔ p ∈ G n ∧ ∀ m < n, p ∉ G m := by
    simp [disjointed_eq_inter_compl]
  have hmT : Lift.numDuels β₀ j * Lift.duelLength β₀ j ≤ V := Nat.mul_le_mul_right _ (by omega)
  -- the events depend on the samples that are read
  have hread {n m : ℕ} (hmn : m ≤ n) {u : Lift.Seed α} {x x' : ℕ → α → ℝ}
      (h : ∀ c, ∀ i < if c = o then n else V, x i c = x' i c) (hm : (u, x) ∈ G m) :
      (u, x') ∈ G m ∧ ((u, x) ∈ E → (u, x') ∈ E) := by
    have hco : ∑ κ ∈ Finset.range (Lift.numDuels β₀ j),
        Lift.duelPulls box β₀ u (fun a i ↦ x i a) j o d κ ≤ if o = o then n else V := by
      rw [ite_eq_left rfl]
      exact ((le_max_right _ _).trans hm.1).trans hmn
    have hd : Lift.numDuels β₀ j * Lift.duelLength β₀ j ≤ if d = o then n else V := by
      rwa [ite_eq_right hod.symm]
    have hcost : Lift.testCost box β₀ u (fun a i ↦ x' i a) j o d =
        Lift.testCost box β₀ u (fun a i ↦ x i a) j o d :=
      Finset.sum_congr rfl fun κ hκ ↦ duelPulls_congr box β₀ u h hco hd (Finset.mem_range.1 hκ)
    have h3 : (fun i : Fin m ↦ x i o) = fun i : Fin m ↦ x' i o :=
      funext fun i ↦ h o i ((i.isLt.trans_le hmn).trans_eq (ite_eq_left rfl).symm)
    have h4 : (fun i : Fin V ↦ x i d) = fun i : Fin V ↦ x' i d :=
      funext fun i ↦ h d i (i.isLt.trans_eq (ite_eq_right hod.symm).symm)
    refine ⟨⟨hcost.symm ▸ hm.1, hm.2.trans_eq (by simp only [h3, h4])⟩, fun hx ↦ ⟨?_, ?_⟩⟩
    · exact hx.1.trans_eq (congrArg _ (worseVotes_congr box β₀ u h hco hd).symm)
    · exact (h4 ▸ hx.2 : (fun i : Fin V ↦ x' i d) ∈ A)
  have hcongr (u : Lift.Seed α) (n : ℕ) (x x' : ℕ → α → ℝ)
      (h : ∀ c, ∀ i < if c = o then n else V, x i c = x' i c) (hx : (u, x) ∈ E ∩ disjointed G n) :
      (u, x') ∈ E ∩ disjointed G n := by
    obtain ⟨hg, hmin⟩ := (hmem _ _).1 hx.2
    obtain ⟨hg', hE'⟩ := hread le_rfl h hg
    exact ⟨hE' hx.1, (hmem _ _).2 ⟨hg', fun m hm hm' ↦
      hmin m hm (hread hm.le (fun c i hi ↦ (h c i hi).symm) hm').1⟩⟩
  have hlik (u : Lift.Seed α) (n : ℕ) (x : ℕ → α → ℝ) (h : (u, x) ∈ E ∩ disjointed G n) :
      ENNReal.ofReal (η * Real.exp (η * (φ * j))) ≤ ∏ i : Fin n, ENNReal.ofReal (f (x i o)) := by
    have hg := disjointed_subset G n h.2
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hf0 _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < φ * j := by positivity
    rcases hres _ h.1.2 n ((le_max_left _ _).trans hg.1) fun i ↦ x i o with h | h
    · refine le_trans ?_ h
      gcongr
      exact hg.2
    · exact absurd (hg.2.trans_eq (congrArg _ h)) (not_le.2 (by simpa using hpos))
  have hU := MeasurableSet.iUnion hH
  calc _ ≤ ENNReal.ofReal (η * Real.exp (η * (φ * j))) *
        ((Lift.seedLaw α).prod (streamMeasure ν)) (⋃ n, E ∩ disjointed G n) := by
        rw [← Set.inter_iUnion, iUnion_disjointed]
        gcongr
        rintro p ⟨hv, hs, hzA⟩
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hs
        have h1 := (Lift.testSize_le_iff box β₀ Ψ p.1 fun a i ↦ p.2 i a).1 hm.ge
        rw [ite_eq_right hφ.ne'] at h1
        obtain ⟨n, -, hn⟩ := h1
        exact ⟨⟨hv, hzA⟩, Set.mem_iUnion.2 ⟨n, hn⟩⟩
    _ ≤ ((Lift.seedLaw α).prod (streamMeasure ν')) (⋃ n, E ∩ disjointed G n) := by
        rw [Measure.prod_apply hU, Measure.prod_apply hU,
          ← lintegral_const_mul _ (measurable_measure_prodMk_left hU)]
        refine lintegral_mono fun u ↦ ?_
        simp only [Set.preimage_iUnion]
        exact mul_measure_iUnion_le_of_le_prod hf ho hne V (fun n ↦ measurable_prodMk_left (hH n))
          (fun m n hmn ↦ ((disjoint_disjointed G hmn).mono inf_le_right inf_le_right).preimage _)
          (hcongr u) (hlik u)
    _ ≤ _ := measure_mono (Set.iUnion_subset fun n p hp ↦ hp.1.1)

/-- [INC-P019, proof of Lemma `lem:gain`, Steps 4 and 5] The wrong rejection of `o` against `d`, if
there is a guard. The constant `η` depends on the laws of the two arms and on the guard only. -/
lemma exists_rejection_le [MeasurableSingletonClass α] {F : Set (Measure ℝ)} (hF : IsLawClass F)
    (hΨ : IsGuard F Ψ) {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F))
    (o d : α) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ((ν d)[id] < (ν o)[id] →
      ∀ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box → ∀ β₀ : ℝ, 1 ≤ β₀ →
        ∀ᶠ j : ℕ in atTop, ∀ φ : ℝ, 0 < φ → φ ≤ 1 →
          ((Lift.seedLaw α).prod (streamMeasure ν)).real
            {p | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
              Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d (Lift.numDuels β₀ j) ∧
              Lift.testSize box β₀ Ψ p.1 (fun a i ↦ p.2 i a) j φ o d ≠ ⊤} ≤
            2 * η⁻¹ * Real.exp (-((1 + η * φ + Lift.eta β₀ j / 4) * j))) := by
  by_cases hdo : (ν d)[id] < (ν o)[id]
  swap
  · exact ⟨1 / 4, by norm_num, le_rfl, fun h ↦ absurd h hdo⟩
  have hod : o ≠ d := fun h ↦ hdo.ne (by rw [h])
  obtain ⟨R, hR, hdR, f, hf, hf0, hRf, η, hη, hη4, hA⟩ := hΨ.reserve _ (hν o) _ (hν d) hdo
  obtain ⟨ν', _, hν', ho, hne⟩ := exists_kernel_update hF hν o hR
  refine ⟨η, hη, hη4, fun _ box hbox β₀ hβ₀ ↦ ?_⟩
  have hdo' : (ν' d)[id] < (ν' o)[id] := by rwa [ho, hne d hod.symm]
  filter_upwards [eventually_votes_le hF hbox hβ₀ hν' hdo', eventually_gt_atTop 0,
    (tendsto_beta β₀).eventually_ge_atTop η⁻¹] with j ⟨_, _, hvote, _⟩ hj hβη φ hφ hφ1
  have hβ := one_le_beta hβ₀ j
  have hm1 : (j : ℝ) ≤ Lift.numDuels β₀ j * Lift.beta β₀ j :=
    (le_numDuels_mul_beta hβ₀ j).trans' (le_mul_of_one_le_left (by positivity)
      (by linarith [(eta_mem hβ₀ j).1]))
  have hT : Lift.beta β₀ j ^ 2 / 2 ≤ Lift.duelLength β₀ j := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Lift.beta β₀ j by linarith)
    have h2 : Real.exp (Lift.beta β₀ j) ≤ Lift.duelLength β₀ j := Nat.le_ceil _
    linarith
  -- `η V_j ≥ 2 j`
  have hV : 2 * (j : ℝ) ≤ η * Lift.maxSamples β₀ j := by
    have h1 : 1 ≤ η * Lift.beta β₀ j := by rwa [inv_le_iff_one_le_mul₀' hη] at hβη
    unfold Lift.maxSamples
    push_cast
    calc 2 * (j : ℝ)
      _ ≤ 2 * (Lift.numDuels β₀ j * Lift.beta β₀ j) * (η * Lift.beta β₀ j) := by
        nlinarith [show (0 : ℝ) ≤ Lift.numDuels β₀ j * Lift.beta β₀ j by positivity]
      _ = η * (4 * Lift.numDuels β₀ j * (Lift.beta β₀ j ^ 2 / 2)) := by ring
      _ ≤ _ := by gcongr
  have hV1 : 1 ≤ Lift.maxSamples β₀ j := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    rw [h0, Nat.cast_zero, mul_zero] at hV
    linarith [show (0 : ℝ) < j by exact_mod_cast hj]
  obtain ⟨A, hAm, hAp, hres⟩ := hA _ hV1
  have h1 := mul_measure_rejection_le box Ψ (β₀ := β₀) hod hf hf0 (ho.trans hRf) hne hj hφ hη hAm
    hres
  have h2 := (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans hvote
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  -- the exceptional event of (G2)
  have hmA : Measurable fun (x : ℕ → α → ℝ) (i : Fin (Lift.maxSamples β₀ j)) ↦ x i d := by fun_prop
  have h3 : ((Lift.seedLaw α).prod (streamMeasure ν)).real
      {p | (fun i : Fin (Lift.maxSamples β₀ j) ↦ p.2 i d) ∈ Aᶜ} ≤
        η⁻¹ * Real.exp (-(η * Lift.maxSamples β₀ j)) := by
    refine ((measurePreserving_snd (μ := Lift.seedLaw α)
      (ν := streamMeasure ν)).measureReal_preimage (hmA hAm.compl).nullMeasurableSet).trans_le ?_
    rw [← map_measureReal_apply hmA hAm.compl, map_stack_streamMeasure,
      probReal_compl_eq_one_sub hAm]
    linarith
  have h6 : ((Lift.seedLaw α).prod (streamMeasure ν)).real
      {p | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
        Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d (Lift.numDuels β₀ j) ∧
        Lift.testSize box β₀ Ψ p.1 (fun a i ↦ p.2 i a) j φ o d ≠ ⊤ ∧
        (fun i : Fin (Lift.maxSamples β₀ j) ↦ p.2 i d) ∈ A} ≤
      η⁻¹ * Real.exp (-((1 + η * φ + Lift.eta β₀ j / 4) * j)) := by
    rw [show -((1 + η * φ + Lift.eta β₀ j / 4) * j) =
      -((1 + Lift.eta β₀ j / 4) * j) - η * (φ * j) by ring, Real.exp_sub, ← mul_div_assoc,
      le_div_iff₀ (Real.exp_pos _), ← mul_le_mul_iff_right₀ hη, ← mul_assoc η η⁻¹,
      mul_inv_cancel₀ hη.ne', one_mul]
    refine le_trans (le_of_eq ?_) h2
    rw [measureReal_def]
    ring
  have h7 : Real.exp (-(η * Lift.maxSamples β₀ j)) ≤
      Real.exp (-((1 + η * φ + Lift.eta β₀ j / 4) * j)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (le_trans ?_ hV))
    gcongr
    nlinarith [(eta_mem hβ₀ j).2]
  refine ((measureReal_mono fun p hp ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add h6 (h3.trans (mul_le_mul_of_nonneg_left h7 (inv_pos.2 hη).le))))).trans_eq (by ring)
  by_cases hp' : (fun i : Fin (Lift.maxSamples β₀ j) ↦ p.2 i d) ∈ A
  · exact Or.inl ⟨hp.1, hp.2, hp'⟩
  · exact Or.inr hp'

end Rejection

/-- [INC-P019, Lemma `lem:gain`(iii)] The guard makes the wrong rejections less likely. See
`Incognita.Statements.P019.gain_rejection`. The disjunction on the schedule is not used. -/
theorem gain_rejection {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (Ψ : TwoSampleStatistic) (hΨ : IsGuard F Ψ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) :
    ∃ η C₁ : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box →
      ∀ β₀ : ℝ, 1 ≤ β₀ → ∀ (g : Grid (Fintype.card α)) (D : LiftSchedule), D.IsSchedule g →
        D.IsAdmissible (Fintype.card α) β₀ →
          Tendsto D.conf atTop (nhds 0) ∨ IsStrongGuard F Ψ →
            ∀ᶠ k : ℕ in atTop, ((Lift.seedLaw α).prod (streamMeasure ν)).real
                {p | (p.1, fun a i ↦ p.2 i a) ∈
                  Lift.wrongRejection box β₀ Ψ ν (D.testLevel k) (D.conf k)} ≤
              C₁ * Real.exp (-((1 + η * D.conf k + Lift.eta β₀ (D.testLevel k) / 4) *
                D.testLevel k)) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  choose η hη hη4 hle using fun q : α × α ↦ exists_rejection_le Ψ hF hΨ hν q.1 q.2
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min η
  have h2 : 1 ≤ 2 * (η q₀)⁻¹ := by
    have := one_le_inv_iff₀.2 ⟨hη q₀, (hη4 q₀).trans (by norm_num)⟩
    linarith
  refine ⟨η q₀, (Fintype.card α : ℝ) ^ 2 * (2 * (η q₀)⁻¹), hη q₀, hη4 q₀,
    fun box hbox β₀ hβ₀ g D hD hadm _ ↦ ?_⟩
  have hlev := tendsto_testLevel hD hadm
  have h3 := eventually_all.2 fun q ↦ eventually_imp_distrib_left.2 fun h ↦ hle q h box hbox β₀ hβ₀
  filter_upwards [hlev.eventually h3, hlev.eventually (errors hF hK (Fintype.equivFin α).symm hbox
    hβ₀ ν hν), eventually_ge_atTop 1] with k hk herr hk1
  obtain ⟨hφ0, hφ1⟩ := hD.conf_mem k hk1
  set j := D.testLevel k
  rcases hφ0.eq_or_lt with h0 | h0
  · rw [← h0, Lift.wrongRejection_zero, mul_zero, add_zero]
    refine herr.2.1.trans ?_
    gcongr
    exact le_mul_of_one_le_right (by positivity) h2
  · rw [mul_assoc]
    refine measureReal_le_card_sq_mul (E := fun o d ↦ {p | (ν d)[id] < (ν o)[id] ∧
      (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
        Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d (Lift.numDuels β₀ j) ∧
      Lift.testSize box β₀ Ψ p.1 (fun a i ↦ p.2 i a) j (D.conf k) o d ≠ ⊤}) ?_
      (by have := hη q₀; positivity) fun o d ↦ ?_
    · rintro p ⟨o, d, ho, hd, h⟩
      exact ⟨o, d, (sub_lt_sub_iff_left _).1 (ho.trans_lt hd), h⟩
    · by_cases hdo : (ν d)[id] < (ν o)[id]
      · simp only [hdo, true_and]
        refine (hk (o, d) hdo _ h0 hφ1).trans ?_
        have h4 := hq₀ (o, d)
        have h5 := hη q₀
        gcongr
      · simp only [hdo, false_and, Set.ofPred_false, measureReal_empty]
        have := hη q₀
        positivity

end Incognita.P019
