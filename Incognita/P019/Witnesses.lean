/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FutureEnds
public import Incognita.BatchedBandits.LiftFailures
public import Incognita.BatchedBandits.LiftLevels
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Dirac
public import Incognita.P006.KnownCases
public import Incognita.P014.Witnesses

/-! # Joint satisfiability of the hypotheses of the frozen statements of P019

For each frozen statement `Incognita.Statements.P019.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4).

The common class is `bernLaws`, the Bernoulli laws `Ber(q)` with `q ∈ [0, 1)`. LMLExplore's KL-UCB,
for two arms, is an optimal box on it (`isOptimalBox_klucb`), and all its pairs `(Ber(p), u)` with
`p < u < 1` are regular (`isRegularPair_bernLaws`). The instance is
`Incognita.P000.exampleBandit = (Ber(0.7), Ber(0.5))` on `Bool`, whose arm `false` is sub-optimal.
The grids are the doubly exponential grid `t_ℓ = 2^{2^{ℓ-1}}` (`Incognita.P011.dexpTwo`), with limit
`2` and long batches, and, for the lower bounds, the sequential grid. The batched learners are HY
and KL-UCB.

Theorems `thm:schedule` and `thm:exact` need more:
* `meanGuard` is a strong guard for `bernLaws` (`isStrongGuard_meanGuard`);
* the schedule of `Lift_3` on `dexpTwo` is admissible (`isAdmissible_threeEnds_dexpTwo`);
* `fragileLaws` is a fragile class of laws on `[0, 1]` (`isFragile_fragileLaws`), and on its
  instances `(P_i, Q)` the learner `firstRewardAlg true false` of `𝓜_0` has bounded costs
  (`integral_pullCount_firstRewardAlg_le`).

The lemmas on `Lift` need a run of the learner for given seeds and stacks (`exists_lift_run`) and
the constants of the event `ℬ⁴_j` (`exists_guard_constants`).

For `cor:ends`, `zero_mem_exactFutureEnds` is the witness of the definition `exactFutureEnds`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter LMLExplore LMLExplore.Bandits
  InformationTheory Incognita.BatchedBandits Incognita.StochasticBandits Incognita.P000

open Incognita.P006 (two_le_card_bool)
open Incognita.P011 (dexpTwo hyFamily hyFamily_isConsistent tendsto_ratio_doublyExp)
open Incognita.P014 (dexpTwo_ratio_le)

open scoped ENNReal NNReal Topology unitInterval Finset

namespace Incognita.P019

/-! ### The Bernoulli laws of mean smaller than `1` -/

/-- The Bernoulli laws `Ber(q)` on `{0, 1}` with `q ∈ [0, 1)`. -/
def bernLaws : Set (Measure ℝ) := {P | ∃ q : I, (q : ℝ) < 1 ∧ P = Ber((1 : ℝ), 0, q)}

/-- The mean of `Ber(q)`, for the integrand `id x` of the notation `P[id]`. -/
lemma integral_bernoulli (q : I) : Ber((1 : ℝ), 0, q)[id] = (q : ℝ) :=
  TauCeti.Probability.integral_id_bernoulliMeasure _

lemma bernLaws_subset_unitLaws : bernLaws ⊆ unitLaws := by
  rintro _ ⟨q, -, rfl⟩
  exact bernoulliMeasure_mem_unitLaws q

lemma isLawClass_bernLaws : IsLawClass bernLaws where
  nonempty := ⟨_, 0, by simp, rfl⟩
  isProbabilityMeasure := by
    rintro _ ⟨q, -, rfl⟩
    infer_instance
  integrable := by
    rintro _ ⟨q, -, rfl⟩
    exact integrable_bernoulliMeasure _ _ _ _

/-- The instances of `bernLaws` are instances of P006's class `𝒫`. -/
lemma productClass_bernLaws_subset {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α] :
    productClass (fun _ : α ↦ bernLaws) ⊆ unitBandits α := fun ν hν ↦ by
  have := Fintype.ofFinite α
  refine ⟨fun a ↦ bernLaws_subset_unitLaws (hν a), ?_⟩
  obtain ⟨q, hq, h⟩ := hν (bestArm ν)
  rw [iSup_integral_eq_integral_bestArm, h, integral_bernoulli]
  exact hq

/-- On `bernLaws`, `𝒦(Ber(p), u)` is the binary relative entropy. -/
lemma dInf_bernLaws {p : I} {u : ℝ} (hpu : (p : ℝ) ≤ u) (hu : u < 1) :
    dInf bernLaws Ber((1 : ℝ), 0, p) u = klBer p u := by
  refine le_antisymm (ge_of_tendsto (tendsto_klBer_nhdsGT p.property hpu hu) ?_) ?_
  · filter_upwards [Ioo_mem_nhdsGT hu] with q hq
    have hqI : q ∈ Set.Icc (0 : ℝ) 1 := ⟨p.property.1.trans (hpu.trans hq.1.le), hq.2.le⟩
    calc dInf bernLaws _ u ≤ klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, ⟨q, hqI⟩) :=
          dInf_le ⟨⟨q, hqI⟩, hq.2, rfl⟩ (by rw [integral_bernoulli]; exact hq.1)
      _ = klBer p q := klDiv_bernoulliMeasure one_ne_zero p ⟨q, hqI⟩
  · rw [← dInf_unitLaws_bernoulliMeasure hpu hu]
    exact LMLExplore.Bandits.dInf_anti bernLaws_subset_unitLaws

/-- **Witness** of `IsRegularPair`: `(Ber(p), u)` is regular in `bernLaws` for `p < u < 1`. The laws
`P^±` are `Ber(q)` with `q` close to `u`, and `G` is `Ber(u)`. -/
lemma isRegularPair_bernLaws {p : I} {u : ℝ} (hpu : (p : ℝ) < u) (hu : u < 1) :
    IsRegularPair bernLaws Ber((1 : ℝ), 0, p) u where
  mem := ⟨p, hpu.trans hu, rfl⟩
  integral_lt := by rwa [integral_bernoulli]
  dInf_ne_top := by
    rw [dInf_bernLaws hpu.le hu]
    exact klBer_ne_top ⟨p.property.1.trans_lt hpu, hu⟩
  exists_close ε hε := by
    have hu0 : 0 < u := p.property.1.trans_lt hpu
    have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0.le, hu.le⟩
    have hcont {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : ContinuousAt (fun q ↦ klBer r q) u :=
      (continuousOn_klBer.comp (f := fun q : ℝ ↦ (r, q)) (by fun_prop)
        fun q hq ↦ ⟨hr, hq⟩).continuousAt (Ioo_mem_nhds hu0 hu)
    have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
    have h1 : ∀ᶠ q in 𝓝 u, klBer p q < klBer p u + ε :=
      (hcont p.property).eventually_lt_const
        (ENNReal.lt_add_right (klBer_ne_top ⟨hu0, hu⟩) hε'.ne')
    have h2 : ∀ᶠ q in 𝓝 u, klBer u q < ε :=
      (hcont huI).eventually_lt_const (by simpa only [klBer_self] using hε')
    have h3 : ∀ᶠ q in 𝓝 u, q ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhds hu0 hu
    have h := h1.and (h2.and h3)
    obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqu⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio u))).exists
    obtain ⟨r, ⟨hr1, hr2, hr3⟩, hru⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi u))).exists
    have hkl (s : I) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        klDiv Ber((1 : ℝ), 0, s) Ber((1 : ℝ), 0, ⟨t, ht⟩) = klBer s t :=
      klDiv_bernoulliMeasure one_ne_zero s ⟨t, ht⟩
    have hq := Set.Ioo_subset_Icc_self hq3
    have hr := Set.Ioo_subset_Icc_self hr3
    rw [dInf_bernLaws hpu.le hu]
    refine ⟨Ber((1 : ℝ), 0, ⟨q, hq⟩), ⟨_, hq3.2, rfl⟩, Ber((1 : ℝ), 0, ⟨r, hr⟩),
      ⟨_, hr3.2, rfl⟩, Ber((1 : ℝ), 0, ⟨u, huI⟩), inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integral_bernoulli]; exact hqu
    · rw [integral_bernoulli]; exact hru
    · rw [hkl]; exact hq1.le
    · rw [hkl]; exact hr1.le
    · rw [hkl]; exact hq2.le
    · rw [hkl]; exact hr2.le

/-! ### KL-UCB is an optimal box -/

section Klucb

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- For every instance of laws on `[0, 1]`, the expected number of pulls of a sub-optimal arm by
KL-UCB is at most `C log T` for all `T ≥ 2`. -/
lemma exists_klucb_le_log (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1) {a : α} (ha : 0 < gap ν a) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure klucb (Environment.bandit ν)) ≤ C * Real.log T := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (KLUCB.integral_pullCount_eventually_le
    (IT.isAlgEnvSeq_trajMeasure klucb (Environment.bandit ν)) hν a ha (lt_add_one _))
  set c := (klBer (ν a)[id] (ν (bestArm ν))[id]).toReal⁻¹ + 1
  have hc : 0 ≤ c := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c + n₀ / Real.log 2, fun T hT ↦ ?_⟩
  have hT' : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos (by exact_mod_cast hT)
  have h0 : 0 ≤ Real.log T := hlog2.le.trans hT'
  rw [add_mul]
  rcases le_total n₀ T with h | h
  · exact (hn₀ T h).trans (le_add_of_nonneg_right (by positivity))
  · have h1 : ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure klucb (Environment.bandit ν)) ≤ T := by
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
        (integrable_const (T : ℝ)) (.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      exact Nat.cast_le.2 (pullCount_le a T ω)
    have h2 : (n₀ : ℝ) ≤ n₀ / Real.log 2 * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      gcongr
    have h3 : (T : ℝ) ≤ n₀ := by exact_mod_cast h
    linarith [mul_nonneg hc h0]

end Klucb

/-- In the instance `(P, Q)`, the largest mean is the larger of the two. -/
lemma iSup_pairBandit (P Q : Measure ℝ) :
    (⨆ b, (pairBandit P Q b)[id]) = max P[id] Q[id] := by
  refine le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩)) ?_
  have hb : BddAbove (Set.range fun b ↦ (pairBandit P Q b)[id]) := Set.finite_range _ |>.bddAbove
  exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

/-- **Witness** of `IsLogarithmicBox`: KL-UCB for two arms is a logarithmic box on every class of
laws on `[0, 1]`. -/
lemma isLogarithmicBox_klucb {F : Set (Measure ℝ)} (hF : F ⊆ unitLaws) :
    IsLogarithmicBox F (klucb : Algorithm Unit (Fin 2) ℝ) := by
  intro P hP Q hQ _ _ hPQ
  have hP' := (hF hP).2
  have hQ' := (hF hQ).2
  refine ⟨exists_klucb_le_log _ (Fin.forall_fin_two.2 ⟨hP', hQ'⟩) ?_,
    exists_klucb_le_log _ (Fin.forall_fin_two.2 ⟨hQ', hP'⟩) ?_⟩
  · rw [gap, iSup_pairBandit, max_eq_right hPQ.le]
    exact sub_pos.2 hPQ
  · rw [gap, iSup_pairBandit, max_eq_left hPQ.le]
    exact sub_pos.2 hPQ

/-- **Witness** of `IsOptimalBox`: KL-UCB for two arms is an optimal box on `bernLaws`. -/
lemma isOptimalBox_klucb : IsOptimalBox bernLaws (klucb : Algorithm Unit (Fin 2) ℝ) where
  isLogarithmicBox := isLogarithmicBox_klucb bernLaws_subset_unitLaws
  boxRate_le P hP Q hQ _ _ hPQ := by
    have hP' := (bernLaws_subset_unitLaws hP).2
    have hQ' := (bernLaws_subset_unitLaws hQ).2
    have hsup : (pairBandit P Q (bestArm (pairBandit P Q)))[id] = Q[id] := by
      rw [← iSup_integral_eq_integral_bestArm, iSup_pairBandit, max_eq_right hPQ.le]
    have hgap : 0 < gap (pairBandit P Q) 0 := by
      rw [gap, iSup_pairBandit, max_eq_right hPQ.le]
      exact sub_pos.2 hPQ
    obtain ⟨p, hp, rfl⟩ := hP
    obtain ⟨q, hq, rfl⟩ := hQ
    rw [integral_bernoulli, integral_bernoulli] at hPQ
    rw [integral_bernoulli] at hsup ⊢
    have hd : klBer p q ≠ 0 := fun h ↦ hPQ.ne ((klBer_eq_zero_iff p.property q.property).1 h)
    have hd' : klBer p q ≠ ∞ := klBer_ne_top ⟨p.property.1.trans_lt hPQ, hq⟩
    rw [dInf_bernLaws hPQ.le hq, ← ENNReal.ofReal_toReal hd',
      ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hd hd')]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (inv_nonneg.2 ENNReal.toReal_nonneg) (NNReal.coe_nonneg δ)]
    have h := KLUCB.integral_pullCount_eventually_le (c := (klBer p q).toReal⁻¹ + δ)
      (IT.isAlgEnvSeq_trajMeasure klucb (Environment.bandit
        (pairBandit Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q))))
      (Fin.forall_fin_two.2 ⟨hP', hQ'⟩) 0 hgap
      (by rw [hsup, pairBandit_zero, integral_bernoulli]; exact lt_add_of_pos_right _ hδ)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.log_pos ?_)).2 hn)
    exact_mod_cast hn2

/-! ### The common instance -/

lemma exampleBandit_mem : exampleBandit ∈ productClass fun _ ↦ bernLaws := fun b ↦
  ⟨_, by cases b <;> norm_num, bernoulliBandit_apply _ _⟩

lemma exampleBandit_gap : 0 < gap exampleBandit false := Incognita.P006.example_instance.2.2

lemma isRegularPair_exampleBandit :
    IsRegularPair bernLaws (exampleBandit false) (⨆ b, (exampleBandit b)[id]) := by
  rw [Incognita.P006.iSup_bernoulliBandit_bool Incognita.P006.example_means.1,
    bernoulliBandit_apply]
  have h : ((⟨7 / 10, by norm_num, by norm_num⟩ : I) : ℝ) < 1 := by norm_num
  exact isRegularPair_bernLaws (p := ⟨1 / 2, by norm_num, by norm_num⟩) (by norm_num) h

/-! ### Theorem `thm:main` and Corollary `cor:equiv` -/

/-- `Incognita.Statements.P019.main_three_ends`: `bernLaws`, KL-UCB, `β₀ = 1`, the grid
`dexpTwo` and the example instance. -/
lemma main_three_ends_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (box : Algorithm Unit (Fin 2) ℝ)
      (β₀ : ℝ) (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool),
      IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧ IsLogarithmicBox F box ∧ 1 ≤ β₀ ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ g.HasLongBatches ∧
      ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a :=
  ⟨bernLaws, (Fintype.equivFin Bool).symm, klucb, 1, dexpTwo, exampleBandit, inferInstance,
    false, isLawClass_bernLaws, two_le_card_bool, isOptimalBox_klucb.isLogarithmicBox, le_rfl,
    dexpTwo_ratio_le, hasLongBatches_doublyExp _, exampleBandit_mem, exampleBandit_gap⟩

/-- `Incognita.Statements.P019.main_no_end`: as for `main_three_ends`, with `ε = 1` and `x = 2`. -/
lemma main_no_end_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (box : Algorithm Unit (Fin 2) ℝ)
      (β₀ ε x : ℝ) (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν)
      (a : Bool), IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧ IsLogarithmicBox F box ∧ 1 ≤ β₀ ∧ 0 < ε ∧
      1 ≤ x ∧ Tendsto g.ratio atTop (𝓝 x) ∧ ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a :=
  ⟨bernLaws, (Fintype.equivFin Bool).symm, klucb, 1, 1, 2, dexpTwo, exampleBandit, inferInstance,
    false, isLawClass_bernLaws, two_le_card_bool, isOptimalBox_klucb.isLogarithmicBox, le_rfl,
    one_pos, one_le_two, tendsto_ratio_doublyExp _, exampleBandit_mem, exampleBandit_gap⟩

/-- `Incognita.Statements.P019.main_optimal_box`: as for `main_no_end`; the grid `dexpTwo` satisfies
both conditions of the claim 3, and HY is a learner batched on it and consistent. -/
lemma main_optimal_box_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (box : Algorithm Unit (Fin 2) ℝ)
      (β₀ ε x : ℝ) (g : Grid (Fintype.card Bool)) (π : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧
      IsOptimalBox F box ∧ 1 ≤ β₀ ∧ ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a ∧
      IsRegularPair F (ν a) (⨆ b, (ν b)[id]) ∧ (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      g.HasLongBatches ∧ 0 < ε ∧ 1 ≤ x ∧ Tendsto g.ratio atTop (𝓝 x) ∧ IsBatched π g ∧
      IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F)) :=
  ⟨bernLaws, (Fintype.equivFin Bool).symm, klucb, 1, 1, 2, dexpTwo, hyFamily dexpTwo, exampleBandit,
    inferInstance, false, isLawClass_bernLaws, two_le_card_bool, isOptimalBox_klucb, le_rfl,
    exampleBandit_mem, exampleBandit_gap, isRegularPair_exampleBandit, dexpTwo_ratio_le,
    hasLongBatches_doublyExp _, one_pos, one_le_two, tendsto_ratio_doublyExp _,
    (Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl).isBatched _,
    (hyFamily_isConsistent one_le_two _ (tendsto_ratio_doublyExp _)).mono
      productClass_bernLaws_subset⟩

/-- `Incognita.Statements.P019.exists_box_iff`: `bernLaws`, for which (a) holds with KL-UCB. -/
lemma exists_box_iff_satisfiable :
    ∃ F : Set (Measure ℝ), IsLawClass F ∧
      ∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box :=
  ⟨bernLaws, isLawClass_bernLaws, klucb, isOptimalBox_klucb.isLogarithmicBox⟩

/-! ### Theorem `thm:lower` -/

/-- The hypotheses shared by the two lower bounds, for `bernLaws`, the sequential grid, KL-UCB and
the example instance; the grid has bounded ratios and the counts are logarithmic. -/
lemma lower_satisfiable :
    ∃ (F : Set (Measure ℝ)) (g : Grid (Fintype.card Bool)) (π : Algorithm Unit Bool ℝ)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), IsLawClass F ∧
      2 ≤ Fintype.card Bool ∧ IsBatched π g ∧
      IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F)) ∧ ν ∈ productClass (fun _ ↦ F) ∧
      0 < gap ν a ∧ IsRegularPair F (ν a) (⨆ b, (ν b)[id]) ∧
      ((fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun ℓ ↦ Real.log (g.t (ℓ + 2))) ∧
      ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X := by
  refine ⟨bernLaws, seqTwo, klucb, exampleBandit, inferInstance, false, isLawClass_bernLaws,
    two_le_card_bool, klucb_isBatched_sequential_two,
    (klucb_isConsistentAtBatchEnds _).mono productClass_bernLaws_subset, exampleBandit_mem,
    exampleBandit_gap, isRegularPair_exampleBandit, ?_,
    ⟨2, tendsto_ratio_seqTwo.eventually (eventually_le_nhds one_lt_two)⟩⟩
  obtain ⟨C, hC⟩ := exists_klucb_le_log exampleBandit
    (fun b ↦ (bernLaws_subset_unitLaws (exampleBandit_mem b)).2) exampleBandit_gap
  have h2 (ℓ : ℕ) : 2 ≤ seqTwo.t (ℓ + 1) :=
    seqTwo.two_le_t (by omega)
  refine Asymptotics.IsBigO.of_bound |C| (.of_forall fun ℓ ↦ ?_)
  have h1 : 0 ≤ Real.log (seqTwo.t (ℓ + 1)) := Real.log_natCast_nonneg _
  have h3 : Real.log (seqTwo.t (ℓ + 1)) ≤ Real.log (seqTwo.t (ℓ + 2)) :=
    Real.log_le_log (by exact_mod_cast two_pos.trans_le (h2 ℓ))
      (by exact_mod_cast seqTwo.strictMono.monotone (Nat.le_succ _))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (h1.trans h3)]
  exact (hC _ (h2 ℓ)).trans (mul_le_mul (le_abs_self C) h3 h1 (abs_nonneg C))

/-- `Incognita.Statements.P019.lower_liminf`: see `lower_satisfiable`. -/
alias lower_liminf_satisfiable := lower_satisfiable

/-- `Incognita.Statements.P019.lower_limsup`: see `lower_satisfiable`. -/
alias lower_limsup_satisfiable := lower_satisfiable

/-! ### Proposition `prop:regular` -/

/-- `Incognita.Statements.P019.regular_convex`: the laws on `[0, 1]`, `P = Ber(1/2)` and
`u = 7/10`. -/
lemma regular_convex_satisfiable :
    ∃ (F : Set (Measure ℝ)) (P : Measure ℝ) (u : ℝ), IsLawClass F ∧ P ∈ F ∧ P[id] < u ∧
      Convex ℝ≥0∞ F ∧ dInf F P u ≠ ∞ := by
  refine ⟨unitLaws, Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num, by norm_num⟩), 7 / 10,
    ⟨⟨_, bernoulliMeasure_mem_unitLaws 0⟩, fun P hP ↦ hP.1, fun P hP ↦ ?_⟩,
    bernoulliMeasure_mem_unitLaws _, by rw [integral_bernoulli]; norm_num,
    fun P hP Q hQ a b _ _ hab ↦ smul_add_smul_mem_unitLaws hP hQ hab, ?_⟩
  · have := hP.1
    exact Integrable.of_mem_Icc 0 1 aemeasurable_id hP.2
  · rw [dInf_unitLaws_bernoulliMeasure (by norm_num) (by norm_num)]
    exact klBer_ne_top (by norm_num)

/-- `Incognita.Statements.P019.regular_family`: the Bernoulli laws `Ber(θ)`, `θ ∈ Θ = (0, 1)`, with
`θ = 1/2` and `ϑ = 7/10`. -/
lemma regular_family_satisfiable :
    ∃ (Θ : Set ℝ) (p : ℝ → Measure ℝ) (θ ϑ : ℝ), IsOpen Θ ∧ Θ.OrdConnected ∧
      IsLawClass (p '' Θ) ∧ ContinuousOn (fun θ ↦ (p θ)[id]) Θ ∧
      StrictMonoOn (fun θ ↦ (p θ)[id]) Θ ∧ (∀ θ ∈ Θ, ∀ θ' ∈ Θ, klDiv (p θ) (p θ') ≠ ∞) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ klDiv (p q.1) (p q.2)) (Θ ×ˢ Θ) ∧
      (∀ θ ∈ Θ, MonotoneOn (fun θ' ↦ klDiv (p θ) (p θ')) (Θ ∩ Set.Ici θ)) ∧
      θ ∈ Θ ∧ ϑ ∈ Θ ∧ (p θ)[id] < (p ϑ)[id] := by
  set p : ℝ → Measure ℝ := fun θ ↦ Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one θ)
  have hp {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : (p θ)[id] = θ := by
    rw [integral_bernoulli, Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hθ)]
  have hkl (θ θ' : ℝ) : klDiv (p θ) (p θ') = klBer θ θ' := (klBer_def θ θ').symm
  have h1 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h2 : (7 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨Set.Ioo 0 1, p, 1 / 2, 7 / 10, isOpen_Ioo, Set.ordConnected_Ioo,
    ⟨⟨_, _, h1, rfl⟩, ?_, ?_⟩, continuousOn_id.congr fun θ hθ ↦ hp hθ,
    fun θ hθ θ' hθ' h ↦ ?_, fun θ _ θ' hθ' ↦ ?_, ?_, fun θ _ ↦ ?_, h1, h2, ?_⟩
  · rintro _ ⟨θ, -, rfl⟩
    infer_instance
  · rintro _ ⟨θ, -, rfl⟩
    exact integrable_bernoulliMeasure _ _ _ _
  · simpa only [hp hθ, hp hθ'] using h
  · rw [hkl]
    exact klBer_ne_top hθ'
  · simp only [hkl]
    exact continuousOn_klBer.mono (Set.prod_mono Set.Ioo_subset_Icc_self subset_rfl)
  · simp only [hkl]
    exact (monotoneOn_klBer θ).mono Set.inter_subset_right
  · rw [hp h1, hp h2]
    norm_num

/-- `Incognita.Statements.P019.regular_gaussian`: the standard Gaussian law and `u = 1`. -/
lemma regular_gaussian_satisfiable : ∃ (m : ℝ) (v : ℝ≥0) (u : ℝ), 0 < v ∧ m < u :=
  ⟨0, 1, 1, one_pos, one_pos⟩

/-! ### Proposition `prop:pair` and Theorem `thm:between` -/

/-- `Incognita.Statements.P019.between_regular`: `bernLaws`, the grid `dexpTwo`, with limit `2`, and
the laws `Ber(1/2)` and `Ber(7/10)`. The first alternative of the last hypothesis holds; there is a
logarithmic box. -/
lemma between_regular_satisfiable :
    ∃ (F : Set (Measure ℝ)) (g : Grid 2) (x : ℝ) (P Q : Measure ℝ), IsLawClass F ∧ 1 ≤ x ∧
      Tendsto g.ratio atTop (𝓝 x) ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ∈ F ∧
      Q ∈ F ∧ P[id] < Q[id] ∧ (IsRegularPair F P Q[id] ∨ Convex ℝ≥0∞ F) ∧
      ∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box := by
  refine ⟨bernLaws, dexpTwo, 2, Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num, by norm_num⟩),
    Ber((1 : ℝ), 0, ⟨7 / 10, by norm_num, by norm_num⟩), isLawClass_bernLaws, one_le_two,
    tendsto_ratio_doublyExp _, inferInstance, inferInstance, ⟨_, by norm_num, rfl⟩,
    ⟨_, by norm_num, rfl⟩, ?_, Or.inl ?_, klucb, isOptimalBox_klucb.isLogarithmicBox⟩
  · rw [integral_bernoulli, integral_bernoulli]
    norm_num
  · rw [integral_bernoulli]
    exact isRegularPair_bernLaws (by norm_num) (by norm_num)

/-- `Incognita.Statements.P019.between_bounds`: see `between_regular_satisfiable`. -/
alias between_bounds_satisfiable := between_regular_satisfiable

/-- `Incognita.Statements.P019.sequential_constant`: see `between_regular_satisfiable`. -/
alias sequential_constant_satisfiable := between_regular_satisfiable

/-- `Incognita.Statements.P019.between_three_laws`: the grid `dexpTwo`, with limit `2`, and
`h = 3/4`. -/
lemma between_three_laws_satisfiable :
    ∃ (g : Grid 2) (x h : ℝ) (F : Set (Measure ℝ)), 1 ≤ x ∧ Tendsto g.ratio atTop (𝓝 x) ∧
      h ∈ Set.Ioo (1 / 2) 1 ∧ F = {Measure.dirac 0, Measure.dirac (1 / 2),
        ENNReal.ofReal (1 - h) • Measure.dirac 0 + ENNReal.ofReal h • Measure.dirac 1} :=
  ⟨dexpTwo, 2, 3 / 4, _, one_le_two, tendsto_ratio_doublyExp _, by norm_num, rfl⟩

/-! ### Proposition `prop:free` -/

/-- `Incognita.Statements.P019.finite_means`: two arms and `w(t) = t`, with the grid `dexpTwo` and
the example instance for the quantifiers of the conclusion. -/
lemma finite_means_satisfiable :
    ∃ (w : ℝ → ℝ) (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ) (a : Bool),
      2 ≤ Fintype.card Bool ∧ (∀ t, 1 ≤ t → 0 < w t) ∧ Tendsto w atTop atTop ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      ν ∈ productClass (fun _ ↦ {P | IsProbabilityMeasure P ∧ Integrable id P}) ∧ 0 < gap ν a :=
  ⟨id, dexpTwo, exampleBandit, false, two_le_card_bool, fun _ ht ↦ one_pos.trans_le ht, tendsto_id,
    dexpTwo_ratio_le, fun b ↦ ⟨isLawClass_bernLaws.isProbabilityMeasure _ (exampleBandit_mem b),
      isLawClass_bernLaws.integrable _ (exampleBandit_mem b)⟩, exampleBandit_gap⟩

/-! ### A strong guard -/

/-- The guard of the proof of Proposition `prop:guards`(a) for laws on `[0, 1]`: with the means
`ȳ` and `z̄` of the two samples, `Ψ(y; z) = n (1 + log (1 / (1 - z̄)))` if `ȳ < z̄ < 1`, and `0`
otherwise. The paper's guard is also `0` if an element of the samples is not in `[0, 1]`, which has
probability `0` here. -/
noncomputable def meanGuard : TwoSampleStatistic where
  toFun n n' y z := if (∑ i, y i) / n < (∑ i, z i) / n' ∧ (∑ i, z i) / n' < 1 then
    (n * (1 - Real.log (1 - (∑ i, z i) / n'))).toNNReal else 0
  measurable n n' := by
    have hy : Measurable fun x : (Fin n → ℝ) × (Fin n' → ℝ) ↦ (∑ i, x.1 i) / n := by fun_prop
    have hz : Measurable fun x : (Fin n → ℝ) × (Fin n' → ℝ) ↦ (∑ i, x.2 i) / n' := by fun_prop
    exact Measurable.ite ((measurableSet_lt hy hz).inter (measurableSet_lt hz measurable_const))
      (by fun_prop) measurable_const

lemma meanGuard_apply (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ) :
    meanGuard n n' y z = if (∑ i, y i) / n < (∑ i, z i) / n' ∧ (∑ i, z i) / n' < 1 then
      (n * (1 - Real.log (1 - (∑ i, z i) / n'))).toNNReal else 0 := rfl

/-- Hoeffding's inequality for the mean of `n` independent variables of law `Ber(q)`, on each side
(`s = 1` and `s = -1`). -/
lemma measureReal_pi_bernoulli_le (q : I) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) {s : ℝ}
    (hs : s ^ 2 = 1) :
    (Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)).real {z | δ ≤ s * ((∑ i, z i) / n - q)} ≤
      Real.exp (-(2 * δ ^ 2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : HasSubgaussianMGF (fun x : ℝ ↦ s * (x - q)) (1 / 4) Ber((1 : ℝ), 0, q) := by
    have h := (hasSubgaussianMGF_of_mem_Icc_zero_one (μ := Ber((1 : ℝ), 0, q)) aemeasurable_id
      (bernoulliMeasure_mem_unitLaws q).2).const_mul s
    rw [integral_bernoulli] at h
    have hc : (⟨s ^ 2, sq_nonneg s⟩ * (1 / 4) : ℝ≥0) = 1 / 4 := NNReal.eq (by
      change s ^ 2 * ((1 / 4 : ℝ≥0) : ℝ) = _
      rw [hs, one_mul])
    rwa [hc] at h
  have hX (i : Fin n) : HasSubgaussianMGF (fun z : Fin n → ℝ ↦ s * (z i - q)) (1 / 4)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) := by
    refine HasSubgaussianMGF.of_map (X := fun x : ℝ ↦ s * (x - q)) (Y := fun z : Fin n → ℝ ↦ z i)
      (measurable_pi_apply i).aemeasurable ?_
    rwa [(measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) i).map_eq]
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) (X := fun _ x ↦ s * (x - q))
      fun _ ↦ by fun_prop) (c := fun _ ↦ 1 / 4) (fun i _ ↦ hX i) (ε := n * δ) (by positivity)
  convert h using 2
  · ext z
    have : ∑ i, s * (z i - q) = n * (s * ((∑ i, z i) / n - q)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
      field_simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, this, mul_le_mul_iff_right₀ hn0]
  · simp
    field_simp
    ring

/-- **(G1)** for `meanGuard`, with a constant larger than `log (1 / (1 - q)) ≥ 𝒦(Ber(p), q)`. -/
lemma detects_meanGuard {p q : I} (hpq : (p : ℝ) < q) (hq : (q : ℝ) < 1) :
    meanGuard.Detects Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) (1 / 2 - Real.log (1 - q)) := by
  have hq0 : 0 < 1 - (q : ℝ) := sub_pos.2 hq
  have hlog : Real.log (1 - q) ≤ 0 := Real.log_nonpos hq0.le (by linarith [q.property.1])
  refine ⟨by linarith, ?_⟩
  set δ := min (((q : ℝ) - p) / 2) ((1 - q) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ((q : ℝ) - p) / 2 := min_le_left _ _
  have hδ2 : δ ≤ (1 - (q : ℝ)) / 2 := min_le_right _ _
  set C := max (1 / (2 * δ ^ 2)) 9 with hC
  have hC9 : 9 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun n n' hn hnn' ↦ ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
  set μ := Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, p)
  set ν := Measure.pi fun _ : Fin n' ↦ Ber((1 : ℝ), 0, q)
  -- if the two means are close to `p` and `q`, the guard is passed
  have hsub : {x : (Fin n → ℝ) × (Fin n' → ℝ) |
      (meanGuard n n' x.1 x.2 : ℝ) < (1 / 2 - Real.log (1 - q)) * n} ⊆
      ({y | δ ≤ 1 * ((∑ i, y i) / n - p)} ×ˢ Set.univ ∪
        Set.univ ×ˢ {z | δ ≤ 1 * ((∑ i, z i) / n' - q)}) ∪
        Set.univ ×ˢ {z | δ ≤ -1 * ((∑ i, z i) / n' - q)} := by
    rintro ⟨y, z⟩ h
    by_contra hout
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
      not_or, not_le] at hout
    obtain ⟨⟨h1, h2⟩, h3⟩ := hout
    have h : (meanGuard n n' y z : ℝ) < (1 / 2 - Real.log (1 - q)) * n := h
    refine absurd h (not_lt.2 ?_)
    have hz : 0 < 1 - (∑ i, z i) / n' := by linarith
    have hl : Real.log (1 - (∑ i, z i) / n') ≤ Real.log (1 - q) + 1 / 2 := by
      have h4 : Real.log ((1 - (∑ i, z i) / n') / (1 - q)) ≤ (1 - (∑ i, z i) / n') / (1 - q) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hz hq0)
      have h5 : (1 - (∑ i, z i) / n') / (1 - q) - 1 ≤ 1 / 2 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hq0]
        linarith
      rw [Real.log_div hz.ne' hq0.ne'] at h4
      linarith
    have hc : (∑ i, y i) / n < (∑ i, z i) / n' ∧ (∑ i, z i) / n' < 1 :=
      ⟨by linarith, by linarith⟩
    rw [meanGuard_apply, ite_eq_left hc]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hexp {m : ℕ} (hm : (n : ℝ) ≤ m) :
      Real.exp (-(2 * δ ^ 2 * m)) ≤ Real.exp (-(2 * δ ^ 2 * n)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hpow : (n : ℝ) ^ (1 / C) ≤ 1 + 2 * δ ^ 2 * n := by
    have h1 := rpow_one_add_le_one_add_mul_self (s := (n : ℝ) - 1) (by linarith)
      (p := 1 / C) (by positivity) (by rw [div_le_one hC0]; linarith)
    have h2 : 1 / C ≤ 2 * δ ^ 2 := by
      rw [one_div_le hC0 (by positivity)]
      exact le_max_left _ _
    have h3 : 1 / C * ((n : ℝ) - 1) ≤ 2 * δ ^ 2 * n :=
      mul_le_mul h2 (by linarith) (by linarith) (by positivity)
    rw [add_sub_cancel] at h1
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ Real.exp (-(2 * δ ^ 2 * n)) + Real.exp (-(2 * δ ^ 2 * n)) +
        Real.exp (-(2 * δ ^ 2 * n)) := by
      refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · rw [measureReal_prod_prod, probReal_univ, mul_one]
        exact measureReal_pi_bernoulli_le p hn hδ0.le (by norm_num)
      · rw [measureReal_prod_prod, probReal_univ, one_mul]
        exact (measureReal_pi_bernoulli_le q (hn.trans hnn') hδ0.le (by norm_num)).trans (hexp hnn)
      · rw [measureReal_prod_prod, probReal_univ, one_mul]
        exact (measureReal_pi_bernoulli_le q (hn.trans hnn') hδ0.le (by norm_num)).trans (hexp hnn)
    _ = 3 * Real.exp 1 * Real.exp (-(1 + 2 * δ ^ 2 * n)) := by
      have : Real.exp 1 * Real.exp (-(1 + 2 * δ ^ 2 * n)) = Real.exp (-(2 * δ ^ 2 * n)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination (-3) * this
    _ ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)) := by
      have := Real.exp_one_lt_d9
      gcongr
      linarith

/-- **(G2)** for `meanGuard`: `R = Ber(r)` and `R' = Ber(r')` with `q < r' < r`. -/
lemma reserve_meanGuard {q r : I} (hqr : (q : ℝ) < r) (hr : (r : ℝ) < 1) :
    ∃ R' ∈ bernLaws, (q : ℝ) < R'[id] ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y, 0 < f y) ∧
      R' = Ber((1 : ℝ), 0, r).withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ n' : ℕ, 1 ≤ n' → ∃ A : Set (Fin n' → ℝ), MeasurableSet A ∧
        1 - η⁻¹ * Real.exp (-(η * n')) ≤ (Measure.pi fun _ : Fin n' ↦ Ber((1 : ℝ), 0, q)).real A ∧
        ∀ z ∈ A, ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → ℝ,
          η * Real.exp (η * meanGuard n n' y z) ≤ ∏ i, f (y i) ∨ meanGuard n n' y z = 0 := by
  have hq0 : 0 ≤ (q : ℝ) := q.property.1
  have hr0 : 0 < (r : ℝ) := hq0.trans_lt hqr
  set t : ℝ := ((q : ℝ) + r) / 2 with ht
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hr1 : 0 < 1 - (r : ℝ) := by linarith
  -- `m` is the level under which the mean of `z` stays
  set m : ℝ := (q + t) / 2 with hm
  have hm1 : 0 < 1 - m := by linarith
  set a := Real.log (t / r) with ha
  set b := Real.log ((1 - t) / (1 - r)) with hb
  have ha1 : 1 - r / t ≤ a := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hr0)
    rwa [inv_div] at this
  have hb1 : 1 - (1 - r) / (1 - t) ≤ b := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos ht1 hr1)
    rwa [inv_div] at this
  have hab : a ≤ b := (Real.log_nonpos (by positivity) ((div_le_one hr0).2 (by linarith))).trans
    (Real.log_nonneg ((one_le_div hr1).2 (by linarith)))
  set κ := m * a + (1 - m) * b with hκ
  have hκ0 : 0 < κ := by
    have h1 : 0 < (r - t) * (t - m) / (t * (1 - t)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos ht0 ht1)
    have h2 : m * (1 - r / t) + (1 - m) * (1 - (1 - r) / (1 - t)) =
        (r - t) * (t - m) / (t * (1 - t)) := by
      field_simp
      ring
    have h3 := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ m by linarith)
    have h4 := mul_le_mul_of_nonneg_left hb1 hm1.le
    linarith
  set Λ := 1 - Real.log (1 - m) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have := Real.log_nonpos hm1.le (by linarith)
    linarith
  set η := min (1 / 4) (min (2 * (m - q) ^ 2) (κ / Λ)) with hη
  have hmq : 0 < m - q := by linarith
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ 2 * (m - q) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η * Λ ≤ κ :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Ber((1 : ℝ), 0, ⟨t, htI⟩), ⟨_, by linarith, rfl⟩, by rw [integral_bernoulli]; linarith,
    fun y ↦ Real.exp (y * a + (1 - y) * b), by fun_prop, fun _ ↦ Real.exp_pos _, ?_, η, hη0, hη1,
    fun n' hn' ↦ ⟨{z | (∑ i, z i) / n' < m}, measurableSet_lt (by fun_prop) measurable_const, ?_,
      fun z hz n hn y ↦ ?_⟩⟩
  · -- the density at `1` is `t / r`, and at `0` it is `(1 - t) / (1 - r)`
    have h1 : Real.exp (1 * a + (1 - 1) * b) * r = t := by
      rw [one_mul, sub_self, zero_mul, add_zero, ha, Real.exp_log (by positivity)]
      field_simp
    have h0 : Real.exp (0 * a + (1 - 0) * b) * (1 - r) = 1 - t := by
      rw [zero_mul, sub_zero, one_mul, zero_add, hb, Real.exp_log (by positivity)]
      field_simp
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ, bernoulliMeasure_def,
      bernoulliMeasure_def, lintegral_add_measure, lintegral_add_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, Pi.mul_apply, ENNReal.smul_def, smul_eq_mul]
    have e (x : unitInterval) : ((unitInterval.toNNReal x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x :=
      (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal x)).symm
    have e1 : (unitInterval.toNNReal r : ℝ≥0∞) * ENNReal.ofReal (Real.exp (1 * a + (1 - 1) * b))
        = unitInterval.toNNReal ⟨t, htI⟩ := by
      rw [e, e, ← ENNReal.ofReal_mul hr0.le, mul_comm, h1]
    have e0 : (unitInterval.toNNReal (unitInterval.symm r) : ℝ≥0∞)
        * ENNReal.ofReal (Real.exp (0 * a + (1 - 0) * b))
        = unitInterval.toNNReal (unitInterval.symm ⟨t, htI⟩) := by
      rw [e, e, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, ← ENNReal.ofReal_mul hr1.le,
        mul_comm, h0]
    rw [← mul_assoc, ← mul_assoc, e1, e0]
  · have h1 := measureReal_pi_bernoulli_le q hn' hmq.le (s := 1) (by norm_num)
    have h2 : {z : Fin n' → ℝ | (∑ i, z i) / n' < m} =
        {z | m - q ≤ 1 * ((∑ i, z i) / n' - q)}ᶜ := by
      ext z
      simp
    rw [h2, probReal_compl_eq_one_sub (measurableSet_le measurable_const (by fun_prop))]
    have h3 : Real.exp (-(2 * (m - q) ^ 2 * n')) ≤ η⁻¹ * Real.exp (-(η * n')) := by
      have h4 : Real.exp (-(2 * (m - q) ^ 2 * n')) ≤ Real.exp (-(η * n')) := by gcongr
      exact h4.trans (le_mul_of_one_le_left (Real.exp_pos _).le
        ((one_le_inv₀ hη0).2 (by linarith)))
    linarith
  · by_cases hc : (∑ i, y i) / n < (∑ i, z i) / n' ∧ (∑ i, z i) / n' < 1
    · left
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hz : (∑ i, z i) / n' < m := hz
      have h1 : (meanGuard n n' y z : ℝ) ≤ n * Λ := by
        rw [meanGuard_apply, ite_eq_left hc, Real.coe_toNNReal']
        refine max_le (mul_le_mul_of_nonneg_left ?_ hn0.le) (by positivity)
        have := Real.log_le_log hm1 (show 1 - m ≤ 1 - (∑ i, z i) / n' by linarith)
        linarith
      have h2 : ∑ i, (y i * a + (1 - y i) * b) =
          n * ((∑ i, y i) / n * a + (1 - (∑ i, y i) / n) * b) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib]
        simp
        field_simp
      have h3 : κ ≤ (∑ i, y i) / n * a + (1 - (∑ i, y i) / n) * b := by
        nlinarith [hc.1.trans hz]
      rw [← Real.exp_sum, h2]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)).trans
        (Real.exp_le_exp.2 ?_)
      calc η * (meanGuard n n' y z : ℝ) ≤ η * (n * Λ) := by gcongr
        _ = n * (η * Λ) := by ring
        _ ≤ _ := by gcongr; exact hη3.trans h3
    · right
      exact ite_eq_right hc

/-- **Witness** of `IsGuard` and `IsStrongGuard`: `meanGuard` is a strong guard for `bernLaws`. -/
lemma isStrongGuard_meanGuard : IsStrongGuard bernLaws meanGuard := by
  have h : ∀ P ∈ bernLaws, ∀ Q ∈ bernLaws, P[id] < Q[id] →
      ∃ c, dInf bernLaws P Q[id] < ENNReal.ofReal c ∧ meanGuard.Detects P Q c := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [integral_bernoulli, integral_bernoulli] at hpq
    refine ⟨_, ?_, detects_meanGuard hpq hq⟩
    have hq0 : 0 < 1 - (q : ℝ) := sub_pos.2 hq
    have hlog : Real.log (1 - q) ≤ 0 := Real.log_nonpos hq0.le (by linarith [q.property.1])
    rw [integral_bernoulli, dInf_bernLaws hpq.le hq]
    refine (Incognita.P006.KnownCases.klBer_le_ofReal_log hpq.le hq).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_)
    rw [Real.log_div (by linarith) hq0.ne']
    have : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [p.property.1])
    linarith
  refine ⟨⟨fun P hP Q hQ hPQ ↦ ?_, fun P hP Q hQ hPQ ↦ ?_, ?_⟩, h⟩
  · obtain ⟨c, hc, -⟩ := h P hP Q hQ hPQ
    exact (hc.trans ENNReal.ofReal_lt_top).ne
  · obtain ⟨c, -, hc⟩ := h P hP Q hQ hPQ
    exact ⟨c, hc⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨q, hq, rfl⟩ hqr
    rw [integral_bernoulli, integral_bernoulli] at hqr
    rw [integral_bernoulli]
    exact reserve_meanGuard hqr hr

/-! ### An admissible schedule -/

/-- A crude bound of the number of samples of a test, for `β₀ = 1`. -/
lemma maxSamples_one_le {j : ℕ} (hj : 1 ≤ j) : Lift.maxSamples 1 j ≤ 48 * j ^ 2 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog : 0 ≤ Real.log j := Real.log_nonneg hj1
  have hβ : 1 ≤ Lift.beta 1 j := by unfold Lift.beta; linarith
  have hη : Lift.eta 1 j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  have hm : Lift.numDuels 1 j ≤ 3 * j := by
    refine Nat.ceil_le.2 ?_
    push_cast
    exact mul_le_mul (by linarith) (div_le_self (by linarith) hβ) (by positivity) (by norm_num)
  have hT : Lift.duelLength 1 j ≤ 4 * j := by
    have h1 : Real.exp (Lift.beta 1 j) ≤ Real.exp 1 * j := by
      have h2 : Lift.beta 1 j ≤ 1 + Real.log j := by unfold Lift.beta; linarith
      refine (Real.exp_le_exp.2 h2).trans_eq ?_
      rw [Real.exp_add, Real.exp_log (by linarith)]
    refine Nat.ceil_le.2 (h1.trans ?_)
    push_cast
    have := Real.exp_one_lt_d9
    gcongr
    linarith
  calc Lift.maxSamples 1 j ≤ 4 * (3 * j) * (4 * j) := by unfold Lift.maxSamples; gcongr
    _ = 48 * j ^ 2 := by ring

/-- **Witness** of `LiftSchedule.IsAdmissible`: the schedule of `Lift_3` on the grid
`t_ℓ = 2^{2^{ℓ-1}}`, for `β₀ = 1`; here `A = 2` and `k₀ = 6`. -/
lemma isAdmissible_threeEnds_dexpTwo :
    (LiftSchedule.threeEnds dexpTwo).IsAdmissible (Fintype.card Bool) 1 := by
  have ht {k : ℕ} (hk : 1 ≤ k) : dexpTwo.t k = 2 ^ 2 ^ (k - 1) := Grid.doublyExp_t hk
  have hl {k : ℕ} (hk : 1 ≤ k) : Real.log (dexpTwo.t k) = 2 ^ (k - 1) * Real.log 2 := by
    rw [ht hk]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hlev {k : ℕ} (hk : 1 ≤ k) : (LiftSchedule.threeEnds dexpTwo).level
      ((LiftSchedule.threeEnds dexpTwo).stop k) =
        (LiftSchedule.threeEnds dexpTwo).testLevel k := rfl
  refine ⟨⟨2, 6, by norm_num, by norm_num, fun k hk ↦ ⟨?_, ?_⟩⟩, fun δ _ ↦ ?_⟩
  · rw [hlev (by omega), LiftSchedule.threeEnds_testLevel _ (by omega),
      LiftSchedule.threeEnds_testLevel _ (by omega)]
    refine Nat.ceil_le.2 ?_
    push_cast
    have h1 := Nat.le_ceil (Real.log (dexpTwo.t (k + 2)))
    have h2 : Real.log (dexpTwo.t (k + 1 + 2)) = 2 * Real.log (dexpTwo.t (k + 2)) := by
      rw [hl (by omega), hl (by omega), show k + 1 + 2 - 1 = (k + 2 - 1) + 1 by omega, pow_succ]
      ring
    linarith
  · -- all the rounds of the batch `k + 1` have the level `i_{k+1}`
    have hall : {t ∈ Finset.Ioc ((LiftSchedule.threeEnds dexpTwo).stop k)
        ((LiftSchedule.threeEnds dexpTwo).stop (k + 1)) |
          (LiftSchedule.threeEnds dexpTwo).testLevel (k + 1) ≤
            (LiftSchedule.threeEnds dexpTwo).level t} =
        Finset.Ioc (dexpTwo.t k) (dexpTwo.t (k + 1)) := by
      refine Finset.filter_true_of_mem fun t h ↦ ?_
      have h' : dexpTwo.t k < t ∧ t ≤ dexpTwo.t (k + 1) := Finset.mem_Ioc.1 h
      have hb : dexpTwo.batchOf (t - 1) = k + 1 :=
        dexpTwo.batchOf_eq_iff.2 ⟨by omega, by omega⟩
      rw [LiftSchedule.threeEnds_testLevel _ (by omega)]
      simp only [LiftSchedule.threeEnds, Grid.levelThree, hb, le_refl]
    rw [hall, Nat.card_Ioc, hlev (by omega), LiftSchedule.threeEnds_testLevel _ (by omega)]
    set j := ⌈Real.log (dexpTwo.t (k + 1 + 2))⌉₊
    set N := 2 ^ (k - 1) with hN
    have hN32 : 32 ≤ N := Nat.pow_le_pow_right (n := 2) two_pos (show 5 ≤ k - 1 by omega)
    have hj1 : 1 ≤ j := Nat.one_le_ceil_iff.2 (dexpTwo.logEnd_pos (by omega))
    have hj : j ≤ 8 * N := by
      refine Nat.ceil_le.2 ?_
      rw [hl (by omega), show k + 1 + 2 - 1 = (k - 1) + 3 by omega, pow_add, hN]
      push_cast
      have h1 := Real.log_two_lt_d9
      have h2 : (0 : ℝ) < 2 ^ (k - 1) := by positivity
      nlinarith
    have hpow : ∀ n : ℕ, 32 ≤ n → 6144 * n ^ 2 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ 2 n]
        nlinarith
    have h1 : dexpTwo.t k = 2 ^ N := ht (by omega)
    have h2 : dexpTwo.t (k + 1) = 2 ^ N * 2 ^ N := by
      rw [ht (by omega), ← pow_add, hN, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      congr 1
      ring
    have h3 : Fintype.card Bool * Lift.maxSamples 1 j ≤ 6144 * N ^ 2 := by
      have := (maxSamples_one_le hj1).trans
        (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left hj 2))
      rw [Fintype.card_bool]
      nlinarith
    have h4 : 2 ^ N + 2 ^ N ≤ 2 ^ N * 2 ^ N := by
      have : 2 ≤ 2 ^ N := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos (by omega)
      nlinarith
    have h5 := hpow N hN32
    rw [h1, h2]
    omega
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [LiftSchedule.threeEnds_testLevel _ hk]
    simp only [LiftSchedule.threeEnds, mul_zero, add_zero, one_mul]
    exact Nat.le_ceil _

/-! ### A fragile class -/

/-- The points `1 / (i + 3)`, smaller than `1 / 2`. -/
noncomputable def fragilePoint (i : ℕ) : ℝ := 1 / (i + 3)

lemma fragilePoint_mem (i : ℕ) : fragilePoint i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fragilePoint
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩

lemma fragilePoint_lt (i : ℕ) : fragilePoint i < 1 / 2 := by
  unfold fragilePoint
  exact one_div_lt_one_div_of_lt two_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])

lemma fragilePoint_pos (i : ℕ) : 0 < fragilePoint i := by
  unfold fragilePoint
  positivity

/-- The law that charges the point `1 / (i + 3)` with the mass `2^{-(i+1)}`. -/
noncomputable def fragileMix : Measure ℝ :=
  Measure.sum fun i : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (i + 1) • Measure.dirac (fragilePoint i)

lemma fragileMix_mem : fragileMix ∈ unitLaws := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp [fragileMix, Measure.sum_apply _ MeasurableSet.univ, ENNReal.tsum_geometric_add_one,
      ENNReal.one_sub_inv_two, ENNReal.inv_mul_cancel]
  · rw [fragileMix, Measure.ae_sum_iff]
    exact fun i ↦
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (fragilePoint_mem i)) _

lemma fragileMix_singleton (i : ℕ) : fragileMix {fragilePoint i} = (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
  rw [fragileMix, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single i]
  · simp
  · intro j hj
    have : fragilePoint j ≠ fragilePoint i := fun h ↦ hj (by
      unfold fragilePoint at h
      rw [one_div, one_div] at h
      exact_mod_cast add_right_cancel (inv_injective h))
    simp [this]

/-- The laws `P^±` of the fragile class: a quarter of `fragileMix`, and the mass `3/4` at `z`. -/
noncomputable def fragileEnd (z : ℝ) : Measure ℝ :=
  (1 / 4 : ℝ≥0∞) • fragileMix + (3 / 4 : ℝ≥0∞) • Measure.dirac z

lemma fragileEnd_mem {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : fragileEnd z ∈ unitLaws :=
  smul_add_smul_mem_unitLaws fragileMix_mem (dirac_mem_unitLaws hz) (by
    rw [ENNReal.div_add_div_same, show (1 + 3 : ℝ≥0∞) = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

/-- The mean of `fragileEnd z` is between `3z/4` and `1/4 + 3z/4`. -/
lemma integral_fragileEnd (z : ℝ) :
    (fragileEnd z)[id] ∈ Set.Icc (3 / 4 * z) (1 / 4 + 3 / 4 * z) := by
  have := fragileMix_mem.1
  have hint : Integrable id fragileMix := Integrable.of_mem_Icc 0 1 aemeasurable_id fragileMix_mem.2
  have h0 : 0 ≤ ∫ x, id x ∂fragileMix :=
    integral_nonneg_of_ae (fragileMix_mem.2.mono fun x hx ↦ hx.1)
  have h1 : ∫ x, id x ∂fragileMix ≤ 1 :=
    (integral_mono_ae hint (integrable_const 1) (fragileMix_mem.2.mono fun x hx ↦ hx.2)).trans_eq
      (by simp)
  have h : (fragileEnd z)[id] = 1 / 4 * ∫ x, id x ∂fragileMix + 3 / 4 * z := by
    rw [fragileEnd, integral_add_measure (hint.smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by
        exact ENNReal.div_ne_top (by norm_num) (by norm_num))),
      integral_smul_measure, integral_smul_measure, integral_dirac]
    simp
  rw [h]
  constructor <;> linarith

/-- `KL(δ_{1/(i+3)}, P^±) = log 4 + (i + 1) log 2`. -/
lemma klDiv_fragileEnd {z : ℝ} (hz : z = 0 ∨ z = 1) (i : ℕ) :
    klDiv (Measure.dirac (fragilePoint i)) (fragileEnd z) =
      ENNReal.ofReal (Real.log 4 + (i + 1) * Real.log 2) := by
  have hzI : z ∈ Set.Icc (0 : ℝ) 1 := by rcases hz with rfl | rfl <;> simp
  have hne : z ≠ fragilePoint i := by
    have h1 := fragilePoint_pos i
    have h2 := fragilePoint_lt i
    rcases hz with rfl | rfl
    · exact h1.ne
    · exact fun h ↦ by linarith
  have := (fragileEnd_mem hzI).1
  have hval : fragileEnd z {fragilePoint i} = 1 / 4 * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
    simp [fragileEnd, fragileMix_singleton, hne]
  rw [klDiv_dirac_left (by rw [hval]; simp), measureReal_def, hval]
  congr 1
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp [Real.log_inv]
  ring

/-- The fragile class: `P⁻`, `P⁺`, `Q = δ_{1/2}` and the laws `P_i = δ_{1/(i+3)}`. -/
noncomputable def fragileLaws : Set (Measure ℝ) :=
  {fragileEnd 0, fragileEnd 1, Measure.dirac (1 / 2)} ∪
    Set.range fun i ↦ Measure.dirac (fragilePoint i)

lemma fragileLaws_subset_unitLaws : fragileLaws ⊆ unitLaws := by
  rintro _ ((rfl | rfl | rfl) | ⟨i, rfl⟩)
  exacts [fragileEnd_mem (by simp), fragileEnd_mem (by simp), dirac_mem_unitLaws (by norm_num),
    dirac_mem_unitLaws (fragilePoint_mem i)]

lemma isLawClass_fragileLaws : IsLawClass fragileLaws where
  nonempty := ⟨_, Or.inr ⟨0, rfl⟩⟩
  isProbabilityMeasure P hP := (fragileLaws_subset_unitLaws hP).1
  integrable P hP := by
    have := (fragileLaws_subset_unitLaws hP).1
    exact Integrable.of_mem_Icc 0 1 aemeasurable_id (fragileLaws_subset_unitLaws hP).2

/-- `P⁺` is the only law of the class with a mean larger than `1/2`. -/
lemma dInf_fragileLaws (i : ℕ) :
    dInf fragileLaws (Measure.dirac (fragilePoint i)) (Measure.dirac (1 / 2 : ℝ))[id] =
      ENNReal.ofReal (Real.log 4 + (i + 1) * Real.log 2) := by
  have h1 := (integral_fragileEnd 1).1
  rw [integral_dirac, ← klDiv_fragileEnd (Or.inr rfl) i]
  refine le_antisymm (dInf_le (Or.inl (Or.inr (Or.inl rfl))) (by simp only [id] at h1 ⊢; linarith))
    (le_dInf_iff.2 ?_)
  rintro _ ((rfl | rfl | rfl) | ⟨j, rfl⟩) h
  · have h0 := (integral_fragileEnd 0).2
    simp only [id] at h h0
    linarith
  · exact le_rfl
  · rw [integral_dirac] at h
    exact absurd h (lt_irrefl _)
  · rw [integral_dirac] at h
    exact absurd h (fragilePoint_lt j).not_gt

/-- **Witness** of `IsFragile`, with its data. -/
lemma fragileLaws_data : Measure.dirac (1 / 2 : ℝ) ∈ fragileLaws ∧ fragileEnd 0 ∈ fragileLaws ∧
    fragileEnd 1 ∈ fragileLaws ∧ (fragileEnd 0)[id] < (Measure.dirac (1 / 2 : ℝ))[id] ∧
    (Measure.dirac (1 / 2 : ℝ))[id] < (fragileEnd 1)[id] ∧
    klDiv (Measure.dirac (fragilePoint 0)) (fragileEnd 0) ≠ ⊤ ∧
    klDiv (Measure.dirac (fragilePoint 0)) (fragileEnd 1) ≠ ⊤ ∧
    (∀ i, Measure.dirac (fragilePoint i) ∈ fragileLaws ∧
      (Measure.dirac (fragilePoint i))[id] < (Measure.dirac (1 / 2 : ℝ))[id] ∧
      dInf fragileLaws (Measure.dirac (fragilePoint i)) (Measure.dirac (1 / 2 : ℝ))[id] ≠ ⊤) ∧
    Tendsto (fun i ↦ dInf fragileLaws (Measure.dirac (fragilePoint i))
      (Measure.dirac (1 / 2 : ℝ))[id]) atTop (𝓝 ⊤) ∧
    limsup (fun i ↦ klDiv (Measure.dirac (fragilePoint i)) (fragileEnd 0) /
      dInf fragileLaws (Measure.dirac (fragilePoint i)) (Measure.dirac (1 / 2 : ℝ))[id]) atTop ≤ 1 ∧
    limsup (fun i ↦ klDiv (Measure.dirac (fragilePoint i)) (fragileEnd 1) /
      dInf fragileLaws (Measure.dirac (fragilePoint i)) (Measure.dirac (1 / 2 : ℝ))[id]) atTop ≤
        1 := by
  have h0 := (integral_fragileEnd 0).2
  have h1 := (integral_fragileEnd 1).1
  have hQ : (Measure.dirac (1 / 2 : ℝ))[id] = 1 / 2 := integral_dirac _ _
  simp only [dInf_fragileLaws, klDiv_fragileEnd (Or.inl rfl), klDiv_fragileEnd (Or.inr rfl)]
  refine ⟨Or.inl (Or.inr (Or.inr rfl)), Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl rfl)),
    by linarith, by linarith, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top,
    fun i ↦ ⟨Or.inr ⟨i, rfl⟩, ?_, ENNReal.ofReal_ne_top⟩,
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
        (Real.log_pos one_lt_two))),
    limsup_le_of_le (by isBoundedDefault) (.of_forall fun _ ↦ ENNReal.div_self_le_one),
    limsup_le_of_le (by isBoundedDefault) (.of_forall fun _ ↦ ENNReal.div_self_le_one)⟩
  rw [integral_dirac, hQ]
  exact fragilePoint_lt i

lemma isFragile_fragileLaws : IsFragile fragileLaws := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fragileLaws_data
  exact ⟨_, h1, _, h2, _, h3, h4, h5, ⟨_, inferInstance, h6, h7⟩, _, h8⟩

/-! ### A learner of `𝓜_0` with bounded costs on the instances `(P_i, Q)` -/

/-- On an instance of two Dirac laws with one arm `a` of law `δ_y`, `y < 1/2`, and the other of law
`δ_{1/2}`, the learner `firstRewardAlg true false g` pulls `a` at most `t_1` times. -/
lemma integral_pullCount_firstRewardAlg_le (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ)
    [IsMarkovKernel ν] {a : Bool} {y : ℝ} (hy : y < 1 / 2) (ha : ν a = Measure.dirac y)
    (hb : ∀ b ≠ a, ν b = Measure.dirac (1 / 2)) (t : ℕ) :
    ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (firstRewardAlg true false g) (Environment.bandit ν)) ≤ g.t 1 := by
  set μ := trajMeasure (firstRewardAlg true false g) (Environment.bandit ν)
  have h := IT.isAlgEnvSeq_trajMeasure (firstRewardAlg true false g) (Environment.bandit ν)
  have hact : ∀ᵐ ω ∂μ, ∀ n, IT.action n ω =
      firstRewardNext true false g n (history IT.obs IT.action IT.feedback n ω, IT.obs n ω) := by
    rw [ae_all_iff]
    exact fun n ↦ h.action_ae_eq_deterministic n
  have h1 : 0 < g.t 1 := two_pos.trans_le g.two_le_t_one
  -- the first reward is the value of the arm `true`
  have hfb : ∀ᵐ ω ∂μ, (IT.feedback 0 ω < 1 / 2 ↔ a = true) := by
    have hA : IT.action 0 =ᵐ[μ] fun _ ↦ true := by
      filter_upwards [hact] with ω hω
      rw [hω 0, firstRewardNext, dite_eq_right (by omega)]
    have hmap : μ.map (IT.action 0) = Measure.dirac true := by
      rw [Measure.map_congr hA, Measure.map_const, measure_univ, one_smul]
    have hlaw := (Learning.IsAlgEnvSeq.hasCondDistrib_feedback_bandit h 0).hasLaw_comp
    rw [hmap, Measure.dirac_bind ν.measurable] at hlaw
    refine (hlaw.ae_iff (p := fun x : ℝ ↦ (x < 1 / 2 ↔ a = true)) ?_).2 ?_
    · have hms : MeasurableSet {x : ℝ | x < 1 / 2} := measurableSet_Iio
      exact (measurableSet_setOfPred.1 hms).iff measurable_const
    · by_cases hat : a = true
      · rw [← hat, ha, ae_dirac_eq]
        simpa [hat] using hy
      · rw [hb true (Ne.symm hat), ae_dirac_eq]
        simp [hat]
  have hle : ∀ᵐ ω ∂μ, pullCount IT.action a t ω ≤ g.t 1 := by
    filter_upwards [hact, hfb] with ω hω h0
    rw [pullCount_eq_sum, ← Finset.card_filter]
    refine (Finset.card_le_card (t := Finset.range (g.t 1)) fun n hn ↦ ?_).trans_eq
      (Finset.card_range _)
    rw [Finset.mem_range]
    by_contra hlt
    have h2 := (Finset.mem_filter.1 hn).2
    rw [hω n, firstRewardNext, dite_eq_left (not_lt.1 hlt)] at h2
    split_ifs at h2 with h3
    · exact absurd (h2.trans (h0.1 h3)) (by simp)
    · exact h3 (h0.2 h2.symm)
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
    (integrable_const (g.t 1 : ℝ)) ?_).trans_eq (by simp)
  filter_upwards [hle] with ω hω using Nat.cast_le.2 hω

/-- So the costs of this learner on these instances are `o(log t_ℓ)`. -/
lemma limsup_firstRewardAlg_le (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ)
    [IsMarkovKernel ν] {a : Bool} {y : ℝ} (hy : y < 1 / 2) (ha : ν a = Measure.dirac y)
    (hb : ∀ b ≠ a, ν b = Measure.dirac (1 / 2)) (c : ℝ≥0∞) :
    limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (firstRewardAlg true false g) (Environment.bandit ν))) /
        Real.log (g.t ℓ))) atTop ≤ c := by
  have h0 : Tendsto (fun ℓ ↦ ENNReal.ofReal ((g.t 1 : ℝ) / Real.log (g.t ℓ))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (g.tendsto_logEnd_atTop.const_div_atTop (g.t 1 : ℝ))
    rwa [ENNReal.ofReal_zero] at this
  refine ((limsup_le_limsup (.of_forall fun ℓ ↦ ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (integral_pullCount_firstRewardAlg_le g ν hy ha hb _)
      (g.logEnd_nonneg ℓ))) (by isBoundedDefault) (by isBoundedDefault)).trans_eq
        h0.limsup_eq).trans zero_le

/-! ### Theorems `thm:schedule`, `thm:exact` and `thm:price`, Lemma `lem:params` -/

/-- `Incognita.Statements.P019.schedule_transfer`: `bernLaws`, KL-UCB, `β₀ = 1`, the schedule of
`Lift_3` on the grid `dexpTwo`, whose confidences are `0`, and the example instance. The three
alternatives for the guard hold: (a) with `Ψ = 0`, (b) and (c) with `Ψ = meanGuard`. -/
lemma schedule_transfer_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (box : Algorithm Unit (Fin 2) ℝ)
      (β₀ : ℝ) (g : Grid (Fintype.card Bool)) (D : LiftSchedule) (Ψ : TwoSampleStatistic)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧
      IsLogarithmicBox F box ∧ 1 ≤ β₀ ∧ D.IsSchedule g ∧ D.IsAdmissible (Fintype.card Bool) β₀ ∧
      (∀ k, 1 ≤ k → D.conf k = 0) ∧ (IsGuard F Ψ ∧ Tendsto D.conf atTop (𝓝 0)) ∧
      IsStrongGuard F Ψ ∧ ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a :=
  ⟨bernLaws, (Fintype.equivFin Bool).symm, klucb, 1, dexpTwo, LiftSchedule.threeEnds dexpTwo,
    meanGuard, exampleBandit, inferInstance, false, isLawClass_bernLaws, two_le_card_bool,
    isOptimalBox_klucb.isLogarithmicBox, le_rfl, LiftSchedule.isSchedule_threeEnds _,
    isAdmissible_threeEnds_dexpTwo, fun _ _ ↦ rfl,
    ⟨isStrongGuard_meanGuard.toIsGuard, tendsto_const_nhds⟩, isStrongGuard_meanGuard,
    exampleBandit_mem, exampleBandit_gap⟩

/-- `Incognita.Statements.P019.exact_strong_guard`: `bernLaws`, KL-UCB, `β₀ = 1`, `meanGuard` and,
for the quantifiers of the conclusion, `x = 2`, the grid `dexpTwo` and the example instance. The
hypotheses of `exact_guard` hold too. -/
lemma exact_strong_guard_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (box : Algorithm Unit (Fin 2) ℝ)
      (β₀ : ℝ) (Ψ : TwoSampleStatistic) (x : ℝ) (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧
      IsLogarithmicBox F box ∧ 1 ≤ β₀ ∧ IsStrongGuard F Ψ ∧ IsGuard F Ψ ∧ 1 ≤ x ∧
      Tendsto g.ratio atTop (𝓝 x) ∧ g.HasLongBatches ∧ ν ∈ productClass (fun _ ↦ F) ∧
      0 < gap ν a :=
  ⟨bernLaws, (Fintype.equivFin Bool).symm, klucb, 1, meanGuard, 2, dexpTwo, exampleBandit,
    inferInstance, false, isLawClass_bernLaws, two_le_card_bool,
    isOptimalBox_klucb.isLogarithmicBox, le_rfl, isStrongGuard_meanGuard,
    isStrongGuard_meanGuard.toIsGuard, one_le_two, tendsto_ratio_doublyExp _,
    hasLongBatches_doublyExp _, exampleBandit_mem, exampleBandit_gap⟩

/-- `Incognita.Statements.P019.exact_guard`: see `exact_strong_guard_satisfiable`. -/
alias exact_guard_satisfiable := exact_strong_guard_satisfiable

/-- `Incognita.Statements.P019.exact_fragile`: `fragileLaws`, KL-UCB and `x = 2`. -/
lemma exact_fragile_satisfiable :
    ∃ (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) (x : ℝ), IsLawClass F ∧
      2 ≤ Fintype.card Bool ∧ IsLogarithmicBox F box ∧ IsFragile F ∧ 1 ≤ x :=
  ⟨fragileLaws, klucb, 2, isLawClass_fragileLaws, two_le_card_bool,
    isLogarithmicBox_klucb fragileLaws_subset_unitLaws, isFragile_fragileLaws, one_le_two⟩

/-- `Incognita.Statements.P019.exact_fragile_growth`: `fragileLaws` with its laws, KL-UCB, `x = 2`,
the learner `firstRewardAlg true false`, whose costs on the instances `(P_i, Q)` are bounded, and
`f = 1`. -/
lemma exact_fragile_growth_satisfiable :
    ∃ (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) (x : ℝ) (Q Pm Pp G : Measure ℝ)
      (P : ℕ → Measure ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (f : ℕ → ℝ),
      IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧ IsLogarithmicBox F box ∧ 1 ≤ x ∧
      (Q ∈ F ∧ Pm ∈ F ∧ Pp ∈ F ∧ Pm[id] < Q[id] ∧ Q[id] < Pp[id] ∧ klDiv G Pm ≠ ⊤ ∧
        klDiv G Pp ≠ ⊤ ∧ (∀ i, P i ∈ F ∧ (P i)[id] < Q[id] ∧ dInf F (P i) Q[id] ≠ ⊤) ∧
        Tendsto (fun i ↦ dInf F (P i) Q[id]) atTop (𝓝 ⊤) ∧
        limsup (fun i ↦ klDiv (P i) Pm / dInf F (P i) Q[id]) atTop ≤ 1 ∧
        limsup (fun i ↦ klDiv (P i) Pp / dInf F (P i) Q[id]) atTop ≤ 1) ∧
      IsProbabilityMeasure G ∧ InfoModel (1 : ℕ∞) π ∧
      (∀ g : Grid (Fintype.card Bool), Tendsto g.ratio atTop (𝓝 x) → g.HasLongBatches →
        ∀ (i : ℕ) (ν : Kernel Bool ℝ) [IsMarkovKernel ν] (a : Bool), ν a = P i →
          (∀ b ≠ a, ν b = Q) →
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop ≤
                ENNReal.ofReal (x ^ 2) * (dInf F (P i) Q[id])⁻¹) ∧
      (∀ t, 1 ≤ t → 0 < f t) ∧
      (fun t : ℕ ↦ Real.log (f t)) =o[atTop] fun t : ℕ ↦ Real.log t :=
  ⟨fragileLaws, klucb, 2, _, _, _, _, _, firstRewardAlg true false, fun _ ↦ 1,
    isLawClass_fragileLaws, two_le_card_bool, isLogarithmicBox_klucb fragileLaws_subset_unitLaws,
    one_le_two, fragileLaws_data, inferInstance, (infoModel_firstRewardAlg true false).mono zero_le,
    fun g _ _ i ν _ _ ha hb ↦ limsup_firstRewardAlg_le g ν (fragilePoint_lt i) ha hb _,
    fun _ _ ↦ one_pos, by simpa only [Real.log_one] using Asymptotics.isLittleO_zero _ _⟩

/-- In the example instance, `𝒦_a > 0` for the sub-optimal arm. -/
lemma exampleBandit_dInf_pos :
    0 < dInf bernLaws (exampleBandit false) (⨆ b, (exampleBandit b)[id]) := by
  rw [Incognita.P006.iSup_bernoulliBandit_bool Incognita.P006.example_means.1,
    bernoulliBandit_apply]
  have h1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h2 : (7 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine (pos_iff_ne_zero.2 fun h ↦ ?_).trans_eq
    (dInf_bernLaws (p := ⟨1 / 2, h1⟩) (u := 7 / 10) (by norm_num) (by norm_num)).symm
  have := (klBer_eq_zero_iff h1 h2).1 h
  norm_num at this

/-- `Incognita.Statements.P019.price_lower`: `bernLaws`, `X = 1`, every `k`, HY and the example
instance. -/
lemma price_lower_satisfiable :
    ∃ (F : Set (Measure ℝ)) (X : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), IsLawClass F ∧
      2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧ (∀ k : ℕ, InfoModel (k : ℕ∞) π) ∧
      (∀ g ∈ longGridClass (Fintype.card Bool) X,
        IsConsistentAtBatchEnds (π g) g (productClass (fun _ ↦ F))) ∧
      ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a ∧ IsRegularPair F (ν a) (⨆ b, (ν b)[id]) ∧
      0 < dInf F (ν a) (⨆ b, (ν b)[id]) :=
  ⟨bernLaws, 1, hyFamily, exampleBandit, inferInstance, false, isLawClass_bernLaws,
    two_le_card_bool, le_rfl, Incognita.P014.hyFamily_price.1,
    fun g hg ↦ (Incognita.P014.hyFamily_price.2.1 g (longGridClass_subset_gridClass _ _ hg)).mono
      productClass_bernLaws_subset, exampleBandit_mem, exampleBandit_gap,
    isRegularPair_exampleBandit, exampleBandit_dInf_pos⟩

/-- `Incognita.Statements.P019.price_upper`: `bernLaws`, KL-UCB, `X = 2`, `β₀ = ε = 1` and, for the
quantifiers of the conclusion, the grid `dexpTwo` of `𝒢_2` and the example instance. -/
lemma price_upper_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (X : ℝ)
      (box : Algorithm Unit (Fin 2) ℝ) (β₀ ε : ℝ) (g : Grid (Fintype.card Bool))
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), IsLawClass F ∧
      2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧ IsOptimalBox F box ∧ 1 ≤ β₀ ∧ 0 < ε ∧
      g ∈ longGridClass (Fintype.card Bool) X ∧ ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a ∧
      IsRegularPair F (ν a) (⨆ b, (ν b)[id]) ∧ 0 < dInf F (ν a) (⨆ b, (ν b)[id]) :=
  ⟨bernLaws, (Fintype.equivFin Bool).symm, 2, klucb, 1, 1, dexpTwo, exampleBandit, inferInstance,
    false, isLawClass_bernLaws, two_le_card_bool, one_le_two, isOptimalBox_klucb, le_rfl, one_pos,
    doublyExp_mem_longGridClass _, exampleBandit_mem, exampleBandit_gap,
    isRegularPair_exampleBandit, exampleBandit_dInf_pos⟩

/-- `Incognita.Statements.P019.params_bounds`: `β₀ = 1` and `j = 1`. -/
lemma params_bounds_satisfiable : ∃ (β₀ : ℝ) (j : ℕ), 1 ≤ β₀ ∧ 1 ≤ j := ⟨1, 1, le_rfl, le_rfl⟩

/-! ### The lemmas on the duels and on `Lift` -/

/-- A sequence can be defined by a rule that gives each term from the previous ones. -/
lemma exists_forall_eq_rec {β : Type*} (f : (n : ℕ) → (Fin n → β) → β) :
    ∃ ω : ℕ → β, ∀ n, ω n = f n fun i ↦ ω i :=
  ⟨fun n ↦ Nat.strongRecOn n fun n ih ↦ f n fun i ↦ ih i i.isLt, fun n ↦ Nat.strongRecOn_eq _ n⟩

/-- **Witness** of the runs of `Lift` in `service`, `wrong_leader` and `planning`: there is one for
all the parameters, seeds and stacks. -/
lemma exists_lift_run {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) (D : LiftSchedule) (u : Lift.Seed α) (X : α → ℕ → ℝ) :
    ∃ ω : ℕ → Round Unit α ℝ, (∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω)) ∧
      ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω) := by
  obtain ⟨ω, hω⟩ := exists_forall_eq_rec fun n (h : Hist Unit α ℝ n) ↦
    (((), Lift.next e box β₀ Ψ D u n h,
      X (Lift.next e box β₀ Ψ D u n h) (pullCount' n h (Lift.next e box β₀ Ψ D u n h))) :
      Round Unit α ℝ)
  have hact n : IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω) :=
    congrArg Round.action (hω n)
  refine ⟨ω, hact, fun n ↦ ?_⟩
  rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback), hact]
  exact congrArg Round.feedback (hω n)

/-- **Witness** of the constants of `ℬ⁴_j` in `gain_size`, `gain_summable` and `planning`, for
`bernLaws`, `meanGuard` and the example instance. -/
lemma exists_guard_constants : ∃ b : Bool → Bool → ℝ, ∀ c o, 0 < gap exampleBandit c →
    gap exampleBandit o = 0 → meanGuard.Detects (exampleBandit c) (exampleBandit o) (b c o) ∧
      (IsStrongGuard bernLaws meanGuard → dInf bernLaws (exampleBandit c)
        (⨆ i, (exampleBandit i)[id]) < ENNReal.ofReal (b c o)) := by
  have h (c o : Bool) : ∃ b : ℝ, 0 < gap exampleBandit c → gap exampleBandit o = 0 →
      meanGuard.Detects (exampleBandit c) (exampleBandit o) b ∧
      (IsStrongGuard bernLaws meanGuard → dInf bernLaws (exampleBandit c)
        (⨆ i, (exampleBandit i)[id]) < ENNReal.ofReal b) := by
    by_cases hco : 0 < gap exampleBandit c ∧ gap exampleBandit o = 0
    · have ho : (exampleBandit o)[id] = ⨆ i, (exampleBandit i)[id] := (sub_eq_zero.1 hco.2).symm
      obtain ⟨b, hb, hd⟩ := isStrongGuard_meanGuard.detects_gt _ (exampleBandit_mem c) _
        (exampleBandit_mem o) (by rw [ho]; exact sub_pos.1 hco.1)
      exact ⟨b, fun _ _ ↦ ⟨hd, fun _ ↦ ho ▸ hb⟩⟩
    · exact ⟨0, fun h1 h2 ↦ (hco ⟨h1, h2⟩).elim⟩
  choose b hb using h
  exact ⟨b, hb⟩

/-- `Incognita.Statements.P019.chain_law`: KL-UCB, `β₀ = 1`, the example instance, its two arms and
the level `1`. The hypotheses of `chain_samples` and `chain_cost_mono` are among these, with any
seeds, stacks and number of duels. -/
lemma chain_law_satisfiable :
    ∃ (_ : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν)
      (c d : Bool) (j : ℕ) (_ : Lift.Seed Bool) (_ : Bool → ℕ → ℝ), 1 ≤ β₀ ∧ c ≠ d ∧ 1 ≤ j :=
  ⟨klucb, 1, exampleBandit, inferInstance, false, true, 1, fun _ _ ↦ 0, fun _ _ ↦ 0, le_rfl,
    Bool.false_ne_true, le_rfl⟩

/-- `Incognita.Statements.P019.chain_samples`: see `chain_law_satisfiable`. -/
alias chain_samples_satisfiable := chain_law_satisfiable

/-- `Incognita.Statements.P019.chain_cost_mono`: see `chain_law_satisfiable`. -/
alias chain_cost_mono_satisfiable := chain_law_satisfiable

/-- `Incognita.Statements.P019.votes`: `κ₀ = 1` and, for the quantifiers of the conclusion, for
every `b₀`, a larger `b`, `j = m = 1` and the coordinates of an infinite product of laws
`Ber(e^{-b})`. -/
lemma votes_satisfiable (b₀ : ℝ) :
    ∃ (κ₀ b η : ℝ) (j m : ℕ) (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (W : ℕ → (ℕ → Bool) → Bool) (q : ℝ), 1 ≤ κ₀ ∧ b₀ ≤ b ∧ η = b ^ (-(1 / 2 : ℝ)) ∧ 1 ≤ j ∧
      (1 + 2 * η) * (j / b) ≤ m ∧ (∀ i < 4 * m, Measurable (W i)) ∧
      iIndepFun (fun i : Fin (4 * m) ↦ W i) P ∧ (∀ i < 4 * m, P.real {ω | W i ω = true} = q) ∧
      q ≤ 4 * κ₀ * b * Real.exp (-b) := by
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  have hη : b ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let q : I := ⟨Real.exp (-b), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  refine ⟨1, b, _, 1, 1, Measure.infinitePi fun _ ↦ Ber(true, false, q), inferInstance,
    fun i ω ↦ ω i, q, le_rfl, le_max_left _ _, rfl, le_rfl, ?_, fun i _ ↦ measurable_pi_apply i,
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp Fin.val_injective,
    fun i _ ↦ ?_, ?_⟩
  · push_cast
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  · have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber(true, false, q))
      i).measureReal_preimage (MeasurableSet.singleton true).nullMeasurableSet
    rw [bernoulliMeasure_true_false_real_singleton] at h
    exact h
  · exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

/-- `Incognita.Statements.P019.one_duel`: `bernLaws`, KL-UCB, `Ber(1/2)` and `Ber(7/10)` and, for
the quantifiers of the conclusion, `β₀ = 1` and, for every `j`, the coordinates of an infinite
product. -/
lemma one_duel_satisfiable (j : ℕ) :
    ∃ (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) (P Q : Measure ℝ)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (β₀ : ℝ) (μ : Measure (ℕ → ℕ))
      (_ : IsProbabilityMeasure μ) (Y : ℕ → (ℕ → ℕ) → ℕ), IsLawClass F ∧ IsLogarithmicBox F box ∧
      P ∈ F ∧ Q ∈ F ∧ P[id] ≠ Q[id] ∧ 1 ≤ β₀ ∧
      (∀ i < 4 * Lift.numDuels β₀ j, HasLaw (Y i)
        ((trajMeasure box (Environment.bandit (pairBandit P Q))).map
          (pullCount IT.action 0 (Lift.duelLength β₀ j))) μ) ∧
      iIndepFun (fun i : Fin (4 * Lift.numDuels β₀ j) ↦ Y i) μ := by
  have hm : Measurable (pullCount (IT.action (𝓞 := Unit) (𝓐 := Fin 2) (𝓨 := ℝ)) 0
      (Lift.duelLength 1 j)) := measurable_pullCount (fun n ↦ IT.measurable_action n) _ _
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : I := ⟨7 / 10, by norm_num, by norm_num⟩
  let R : Measure ℕ := (trajMeasure klucb (Environment.bandit
    (pairBandit Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q)))).map
      (pullCount IT.action 0 (Lift.duelLength 1 j))
  have hR : IsProbabilityMeasure R := 
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨bernLaws, klucb, Ber((1 : ℝ), 0, p), Ber((1 : ℝ), 0, q), inferInstance, inferInstance, 1,
    Measure.infinitePi fun _ ↦ R, inferInstance, fun i ω ↦ ω i,
    isLawClass_bernLaws, isOptimalBox_klucb.isLogarithmicBox, ⟨p, by norm_num [p], rfl⟩,
    ⟨q, by norm_num [q], rfl⟩, ?_, le_rfl,
    fun i _ ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ R) i).hasLaw,
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp Fin.val_injective⟩
  rw [integral_bernoulli, integral_bernoulli]
  norm_num

/-- `Incognita.Statements.P019.errors`: see `main_three_ends_satisfiable`. -/
alias errors_satisfiable := main_three_ends_satisfiable

/-- `Incognita.Statements.P019.gain_size`: the instance of `schedule_transfer_satisfiable`, for
which the two alternatives for the guard hold, and the constants of `exists_guard_constants`;
`A = 1`. The hypotheses of `gain_summable` and `gain_rejection` are among these. -/
lemma gain_size_satisfiable :
    ∃ (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
      (g : Grid (Fintype.card Bool)) (D : LiftSchedule) (Ψ : TwoSampleStatistic)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (b : Bool → Bool → ℝ) (A : ℕ), IsLawClass F ∧
      2 ≤ Fintype.card Bool ∧ IsLogarithmicBox F box ∧ 1 ≤ β₀ ∧ D.IsSchedule g ∧
      D.IsAdmissible (Fintype.card Bool) β₀ ∧ (IsGuard F Ψ ∧ Tendsto D.conf atTop (𝓝 0)) ∧
      IsStrongGuard F Ψ ∧ ν ∈ productClass (fun _ ↦ F) ∧
      (∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
        (IsStrongGuard F Ψ → dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) ∧ 1 ≤ A :=
  have ⟨b, hb⟩ := exists_guard_constants
  ⟨bernLaws, klucb, 1, dexpTwo, LiftSchedule.threeEnds dexpTwo, meanGuard, exampleBandit,
    inferInstance, b, 1, isLawClass_bernLaws, two_le_card_bool,
    isOptimalBox_klucb.isLogarithmicBox, le_rfl, LiftSchedule.isSchedule_threeEnds _,
    isAdmissible_threeEnds_dexpTwo, ⟨isStrongGuard_meanGuard.toIsGuard, tendsto_const_nhds⟩,
    isStrongGuard_meanGuard, exampleBandit_mem, hb, le_rfl⟩

/-- `Incognita.Statements.P019.gain_summable`: see `gain_size_satisfiable`. -/
alias gain_summable_satisfiable := gain_size_satisfiable

/-- `Incognita.Statements.P019.gain_rejection`: see `gain_size_satisfiable`. -/
alias gain_rejection_satisfiable := gain_size_satisfiable

/-- `Incognita.Statements.P019.planning`: the instance of `gain_size_satisfiable`, for which the
alternatives for the guard hold, (a) with `Ψ = 0`, (b) and (c) with `Ψ = meanGuard`, the constants
`A` and `k₀` of this admissible schedule and, for every statistic and all seeds and stacks, a run of
`Lift`. The hypotheses of `service` and `wrong_leader` are among these, with `k = k₀ + 1`. -/
lemma planning_satisfiable :
    ∃ (F : Set (Measure ℝ)) (e : Fin (Fintype.card Bool) ≃ Bool) (box : Algorithm Unit (Fin 2) ℝ)
      (β₀ : ℝ) (g : Grid (Fintype.card Bool)) (D : LiftSchedule) (A k₀ : ℕ)
      (Ψ : TwoSampleStatistic) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (b : Bool → Bool → ℝ)
      (a : Bool), IsLawClass F ∧ 2 ≤ Fintype.card Bool ∧ IsLogarithmicBox F box ∧ 1 ≤ β₀ ∧
      D.IsSchedule g ∧ D.IsAdmissible (Fintype.card Bool) β₀ ∧ 1 ≤ A ∧ 1 ≤ k₀ ∧
      (∀ k, k₀ ≤ k → D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
        Fintype.card Bool * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
          #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t}) ∧
      ν ∈ productClass (fun _ ↦ F) ∧ (∀ k, 1 ≤ k → D.conf k = 0) ∧
      (IsGuard F Ψ ∧ Tendsto D.conf atTop (𝓝 0)) ∧ IsStrongGuard F Ψ ∧
      (∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
        (IsStrongGuard F Ψ → dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) ∧
      0 < gap ν a ∧
      ∀ (Ψ' : TwoSampleStatistic) (u : Lift.Seed Bool) (X : Bool → ℕ → ℝ),
        ∃ (ω : ℕ → Round Unit Bool ℝ) (N : ℕ → Bool → ℕ),
          (∀ n, IT.action n ω = Lift.next e box β₀ Ψ' D u n (IT.hist n ω)) ∧
          (∀ n, IT.feedback n ω =
            X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω)) ∧
          ∀ k c, N k c = pullCount IT.action c (D.stop k) ω := by
  obtain ⟨b, hb⟩ := exists_guard_constants
  obtain ⟨A, k₀, hA, hk₀, hS⟩ := isAdmissible_threeEnds_dexpTwo.1
  refine ⟨bernLaws, (Fintype.equivFin Bool).symm, klucb, 1, dexpTwo,
    LiftSchedule.threeEnds dexpTwo, A, k₀, meanGuard, exampleBandit, inferInstance, b, false,
    isLawClass_bernLaws, two_le_card_bool, isOptimalBox_klucb.isLogarithmicBox, le_rfl,
    LiftSchedule.isSchedule_threeEnds _, isAdmissible_threeEnds_dexpTwo, hA, hk₀, hS,
    exampleBandit_mem, fun _ _ ↦ rfl, ⟨isStrongGuard_meanGuard.toIsGuard, tendsto_const_nhds⟩,
    isStrongGuard_meanGuard, hb, exampleBandit_gap, fun Ψ' u X ↦ ?_⟩
  obtain ⟨ω, hact, hrew⟩ := exists_lift_run (Fintype.equivFin Bool).symm klucb 1 Ψ'
    (LiftSchedule.threeEnds dexpTwo) u X
  exact ⟨ω, _, hact, hrew, fun _ _ ↦ rfl⟩

/-- `Incognita.Statements.P019.service`: see `planning_satisfiable`. -/
alias service_satisfiable := planning_satisfiable

/-- `Incognita.Statements.P019.wrong_leader`: see `planning_satisfiable`. -/
alias wrong_leader_satisfiable := planning_satisfiable

/-! ### Lemma `lem:levels` -/

/-- `Incognita.Statements.P019.levels_two_guard`: `bernLaws`, `meanGuard`, KL-UCB, `β₀ = ε = 1`,
`X = x = 2` and the grid `dexpTwo`, for the quantifiers of the conclusion: its limit is `2`, its
ratios are bounded, its batches are long, and it is in `𝒢_2`. The hypotheses of the six parts of
Lemma `lem:levels` are among these. -/
lemma levels_two_guard_satisfiable :
    ∃ (F : Set (Measure ℝ)) (Ψ : TwoSampleStatistic) (_ : Fin (Fintype.card Bool) ≃ Bool)
      (_ : Algorithm Unit (Fin 2) ℝ) (β₀ X ε x : ℝ) (g : Grid (Fintype.card Bool)),
      IsLawClass F ∧ IsGuard F Ψ ∧ 2 ≤ Fintype.card Bool ∧ 1 ≤ β₀ ∧ 1 ≤ X ∧ 0 < ε ∧ 1 ≤ x ∧
      Tendsto g.ratio atTop (𝓝 x) ∧ (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      g.HasLongBatches ∧ g ∈ longGridClass (Fintype.card Bool) X ∧
      limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ≤ X :=
  ⟨bernLaws, meanGuard, (Fintype.equivFin Bool).symm, klucb, 1, 2, 1, 2, dexpTwo,
    isLawClass_bernLaws, isStrongGuard_meanGuard.toIsGuard, two_le_card_bool, le_rfl, one_le_two,
    one_pos, one_le_two, tendsto_ratio_doublyExp _, dexpTwo_ratio_le, hasLongBatches_doublyExp _,
    doublyExp_mem_longGridClass _, (doublyExp_mem_longGridClass _).2⟩

/-- `Incognita.Statements.P019.levels_three`: see `levels_two_guard_satisfiable`. -/
alias levels_three_satisfiable := levels_two_guard_satisfiable

/-- `Incognita.Statements.P019.levels_two_factor`: see `levels_two_guard_satisfiable`. -/
alias levels_two_factor_satisfiable := levels_two_guard_satisfiable

/-- `Incognita.Statements.P019.levels_zero_factor`: see `levels_two_guard_satisfiable`. -/
alias levels_zero_factor_satisfiable := levels_two_guard_satisfiable

/-- `Incognita.Statements.P019.levels_zero`: see `levels_two_guard_satisfiable`. -/
alias levels_zero_satisfiable := levels_two_guard_satisfiable

/-- `Incognita.Statements.P019.levels_zero_guard`: see `levels_two_guard_satisfiable`. -/
alias levels_zero_guard_satisfiable := levels_two_guard_satisfiable

/-! ### Proposition `prop:guards` and Corollary `cor:ends` -/

/-- `Incognita.Statements.P019.guard_bounded` and `Incognita.Statements.P019.guard_gaussian` have no
hypothesis; their classes are not empty. -/
lemma guard_bounded_satisfiable :
    {P ∈ unitLaws | P[id] < 1}.Nonempty ∧ gaussianLaws.Nonempty :=
  ⟨⟨Ber((1 : ℝ), 0, 0), bernoulliMeasure_mem_unitLaws 0, by simp⟩,
    ⟨_, gaussianReal_mem_gaussianLaws 0 one_pos⟩⟩

/-- `Incognita.Statements.P019.guard_gaussian`: see `guard_bounded_satisfiable`. -/
alias guard_gaussian_satisfiable := guard_bounded_satisfiable

/-- `Incognita.Statements.P019.guard_heavy_tails`: `γ = D = 1`; the class contains `δ_0`. -/
lemma guard_heavy_tails_satisfiable :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}.Nonempty :=
  ⟨1, 1, one_pos, one_pos, Measure.dirac 0, dirac_zero_mem_momentLaws one_pos, by simp⟩

/-- `Incognita.Statements.P019.ends_exp_family`: two arms and the family of `ρ = 𝒩(0, 1)`, that is
the laws `𝒩(θ, 1)`. The first case holds for `Θ = (0, ∞)` and the second one for `Θ = ℝ`. The
hypotheses of `guard_exp_family` hold too. -/
lemma ends_exp_family_satisfiable :
    ∃ (ρ : Measure ℝ) (Θ Θ' : Set ℝ), 2 ≤ Fintype.card Bool ∧ NeZero ρ ∧
      (∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c) ∧ IsOpen (integrableExpSet id ρ) ∧
      (IsOpen Θ ∧ Θ.OrdConnected ∧ Θ.Nonempty ∧ Θ ⊆ integrableExpSet id ρ ∧
        (BddBelow Θ ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀})) ∧
      (IsOpen Θ' ∧ Θ'.OrdConnected ∧ Θ'.Nonempty ∧ Θ' ⊆ integrableExpSet id ρ ∧
        ¬ (BddBelow Θ' ∨ ∃ y₀, IsLeast ρ.support y₀ ∧ 0 < ρ {y₀})) := by
  have hu : integrableExpSet id (gaussianReal 0 1) = Set.univ := integrableExpSet_id_gaussianReal
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine ⟨gaussianReal 0 1, Set.Ioi 0, Set.univ, two_le_card_bool, inferInstance,
    not_ae_eq_const_gaussianReal 0 one_ne_zero, hu ▸ isOpen_univ,
    ⟨isOpen_Ioi, Set.ordConnected_Ioi, Set.nonempty_Ioi, hu ▸ Set.subset_univ _,
      .inl bddBelow_Ioi⟩,
    ⟨isOpen_univ, Set.ordConnected_univ, Set.univ_nonempty, hu.ge, ?_⟩⟩
  rintro (h | ⟨y, -, hy⟩)
  · exact not_bddBelow_univ h
  · simp at hy

/-- `Incognita.Statements.P019.guard_exp_family`: see `ends_exp_family_satisfiable`. -/
alias guard_exp_family_satisfiable := ends_exp_family_satisfiable

/-- `Incognita.Statements.P019.ends_gaussian`: two arms. -/
lemma ends_gaussian_satisfiable : 2 ≤ Fintype.card Bool := two_le_card_bool

/-- `Incognita.Statements.P019.ends_no_end`: two arms and, for the quantifiers of the conclusion,
`γ = D = 1`. -/
lemma ends_no_end_satisfiable : ∃ γ D : ℝ, 2 ≤ Fintype.card Bool ∧ 0 < γ ∧ 0 < D :=
  ⟨1, 1, two_le_card_bool, one_pos, one_pos⟩

/-- **Witness** of `exactFutureEnds`: no future end is needed for the class `{δ_0, δ_{1/2}}`, for
which the constant is `x² / ∞ = 0`: the learner `firstRewardAlg true false` of `𝓜_0` has bounded
costs on its instances. -/
lemma zero_mem_exactFutureEnds :
    0 ∈ exactFutureEnds Bool {Measure.dirac (0 : ℝ), Measure.dirac (1 / 2)} := by
  refine ⟨firstRewardAlg true false, infoModel_firstRewardAlg true false,
    fun x _ g _ _ ν _ hν a ha ↦ ?_⟩
  have hmean (b : Bool) : (ν b)[id] ≤ 1 / 2 := by
    rcases hν b with h | h <;> rw [h] <;> simp
  have hsup : ⨆ b, (ν b)[id] ≤ 1 / 2 := ciSup_le hmean
  have ha0 : ν a = Measure.dirac 0 := (hν a).resolve_right fun h ↦ by
    rw [gap, h, integral_dirac] at ha
    exact absurd (sub_pos.1 ha) (not_lt.2 hsup)
  have hlt : 0 < ⨆ b, (ν b)[id] := by simpa [gap, ha0] using ha
  obtain ⟨o, ho⟩ := exists_lt_of_lt_ciSup hlt
  have ho' : ν o = Measure.dirac (1 / 2) := (hν o).resolve_left fun h ↦ by simp [h] at ho
  have hb : ∀ b ≠ a, ν b = Measure.dirac (1 / 2) := fun b hba ↦ by
    have hoa : o ≠ a := fun h ↦ by simp [h, ha0] at ho
    rwa [show b = o by revert hba hoa; cases a <;> cases b <;> cases o <;> simp]
  have hK : dInf {Measure.dirac (0 : ℝ), Measure.dirac (1 / 2)} (ν a) (⨆ b, (ν b)[id]) = ⊤ := by
    refine top_le_iff.1 (le_dInf_iff.2 fun Q hQ hm ↦ ?_)
    have h1 : 1 / 2 ≤ ⨆ b, (ν b)[id] := by
      have := le_ciSup (f := fun b ↦ (ν b)[id]) (Set.finite_range _).bddAbove o
      simpa [ho'] using this
    have h2 : Q[id] ≤ 1 / 2 := by rcases hQ with rfl | rfl <;> simp
    exact absurd (h1.trans_lt hm) (not_lt.2 h2)
  rw [hK, ENNReal.inv_top, mul_zero]
  exact tendsto_of_le_liminf_of_limsup_le zero_le
    (limsup_firstRewardAlg_le g ν (by norm_num) ha0 hb 0)

/-! ### The lemmas of the lower bounds -/

/-- `Incognita.Statements.P019.maximal_lln`: the coordinates of an infinite product of laws
`Ber(1/2)` on `{0, 1}`, and `c = ζ = 1`. -/
lemma maximal_lln_satisfiable :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (W : ℕ → (ℕ → ℝ) → ℝ) (v c ζ : ℝ),
      Integrable (W 0) P ∧ iIndepFun W P ∧ (∀ i, IdentDistrib (W i) (W 0) P P) ∧ P[W 0] = v ∧
      0 ≤ v ∧ 0 < c ∧ 0 < ζ := by
  let q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h (i : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω i) Ber((1 : ℝ), 0, q)
      (Measure.infinitePi fun _ ↦ Ber((1 : ℝ), 0, q)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), 0, q)) i).hasLaw
  refine ⟨_, inferInstance, fun i ω ↦ ω i, 1 / 2, 1, 1, ?_,
    iIndepFun_infinitePi (P := fun _ ↦ Ber((1 : ℝ), 0, q)) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id, fun i ↦ (h i).identDistrib (h 0), ?_, by norm_num, one_pos, one_pos⟩
  · exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), 0, q))
      0).integrable_comp_of_integrable
        (isLawClass_bernLaws.integrable _ ⟨q, by norm_num [q], rfl⟩)
  · exact (h 0).integral_eq.trans (integral_bernoulli q)

/-- `Incognita.Statements.P019.box_lower`: see `between_regular_satisfiable`. -/
alias box_lower_satisfiable := between_regular_satisfiable

end Incognita.P019
