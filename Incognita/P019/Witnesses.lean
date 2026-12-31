/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels
public import Incognita.P014.Witnesses

/-! # Joint satisfiability of the hypotheses of the frozen statements of P019

For each frozen statement `Incognita.Statements.P019.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4).

The class is `bernLaws`, the Bernoulli laws `Ber(q)` with `q ∈ [0, 1)`. LMLExplore's KL-UCB, for two
arms, is an optimal box on it (`isOptimalBox_klucb`), and all its pairs `(Ber(p), u)` with
`p < u < 1` are regular (`isRegularPair_bernLaws`). The instance is
`Incognita.P000.exampleBandit = (Ber(0.7), Ber(0.5))` on `Bool`, whose arm `false` is sub-optimal.
The grids are the doubly exponential grid `t_ℓ = 2^{2^{ℓ-1}}` (`Incognita.P011.dexpTwo`), with limit
`2` and long batches, and, for the lower bounds, the sequential grid. The batched learners are HY
and KL-UCB. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter LMLExplore LMLExplore.Bandits
  InformationTheory Incognita.BatchedBandits Incognita.StochasticBandits Incognita.P000

open Incognita.P006 (two_le_card_bool)
open Incognita.P011 (dexpTwo hyFamily hyFamily_isConsistent tendsto_ratio_doublyExp)
open Incognita.P014 (dexpTwo_ratio_le)

open scoped ENNReal NNReal Topology unitInterval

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

/-- **Witness** of `IsOptimalBox`: KL-UCB for two arms is an optimal box on `bernLaws`. -/
lemma isOptimalBox_klucb : IsOptimalBox bernLaws (klucb : Algorithm Unit (Fin 2) ℝ) where
  isLogarithmicBox P hP Q hQ _ _ hPQ := by
    have hP' := (bernLaws_subset_unitLaws hP).2
    have hQ' := (bernLaws_subset_unitLaws hQ).2
    refine ⟨exists_klucb_le_log _ (Fin.forall_fin_two.2 ⟨hP', hQ'⟩) ?_,
      exists_klucb_le_log _ (Fin.forall_fin_two.2 ⟨hQ', hP'⟩) ?_⟩
    · rw [gap, iSup_pairBandit, max_eq_right hPQ.le]
      exact sub_pos.2 hPQ
    · rw [gap, iSup_pairBandit, max_eq_left hPQ.le]
      exact sub_pos.2 hPQ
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

end Incognita.P019
