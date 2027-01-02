/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.TermA
public import Incognita.P019.FutureEnds
public import Incognita.P019.GuardHeavyTails
public import Incognita.P019.ImedBounded
public import Incognita.P019.MomentDuality
public import Incognita.P019.MomentKinf

/-! # P019, `cor:families`(d) and `cor:ends`(i): heavy tails and models with `k⋆ = 0`

The asymptotic bound of [AJK21, Corollary 2] on `KL_inf-UCB` for `momentLaws γ D`, for every
learner following `kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N)` whatever
the tie-breaking rule, and its consequences:

* `empiricalLaw_history_eq_armObs`, `eventually_le_of_mul_le_klucbKurtThreshold`: helpers.
* `exists_sum_measureReal_kinfIndex_le_le`: bounded expected underestimation of a better arm.
* `exists_delta_sum_measureReal_lt_kinfIndex_le`: asymptotic overestimation bound `c log T`.
* `kinfIndex_momentLaws_eventually_le`: asymptotic pull-count bound for `KL_inf-UCB`.
* `families_heavy_tails`: the frozen statement of [INC-P019, Corollary `cor:families`(d)].
* `ends_no_end`: the frozen statement of [INC-P019, Corollary `cor:ends`(i)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- Along a run, the empirical law of the rewards of a pulled arm `a` before round `t` is the
uniform empirical measure of its observations `LMLExplore.armObs A R a t ω`. -/
lemma empiricalLaw_history_eq_armObs {α : Type*} [DecidableEq α] {Ω : Type*} {O : ℕ → Ω → Unit}
    {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {a : α} {t : ℕ} {ω : Ω} (hN : pullCount A a t ω ≠ 0) :
    LMLExplore.empiricalLaw Finset.univ (fun s ↦ (history O A R t ω s).action)
        (fun s ↦ (history O A R t ω s).feedback) a =
      (pullCount A a t ω : ℝ≥0∞)⁻¹ •
        ∑ i, Measure.dirac (LMLExplore.armObs A R a t ω i) := by
  have hcard : ((Finset.univ : Finset (Fin t)).filter
      fun s ↦ (history O A R t ω s).action = a).card = pullCount A a t ω := by
    rw [pullCount_eq_pullCount' (O := O) (A := A) (R' := R)]; rfl
  rw [LMLExplore.empiricalLaw_eq_smul_sum (by rwa [hcard]), hcard]
  congr 1
  calc ∑ s ∈ Finset.univ with (history O A R t ω s).action = a,
        Measure.dirac (history O A R t ω s).feedback
      = ∑ s : Fin t, if (history O A R t ω s).action = a
          then Measure.dirac (history O A R t ω s).feedback else 0 := Finset.sum_filter _ _
    _ = ∑ s ∈ Finset.range t, if A s ω = a then Measure.dirac (R s ω) else 0 :=
        Fin.sum_univ_eq_sum_range (fun s ↦ if A s ω = a then Measure.dirac (R s ω) else 0) t
    _ = ∑ i, LMLExplore.armObs A (fun n ω ↦ Measure.dirac (R n ω)) a t ω i :=
        (LMLExplore.sum_armObs (A := A) (fun n ω ↦ Measure.dirac (R n ω)) a t ω).symm
    _ = _ := by simp only [LMLExplore.armObs_def]

/-- For any `k > 0` and `c > 1 / k`, eventually every `s : ℕ` with
`s * k ≤ klucbKurtThreshold T s` satisfies `s ≤ c * log T`. -/
lemma eventually_le_of_mul_le_klucbKurtThreshold {k c : ℝ} (hk : 0 < k) (hc : 1 / k < c) :
    ∀ᶠ T : ℕ in atTop, ∀ s : ℕ, (s : ℝ) * k ≤ klucbKurtThreshold T s →
      (s : ℝ) ≤ c * Real.log T := by
  have hc0 : 0 < c := (one_div_pos.2 hk).trans hc
  set ρ := k * c - 1
  have hρ : 0 < ρ := by simp only [ρ]; rw [div_lt_iff₀ hk] at hc; linarith
  have hmono : ∀ {x y : ℝ}, 2 / k ≤ y → y ≤ x →
      k * y - 2 * Real.log (1 + y) ≤ k * x - 2 * Real.log (1 + x) := fun {x y} hy hxy ↦ by
    have h2k : 0 < 2 / k := div_pos zero_lt_two hk
    have h1 : Real.log (1 + x) - Real.log (1 + y) ≤ (x - y) / (1 + y) := by
      have hy1 : 0 < 1 + y := by linarith
      have hx1 : 0 < 1 + x := by linarith
      rw [← Real.log_div hx1.ne' hy1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hx1 hy1)).trans_eq ?_
      field_simp; ring
    have h2 : (x - y) / (1 + y) ≤ (x - y) / (2 / k) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 hxy) h2k (by linarith)
    have h3 : (x - y) / (2 / k) = k / 2 * (x - y) := by field_simp
    linarith
  have hkey : ∀ᶠ u : ℝ in atTop, 2 / k ≤ c * u ∧
      u + 2 * Real.log u + 2 * Real.log (1 + c * u) + 1 < k * (c * u) := by
    filter_upwards [eventually_ge_atTop (max 1 (max (1 / c) (2 / (k * c)))),
      Real.isLittleO_log_id_atTop.bound (c := ρ / 8) (by positivity),
      eventually_gt_atTop ((2 * Real.log (2 * c) + 1) / (ρ / 2))] with u hu hlo hC
    have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
    have huc : 1 ≤ c * u := by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
      rwa [div_le_iff₀ hc0, mul_comm] at this
    have hu2k : 2 / k ≤ c * u := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
      rw [div_le_iff₀ (mul_pos hk hc0)] at this; rw [div_le_iff₀ hk]; linarith
    have hlu : Real.log u ≤ ρ / 8 * u := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1),
        abs_of_nonneg (zero_le_one.trans hu1)] using hlo
    have hlcu : Real.log (1 + c * u) ≤ Real.log (2 * c) + Real.log u := by
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by linarith) (by nlinarith)
    rw [div_lt_iff₀ (half_pos hρ)] at hC
    exact ⟨hu2k, by simp only [ρ] at hlu hC; linarith⟩
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hkey]
    with T hT ⟨h2k, hlt⟩ s hs
  by_contra hgt
  rw [klucbKurtThreshold, max_eq_left hT] at hs
  simp only [Function.comp_apply] at h2k hlt
  linarith [hmono h2k (not_le.1 hgt).le]

section Policy

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {alg : Algorithm Unit α ℝ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {γ D : ℝ}

/-- **Underestimation of an arm by `KL_inf-UCB`**: for `ν b ∈ momentLaws γ D` with
`m(ν b) < D^{1/(1+γ)}` and `μ < m(ν b)`, the index of `b` is at most `μ` in at most `5/2` rounds
in expectation. -/
lemma exists_sum_measureReal_kinfIndex_le_le (hγ : 0 < γ) (hD : 0 < D)
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (b : α) (hb : ν b ∈ momentLaws γ D)
    (hbm : (ν b)[id] < D ^ (1 / (1 + γ))) {μ : ℝ} (hμ : μ < (ν b)[id]) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ t ∈ Finset.range n, P.real
      {ω | kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N) t
        (history O A R t ω) b ≤ (μ : EReal)} ≤ C := by
  refine ⟨1 + 3 / 2, fun n ↦ ?_⟩
  set x : ℕ → ℝ := fun t ↦
    Real.log ((max t 3 : ℕ) : ℝ) + 2 * Real.log (Real.log ((max t 3 : ℕ) : ℝ))
  have hround (t : ℕ) : P.real {ω | kinfIndex (momentLaws γ D)
      (fun n N ↦ klucbKurtThreshold (n + 1) N) t (history O A R t ω) b ≤ (μ : EReal)} ≤
      Real.exp (-x (t + 1)) := by
    let p : (s : ℕ) → (Fin s → ℝ) → Prop := fun s y ↦ 1 ≤ s ∧
      ENNReal.ofReal (x (t + 1) + 1 + 2 * Real.log ((s : ℝ) + 1)) ≤
        (s : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D)
          ((s : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i)) (ν b)[id]
    have hsub : {ω | kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N) t
          (history O A R t ω) b ≤ (μ : EReal)} ⊆
        {ω | ∃ t' < t + 1, p (pullCount A b t' ω) (LMLExplore.armObs A R b t' ω)} := by
      intro ω hω
      have hU := lt_of_le_of_lt hω (EReal.coe_lt_coe_iff.2 hμ)
      have hN : pullCount A b t ω ≠ 0 := fun h0 ↦ by
        have h0' : pullCount' t (history O A R t ω) b = 0 :=
          (pullCount_eq_pullCount' (O := O) (A := A) (R' := R)).symm.trans h0
        simp only [kinfIndex, h0', ↓reduceIte] at hU; exact not_top_lt hU
      have hN' : pullCount' t (history O A R t ω) b ≠ 0 := by
        rwa [← pullCount_eq_pullCount' (O := O) (A := A) (R' := R)]
      refine ⟨t, Nat.lt_succ_self t, Nat.one_le_iff_ne_zero.2 hN, ?_⟩
      simp only [kinfIndex, hN', ↓reduceIte] at hU
      rw [← pullCount_eq_pullCount' (O := O) (A := A) (R' := R),
        empiricalLaw_history_eq_armObs hN] at hU
      rw [show x (t + 1) + 1 + 2 * Real.log ((pullCount A b t ω : ℝ) + 1) =
          klucbKurtThreshold (t + 1) (pullCount A b t ω) by
        unfold klucbKurtThreshold; simp only [x]; rw [add_comm (pullCount A b t ω : ℝ) 1]; ring]
      by_contra hlt; exact (not_le.2 hU) (le_sSup ⟨(ν b)[id], (not_le.1 hlt).le, rfl⟩)
    have hle : P {ω | kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N) t
        (history O A R t ω) b ≤ (μ : EReal)} ≤ ENNReal.ofReal (Real.exp (-x (t + 1))) := by
      refine ((measure_mono hsub).trans
        (LMLExplore.measure_exists_lt_pullCount_armObs_le h b (t + 1) p)).trans ((measure_mono ?_).trans
        (momentLaws_upper_deviation hγ hD hb hbm (fun l ↦ hasLaw_eval_eval_streamMeasure ν l b)
          (iIndepFun_eval_streamMeasure'' ν b) (x := x (t + 1))))
      rintro y ⟨s, -, hs1, hsd⟩
      exact ⟨s, hs1, by rwa [← Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (y l b)) s]⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (ENNReal.toReal_ofReal (Real.exp_pos _).le).le
  calc _ ≤ ∑ t ∈ Finset.range n, Real.exp (-x (t + 1)) := Finset.sum_le_sum fun t _ ↦ hround t
    _ = ∑ m ∈ Finset.Ico 1 (n + 1), Real.exp (-x m) := by
        rw [← Finset.sum_Ico_add' (fun m ↦ Real.exp (-x m)) 0 n 1]; simp
    _ ≤ 1 + ∑ m ∈ Finset.Ico 2 (n + 1), Real.exp (-x m) := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)]
          exact add_le_add (Real.exp_le_one_iff.2 (neg_nonpos.2 (P005.exp_neg_devLevel 1).1)) le_rfl
    _ ≤ 1 + 3 / 2 := add_le_add_right (by
        simp_rw [x, (P005.exp_neg_devLevel _).2]; exact P005.sum_Ico_inv_mul_log_sq_le le_rfl _) 1

/-- **Overestimation of an arm by `KL_inf-UCB`**: for `ν a ∈ momentLaws γ D`,
`m(ν a) < μ < D^{1/(1+γ)}` and `c > 1 / 𝒦(ν a, μ)`, there is `δ > 0` such that eventually `a` is
pulled with index larger than `μ - δ` at most `c log T` times in expectation. -/
lemma exists_delta_sum_measureReal_lt_kinfIndex_le (hγ : 0 < γ) (hD : 0 < D)
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (a : α) (ha : ν a ∈ momentLaws γ D)
    {μ : ℝ} (hμa : (ν a)[id] < μ) (hμM : μ < D ^ (1 / (1 + γ))) {c : ℝ}
    (hc : ((LMLExplore.Bandits.dInf (momentLaws γ D) (ν a) μ).toReal)⁻¹ < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, ∑ t ∈ Finset.range T, P.real
      {ω | A t ω = a ∧ ((μ - δ : ℝ) : EReal) <
        kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N) t
          (history O A R t ω) a} ≤ c * Real.log T := by
  set K := LMLExplore.Bandits.dInf (momentLaws γ D) (ν a) μ
  have hKpos : 0 < K := (dInf_momentLaws_lsc_and_pos (P := ⟨ν a, ha.1⟩) hγ hD hμM).2 hμa
  have hKtop : K ≠ ⊤ := ((LMLExplore.Bandits.dInf_anti
      (M := {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}) (fun _ h ↦ h.1)).trans_lt
    (dInf_mean_lt_lt (isLawClass_momentLaws hγ hD) convex_momentLaws (dirac_mem_momentLaws hγ hD)
      ha hμa hμM (lt_add_one _))).ne_top
  have hKr : 0 < K.toReal := ENNReal.toReal_pos hKpos.ne' hKtop
  set c' := ((K.toReal)⁻¹ + c) / 2
  have hc'1 : (K.toReal)⁻¹ < c' := by simp only [c']; linarith
  have hc'2 : c' < c := by simp only [c']; linarith
  have hc'0 : 0 < c' := (inv_pos.2 hKr).trans hc'1
  have h1c' : 1 / c' < K.toReal := by rw [one_div, inv_lt_comm₀ hc'0 hKr]; exact hc'1
  set ε := (K.toReal - 1 / c') / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set k := K.toReal - ε
  have hk : 0 < k := by simp only [k, ε]; linarith [one_div_pos.2 hc'0]
  have hkc' : 1 / k < c' := by
    rw [div_lt_iff₀ hk]; have : 1 / c' < k := by simp only [k, ε]; linarith
    rwa [div_lt_iff₀ hc'0, mul_comm] at this
  obtain ⟨δ, hδ, J, η, hη, hlow⟩ := momentLaws_lower_deviation hγ hD ha hμa hμM hε
  refine ⟨δ, hδ, ?_⟩
  let g : ℕ → ℝ := fun s ↦ 2 * J * Real.exp (-(2 * s * η ^ 2))
  have hg : Summable g :=
    ((Real.summable_exp_nat_mul_iff (a := -(2 * η ^ 2)).2 (by nlinarith [sq_pos_of_pos hη])).mul_left
      (2 * (J : ℝ))).congr fun s ↦ by simp only [g]; congr 2; ring
  have hg0 (s : ℕ) : 0 ≤ g s := by positivity
  filter_upwards [eventually_ge_atTop 1, eventually_le_of_mul_le_klucbKurtThreshold hk hkc',
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.2 hc'2)).eventually_ge_atTop (1 + ∑' s, g s)] with T hT1 hST hbig
  set s₀ := c' * Real.log T
  have hs₀ : 0 ≤ s₀ := mul_nonneg hc'0.le (Real.log_nonneg (by exact_mod_cast hT1))
  let p : (s : ℕ) → (Fin s → ℝ) → Prop := fun s y ↦ s = 0 ∨
    (s : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D)
      ((s : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i)) (μ - δ) ≤ ENNReal.ofReal (klucbKurtThreshold T s)
  have hpm (s : ℕ) : MeasurableSet {y | p s y} := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp only [p, true_or, Set.ofPred_true]; exact MeasurableSet.univ
    · simp only [p, hs, false_or]
      exact measurableSet_le (measurable_const.mul (measurable_dInf_momentLaws_empirical hγ hD
        (Nat.one_le_iff_ne_zero.2 hs) (μ - δ))) measurable_const
  have htrans : ∑ t ∈ Finset.range T, P.real {ω | A t ω = a ∧ ((μ - δ : ℝ) : EReal) <
        kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N) t
          (history O A R t ω) a} ≤
      ∑ s ∈ Finset.range T, (streamMeasure ν).real {x | p s fun i ↦ x i a} := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _)
      ((Finset.sum_le_sum fun t ht ↦ measure_mono fun ω hω ↦ ?_).trans
        (LMLExplore.sum_measure_action_eq_and_pullCount_armObs_le h a T
          (p := p) fun s ↦ measurableSet_setOfPred.1 (hpm s)))
    obtain ⟨h1, h2⟩ := hω; refine ⟨h1, ?_⟩
    by_cases hN : pullCount A a t ω = 0
    · exact Or.inl hN
    · right
      have hN' : pullCount' t (history O A R t ω) a ≠ 0 := by
        rwa [← pullCount_eq_pullCount' (O := O) (A := A) (R' := R)]
      simp only [kinfIndex, hN', ↓reduceIte] at h2
      obtain ⟨u, hu, hμu⟩ : ∃ u : ℝ, (pullCount' t (history O A R t ω) a : ℝ≥0∞) *
          LMLExplore.Bandits.dInf (momentLaws γ D)
            (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (history O A R t ω s).action)
              (fun s ↦ (history O A R t ω s).feedback) a) u ≤
          ENNReal.ofReal (klucbKurtThreshold (t + 1) (pullCount' t (history O A R t ω) a)) ∧
          μ - δ < u := by
        by_contra hcon; push Not at hcon
        exact (not_le.2 h2) (sSup_le fun _ ⟨u, hu, heq⟩ ↦ heq ▸ EReal.coe_le_coe_iff.2 (hcon u hu))
      rw [← pullCount_eq_pullCount' (O := O) (A := A) (R' := R),
        empiricalLaw_history_eq_armObs hN] at hu
      exact (mul_le_mul_right (dInf_mono _ _ hμu.le) _).trans (hu.trans
        (ENNReal.ofReal_le_ofReal (P005.klucbKurtThreshold_mono (Finset.mem_range.1 ht) _)))
  have hcount (s : ℕ) : (streamMeasure ν).real {x | p s fun i ↦ x i a} ≤
      (if (s : ℝ) ≤ s₀ then 1 else 0) + g s := by
    split_ifs with hs
    · exact measureReal_le_one.trans (le_add_of_nonneg_right (hg0 s))
    · rw [zero_add]
      have hs1 : 1 ≤ s := by exact_mod_cast (hs₀.trans_lt (not_le.1 hs))
      have hkl : klucbKurtThreshold T s < (s : ℝ) * k := not_le.1 fun hle ↦ hs (hST s hle)
      have hsub : {x : ℕ → α → ℝ | p s fun i ↦ x i a} ⊆
          {x | LMLExplore.Bandits.dInf (momentLaws γ D)
            ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l a)) (μ - δ) +
            ENNReal.ofReal ε ≤ K} := by
        rintro x (h0 | hsd)
        · omega
        · rw [Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (x l a)) s] at hsd
          have hlt : (s : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D)
              ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l a)) (μ - δ) <
              (s : ℝ≥0∞) * ENNReal.ofReal k := hsd.trans_lt (by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg s)]
            exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by exact_mod_cast hs1) hk)).2 hkl)
          have hd : LMLExplore.Bandits.dInf (momentLaws γ D)
              ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l a)) (μ - δ) <
              ENNReal.ofReal k := by
            by_contra hge; exact hlt.not_ge (mul_le_mul_right (not_lt.1 hge) _)
          exact (add_le_add_left hd.le _).trans_eq (by
            rw [← ENNReal.ofReal_add hk.le hε.le, show k + ε = K.toReal by ring,
              ENNReal.ofReal_toReal hKtop])
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
        (hlow (fun l ↦ hasLaw_eval_eval_streamMeasure ν l a)
          (iIndepFun_eval_streamMeasure'' ν a) s hs1))).trans (ENNReal.toReal_ofReal (hg0 s)).le
  have hcard : ∑ s ∈ Finset.range T, (if (s : ℝ) ≤ s₀ then (1 : ℝ) else 0) ≤ s₀ + 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.range T).filter (fun s : ℕ ↦ (s : ℝ) ≤ s₀) ⊆
        Finset.range (⌊s₀⌋₊ + 1) := fun s hs ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.1 hs).2))
    calc (((Finset.range T).filter fun s : ℕ ↦ (s : ℝ) ≤ s₀).card : ℝ)
        ≤ ((⌊s₀⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      _ ≤ s₀ + 1 := by push_cast; linarith [Nat.floor_le hs₀]
  calc _ ≤ ∑ s ∈ Finset.range T, ((if (s : ℝ) ≤ s₀ then (1 : ℝ) else 0) + g s) :=
        htrans.trans (Finset.sum_le_sum fun s _ ↦ hcount s)
    _ ≤ (s₀ + 1) + ∑' s, g s := by
        rw [Finset.sum_add_distrib]; exact add_le_add hcard (hg.sum_le_tsum _ fun s _ ↦ hg0 s)
    _ ≤ c * Real.log T := by simp only [s₀, Function.comp_apply] at hbig ⊢; linarith

/-- **Asymptotic pull-count bound for `KL_inf-UCB` on heavy tails** [AJK21, Corollary 2]: every
learner following `kinfIndex (momentLaws γ D) (fun n N ↦ klucbKurtThreshold (n + 1) N)` pulls a
suboptimal arm `a` at most `c log T` times in expectation for `T` large. -/
lemma kinfIndex_momentLaws_eventually_le (hγ : 0 < γ) (hD : 0 < D)
    (halg : IsIndexPolicy alg
      (kinfIndex (momentLaws γ D) fun n N ↦ klucbKurtThreshold (n + 1) N))
    {a b : α} (ha : ν a ∈ momentLaws γ D) (hb : ν b ∈ momentLaws γ D)
    (hab : (ν a)[id] < (ν b)[id]) (hbm : (ν b)[id] < D ^ (1 / (1 + γ))) {c : ℝ}
    (hc : ((LMLExplore.Bandits.dInf (momentLaws γ D) (ν a) (ν b)[id]).toReal)⁻¹ < c) :
    ∀ᶠ T : ℕ in atTop, ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ c * Real.log T := by
  set c' := (((LMLExplore.Bandits.dInf (momentLaws γ D) (ν a) (ν b)[id]).toReal)⁻¹ + c) / 2
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  obtain ⟨δ, hδ, hover⟩ := exists_delta_sum_measureReal_lt_kinfIndex_le (c := c') hγ hD h a ha
    hab hbm (by simp only [c']; linarith)
  obtain ⟨C₁, hunder⟩ :=
    exists_sum_measureReal_kinfIndex_le_le hγ hD h b hb hbm (sub_lt_self _ hδ)
  filter_upwards [hover, ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (show 0 < c - c' by simp only [c']; linarith)).eventually_ge_atTop C₁] with T hT hC
  refine (integral_pullCount_le_of_isIndexPolicy halg
    (measurable_kinfIndex_momentLaws hγ hD _) _ a b (((ν b)[id] - δ : ℝ) : EReal) T).trans ?_
  simp only [Function.comp_apply] at hC; linarith [hunder T]

end Policy

/-! ### The frozen statements -/

/-- **Corollary `cor:families`(d)** [INC-P019], with its sentence "In each case": for `γ, D > 0`
and the class `F` of laws with `∫ |y|^{1+γ} dP ≤ D` and mean smaller than `D^{1/(1+γ)}`, every
pair `(P, m(Q))` with `m(P) < m(Q)` is regular, and `KL_inf-UCB` [AJK21] is an optimal box on `F`.
-/
theorem families_heavy_tails {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    (∀ P ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))},
      ∀ Q ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}, P[id] < Q[id] →
        IsRegularPair {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} P Q[id]) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box
      (kinfIndex (momentLaws γ D) fun n N ↦ klucbKurtThreshold (n + 1) N)) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box
      (kinfIndex (momentLaws γ D) fun n N ↦ klucbKurtThreshold (n + 1) N) →
        IsOptimalBox {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} box := by
  refine ⟨fun _ hP _ hQ hPQ ↦ (isLawClass_mean_lt_and_isRegularPair (isLawClass_momentLaws hγ hD)
      convex_momentLaws (dirac_mem_momentLaws hγ hD) hP).2 _ hPQ hQ.2,
    ⟨_, isIndexPolicy_indexAlgorithm _ (measurable_kinfIndex_momentLaws hγ hD _)⟩,
    fun box hbox ↦ isOptimalBox_of_eventually_le fun P hP Q hQ _ _ hPQ ↦ ?_⟩
  have hKpos := (dInf_momentLaws_lsc_and_pos (P := ⟨P, hP.1.1⟩) hγ hD hQ.2).2 hPQ
  have hKtop : LMLExplore.Bandits.dInf (momentLaws γ D) P Q[id] ≠ ⊤ :=
    ((LMLExplore.Bandits.dInf_anti (M := {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))})
      (fun _ h ↦ h.1)).trans_lt (dInf_mean_lt_lt (isLawClass_momentLaws hγ hD) convex_momentLaws
        (dirac_mem_momentLaws hγ hD) hP.1 hPQ hQ.2 (lt_add_one _))).ne_top
  refine ⟨(LMLExplore.Bandits.dInf (momentLaws γ D) P Q[id]).toReal,
    ENNReal.toReal_pos hKpos.ne' hKtop,
    (dInf_momentLaws_mean_lt_eq hγ hD hQ.2).trans (ENNReal.ofReal_toReal hKtop).symm,
    fun c hc ↦ ⟨kinfIndex_momentLaws_eventually_le (ν := pairBandit P Q) hγ hD hbox (a := 0)
      (b := 1) hP.1 hQ.1 hPQ hQ.2 hc, kinfIndex_momentLaws_eventually_le (ν := pairBandit Q P) hγ hD
      hbox (a := 1) (b := 0) hP.1 hQ.1 hPQ hQ.2 hc⟩⟩

/-- **Corollary `cor:ends`(i)** [INC-P019]: for `K ≥ 2`, `k⋆ = 0` for the laws on `[0, 1]` of mean
smaller than `1`, and for the laws with `∫ |y|^{1+γ} dP ≤ D` and mean smaller than `D^{1/(1+γ)}`
for all `γ, D > 0`. -/
theorem ends_no_end {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) :
    IsLeast (exactFutureEnds α {P ∈ unitLaws | P[id] < 1}) 0 ∧
      ∀ γ D : ℝ, 0 < γ → 0 < D →
        IsLeast (exactFutureEnds α {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}) 0 := by
  refine ⟨?_, fun γ D hγ hD ↦ ?_⟩
  · obtain ⟨hreg, ⟨box, hbox⟩, hopt⟩ := families_bounded
    obtain ⟨Ψ, hΨ⟩ := guard_bounded
    have h0 : Measure.dirac (0 : ℝ) ∈ {P ∈ unitLaws | P[id] < 1} :=
      ⟨dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩, by simp⟩
    exact isLeast_exactFutureEnds_zero (isLawClass_mean_lt_and_isRegularPair isLawClass_unitLaws
      convex_unitLaws (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) h0).1 hK (hopt box hbox) hreg hΨ
  · obtain ⟨hreg, ⟨box, hbox⟩, hopt⟩ := families_heavy_tails hγ hD
    obtain ⟨Ψ, hΨ⟩ := guard_heavy_tails hγ hD
    have h0 : Measure.dirac (0 : ℝ) ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} :=
      ⟨⟨inferInstance, by
        rw [lintegral_dirac]; simp [Real.zero_rpow (by linarith : (1 : ℝ) + γ ≠ 0)]⟩,
        by simp [Real.rpow_pos_of_pos hD]⟩
    exact isLeast_exactFutureEnds_zero (isLawClass_mean_lt_and_isRegularPair
      (isLawClass_momentLaws hγ hD) convex_momentLaws (dirac_mem_momentLaws hγ hD) h0).1
      hK (hopt box hbox) hreg hΨ

end Incognita.P019
