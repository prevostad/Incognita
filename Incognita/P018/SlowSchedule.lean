/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.CellPrecision
import LMLExplore.Probability.Moments.SubGaussian.EmpiricalLaw
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! # P018, `lem:schedule`: slow schedules exist

For a constant factor `w`, all the properties of a slow schedule but its growth hold at large
horizons (`eventually_slow_bounds`): the good event by the `ℓ¹` deviation of the empirical law on a
partition (`LMLExplore.measure_sum_abs_empirical_preimage_sub_ge_le`), the others because `log T` is
large. The factor `w_T` is then the cube root of an integer that increases by steps of one, each at
a horizon where the next value is allowed (`exists_slow_index`).

## Main statements

* `measure_compl_goodStacks_le`: the probability of the complement of the good event.
* `slow_schedule` [INC-P018, lem:schedule]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

/-! ### The good event -/

@[fun_prop]
lemma measurable_cellDist (P : Measure ℝ) (h n : ℕ) : Measurable fun y ↦ cellDist P h y n := by
  refine Finset.measurable_fun_sum _ fun i _ ↦ (Measurable.sub_const (Measurable.div_const ?_ _)
    _).abs
  exact measurable_from_top.comp (Learning.measurable_pullCount
    (fun u ↦ (measurable_dyadicCell h).comp (measurable_pi_apply u)) i n)

/-- **The good event for one family of laws**: by the `ℓ¹` deviation of the empirical law
on the cells, and a union bound over the arms and the numbers of observations between `n₀` and
`m`. -/
lemma measure_compl_goodStacks_le {β : Type*} [Fintype β] [MeasurableSpace β] (ν : Kernel β ℝ)
    [IsMarkovKernel ν] (h : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Measure.infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) (goodStacks ν h r n₀ m)ᶜ ≤
      ENNReal.ofReal (Fintype.card β * ((m + 1) *
        (2 ^ 2 ^ h * Real.exp (-(r ^ 2 / 2 * n₀))))) := by
  set B : ℝ := 2 ^ 2 ^ h * Real.exp (-(r ^ 2 / 2 * n₀))
  have hB0 : 0 ≤ B := by positivity
  have h1 (k : β) (n : ℕ) (hn : n ∈ Finset.Icc n₀ m) :
      Measure.infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
        {X | r < cellDist (ν k) h (X k) n} ≤ ENNReal.ofReal B := by
    have hn' := (Finset.mem_Icc.1 hn).1
    have h2 := LMLExplore.measure_sum_abs_empirical_preimage_sub_ge_le
      (P := Measure.infinitePi fun _ : ℕ ↦ ν k) (X := fun u (y : ℕ → ℝ) ↦ y u)
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν k) (X := fun _ ↦ id) fun _ ↦ measurable_id)
      (ν := ν k) (s := Finset.range n) (by simpa using (by omega : n ≠ 0))
      (fun u _ ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν k) u).hasLaw)
      (measurable_dyadicCell h) hr
    have h3 : (Measure.infinitePi fun _ : ℕ ↦ ν k).real {y | r ≤ cellDist (ν k) h y n} ≤
        (2 ^ 2 ^ h - 2) * Real.exp (-n * r ^ 2 / 2) := by
      simpa [cellDist, cellFreq, cellLaw, Learning.pullCount,
        map_measureReal_apply (measurable_dyadicCell h) (measurableSet_singleton _)] using h2
    calc _ = (Measure.infinitePi fun _ : ℕ ↦ ν k) {y | r < cellDist (ν k) h y n} :=
          (measurePreserving_eval_infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
            k).measure_preimage (measurableSet_lt measurable_const
              (measurable_cellDist (ν k) h n)).nullMeasurableSet
      _ ≤ (Measure.infinitePi fun _ : ℕ ↦ ν k) {y | r ≤ cellDist (ν k) h y n} :=
          measure_mono (Set.ofPred_subset_ofPred.2 fun _ hy ↦ hy.le)
      _ ≤ ENNReal.ofReal B := by
          refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB0).2 (h3.trans ?_)
          have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast hn'
          refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
          nlinarith [sq_nonneg r]
  calc _ ≤ Measure.infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)
        (⋃ k, ⋃ n ∈ Finset.Icc n₀ m, {X | r < cellDist (ν k) h (X k) n}) := by
        refine measure_mono fun X hX ↦ ?_
        simp only [goodStacks, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hX
        obtain ⟨n, hn, k, hk⟩ := hX
        exact Set.mem_iUnion.2 ⟨k, Set.mem_biUnion (Finset.mem_Icc.2 hn) hk⟩
    _ ≤ ∑ _k : β, ∑ _n ∈ Finset.Icc n₀ m, ENNReal.ofReal B :=
        (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ ↦
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (h1 k)))
    _ ≤ _ := by
        have h2 : ((Finset.Icc n₀ m).card : ℝ≥0∞) ≤ ENNReal.ofReal (m + 1) := by
          rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
          exact_mod_cast (Nat.card_Icc n₀ m).trans_le (Nat.sub_le _ _)
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [ENNReal.ofReal_mul (p := (Fintype.card β : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (m : ℝ) + 1) (by positivity), ENNReal.ofReal_natCast]
        gcongr

/-! ### Large horizons -/

/-- **One value of the factor** [INC-P018, lem:schedule, Step 1]: for constant `w`, `h` and `ρ`, the
numerical bounds of a slow schedule hold at large horizons. The last one is the bound of
`measure_compl_goodStacks_le` for `N` arms and sources. -/
lemma eventually_slow_bounds (α : Type*) [Fintype α] [Nonempty α] (N : ℕ) {w : ℝ} (hw : 1 ≤ w)
    (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log T ∧
      initialPulls T ≤ cappedPulls (Fintype.card α) w T ∧
      w ≤ Real.log T ^ (1 / 8 : ℝ) ∧ w ≤ Real.log (Real.log T) ∧
      (Fintype.card α : ℝ) * (3 * ⌈w * Real.log T⌉₊ + 1) ≤ √T ∧
      (2 : ℝ) ^ h * Real.log (cappedPulls (Fintype.card α) w T + 1) ≤ Real.log T / w ^ 2 ∧
      N * ((cappedPulls (Fintype.card α) w T + 1) *
        (2 ^ 2 ^ h * Real.exp (-(ρ ^ 2 / 2 * initialPulls T)))) ≤
          (Real.log T ^ 2)⁻¹ := by
  have hw0 : 0 < w := by linarith
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card α : ℝ)
  set b : ℝ := ρ ^ 2 / 2
  have hb0 : 0 < b := by positivity
  have hL := Real.tendsto_log_atTop
  obtain ⟨N₁, -, hN₁⟩ := Schedule.exists_initialPulls_le (α := α) hw
  have h1 := (Real.isLittleO_log_id_atTop.def (c := 1 / (14 * K * w)) (by positivity))
  have h2 := (Real.isLittleO_log_id_atTop.def (c := 1 / (2 ^ h * w ^ 2 * (3 * w)))
    (by positivity))
  have h3 : Tendsto (fun s : ℝ ↦ N * (3 * w) * 2 ^ 2 ^ h / b ^ 6 *
      ((b * s) ^ 6 * Real.exp (-(b * s)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
      (tendsto_id.const_mul_atTop hb0)).const_mul (N * (3 * w) * 2 ^ 2 ^ h / b ^ 6)
  filter_upwards [eventually_ge_atTop (N₁ : ℝ), eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (y := 1 / 8) (by norm_num)).comp hL).eventually_ge_atTop w,
    (hL.comp hL).eventually_ge_atTop w, Real.tendsto_sqrt_atTop.eventually h1,
    (hL.const_mul_atTop (show 0 < 3 * w by positivity)).eventually h2,
    (Real.tendsto_sqrt_atTop.comp hL).eventually (h3.eventually_le_const one_pos)]
    with T a1 a2 a3 a4 a5 a6 a7 a8
  simp only [Function.comp_apply] at a4 a5 a8
  set L := Real.log T
  have hwL : 1 ≤ w * L := one_le_mul_of_one_le_of_one_le hw a3
  have hceil := Nat.ceil_le_two_mul (a := w * L) (by norm_num; linarith)
  have hm : (cappedPulls (Fintype.card α) w T : ℝ) + 1 ≤ 3 * w * L := by
    have : (cappedPulls (Fintype.card α) w T : ℝ) ≤ ⌈w * L⌉₊ := by exact_mod_cast min_le_left _ _
    linarith
  refine ⟨a3, hN₁ T a1, a4, a5, ?_, ?_, ?_⟩
  · rw [Real.log_sqrt (by linarith), Real.norm_of_nonneg (by linarith), id,
      Real.norm_of_nonneg (Real.sqrt_nonneg T), one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at a6
    calc K * (3 * ⌈w * L⌉₊ + 1) ≤ K * (3 * (2 * (w * L)) + w * L) := by gcongr
      _ = L / 2 * (14 * K * w) := by ring
      _ ≤ √T := a6
  · rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), id,
      Real.norm_of_nonneg (by linarith)] at a7
    calc _ ≤ 2 ^ h * (1 / (2 ^ h * w ^ 2 * (3 * w)) * (3 * w * L)) := by
          gcongr
          exact (Real.log_le_log (by positivity) hm).trans a7
      _ = L / w ^ 2 := by field_simp
  · have hn : √L ≤ initialPulls T := Nat.le_ceil _
    have hs : √L ^ 6 = L ^ 3 := by
      rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc _ ≤ N * (3 * w * L * (2 ^ 2 ^ h * Real.exp (-(b * √L)))) * L ^ 2 := by
          gcongr
      _ = N * (3 * w) * 2 ^ 2 ^ h / b ^ 6 * ((b * √L) ^ 6 * Real.exp (-(b * √L))) := by
          rw [mul_pow b, hs]
          field_simp
      _ ≤ 1 := a8

/-- **The growth of the factor** [INC-P018, lem:schedule, Step 2]: if each property `P q` holds at
all large horizons, there is an index `q T` that tends to infinity, satisfies `P (q T) T`, and
increases by at most one while `log T` is at most squared. -/
lemma exists_slow_index {P : ℕ → ℝ → Prop} (hP : ∀ q, ∀ᶠ T in atTop, P q T) :
    ∃ (N : ℕ) (q : ℝ → ℕ), 16 ≤ N ∧ (∀ T : ℝ, N ≤ T → P (q T) T) ∧ Monotone q ∧
      Tendsto q atTop atTop ∧
      ∀ T T' : ℝ, N ≤ T → Real.log T' ≤ Real.log T ^ 2 → q T' ≤ q T + 1 := by
  classical
  choose A hA using fun q ↦ eventually_atTop.1 (hP q)
  let t : ℕ → ℝ := fun q ↦ Nat.rec ((max 16 ⌈A 0⌉₊ : ℕ) : ℝ)
    (fun q r ↦ max (A (q + 1)) (Real.exp (Real.log r ^ 2) + 1)) q
  have ht0 : t 0 = (max 16 ⌈A 0⌉₊ : ℕ) := rfl
  have htA (q : ℕ) : A (q + 1) ≤ t (q + 1) := le_max_left _ _
  have htexp (q : ℕ) : Real.exp (Real.log (t q) ^ 2) + 1 ≤ t (q + 1) := le_max_right _ _
  have h16 : (16 : ℝ) ≤ t 0 := by rw [ht0]; exact_mod_cast le_max_left _ _
  have hlog {x : ℝ} (hx : 16 ≤ x) : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hstep (q : ℕ) (hq : 16 ≤ t q) : t q + 1 ≤ t (q + 1) := by
    refine le_trans ?_ (htexp q)
    have h1 := hlog hq
    have h2 : Real.exp (Real.log (t q)) ≤ Real.exp (Real.log (t q) ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_log (by linarith)] at h2
    linarith
  have hge (q : ℕ) : 16 + (q : ℝ) ≤ t q := by
    induction q with
    | zero => simpa using h16
    | succ q ih =>
      have := hstep q (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      push_cast
      linarith
  have ht16 (q : ℕ) : 16 ≤ t q := by linarith [hge q, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hmono : Monotone t := monotone_nat_of_le_succ fun q ↦ by linarith [hstep q (ht16 q)]
  have hex (T : ℝ) : ∃ q, T < t (q + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt T
    exact ⟨n, by have := hge (n + 1); push_cast at this; linarith⟩
  have hfind (T : ℝ) (q : ℕ) (hq : t q ≤ T) : q ≤ Nat.find (hex T) :=
    (Nat.le_find_iff _ _).2 fun m hm ↦ not_lt.2 ((hmono hm).trans hq)
  refine ⟨max 16 ⌈A 0⌉₊, fun T ↦ Nat.find (hex T), le_max_left _ _, fun T hT ↦ ?_,
    fun T T' h ↦ Nat.find_min' _ (h.trans_lt (Nat.find_spec (hex T'))),
    tendsto_atTop.2 fun q ↦ (eventually_ge_atTop (t q)).mono fun T hT ↦ hfind T q hT,
    fun T T' hT h ↦ ?_⟩
  · refine hA _ T ?_
    change A (Nat.find (hex T)) ≤ T
    rcases hq : Nat.find (hex T) with _ | q
    · exact (Nat.le_ceil _).trans (le_trans (by exact_mod_cast le_max_right _ _) hT)
    · exact (htA q).trans (not_lt.1 (Nat.find_min (hex T) (by omega)))
  · refine Nat.find_min' _ ?_
    have hT0 : 16 ≤ T := le_trans (by exact_mod_cast le_max_left _ _) hT
    rcases le_or_gt T' 0 with h0 | h0
    · exact h0.trans_lt (by linarith [ht16 (Nat.find (hex T) + 1 + 1)])
    · have h1 : Real.log T ≤ Real.log (t (Nat.find (hex T) + 1)) :=
        Real.log_le_log (by linarith) (Nat.find_spec (hex T)).le
      have h2 : Real.log T ^ 2 ≤ Real.log (t (Nat.find (hex T) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hlog hT0]) h1 2
      have h3 : T' ≤ Real.exp (Real.log (t (Nat.find (hex T) + 1)) ^ 2) := by
        rw [← Real.log_le_iff_le_exp h0]
        exact h.trans h2
      linarith [htexp (Nat.find (hex T) + 1)]

/-! ### The schedule -/

/-- [INC-P018, Lemma `lem:schedule`] There is a slow schedule that depends only on the model. -/
theorem slow_schedule {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    ∃ S : Schedule α, M.IsSlowSchedule S := by
  cases nonempty_fintype ι
  -- the values `w^{(q)}` of the factor, with their levels and radii
  let w : ℕ → ℝ := fun q ↦ ((q : ℝ) + 1) ^ (1 / 3 : ℝ)
  have hw1 (q : ℕ) : 1 ≤ w q := Real.one_le_rpow (by simp) (by norm_num)
  have hw3 (q : ℕ) : w q ^ 3 = q + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hwmono : Monotone w := fun q q' h ↦ by
    have : (q : ℝ) ≤ q' := by exact_mod_cast h
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hwtend : Tendsto w atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hwstep (q : ℕ) : w (q + 1) ≤ w q + (w q ^ 2)⁻¹ := by
    have h0 : 0 < w q := by linarith [hw1 q]
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    have h2 : (w q + (w q ^ 2)⁻¹) ^ 3 = w q ^ 3 + 3 + 3 * (w q)⁻¹ ^ 3 + (w q ^ 2)⁻¹ ^ 3 := by
      field_simp
      ring
    rw [h2, hw3, hw3]
    push_cast
    have : 0 ≤ 3 * (w q)⁻¹ ^ 3 + (w q ^ 2)⁻¹ ^ 3 := by positivity
    linarith
  choose h₀ hh₀ using fun q ↦ cell_precision hK hM
    (show 0 < (w q ^ 3)⁻¹ by have := hw1 q; positivity)
  choose ρ hρ hprec using fun q ↦ hh₀ q (max (h₀ q) 1) (le_max_left _ _)
  obtain ⟨N, q, h16, hP, hqmono, hqtend, hqstep⟩ := exists_slow_index fun q ↦
    eventually_slow_bounds α (Fintype.card α + Fintype.card ι) (hw1 q) (max (h₀ q) 1) (hρ q)
  have hN : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hlog (T T' : ℝ) (hT : N ≤ T) (h : T ≤ T') : Real.log T ≤ Real.log T' :=
    Real.log_le_log (by linarith) h
  let S : Schedule α :=
    { start := N
      width := fun T ↦ w (q T)
      level := fun T ↦ max (h₀ (q T)) 1
      radius := fun T ↦ ρ (q T)
      three_le_start := by omega
      one_le_width := fun T _ ↦ hw1 _
      one_le_level := fun T _ ↦ le_max_right _ _
      radius_pos := fun T _ ↦ hρ _
      initialPulls_le := fun T hT ↦ (hP T hT).2.1 }
  refine ⟨S, ?_⟩
  constructor
  · exact h16
  · exact hwtend.comp hqtend
  · exact fun T T' _ h ↦ hwmono (hqmono h)
  · intro T T' hT h
    refine min_le_min (Nat.ceil_mono (mul_le_mul (hwmono (hqmono h)) (hlog T T' hT h)
      (by linarith [(hP T hT).1]) (by linarith [hw1 (q T')]))) (Nat.floor_mono ?_)
    gcongr
  · exact fun T hT ↦ (hP T hT).2.2.1
  · exact fun T hT ↦ (hP T hT).2.2.2.1
  · exact fun T hT ↦ (hP T hT).2.2.2.2.1
  · exact fun T _ ↦ hprec _
  · exact fun T hT ↦ (hP T hT).2.2.2.2.2.1
  · intro T hT θ
    obtain ⟨hL, -, -, -, -, -, hgood⟩ := hP T hT
    have := (M.target_mem θ).1
    have := (M.source_mem θ).1
    have hn₀ : 1 ≤ initialPulls T := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by linarith))
    set G := goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)
    set G' := goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)
    calc _ ≤ ((sourceMeasure (M.source θ)).prod
          (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
          ((Set.univ ×ˢ Gᶜ) ×ˢ Set.univ ∪ Set.univ ×ˢ G'ᶜ) := by
          refine measure_mono fun x hx ↦ ?_
          rcases not_and_or.1 hx with h | h
          · exact .inl ⟨⟨trivial, h⟩, trivial⟩
          · exact .inr ⟨trivial, h⟩
      _ ≤ _ := by
          refine (measure_union_le _ _).trans ?_
          simp only [sourceMeasure, Measure.prod_prod, measure_univ, one_mul, mul_one]
          refine (add_le_add (measure_compl_goodStacks_le (M.source θ) _ hn₀ _ (hρ _))
            (measure_compl_goodStacks_le (M.target θ) _ hn₀ _ (hρ _))).trans ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_comm
            (Fintype.card ι : ℝ), ← Nat.cast_add]
          exact ENNReal.ofReal_le_ofReal hgood
  · intro T hT
    have h1 : 1 ≤ w (q T) * Real.log T := one_le_mul_of_one_le_of_one_le (hw1 _) (hP T hT).1
    refine le_trans (b := (⌈w (q T) * Real.log T⌉₊ : ℝ)) (by exact_mod_cast min_le_left _ _) ?_
    rw [mul_assoc]
    exact Nat.ceil_le_two_mul (by norm_num; linarith)
  · exact fun T T' hT _ h ↦ (hwmono (hqstep T T' hT h)).trans (hwstep _)

end Incognita.P018
