/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.FiniteMeans

/-! # P019, `thm:between`(iii): a batched learner for one-sided tests

Suppose that two laws of a class with different means are always separated by a one-sided test:
some `c` bounds all the samples of the worse law, and a sample of the better one is at most `c` with
probability at most `e^{-D}`. Then the arm with the largest sample is a wrong leader with
probability at most `e^{-Dm}` after `m` samples of each arm. The learner of
`exists_algorithm_of_oneSided` is the one of Proposition `prop:free` (`exists_exploreLeader`) with
this leader and about `(1 + ε) (x / D) log n` samples at the round `n`, on a grid with limit `x`.

The paper takes `ε = 0` and treats `x = 1` apart; with `ε > 0` every limit `x ≥ 1` is treated at
once, the sequential grid included.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal Topology unitInterval

namespace Incognita.P019

/-- If no sample of the arm `a` is larger than `c`, and a sample of the arm `o` is at most `c` with
probability at most `q`, then the largest of `m + 1` samples of `o` is at most that of `a` with
probability at most `q ^ (m + 1)`. -/
lemma streamMeasure_sup'_le_sup'_le {α : Type*} [MeasurableSpace α] (ν : Kernel α ℝ)
    [IsMarkovKernel ν] {a o : α} {c : ℝ} {q : ℝ≥0∞} (ha : ν a (Set.Ioi c) = 0)
    (ho : ν o (Set.Iic c) ≤ q) (m : ℕ) :
    streamMeasure ν {x | (range (m + 1)).sup' nonempty_range_add_one (fun i ↦ x i o) ≤
      (range (m + 1)).sup' nonempty_range_add_one (fun i ↦ x i a)} ≤ q ^ (m + 1) := by
  have h1 : ∀ᵐ x ∂streamMeasure ν, ∀ i, x i a ≤ c := ae_all_iff.2 fun i ↦ by
    have h2 : ∀ᵐ y ∂(ν a), y ≤ c := by
      rw [ae_iff]
      simp only [not_le]
      exact ha
    rw [← (hasLaw_eval_eval_streamMeasure ν i a).map_eq] at h2
    exact ae_of_ae_map ((measurable_pi_apply a).comp (measurable_pi_apply i)).aemeasurable h2
  calc streamMeasure ν _
    _ ≤ streamMeasure ν (⋂ i ∈ range (m + 1), (fun x : ℕ → α → ℝ ↦ x i o) ⁻¹' Set.Iic c) := by
        refine measure_mono_ae (h1.mono fun x hx h ↦ Set.mem_iInter₂.2 fun i hi ↦ ?_)
        exact (le_sup' (fun i ↦ x i o) hi).trans (le_trans h (sup'_le _ _ fun i _ ↦ hx i))
    _ = ∏ i ∈ range (m + 1), streamMeasure ν ((fun x : ℕ → α → ℝ ↦ x i o) ⁻¹' Set.Iic c) :=
        (iIndepFun_eval_streamMeasure'' ν o).measure_inter_preimage_eq_mul _
          fun _ _ ↦ measurableSet_Iic
    _ ≤ ∏ _i ∈ range (m + 1), q := prod_le_prod fun i _ ↦ by
        rw [← Measure.map_apply (by fun_prop) measurableSet_Iic,
          (hasLaw_eval_eval_streamMeasure ν i o).map_eq]
        exact ho
    _ = q ^ (m + 1) := by simp

/-- The exploration of `c log s + 2` samples of each of the `K` arms fits in the rounds
`[s/2, s)`, for `s` large. -/
private lemma eventually_mul_ceil_log_lt (K : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ s : ℕ in atTop, K * (⌈c * Real.log s⌉₊ + 1) < s - s / 2 := by
  have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show (0 : ℝ) < 1 / (8 * (K * c + 1)) by positivity)
  filter_upwards [h1, eventually_ge_atTop (16 * K + 1)] with s h1 h2
  have hs : (16 * K + 1 : ℝ) ≤ s := by exact_mod_cast h2
  have hl := Real.log_natCast_nonneg s
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)] at h1
  have h3 := (Nat.ceil_lt_add_one (mul_nonneg hc hl)).le
  have h4 : (K * c + 1) * Real.log s ≤ s / 8 := by
    calc (K * c + 1) * Real.log s ≤ (K * c + 1) * (1 / (8 * (K * c + 1)) * s) := by gcongr
      _ = s / 8 := by field_simp
  have h5 : (K : ℝ) * (⌈c * Real.log s⌉₊ + 1) ≤ K * (c * Real.log s + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) K.cast_nonneg
  have h6 : ((4 * (K * (⌈c * Real.log s⌉₊ + 1)) : ℕ) : ℝ) < (s : ℕ) := by
    push_cast
    nlinarith
  have h7 : 4 * (K * (⌈c * Real.log s⌉₊ + 1)) < s := by exact_mod_cast h6
  omega

/-- **The errors of the leader.** On a grid with limit `x ≥ 1`, let `s` be the last end before the
round `n`. With `(1 + ε) (x / D) log(s / 2)` samples, an error probability `e^{-D}` per sample
gives an error probability at most `(n + 1)^{-(1 + ε/2)}`, for `n` large. -/
private lemma eventually_exp_pow_le {K : ℕ} (g : Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-D) ^
      (⌈(1 + ε) * x / D * Real.log ((g.t (g.batchOf n - 1) / 2 : ℕ) : ℝ)⌉₊ + 1) ≤
        1 / |(n : ℝ) + 1| ^ (1 + ε / 2) := by
  have hb : Tendsto (fun n ↦ g.batchOf n - 1) atTop atTop := tendsto_atTop.2 fun ℓ ↦ by
    filter_upwards [eventually_ge_atTop (g.t ℓ)] with n hn
    have := g.strictMono.lt_iff_lt.1 (hn.trans_lt (g.lt_t_batchOf n))
    omega
  have h1 : ∀ᶠ ℓ in atTop, g.ratio ℓ < (1 + 3 * ε / 4) / (1 + ε / 2) * x := by
    refine hg.eventually_lt_const (lt_mul_of_one_lt_left (by linarith) ?_)
    rw [one_lt_div (by positivity)]
    linarith
  have h2 := g.tendsto_logEnd_atTop.eventually_ge_atTop ((1 + ε) * Real.log 4 / (ε / 4))
  filter_upwards [hb.eventually_ge_atTop 1, hb.eventually ((tendsto_add_atTop_nat 1).eventually h1),
    hb.eventually h2] with n h3 h4 h5
  set ℓ := g.batchOf n - 1
  have hn : n < g.t (ℓ + 1) := by
    have := g.one_le_batchOf n
    rw [show ℓ + 1 = g.batchOf n by omega]
    exact g.lt_t_batchOf n
  have hs := g.two_le_t h3
  have hs0 := g.t_pos h3
  have hL := g.logEnd_pos h3
  -- the next end, and the half of the last one, on the logarithmic scale
  have h6 : (1 + ε / 2) * Real.log (n + 1) ≤ (1 + 3 * ε / 4) * x * g.logEnd ℓ := by
    have h7 : Real.log (n + 1) ≤ g.logEnd (ℓ + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn)
    rw [g.logEnd_succ_eq h3] at h7
    calc (1 + ε / 2) * Real.log (n + 1)
      _ ≤ (1 + ε / 2) * ((1 + 3 * ε / 4) / (1 + ε / 2) * x * g.logEnd ℓ) := by
          gcongr
          exact h7.trans (by gcongr)
      _ = (1 + 3 * ε / 4) * x * g.logEnd ℓ := by field_simp
  have h7 : g.logEnd ℓ - Real.log 4 ≤ Real.log ((g.t ℓ / 2 : ℕ) : ℝ) := by
    have h8 : g.t ℓ ≤ 4 * (g.t ℓ / 2) := by omega
    have h9 : (g.t ℓ : ℝ) ≤ 4 * ((g.t ℓ / 2 : ℕ) : ℝ) := by exact_mod_cast h8
    have h10 : (0 : ℝ) < ((g.t ℓ / 2 : ℕ) : ℝ) := by linarith
    have h11 := Real.log_le_log hs0 h9
    rw [Real.log_mul (by norm_num) h10.ne'] at h11
    have h12 : g.logEnd ℓ = Real.log (g.t ℓ) := rfl
    linarith
  have h8 : (1 + ε) * Real.log 4 ≤ ε / 4 * g.logEnd ℓ := by
    rwa [div_le_iff₀' (by positivity)] at h5
  have h9 : (1 + ε / 2) * Real.log (n + 1) ≤
      (1 + ε) * x * Real.log ((g.t ℓ / 2 : ℕ) : ℝ) := by
    have h10 : (1 + ε) * x * (g.logEnd ℓ - Real.log 4) ≤
        (1 + ε) * x * Real.log ((g.t ℓ / 2 : ℕ) : ℝ) := by gcongr
    have h11 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ x by linarith)
    nlinarith
  have h10 := Nat.le_ceil ((1 + ε) * x / D * Real.log ((g.t ℓ / 2 : ℕ) : ℝ))
  have h11 : (1 + ε) * x * Real.log ((g.t ℓ / 2 : ℕ) : ℝ) =
      D * ((1 + ε) * x / D * Real.log ((g.t ℓ / 2 : ℕ) : ℝ)) := by field_simp
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  rw [abs_of_pos hn0, one_div, ← Real.rpow_neg hn0.le, Real.rpow_def_of_pos hn0,
    ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith

/-- **A learner for one-sided tests** [INC-P019, proof of Theorem `thm:between`(iii)]. Suppose that
two laws of `F` with different means are separated by a one-sided test: some `c` bounds the samples
of the worse law, and a sample of the better one is at most `c` with probability at most `e^{-D}`.
On a grid with limit `x ≥ 1` and for `ε > 0`, some learner batched on `g` has an expected number of
pulls of every sub-optimal arm at most `(1 + ε) (x / D) log T + C`, for every `T`. -/
lemma exists_algorithm_of_oneSided {F : Set (Measure ℝ)} {D : ℝ} (hD : 0 < D)
    (hF : ∀ P ∈ F, ∀ R ∈ F, P[id] < R[id] →
      ∃ c : ℝ, P (Set.Ioi c) = 0 ∧ R (Set.Iic c) ≤ ENNReal.ofReal (Real.exp (-D)))
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Algorithm Unit α ℝ, IsBatched π g ∧
      ∀ ν ∈ productClass (fun _ : α ↦ F), ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a →
        ∃ C : ℝ, ∀ T : ℕ, ∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure π (Environment.bandit ν)) ≤ (1 + ε) * x / D * Real.log T + C := by
  classical
  set c := (1 + ε) * x / D
  have hc : 0 ≤ c := by positivity
  let e := (Fintype.equivFin α).symm
  let m : ℕ → ℕ := fun n ↦ ⌈c * Real.log n⌉₊
  let v : ℕ → ℕ := fun n ↦ m n + 1
  have hv : Monotone v := fun i j hij ↦ by
    refine Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hc)) 1
    rcases i.eq_zero_or_pos with rfl | hi
    · simpa using Real.log_natCast_nonneg j
    · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  -- the leader: the arm with the largest sample
  let R : ℕ → (α → ℕ → ℝ) → α := fun s X ↦
    firstArgmax e fun b ↦ (range (m (s / 2) + 1)).sup' nonempty_range_add_one (X b)
  have hRm (s : ℕ) : Measurable (R s) := measurable_firstArgmax e fun b ↦
    Finset.measurable_range_sup'' (f := fun i (X : α → ℕ → ℝ) ↦ X b i) fun i _ ↦ by fun_prop
  obtain ⟨π, hπ, hrun⟩ := exists_exploreLeader e v hRm
  refine ⟨π g, hπ.isBatched g, fun ν hν _ a ha ↦ ?_⟩
  obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ (ν b)[id])
  obtain ⟨y, hya, hyo⟩ := hF _ (hν a) _ (hν o) (by rw [ho]; exact sub_pos.1 ha)
  -- the errors of the leader have a finite sum
  let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / |(n : ℝ) + 1| ^ (1 + ε / 2))
  have hu : ∑' n, u n ≠ ∞ :=
    ((Real.summable_one_div_nat_add_rpow 1 _).2 (by linarith)).tsum_ofReal_ne_top
  let B : ℕ → Set (ArrayModel.ProbSpace α ℝ) := fun n ↦
    {ω | R (g.t (g.batchOf n - 1)) (fun b i ↦ ω.2 i b) = a}
  have hBm (n : ℕ) : MeasurableSet (B n) := ((hRm _).comp (by fun_prop :
    Measurable fun ω : ArrayModel.ProbSpace α ℝ ↦ fun b i ↦ ω.2 i b)) (measurableSet_singleton a)
  have hPB : ∀ᶠ n in atTop, ArrayModel.arrayMeasure ν (B n) ≤ u n := by
    filter_upwards [eventually_exp_pow_le g hx hg hD hε] with n hn
    set k := m (g.t (g.batchOf n - 1) / 2)
    have hE : MeasurableSet {z : ℕ → α → ℝ |
        (range (k + 1)).sup' nonempty_range_add_one (fun i ↦ z i o) ≤
          (range (k + 1)).sup' nonempty_range_add_one (fun i ↦ z i a)} :=
      measurableSet_le (Finset.measurable_range_sup'' fun i _ ↦ by fun_prop)
        (Finset.measurable_range_sup'' fun i _ ↦ by fun_prop)
    calc ArrayModel.arrayMeasure ν (B n)
      _ ≤ ArrayModel.arrayMeasure ν (Prod.snd ⁻¹' _) := by
          refine measure_mono fun ω (hω : R _ _ = a) ↦ ?_
          have h1 := firstArgmax_spec e (fun b ↦ (range (k + 1)).sup' nonempty_range_add_one
            fun i ↦ ω.2 i b) o
          rw [show firstArgmax e (fun b ↦ (range (k + 1)).sup' nonempty_range_add_one
            fun i ↦ ω.2 i b) = a from hω] at h1
          exact h1
      _ = streamMeasure ν _ := measurePreserving_snd.measure_preimage hE.nullMeasurableSet
      _ ≤ ENNReal.ofReal (Real.exp (-D)) ^ (k + 1) := streamMeasure_sup'_le_sup'_le ν hya hyo k
      _ ≤ u n := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal hn
  -- from some round on, the leader reads the stacks of the model
  have hs : Tendsto (fun n ↦ g.t (g.batchOf n - 1)) atTop atTop := tendsto_atTop.2 fun b ↦ by
    filter_upwards [eventually_ge_atTop (g.t b)] with n hn
    have h1 := g.strictMono.lt_iff_lt.1 (hn.trans_lt (g.lt_t_batchOf n))
    exact (g.le_t b).trans (g.strictMono.monotone (by omega))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hPB.and (hs.eventually (eventually_mul_ceil_log_lt (Fintype.card α) hc)))
  have herr : ∀ᵐ ω ∂ArrayModel.arrayMeasure ν, ∀ n, n₀ ≤ n → ∀ V, v n ≤ V →
      ArrayModel.action (π g) n ω = a → V < pullCount (ArrayModel.action (π g)) a n ω →
        ω ∈ B n := by
    filter_upwards [hrun g ν] with ω hω n hn V hV hA hN
    rcases hω n with h1 | ⟨-, X, hX, hXω⟩
    · rw [hA] at h1
      omega
    · have hcount (b : α) := le_pullCount_of_explore hv (fun k ↦ (hω k).imp_right And.left)
        (Nat.div_le_self (g.t (g.batchOf n - 1)) 2) (hn₀ n hn).2 b
      change R _ (fun b i ↦ ω.2 i b) = a
      rw [← hA, hX]
      refine congrArg (firstArgmax e) (funext fun b ↦ sup'_congr _ rfl fun i hi ↦ ?_)
      exact (hXω b i ((mem_range.1 hi).trans_le (hcount b))).symm
  refine ⟨3 + n₀ + (∑' n, u n).toReal, fun T ↦ ?_⟩
  rw [P004.integral_pullCount_eq_arrayMeasure]
  have hint := integral_pullCount_le_add_tsum (P := ArrayModel.arrayMeasure ν)
    (ArrayModel.measurable_action (π g)) (a := a) hBm hu (n₀ := n₀) (T := T) (V := v T)
    (fun n hn ↦ (hn₀ n hn).1)
    (herr.mono fun ω hω n hn hnT hA hN ↦ hω n hn (v T) (hv hnT.le) hA hN)
  have h1 := (Nat.ceil_lt_add_one (mul_nonneg hc (Real.log_natCast_nonneg T))).le
  have h2 : (v T : ℝ) ≤ c * Real.log T + 2 := by
    simp only [v, m]
    push_cast
    linarith
  linarith

end Incognita.P019
