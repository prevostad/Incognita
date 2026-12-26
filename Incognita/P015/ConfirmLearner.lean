/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.HY.InfoModel
public import Incognita.BatchedBandits.HY.Run
public import Incognita.BatchedBandits.MeanBandit
public import Incognita.StochasticBandits.GravesLai
public import LeanMachineLearning.Online.Bandit.Concentration
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A learner that is uniform over the gap

The witness of the hypotheses of the lower bounds of P015: a batched learner for two Gaussian arms,
on the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, whose ratios tend to `x = 2`, with the finite-time bound
`E_μ[N_c(t_ℓ)] ≤ C (log t_ℓ)⁴ Δ_c⁻⁴` for all `μ ∈ [0, 1]²` (`integral_pullCount_confirmAlg_le`). It
is `2`-uniform, so its degree is `β = x`. The paper leaves open whether an `x`-uniform learner
exists; this one is an example for one grid with `x = 2`.

**The rule.** At `t_ℓ` the arm `b` is *confirmed* as the worse one if its empirical mean is below
that of the other arm by more than three times the sum of the two confidence radii
`√(12 log t_ℓ / N(t_ℓ))`. In batch `ℓ + 1` the learner raises the count of a confirmed arm to
`8 N_b(t_ℓ)`, and pulls the other arm the rest of the time. If no arm is confirmed it pulls each arm
half of the time.

**The analysis.** When all the empirical means at `t_ℓ` and `t_{ℓ-1}` are within their radii, a
sub-optimal arm `c` is pulled at most `8 N_c(t_ℓ) + (1536 log t_ℓ / Δ_c²)²` times up to `t_{ℓ+1}`
(`pullCount_succ_le`): an arm confirmed at `t_{ℓ-1}` stays confirmed at `t_ℓ`, since its count is
multiplied by `8` and `log t` by `2`. The probability of the other case is at most `8 / t_{ℓ+1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits
open Incognita.BatchedBandits

namespace Incognita.P015

/-! ### The learner -/

/-- The grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)`, for two arms: each end is the square of the previous one. -/
abbrev dexpSixteen : Grid (Fintype.card Bool) := Grid.doublyExp 16 (by simp)

/-- The confidence radius `√(12 log t / N)` of an empirical mean of `N` rewards at the end `t`. -/
noncomputable def confRadius (t N : ℕ) : ℝ := √(12 * Real.log t / N)

/-- The arm `b` is **confirmed** as the worse one at the end `t`, for the counts `N` and the
empirical means `m`. -/
def IsConfirmed (t : ℕ) (N : Bool → ℕ) (m : Bool → ℝ) (b : Bool) : Prop :=
  m b + 3 * (confRadius t (N b) + confRadius t (N !b)) < m !b

open Classical in
/-- The arm whose count is raised in the next batch: the confirmed one, and `false` if there is
none. -/
noncomputable def raisedArm (t : ℕ) (N : Bool → ℕ) (m : Bool → ℝ) : Bool :=
  if IsConfirmed t N m true then true else false

open Classical in
/-- The count to which `raisedArm` is raised in a batch from `t` to `t'`: `8` times its count for a
confirmed arm, and `t' / 2` if there is none. -/
noncomputable def quota (t t' : ℕ) (N : Bool → ℕ) (m : Bool → ℝ) : ℕ :=
  if IsConfirmed t N m (raisedArm t N m) then 8 * N (raisedArm t N m) else t' / 2

/-- The arm pulled at the round `n` of batch `ℓ + 1`, `ℓ = batchOf n - 1`. -/
noncomputable def confirmNext (n : ℕ) (h : Hist Unit Bool ℝ n) : Bool :=
  let ℓ := dexpSixteen.batchOf n - 1
  let N := HY.count h (dexpSixteen.t ℓ)
  let m := HY.pseudoMean 0 h (dexpSixteen.t ℓ)
  let b := raisedArm (dexpSixteen.t ℓ) N m
  if pullCount' n h b < quota (dexpSixteen.t ℓ) (dexpSixteen.t (ℓ + 1)) N m then b else !b

lemma measurable_confirmNext (n : ℕ) : Measurable (confirmNext n) := by
  classical
  set ℓ := dexpSixteen.batchOf n - 1
  have hN : ∀ b, Measurable fun h : Hist Unit Bool ℝ n ↦ HY.count h (dexpSixteen.t ℓ) b :=
    fun b ↦ HY.measurable_count _ b
  have hr : ∀ b, Measurable fun h : Hist Unit Bool ℝ n ↦
      confRadius (dexpSixteen.t ℓ) (HY.count h (dexpSixteen.t ℓ) b) :=
    fun b ↦ (measurable_from_nat (f := confRadius (dexpSixteen.t ℓ))).comp (hN b)
  have hc : ∀ b, MeasurableSet {h : Hist Unit Bool ℝ n | IsConfirmed (dexpSixteen.t ℓ)
      (HY.count h (dexpSixteen.t ℓ)) (HY.pseudoMean 0 h (dexpSixteen.t ℓ)) b} := fun b ↦
    measurableSet_lt ((HY.measurable_pseudoMean 0 _ b).add (((hr b).add (hr !b)).const_mul 3))
      (HY.measurable_pseudoMean 0 _ !b)
  have hb : Measurable fun h : Hist Unit Bool ℝ n ↦ raisedArm (dexpSixteen.t ℓ)
      (HY.count h (dexpSixteen.t ℓ)) (HY.pseudoMean 0 h (dexpSixteen.t ℓ)) :=
    Measurable.ite (hc true) measurable_const measurable_const
  have hq : ∀ b, Measurable fun h : Hist Unit Bool ℝ n ↦
      if IsConfirmed (dexpSixteen.t ℓ) (HY.count h (dexpSixteen.t ℓ))
        (HY.pseudoMean 0 h (dexpSixteen.t ℓ)) b then 8 * HY.count h (dexpSixteen.t ℓ) b
      else dexpSixteen.t (ℓ + 1) / 2 := fun b ↦
    Measurable.ite (hc b) ((hN b).const_mul 8) measurable_const
  exact Measurable.ite (measurableSet_lt
      (HY.measurable_comp_arm (fun b ↦ HY.measurable_pullCount'_nat b) hb)
      (HY.measurable_comp_arm hq hb)) hb (measurable_from_top.comp hb)

/-- The learner of the module docstring. -/
noncomputable def confirmAlg : Algorithm Unit Bool ℝ :=
  Algorithm.deterministic (fun n x ↦ confirmNext n x.1)
    fun n ↦ (measurable_confirmNext n).comp measurable_fst

lemma isBatched_confirmAlg : IsBatched confirmAlg dexpSixteen := by
  intro n h h' ha hy
  have h1 : HY.count h (dexpSixteen.t (dexpSixteen.batchOf n - 1)) =
      HY.count h' (dexpSixteen.t (dexpSixteen.batchOf n - 1)) :=
    funext fun c ↦ HY.count_congr ha _ c
  have h2 : HY.pseudoMean 0 h (dexpSixteen.t (dexpSixteen.batchOf n - 1)) =
      HY.pseudoMean 0 h' (dexpSixteen.t (dexpSixteen.batchOf n - 1)) :=
    funext fun c ↦ HY.pseudoMean_congr ha hy le_rfl 0 c
  have h3 : confirmNext n h = confirmNext n h' := by
    simp only [confirmNext, h1, h2, HY.pullCount'_congr ha]
  simp [confirmAlg, Kernel.deterministic_apply, h3]

/-! ### Counts in one batch -/

section Counts

variable {Ω : Type*} {A : ℕ → Ω → Bool} {ω : Ω}

/-- The count of an arm `b` raised to `Q` in the rounds `r, …, s - 1`. -/
lemma pullCount_raise {b : Bool} {Q r s : ℕ} (hrs : r ≤ s)
    (hA : ∀ n, r ≤ n → n < s → A n ω = if pullCount A b n ω < Q then b else !b) :
    pullCount A b s ω ≤ max (pullCount A b r ω) Q ∧
      min Q (pullCount A b r ω + (s - r)) ≤ pullCount A b s ω := by
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    obtain ⟨h1, h2⟩ := ih fun n hn hn' ↦ hA n hn (hn'.trans s.lt_succ_self)
    have h3 := hA s hs s.lt_succ_self
    rw [pullCount_add_one, h3]
    by_cases h : pullCount A b s ω < Q
    · simp only [h, ite_true]
      omega
    · simp only [h, ite_false, Bool.not_eq_eq_eq_not, Bool.eq_not_self, add_zero]
      omega

lemma pullCount_add_not (b : Bool) (n : ℕ) (ω : Ω) :
    pullCount A b n ω + pullCount A (!b) n ω = n := by
  have h := sum_pullCount (A := A) (t := n) (ω := ω)
  rw [Fintype.sum_bool] at h
  cases b <;> simpa [add_comm] using h

end Counts

/-! ### The grid -/

lemma t_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dexpSixteen.t (ℓ + 1) = dexpSixteen.t ℓ ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Grid.doublyExp_t hℓ, Grid.doublyExp_t (by omega), ← pow_mul]
  simp [pow_succ]

lemma sixteen_le_t {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 16 ≤ dexpSixteen.t ℓ := by
  rw [Grid.doublyExp_t hℓ]
  exact Nat.le_self_pow (by positivity) 16

lemma t_one : dexpSixteen.t 1 = 16 := by simp

lemma two_dvd_t (ℓ : ℕ) : 2 ∣ dexpSixteen.t ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h
  · simp [Grid.t_zero]
  · rw [Grid.doublyExp_t h]
    exact dvd_pow (by norm_num) (by positivity)

/-- A batch is long: `8 t_ℓ ≤ t_{ℓ+1}`. -/
lemma eight_mul_t_le (ℓ : ℕ) : 8 * dexpSixteen.t ℓ ≤ dexpSixteen.t (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h
  · simp [Grid.t_zero]
  · rw [t_succ h, sq]
    exact Nat.mul_le_mul_right _ ((by norm_num : 8 ≤ 16).trans (sixteen_le_t h))

lemma log_t_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (dexpSixteen.t (ℓ + 1)) = 2 * Real.log (dexpSixteen.t ℓ) := by
  rw [t_succ hℓ, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

/-- `2 ^ ℓ ≤ log t_ℓ ≤ 2 · 2 ^ ℓ`. -/
lemma log_t_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 ^ ℓ ≤ Real.log (dexpSixteen.t ℓ) ∧ Real.log (dexpSixteen.t ℓ) ≤ 2 * 2 ^ ℓ := by
  have h16 : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  induction ℓ, hℓ using Nat.le_induction with
  | base => rw [t_one, h16]; constructor <;> linarith
  | succ ℓ hℓ ih => rw [log_t_succ hℓ, pow_succ]; constructor <;> linarith [ih.1, ih.2]

/-! ### The deterministic step -/

/-- When the empirical means are within their radii, a confirmed arm is the worse one, by more than
twice the sum of the radii. -/
lemma lt_of_isConfirmed {t : ℕ} {N : Bool → ℕ} {m μ : Bool → ℝ} {b : Bool}
    (hg : ∀ c, |m c - μ c| ≤ confRadius t (N c)) (h : IsConfirmed t N m b) :
    2 * (confRadius t (N b) + confRadius t (N !b)) < μ (!b) - μ b := by
  have h1 := abs_le.mp (hg b)
  have h2 := abs_le.mp (hg !b)
  unfold IsConfirmed at h
  linarith

/-- When the empirical means are within their radii and the worse arm `c` is not confirmed, the gap
is at most four times the sum of the radii. -/
lemma sub_le_of_not_isConfirmed {t : ℕ} {N : Bool → ℕ} {m μ : Bool → ℝ} {c : Bool}
    (hg : ∀ b, |m b - μ b| ≤ confRadius t (N b)) (h : ¬ IsConfirmed t N m c) :
    μ (!c) - μ c ≤ 4 * (confRadius t (N c) + confRadius t (N !c)) := by
  have h1 := abs_le.mp (hg c)
  have h2 := abs_le.mp (hg !c)
  unfold IsConfirmed at h
  linarith

lemma confRadius_nonneg (t N : ℕ) : 0 ≤ confRadius t N := Real.sqrt_nonneg _

/-- The radius is halved when `log t` doubles and the count is multiplied by `8`. -/
lemma confRadius_succ_le {ℓ N N' : ℕ} (hℓ : 1 ≤ ℓ) (hN : 0 < N) (h : 8 * N ≤ N') :
    2 * confRadius (dexpSixteen.t (ℓ + 1)) N' ≤ confRadius (dexpSixteen.t ℓ) N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (8 : ℝ) * N ≤ N' := by exact_mod_cast h
  have hL : 0 ≤ Real.log (dexpSixteen.t ℓ) := Real.log_natCast_nonneg _
  unfold confRadius
  rw [log_t_succ hℓ, show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
    ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  rw [show √4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← mul_div_assoc,
    div_le_div_iff₀ (by linarith) h0]
  nlinarith [mul_le_mul_of_nonneg_left h1 hL]

section Step

variable {Ω : Type*} {A : ℕ → Ω → Bool} {ω : Ω} {m : ℕ → Bool → ℝ} {μ : Bool → ℝ}

/-- The rule of the learner along a run with the actions `A`, for the empirical means `m ℓ` at the
ends `t_ℓ`. -/
def FollowsRule (A : ℕ → Ω → Bool) (m : ℕ → Bool → ℝ) (ω : Ω) : Prop :=
  ∀ ℓ n, dexpSixteen.t ℓ ≤ n → n < dexpSixteen.t (ℓ + 1) →
    A n ω = if pullCount A (raisedArm (dexpSixteen.t ℓ)
          (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ)) n ω <
        quota (dexpSixteen.t ℓ) (dexpSixteen.t (ℓ + 1))
          (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ)
      then raisedArm (dexpSixteen.t ℓ) (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ)
      else !(raisedArm (dexpSixteen.t ℓ) (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ))

/-- After an end at which no arm is confirmed, each arm has half of the pulls. -/
lemma pullCount_of_not_isConfirmed (hA : FollowsRule A m ω) {ℓ : ℕ}
    (h : ∀ b, ¬ IsConfirmed (dexpSixteen.t ℓ) (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ) b)
    (c : Bool) : 2 * pullCount A c (dexpSixteen.t (ℓ + 1)) ω = dexpSixteen.t (ℓ + 1) := by
  have h8 := eight_mul_t_le ℓ
  have hr := pullCount_raise (dexpSixteen.strictMono.monotone (Nat.le_add_right ℓ 1)) (hA ℓ)
  rw [quota, ite_eq_right (h _), raisedArm, ite_eq_right (h true)] at hr
  have h1 := pullCount_le (A := A) false (dexpSixteen.t ℓ) ω
  obtain ⟨k, hk⟩ := two_dvd_t (ℓ + 1)
  have h2 := pullCount_add_not (A := A) false (dexpSixteen.t (ℓ + 1)) ω
  cases c
  · omega
  · simp only [Bool.not_false] at h2
    omega

/-- After an end at which `b` is confirmed, its count is multiplied by `8`. -/
lemma pullCount_of_isConfirmed (hA : FollowsRule A m ω) {ℓ : ℕ} {b : Bool}
    (h : IsConfirmed (dexpSixteen.t ℓ) (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ) b) :
    pullCount A b (dexpSixteen.t (ℓ + 1)) ω = 8 * pullCount A b (dexpSixteen.t ℓ) ω := by
  have h8 := eight_mul_t_le ℓ
  have hb : raisedArm (dexpSixteen.t ℓ) (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ) = b := by
    unfold raisedArm
    cases b
    · refine ite_eq_right fun h' ↦ ?_
      have h1 := confRadius_nonneg (dexpSixteen.t ℓ) (pullCount A true (dexpSixteen.t ℓ) ω)
      have h2 := confRadius_nonneg (dexpSixteen.t ℓ) (pullCount A false (dexpSixteen.t ℓ) ω)
      simp only [IsConfirmed, Bool.not_false, Bool.not_true] at h h'
      linarith
    · exact ite_eq_left h
  have hr := pullCount_raise (dexpSixteen.strictMono.monotone (Nat.le_add_right ℓ 1)) (hA ℓ)
  rw [quota, hb, ite_eq_left h] at hr
  have h1 := pullCount_le (A := A) b (dexpSixteen.t ℓ) ω
  omega

lemma pullCount_pos (hA : FollowsRule A m ω) (h0 : m 0 = 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : Bool) :
    0 < pullCount A c (dexpSixteen.t ℓ) ω := by
  have h1 := pullCount_of_not_isConfirmed (ℓ := 0) hA (fun b ↦ by
    simp [IsConfirmed, h0, confRadius, Grid.t_zero]) c
  rw [zero_add, t_one] at h1
  have h2 := pullCount_mono (A := A) c (dexpSixteen.strictMono.monotone hℓ) ω
  rw [t_one] at h2
  omega

/-- **The deterministic step.** If the empirical means at `t_ℓ` and `t_{ℓ+1}` are within their
radii, the worse arm `c` is pulled at most `8 N_c(t_{ℓ+1}) + (1536 log t_{ℓ+1} / Δ²)²` times up to
`t_{ℓ+2}`. -/
lemma pullCount_succ_le (hA : FollowsRule A m ω) (h0 : m 0 = 0) {c : Bool} (hc : μ c < μ !c)
    {ℓ : ℕ} (hg : ∀ j ∈ ({ℓ, ℓ + 1} : Set ℕ), 1 ≤ j → ∀ b,
      |m j b - μ b| ≤ confRadius (dexpSixteen.t j) (pullCount A b (dexpSixteen.t j) ω)) :
    (pullCount A c (dexpSixteen.t (ℓ + 2)) ω : ℝ) ≤
      8 * pullCount A c (dexpSixteen.t (ℓ + 1)) ω +
        (1536 * Real.log (dexpSixteen.t (ℓ + 1)) / (μ (!c) - μ c) ^ 2) ^ 2 := by
  have hΔ : 0 < μ (!c) - μ c := sub_pos.mpr hc
  have hg1 := hg (ℓ + 1) (by simp) (by omega)
  by_cases h1 : IsConfirmed (dexpSixteen.t (ℓ + 1))
      (fun c ↦ pullCount A c (dexpSixteen.t (ℓ + 1)) ω) (m (ℓ + 1)) c
  · rw [pullCount_of_isConfirmed hA h1]
    push_cast
    exact le_add_of_nonneg_right (sq_nonneg _)
  -- the arm `c` is not confirmed at `t_{ℓ+1}`
  have hgap := sub_le_of_not_isConfirmed hg1 h1
  -- a confirmed arm at `t_ℓ` would be `c`, still confirmed at `t_{ℓ+1}`
  have h2 : ∀ b, ¬ IsConfirmed (dexpSixteen.t ℓ)
      (fun c ↦ pullCount A c (dexpSixteen.t ℓ) ω) (m ℓ) b := by
    intro b hb
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp [IsConfirmed, h0, confRadius, Grid.t_zero] at hb
    have hlt := lt_of_isConfirmed (hg ℓ (by simp) hℓ) hb
    have hbc : b = c := by
      by_contra hne
      have hb' : b = !c := by cases b <;> cases c <;> simp_all
      subst hb'
      have h3 := confRadius_nonneg (dexpSixteen.t ℓ) (pullCount A c (dexpSixteen.t ℓ) ω)
      have h4 := confRadius_nonneg (dexpSixteen.t ℓ) (pullCount A (!c) (dexpSixteen.t ℓ) ω)
      simp only [Bool.not_not] at hlt
      linarith
    subst hbc
    have h8 := eight_mul_t_le ℓ
    have hcount := pullCount_of_isConfirmed hA hb
    have hs1 := pullCount_add_not (A := A) b (dexpSixteen.t ℓ) ω
    have hs2 := pullCount_add_not (A := A) b (dexpSixteen.t (ℓ + 1)) ω
    have h3 := confRadius_succ_le hℓ (pullCount_pos hA h0 hℓ b) hcount.ge
    have h4 := confRadius_succ_le hℓ (pullCount_pos hA h0 hℓ !b)
      (N' := pullCount A (!b) (dexpSixteen.t (ℓ + 1)) ω) (by omega)
    linarith
  -- so each arm has half of the pulls at `t_{ℓ+1}`, and the gap is small
  have hhalf := pullCount_of_not_isConfirmed hA h2
  have ht : (0 : ℝ) < dexpSixteen.t (ℓ + 1) := dexpSixteen.t_pos (by omega)
  have hL : 0 ≤ Real.log (dexpSixteen.t (ℓ + 1)) := Real.log_natCast_nonneg _
  have hrad : ∀ b, confRadius (dexpSixteen.t (ℓ + 1))
      (pullCount A b (dexpSixteen.t (ℓ + 1)) ω) =
        √(24 * Real.log (dexpSixteen.t (ℓ + 1)) / dexpSixteen.t (ℓ + 1)) := fun b ↦ by
    have hb : (2 : ℝ) * pullCount A b (dexpSixteen.t (ℓ + 1)) ω = dexpSixteen.t (ℓ + 1) := by
      exact_mod_cast hhalf b
    have hb0 : (0 : ℝ) < pullCount A b (dexpSixteen.t (ℓ + 1)) ω := by linarith
    rw [confRadius]
    congr 1
    rw [div_eq_div_iff hb0.ne' ht.ne', ← hb]
    ring
  simp only [hrad] at hgap
  have hsq : (μ (!c) - μ c) ^ 2 * dexpSixteen.t (ℓ + 1) ≤
      1536 * Real.log (dexpSixteen.t (ℓ + 1)) := by
    have h3 := pow_le_pow_left₀ hΔ.le hgap 2
    have h4 := Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hL) ht.le)
    rw [← le_div_iff₀ ht]
    calc _ ≤ _ := h3
      _ = 64 * √(24 * Real.log (dexpSixteen.t (ℓ + 1)) / dexpSixteen.t (ℓ + 1)) ^ 2 := by ring
      _ = _ := by rw [h4]; ring
  calc (pullCount A c (dexpSixteen.t (ℓ + 2)) ω : ℝ) ≤ dexpSixteen.t (ℓ + 2) := by
        exact_mod_cast pullCount_le c _ ω
    _ = (dexpSixteen.t (ℓ + 1) : ℝ) ^ 2 := by rw [t_succ (by omega)]; push_cast; rfl
    _ ≤ (1536 * Real.log (dexpSixteen.t (ℓ + 1)) / (μ (!c) - μ c) ^ 2) ^ 2 := by
        refine pow_le_pow_left₀ ht.le ?_ 2
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hsq
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Step

/-! ### The expected number of pulls -/

section Run

variable {μ : Bool → ℝ}

/-- The law of the run of the learner on the Gaussian instance with the means `μ`. -/
noncomputable abbrev confirmLaw (μ : Bool → ℝ) : Measure (ℕ → Round Unit Bool ℝ) :=
  trajMeasure confirmAlg (Environment.bandit (gaussianBandit μ 1))

lemma ae_followsRule (μ : Bool → ℝ) : ∀ᵐ ω ∂(confirmLaw μ), FollowsRule IT.action
    (fun ℓ c ↦ empMean IT.action IT.feedback c (dexpSixteen.t ℓ) ω) ω := by
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure confirmAlg
    (Environment.bandit (gaussianBandit μ 1))).action_ae_all_eq_deterministic] with ω hω ℓ n h1 h2
  have hN : HY.count (history IT.obs IT.action IT.feedback n ω) (dexpSixteen.t ℓ) =
      fun c ↦ pullCount IT.action c (dexpSixteen.t ℓ) ω := funext fun c ↦ HY.count_history h1 c
  have hm : HY.pseudoMean 0 (history IT.obs IT.action IT.feedback n ω) (dexpSixteen.t ℓ) =
      fun c ↦ empMean IT.action IT.feedback c (dexpSixteen.t ℓ) ω := funext fun c ↦ by
    rw [HY.pseudoMean, HY.sum_ind_mul_feedback_history h1, HY.count_history h1, add_zero]
    rfl
  rw [hω n]
  simp only [confirmNext, (dexpSixteen.batchOf_eq_iff).mpr ⟨h1, h2⟩, Nat.add_sub_cancel, hN, hm,
    ← pullCount_eq_pullCount']

/-- The runs where some empirical mean at `t` is not within its radius. -/
def badSet (μ : Bool → ℝ) (t : ℕ) : Set (ℕ → Round Unit Bool ℝ) :=
  {ω | ∃ b, pullCount IT.action b t ω ≠ 0 ∧
    confRadius t (pullCount IT.action b t ω) < |empMean IT.action IT.feedback b t ω - μ b|}

lemma measureReal_badSet_le (μ : Bool → ℝ) {t : ℕ} (ht : 0 < t) :
    (confirmLaw μ).real (badSet μ t) ≤ 4 / (t : ℝ) ^ 5 := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hseq := IT.isAlgEnvSeq_trajMeasure confirmAlg (Environment.bandit (gaussianBandit μ 1))
  have hexp : (((t + 1 : ℕ) : ℝ) - 1) * Real.exp (-(6 * Real.log t)) = 1 / (t : ℝ) ^ 5 := by
    rw [Real.exp_neg, show 6 * Real.log t = Real.log ((t : ℝ) ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    push_cast
    field_simp
    ring
  have hr : ∀ N : ℕ, √(2 * ((1 : NNReal) : ℝ) * (6 * Real.log t) / N) = confRadius t N := fun N ↦ by
    rw [confRadius]; congr 2; push_cast; ring
  have h1 := fun b ↦ prob_exists_sqrt_le_empMean_sub_le hseq
    (hasSubgaussianMGF_gaussianBandit μ 1 b) one_ne_zero (6 * Real.log t) (t + 1)
  have h2 := fun b ↦ prob_exists_empMean_sub_le_neg_sqrt_le hseq
    (hasSubgaussianMGF_gaussianBandit μ 1 b) one_ne_zero (6 * Real.log t) (t + 1)
  simp only [hexp, hr, integral_id_gaussianBandit] at h1 h2
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have h3 : ENNReal.ofReal (4 / (t : ℝ) ^ 5) =
      ∑ _b : Bool, (ENNReal.ofReal (1 / (t : ℝ) ^ 5) + ENNReal.ofReal (1 / (t : ℝ) ^ 5)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Fintype.sum_bool,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h3]
  refine le_trans (measure_mono ?_) ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum
    fun b _ ↦ (measure_union_le _ _).trans (add_le_add (h1 b) (h2 b))))
  rintro ω ⟨b, hb, h⟩
  refine Set.mem_iUnion.mpr ⟨b, ?_⟩
  rcases lt_abs.mp h with h | h
  · exact Or.inl ⟨t, t.lt_succ_self, hb, h.le⟩
  · exact Or.inr ⟨t, t.lt_succ_self, hb, by linarith⟩

/-- One step of the recursion on the expected number of pulls. -/
lemma integral_pullCount_succ_le {c : Bool} (hc : μ c < μ !c) (ℓ : ℕ) :
    ∫ ω, (pullCount IT.action c (dexpSixteen.t (ℓ + 2)) ω : ℝ) ∂(confirmLaw μ) ≤
      8 * ∫ ω, (pullCount IT.action c (dexpSixteen.t (ℓ + 1)) ω : ℝ) ∂(confirmLaw μ) +
        (1536 * Real.log (dexpSixteen.t (ℓ + 1)) / (μ (!c) - μ c) ^ 2) ^ 2 + 8 := by
  set T : ℝ := (dexpSixteen.t (ℓ + 2) : ℝ) with hT
  have hbad : ∀ j ∈ ({ℓ, ℓ + 1} : Set ℕ),
      T * (confirmLaw μ).real (badSet μ (dexpSixteen.t j)) ≤ 4 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h : badSet μ (dexpSixteen.t 0) = ∅ := by
        ext ω; simp [badSet, Grid.t_zero]
      rw [h, measureReal_empty, mul_zero]
      norm_num
    have ht : (1 : ℝ) ≤ dexpSixteen.t j := by
      exact_mod_cast (by norm_num : 1 ≤ 16).trans (sixteen_le_t hj1)
    have hT4 : T ≤ (dexpSixteen.t j : ℝ) ^ 4 := by
      rcases hj with rfl | rfl
      · rw [hT, t_succ (by omega), t_succ hj1]; push_cast; exact le_of_eq (by ring)
      · rw [hT, t_succ (by omega)]; push_cast; exact pow_le_pow_right₀ ht (by norm_num)
    calc T * (confirmLaw μ).real (badSet μ (dexpSixteen.t j))
        ≤ (dexpSixteen.t j : ℝ) ^ 4 * (4 / (dexpSixteen.t j : ℝ) ^ 5) := by
          gcongr
          exact measureReal_badSet_le μ (by have := sixteen_le_t hj1; omega)
      _ = 4 / dexpSixteen.t j := by field_simp
      _ ≤ 4 := div_le_self (by norm_num) ht
  have hmeas : ∀ t, MeasurableSet (badSet μ t) := fun t ↦ by
    have hN : ∀ b, Measurable fun ω : ℕ → Round Unit Bool ℝ ↦ pullCount IT.action b t ω :=
      fun b ↦ measurable_pullCount (fun n ↦ IT.measurable_action n) b t
    have hE : ∀ b, Measurable fun ω : ℕ → Round Unit Bool ℝ ↦
        empMean IT.action IT.feedback b t ω := fun b ↦ measurable_empMean
      (fun n ↦ IT.measurable_action n) (fun n ↦ IT.measurable_feedback n) b t
    rw [badSet, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun b ↦ ((hN b) (measurableSet_singleton 0).compl).inter
      (measurableSet_lt ((measurable_from_nat (f := confRadius t)).comp (hN b))
        ((hE b).sub_const _).abs)
  have hint : ∀ t, Integrable (fun ω ↦ (pullCount IT.action c t ω : ℝ)) (confirmLaw μ) := fun t ↦
    integrable_pullCount (fun n ↦ IT.measurable_action n) c t
  have hi : ∀ j, Integrable ((badSet μ (dexpSixteen.t j)).indicator fun _ ↦ T) (confirmLaw μ) :=
    fun j ↦ (integrable_const T).indicator (hmeas _)
  have hv : ∀ j, ∫ ω, (badSet μ (dexpSixteen.t j)).indicator (fun _ ↦ T) ω ∂(confirmLaw μ) =
      T * (confirmLaw μ).real (badSet μ (dexpSixteen.t j)) := fun j ↦ by
    rw [integral_indicator_const _ (hmeas _), smul_eq_mul, mul_comm]
  set B := (1536 * Real.log (dexpSixteen.t (ℓ + 1)) / (μ (!c) - μ c) ^ 2) ^ 2
  have hB : 0 ≤ B := sq_nonneg _
  calc ∫ ω, (pullCount IT.action c (dexpSixteen.t (ℓ + 2)) ω : ℝ) ∂(confirmLaw μ)
      ≤ ∫ ω, (8 * (pullCount IT.action c (dexpSixteen.t (ℓ + 1)) ω : ℝ) + B +
          ((badSet μ (dexpSixteen.t ℓ)).indicator (fun _ ↦ T) ω +
            (badSet μ (dexpSixteen.t (ℓ + 1))).indicator (fun _ ↦ T) ω)) ∂(confirmLaw μ) := by
        refine integral_mono_ae (hint _) ((((hint _).const_mul 8).add (integrable_const B)).add
          ((hi ℓ).add (hi (ℓ + 1)))) ?_
        filter_upwards [ae_followsRule μ] with ω hω
        have hT0 : 0 ≤ T := Nat.cast_nonneg _
        have hle : (pullCount IT.action c (dexpSixteen.t (ℓ + 2)) ω : ℝ) ≤ T := by
          rw [hT]; exact_mod_cast pullCount_le c _ ω
        have h0 : ∀ j, 0 ≤ (badSet μ (dexpSixteen.t j)).indicator (fun _ ↦ T) ω := fun j ↦
          Set.indicator_nonneg (fun _ _ ↦ hT0) ω
        have hN : (0 : ℝ) ≤ pullCount IT.action c (dexpSixteen.t (ℓ + 1)) ω := Nat.cast_nonneg _
        by_cases hb : ∃ j ∈ ({ℓ, ℓ + 1} : Set ℕ), ω ∈ badSet μ (dexpSixteen.t j)
        · obtain ⟨j, hj, hb⟩ := hb
          have h1 := Set.indicator_of_mem hb fun _ ↦ T
          rcases hj with rfl | rfl
          · linarith [h0 (j + 1)]
          · linarith [h0 ℓ]
        · push Not at hb
          have hz : (fun c ↦ empMean IT.action IT.feedback c (dexpSixteen.t 0) ω) = 0 := by
            ext b; simp [empMean, Grid.t_zero]
          have h1 := pullCount_succ_le hω hz hc (ℓ := ℓ) fun j hj hj1 b ↦ not_lt.mp fun h ↦
            hb j hj ⟨b, (pullCount_pos hω hz hj1 b).ne', h⟩
          linarith [h0 ℓ, h0 (ℓ + 1)]
    _ = 8 * ∫ ω, (pullCount IT.action c (dexpSixteen.t (ℓ + 1)) ω : ℝ) ∂(confirmLaw μ) + B +
          (T * (confirmLaw μ).real (badSet μ (dexpSixteen.t ℓ)) +
            T * (confirmLaw μ).real (badSet μ (dexpSixteen.t (ℓ + 1)))) := by
        have h4 := integral_add ((hint (dexpSixteen.t (ℓ + 1))).const_mul 8)
          (integrable_const (μ := confirmLaw μ) B)
        rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h4
        rw [← hv, ← hv, ← integral_add (hi ℓ) (hi (ℓ + 1)), ← h4]
        exact integral_add (((hint _).const_mul 8).add (integrable_const B))
          ((hi ℓ).add (hi (ℓ + 1)))
    _ ≤ _ := by linarith [hbad ℓ (by simp), hbad (ℓ + 1) (by simp)]

/-- **The finite-time bound of the learner**: on a Gaussian instance with means in `[0, 1]`, the
worse arm `c`, with the gap `Δ`, is pulled at most `3072² (log t_ℓ)⁴ / Δ⁴` times in expectation up
to `t_ℓ`, for every `ℓ ≥ 1`. -/
lemma integral_pullCount_confirmAlg_le (hμ : ∀ b, μ b ∈ Set.Icc (0 : ℝ) 1) {c : Bool}
    (hc : μ c < μ !c) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ ω, (pullCount IT.action c (dexpSixteen.t ℓ) ω : ℝ) ∂(confirmLaw μ) ≤
      3072 ^ 2 * Real.log (dexpSixteen.t ℓ) ^ 4 / (μ (!c) - μ c) ^ 4 := by
  have hΔ : 0 < μ (!c) - μ c := sub_pos.mpr hc
  have hΔ4 : (μ (!c) - μ c) ^ 4 ≤ 1 := pow_le_one₀ hΔ.le (by linarith [(hμ c).1, (hμ !c).2])
  have hpos : 0 < (μ (!c) - μ c) ^ 4 := by positivity
  have key : (∫ ω, (pullCount IT.action c (dexpSixteen.t ℓ) ω : ℝ) ∂(confirmLaw μ)) *
      (μ (!c) - μ c) ^ 4 ≤ 3072 ^ 2 * 16 ^ ℓ := by
    induction ℓ, hℓ using Nat.le_induction with
    | base =>
      have h1 : ∫ ω, (pullCount IT.action c (dexpSixteen.t 1) ω : ℝ) ∂(confirmLaw μ) ≤ 16 := by
        refine (integral_mono (integrable_pullCount (fun n ↦ IT.measurable_action n) c _)
          (integrable_const (16 : ℝ)) fun ω ↦ ?_).trans (by simp)
        have := pullCount_le (A := IT.action) c (dexpSixteen.t 1) ω
        rw [t_one] at this ⊢
        exact_mod_cast this
      nlinarith
    | succ ℓ hℓ ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
      have h1 := mul_le_mul_of_nonneg_right (integral_pullCount_succ_le hc k) hpos.le
      have h2 : (1536 * Real.log (dexpSixteen.t (k + 1)) / (μ (!c) - μ c) ^ 2) ^ 2 *
          (μ (!c) - μ c) ^ 4 = (1536 * Real.log (dexpSixteen.t (k + 1))) ^ 2 := by
        field_simp
      have h3 : (1536 * Real.log (dexpSixteen.t (k + 1))) ^ 2 ≤ 3072 ^ 2 * 4 ^ (k + 1) := by
        have h4 : 1536 * Real.log (dexpSixteen.t (k + 1)) ≤ 3072 * 2 ^ (k + 1) := by
          linarith [(log_t_bounds hℓ).2]
        refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) h4
          2).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, mul_comm (k + 1), pow_mul]
        norm_num
      have h5 : (4 : ℝ) ^ (k + 1) ≤ 16 ^ (k + 1) := by gcongr; norm_num
      have h6 : (1 : ℝ) ≤ 16 ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [add_mul, add_mul, h2] at h1
      rw [pow_succ (16 : ℝ)]
      linarith
  rw [le_div_iff₀ hpos]
  refine key.trans ?_
  gcongr
  calc (16 : ℝ) ^ ℓ = (2 ^ ℓ) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (log_t_bounds hℓ).1 4

end Run

/-- With two arms, the best mean is that of the other arm when `c` is sub-optimal. -/
lemma iSup_eq_not {μ : Bool → ℝ} {c : Bool} (hc : μ c < ⨆ b, μ b) :
    ⨆ b, μ b = μ !c ∧ μ c < μ !c := by
  have h : ⨆ b, μ b = max (μ c) (μ !c) := by
    rw [Incognita.StochasticBandits.iSup_bool_real]
    cases c
    · exact max_comm _ _
    · rfl
  rw [h] at hc ⊢
  have h1 := (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
  exact ⟨max_eq_right h1.le, h1⟩

/-- The finite-time bound, for the instances of the family of `𝒩(0, 1)`. -/
lemma integral_pullCount_meanBandit_le {μ : Bool → ℝ} (hμ : ∀ b, μ b ∈ Set.Icc (0 : ℝ) 1)
    {c : Bool} (hc : μ c < ⨆ b, μ b) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ ω, (pullCount IT.action c (dexpSixteen.t ℓ) ω : ℝ)
        ∂(trajMeasure confirmAlg (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
      3072 ^ 2 * Real.log (dexpSixteen.t ℓ) ^ 4 * ((⨆ b, μ b) - μ c) ^ (-2 * 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := iSup_eq_not hc
  have h3 := integral_pullCount_confirmAlg_le hμ h2 hℓ
  rw [h1, show (-2 * 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (sub_pos.mpr h2).le, Real.rpow_natCast, ← div_eq_mul_inv]
  simpa only [meanBandit_gaussianReal] using h3

/-- The learner is `2`-uniform on the Gaussian instances with means in `[0, 1]`, on a grid of ratio
`x = 2`. -/
theorem isGapUniform_confirmAlg : IsGapUniform confirmAlg dexpSixteen
    (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) 2 := by
  intro p hp
  refine ⟨3072 ^ 2 * (1 / (p / 4) ^ 4), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩ _ c hc ℓ hℓ
  rw [gap_meanBandit fun b ↦ by simp] at hc ⊢
  refine (integral_pullCount_meanBandit_le hμ (sub_pos.mp hc) hℓ).trans ?_
  have ht : (0 : ℝ) ≤ dexpSixteen.t ℓ := Nat.cast_nonneg _
  have h1 := pow_le_pow_left₀ (Real.log_natCast_nonneg _)
    (Real.log_le_rpow_div ht (by positivity : 0 < p / 4)) 4
  rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul ht,
    show p / 4 * ((4 : ℕ) : ℝ) = p by push_cast; ring] at h1
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hc.le _)
  calc _ ≤ (3072 : ℝ) ^ 2 * ((dexpSixteen.t ℓ : ℝ) ^ p / (p / 4) ^ 4) := by gcongr
    _ = _ := by ring

end Incognita.P015
