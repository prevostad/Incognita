/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.Levels

/-! # P019, `lem:levels`: the schedules on the doubled grid

Here `r_k` are the ends of the doubled grid `g.doubling`, `R_k = log r_k`, and `y_k` the factors.

* `eventually_ratio_doubling`: a ratio of the doubled grid is a ratio of `g`, up to a factor
  `1 + log 2 / R_k`; so it has the same limit (`tendsto_ratio_doubling`).
* `tendsto_uninformedLevel_div`: if `y_k → x`, then `λ_t / log t → (1 + ε) x²`.
* `isAdmissible_uninformed`: if moreover the ratios of the doubled grid are at most `x + o(1)`, and
  `ε > 0` or `φ > 0`, the schedule is admissible.
* `levels_zero_factor`, `levels_zero`, `levels_zero_guard`: the frozen statements of [INC-P019,
  Lemma `lem:levels`(iii)–(v)], for `Lift_0^{X,ε}`, `Lift_0^ε` and `Lift_0^Ψ`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped Topology Finset

namespace Incognita.P019

variable {K : ℕ} {g : Grid K}

/-! ### The ratios of the doubled grid -/

/-- [INC-P019, proof of Lemma `lem:levels`, "The ends `r_k`"] The end `t_m` of `g` just before
`r_{k+1} = t_{m+1}` satisfies `r_k ≤ t_m < 2 r_k`. -/
lemma exists_t_doubling_succ (g : Grid K) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m, 1 ≤ m ∧ g.doubling.t (k + 1) = g.t (m + 1) ∧ g.doubling.t k ≤ g.t m ∧
      g.t m < 2 * g.doubling.t k := by
  have hpos := g.doubling.two_le_t hk
  have hlt := g.doubling.strictMono k.lt_succ_self
  have hstep : g.doubling.t (k + 1) = g.endFrom (2 * g.doubling.t k) := rfl
  unfold Grid.endFrom at hstep
  have h1 := fun i ↦ Nat.find_min (g.exists_le_t ((2 * g.doubling.t k : ℕ) : ℝ)) (m := i)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le'
    (Nat.find_spec (g.exists_le_t ((2 * g.doubling.t k : ℕ) : ℝ))).1
  rw [hm] at hstep h1
  obtain ⟨p, hp⟩ := g.isFiner_doubling ⟨k, rfl⟩
  have hpm : p ≤ m := Nat.lt_succ_iff.1 (g.strictMono.lt_iff_lt.1 (hp ▸ hstep ▸ hlt))
  have hp1 : p ≠ 0 := by rintro rfl; rw [g.t_zero] at hp; omega
  refine ⟨m, by omega, hstep, hp ▸ g.strictMono.monotone hpm, ?_⟩
  by_contra! h2
  exact h1 m m.lt_succ_self ⟨by omega, by exact_mod_cast h2⟩

/-- [INC-P019, proof of Lemma `lem:levels`, "The ends `r_k`"] For `k` large, the ratio
`R_{k+1} / R_k` is between `z` and `z (1 + log 2 / R_k)`, where `z` is a ratio of `g` of large
rank. -/
lemma eventually_ratio_doubling {P : ℝ → Prop} (h : ∀ᶠ ℓ in atTop, P (g.ratio ℓ)) :
    ∀ᶠ k in atTop, ∃ z, P z ∧ 1 ≤ z ∧ z ≤ g.doubling.ratio (k + 1) ∧
      g.doubling.ratio (k + 1) ≤ z * (1 + Real.log 2 / g.doubling.logEnd k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop 1,
    g.doubling.strictMono.tendsto_atTop.eventually_ge_atTop (g.t N)] with k hk hkN
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := exists_t_doubling_succ g hk
  have h5 : N ≤ m := g.strictMono.le_iff_le.1 (hkN.trans hm3)
  have hR := g.doubling.logEnd_pos hk
  have hr := g.doubling.t_pos hk
  have h6 : g.logEnd m ≤ Real.log 2 + g.doubling.logEnd k := by
    unfold Grid.logEnd
    rw [← Real.log_mul two_ne_zero hr.ne']
    exact Real.log_le_log (g.t_pos hm1) (by exact_mod_cast hm4.le)
  have h7 : g.doubling.logEnd k ≤ g.logEnd m := Real.log_le_log hr (by exact_mod_cast hm3)
  have h8 : g.doubling.ratio (k + 1) = g.ratio (m + 1) * g.logEnd m / g.doubling.logEnd k := by
    rw [← g.logEnd_succ_eq hm1, g.doubling.ratio_of_two_le (by omega), Nat.add_sub_cancel]
    unfold Grid.logEnd
    rw [hm2]
  have h9 := g.one_le_ratio (m + 1)
  refine ⟨_, hN (m + 1) (by omega), h9, ?_, ?_⟩
  · rw [h8, le_div_iff₀ hR]
    gcongr
  · rw [h8, div_le_iff₀ hR, mul_assoc, add_mul, div_mul_cancel₀ _ hR.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- [INC-P019, proof of Lemma `lem:levels`, "The ends `r_k`"] If the ratios of `g` are at most `X`
for large ranks, those of the doubled grid are at most `c`, for every `c > X`. -/
lemma eventually_ratio_doubling_le {X c : ℝ} (h : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (hc : X < c) :
    ∀ᶠ k in atTop, g.doubling.ratio k ≤ c := by
  have h1 : Tendsto (fun k ↦ X * (1 + Real.log 2 / g.doubling.logEnd k)) atTop (𝓝 X) := by
    simpa using ((g.doubling.tendsto_logEnd_atTop.const_div_atTop (Real.log 2)).const_add
      1).const_mul X
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [eventually_ratio_doubling (P := (· ≤ X)) h, h1.eventually_le_const hc]
    with k ⟨z, hz, _, _, h2⟩ h3
  refine h2.trans (le_trans ?_ h3)
  have := div_nonneg (Real.log_nonneg one_le_two) (g.doubling.logEnd_nonneg k)
  gcongr

/-- [INC-P019, proof of Lemma `lem:levels`, "The ends `r_k`"] If `x_ℓ → x`, the ratios of the
doubled grid have the same limit. -/
lemma tendsto_ratio_doubling {x : ℝ} (hg : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto g.doubling.ratio atTop (𝓝 x) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [eventually_ratio_doubling (hg.eventually_const_lt hc)] with k ⟨z, hz, _, h, _⟩
    exact hz.trans_le h
  · obtain ⟨b, hb1, hb2⟩ := exists_between hc
    obtain ⟨b', hb3, hb4⟩ := exists_between hb2
    exact (eventually_ratio_doubling_le (g.eventually_ratio_le hg hb1) hb3).mono
      fun _ h ↦ h.trans_lt hb4

/-! ### The levels of the rounds -/

section Levels

variable {y : ℕ → ℝ} {ε : ℝ}

/-- The level of a round `t ∈ (r_k, r_{k+1}]`, `k ≥ 1`. -/
lemma uninformedLevel_eq {k t : ℕ} (hk : 1 ≤ k) (h1 : g.doubling.t k < t)
    (h2 : t ≤ g.doubling.t (k + 1)) : LiftSchedule.uninformedLevel g y ε t =
      max (LiftSchedule.doublingLevel g y ε k) ⌈(1 + ε) * y k ^ 2 * Real.log t⌉₊ := by
  have h3 : g.doubling.batchOf (t - 1) = k + 1 :=
    g.doubling.batchOf_eq_iff.2 ⟨by omega, by omega⟩
  rw [LiftSchedule.uninformedLevel, h3, Nat.add_sub_cancel, ite_eq_right]
  have := g.doubling.strictMono.monotone hk
  omega

/-- A round after `r_N` is in a period `(r_k, r_{k+1}]` with `k ≥ N`. -/
lemma exists_mem_period (g : Grid K) {N t : ℕ} (ht : g.doubling.t N < t) :
    ∃ k, N ≤ k ∧ g.doubling.t k < t ∧ t ≤ g.doubling.t (k + 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (g.doubling.one_le_batchOf (t - 1))
  obtain ⟨h1, h2⟩ := g.doubling.batchOf_eq_iff.1 hk
  refine ⟨k, ?_, by omega, by omega⟩
  exact Nat.lt_succ_iff.1 (g.doubling.strictMono.lt_iff_lt.1 (by omega :
    g.doubling.t N < g.doubling.t (k + 1)))

/-- [INC-P019, proof of Lemma `lem:levels`, "The levels"] If `(1 + ε) y_k² ≤ c` for `k` large, then
`λ_t ≤ c log t + 1` for `t` large. -/
lemma eventually_uninformedLevel_le {c : ℝ} (hc : 0 < c)
    (hy : ∀ᶠ k in atTop, (1 + ε) * y k ^ 2 ≤ c) :
    ∀ᶠ t : ℕ in atTop, (LiftSchedule.uninformedLevel g y ε t : ℝ) ≤ c * Real.log t + 1 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hy
  set N := max N₀ 1
  set M := LiftSchedule.doublingLevel g y ε N
  have hceil {k t : ℕ} (hk : N ≤ k) :
      (⌈(1 + ε) * y k ^ 2 * Real.log t⌉₊ : ℝ) ≤ c * Real.log t + 1 := by
    have h1 := Real.log_natCast_nonneg t
    have h2 : (1 + ε) * y k ^ 2 * Real.log t ≤ c * Real.log t :=
      mul_le_mul_of_nonneg_right (hN₀ k ((le_max_left _ _).trans hk)) h1
    exact (Nat.cast_le.2 (Nat.ceil_mono h2)).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hdoub (k : ℕ) (hk : N ≤ k) : (LiftSchedule.doublingLevel g y ε k : ℝ) ≤
      max (M : ℝ) (c * Real.log (g.doubling.t k) + 1) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ k hk ih =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_right N₀ 1).trans hk)
      rw [LiftSchedule.doublingLevel, Nat.cast_max]
      refine max_le (ih.trans (max_le_max le_rfl ?_)) ((hceil hk).trans (le_max_right _ _))
      have := g.doubling.logEnd_monotone (j + 1).le_succ
      unfold Grid.logEnd at this
      gcongr
  have hlog : Tendsto (fun t : ℕ ↦ c * Real.log t) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  filter_upwards [eventually_gt_atTop (g.doubling.t N), hlog.eventually_ge_atTop (M : ℝ)]
    with t ht hM
  obtain ⟨k, hk, h1, h2⟩ := exists_mem_period g ht
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  rw [uninformedLevel_eq hk1 h1 h2, Nat.cast_max]
  refine max_le ((hdoub k hk).trans (max_le (by linarith) ?_)) (hceil hk)
  have := Real.log_le_log (g.doubling.t_pos hk1) (Nat.cast_le.2 h1.le)
  gcongr

/-- In the period `(r_k, r_{k+1}]`, `k ≥ 1`, the level of the round `t` is at least
`(1 + ε) y_k² log t`. -/
lemma le_uninformedLevel {k t : ℕ} (hk : 1 ≤ k) (h1 : g.doubling.t k < t)
    (h2 : t ≤ g.doubling.t (k + 1)) :
    (1 + ε) * y k ^ 2 * Real.log t ≤ LiftSchedule.uninformedLevel g y ε t := by
  rw [uninformedLevel_eq hk h1 h2, Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- [INC-P019, proof of Lemma `lem:levels`, (iii)–(v)] If `y_k → x`, then
`λ_t / log t → (1 + ε) x²`. -/
lemma tendsto_uninformedLevel_div {x : ℝ} (hx : 1 ≤ x) (hε : 0 ≤ ε) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun t : ℕ ↦ (LiftSchedule.uninformedLevel g y ε t : ℝ) / Real.log t) atTop
      (𝓝 ((1 + ε) * x ^ 2)) := by
  have hy' : Tendsto (fun k ↦ (1 + ε) * y k ^ 2) atTop (𝓝 ((1 + ε) * x ^ 2)) :=
    (hy.pow 2).const_mul _
  have hlog : Tendsto (fun t : ℕ ↦ Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hy'.eventually_const_lt hc)
    filter_upwards [eventually_gt_atTop (g.doubling.t (max N 1)), hlog.eventually_gt_atTop 0]
      with t ht h0
    obtain ⟨k, hk, h1, h2⟩ := exists_mem_period g ht
    rw [lt_div_iff₀ h0]
    exact (mul_lt_mul_of_pos_right (hN k ((le_max_left _ _).trans hk)) h0).trans_le
      (le_uninformedLevel ((le_max_right _ _).trans hk) h1 h2)
  · obtain ⟨b, hb1, hb2⟩ := exists_between hc
    have hb0 : 0 < b := lt_trans (by positivity) hb1
    filter_upwards [eventually_uninformedLevel_le (g := g) hb0 (hy'.eventually_le_const hb1),
      hlog.eventually_gt_atTop 0, hlog.eventually_gt_atTop (1 / (c - b))] with t h1 h0 h2
    rw [div_lt_iff₀ (by linarith)] at h2
    rw [div_lt_iff₀ h0]
    linarith

/-! ### Admissibility -/

/-- [INC-P019, proof of Lemma `lem:levels`, (S1)] The level of the tests at `r_k`, `k ≥ 2`, is at
least `(1 + ε) y_{k-1}² (R_k - log 2)`. -/
lemma le_testLevel_uninformed (φ : ℝ) (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    (1 + ε) * y k ^ 2 * (g.doubling.logEnd (k + 1) - Real.log 2) ≤
      (LiftSchedule.uninformed g y ε φ).testLevel (k + 1) := by
  have h1 : 2 * g.doubling.t k ≤ g.doubling.t (k + 1) := g.two_mul_doublingEnd_le k
  have h2 := g.doubling.two_le_t hk
  have h3 := g.doubling.t_pos (show 1 ≤ k + 1 by omega)
  simp only [LiftSchedule.uninformed, show ¬ k + 1 ≤ 1 by omega, ite_false]
  refine le_trans ?_ (le_uninformedLevel hk (by omega) (by omega))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold Grid.logEnd
  rw [← Real.log_div h3.ne' two_ne_zero]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ two_pos]
  exact_mod_cast (by omega : g.doubling.t (k + 1) ≤ (g.doubling.t (k + 1) / 2 + 1) * 2)

/-- [INC-P019, proof of Lemma `lem:levels`, (S2)] At least half of the rounds `t ≤ r_{k+1}`, all in
the period `(r_k, r_{k+1}]`, have a level at least `i_{k+1}`. -/
lemma half_le_card_uninformed (φ : ℝ) (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    (g.doubling.t (k + 1) : ℝ) / 2 ≤ #{t ∈ Finset.Ioc (g.doubling.t k) (g.doubling.t (k + 1)) |
      (LiftSchedule.uninformed g y ε φ).testLevel (k + 1) ≤
        (LiftSchedule.uninformed g y ε φ).level t} := by
  have h1 : 2 * g.doubling.t k ≤ g.doubling.t (k + 1) := g.two_mul_doublingEnd_le k
  have h2 : Finset.Ioc (g.doubling.t (k + 1) / 2) (g.doubling.t (k + 1)) ⊆
      {t ∈ Finset.Ioc (g.doubling.t k) (g.doubling.t (k + 1)) |
        (LiftSchedule.uninformed g y ε φ).testLevel (k + 1) ≤
          (LiftSchedule.uninformed g y ε φ).level t} := by
    intro t ht
    obtain ⟨h3, h4⟩ := Finset.mem_Ioc.1 ht
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, h4⟩, ?_⟩
    simp only [LiftSchedule.uninformed, show ¬ k + 1 ≤ 1 by omega, ite_false]
    exact LiftSchedule.uninformedLevel_mono g y hε h3
  refine le_trans ?_ (Nat.cast_le.2 (Finset.card_le_card h2))
  rw [Nat.card_Ioc, div_le_iff₀ two_pos]
  exact_mod_cast (by omega : g.doubling.t (k + 1) ≤
    (g.doubling.t (k + 1) - g.doubling.t (k + 1) / 2) * 2)

/-- [INC-P019, proof of Lemma `lem:levels`, (iii)–(v)] Let the factors be at least `1`, with the
limit `x`, and let the ratios of the doubled grid be at most `x + o(1)`. If `ε > 0` or `φ > 0`, the
schedule on the doubled grid is admissible. -/
lemma isAdmissible_uninformed {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {x φ : ℝ} (hx : 1 ≤ x)
    (hy1 : ∀ k, 1 ≤ y k) (hy : Tendsto y atTop (𝓝 x))
    (hr : ∀ c, x < c → ∀ᶠ k in atTop, g.doubling.ratio k ≤ c) (hε : 0 ≤ ε) (hφ : 0 ≤ φ)
    (h : 0 < ε ∨ 0 < φ) : (LiftSchedule.uninformed g y ε φ).IsAdmissible K β₀ := by
  have hR := g.doubling.tendsto_logEnd_atTop
  have hlow {k : ℕ} (hk : 1 ≤ k) (h2 : Real.log 2 ≤ g.doubling.logEnd (k + 1) / 2) :
      g.doubling.logEnd (k + 1) / 2 ≤ (LiftSchedule.uninformed g y ε φ).testLevel (k + 1) := by
    refine le_trans ?_ (le_testLevel_uninformed φ hε hk)
    have h3 : 1 ≤ (1 + ε) * y k ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (hy1 k))
    have h4 := Real.log_nonneg one_le_two
    have h5 := le_mul_of_one_le_left
      (show 0 ≤ g.doubling.logEnd (k + 1) - Real.log 2 by linarith) h3
    linarith
  constructor
  · -- (S1) and (S2)
    set c := (1 + ε) * (x ^ 2 + 1) with hc
    have hc0 : 0 < c := by positivity
    have hyc : ∀ᶠ k in atTop, (1 + ε) * y k ^ 2 ≤ c :=
      (hy.pow 2).eventually_le_const (lt_add_one (x ^ 2)) |>.mono fun k hk ↦ by rw [hc]; gcongr
    have hlev : ∀ᶠ k in atTop, ((LiftSchedule.uninformed g y ε φ).level (g.doubling.t k) : ℝ) ≤
        (c + 1) * g.doubling.logEnd k := by
      filter_upwards [g.doubling.strictMono.tendsto_atTop.eventually
        (eventually_uninformedLevel_le (g := g) hc0 hyc), hR.eventually_ge_atTop 1] with k h1 h2
      refine h1.trans ?_
      unfold Grid.logEnd at h2 ⊢
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_add_atTop_nat 1).eventually hlev).and
      ((hr (x + 1) (lt_add_one x)).and ((hR.eventually_ge_atTop (2 * Real.log 2)).and
        ((hR.comp (tendsto_add_atTop_nat 1)).eventually
          ((eventually_mul_maxSamples_lt K hβ₀ (show 0 ≤ c + 1 by positivity)).and
            (eventually_mul_rpow_add_one_le_exp 2 (5 / 4) one_pos))))))
    refine ⟨⌈2 * ((c + 1) * (x + 1))⌉₊, max 2 N, Nat.one_le_ceil_iff.2 (by positivity),
      one_le_two.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
    have hkN : N ≤ k := (le_max_right _ _).trans hk
    obtain ⟨a1, -, a3, a4, a5⟩ := hN k hkN
    have a2 := (hN (k + 1) (by omega)).2.1
    change _ ≤ _ * (LiftSchedule.uninformed g y ε φ).testLevel k ∧
      K * Lift.maxSamples β₀ ((LiftSchedule.uninformed g y ε φ).level (g.doubling.t (k + 1))) <
        #{t ∈ Finset.Ioc (g.doubling.t k) (g.doubling.t (k + 1)) | _}
    have hRk := g.doubling.logEnd_nonneg k
    constructor
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      have h1 := hlow (show 1 ≤ j by omega) (by linarith)
      refine Nat.cast_le (α := ℝ) |>.1 (a1.trans ?_)
      rw [Nat.cast_mul, g.doubling.logEnd_succ_eq (by omega)]
      calc (c + 1) * (g.doubling.ratio (j + 1 + 1) * g.doubling.logEnd (j + 1))
          ≤ (c + 1) * ((x + 1) * g.doubling.logEnd (j + 1)) := by gcongr
        _ = 2 * ((c + 1) * (x + 1)) * (g.doubling.logEnd (j + 1) / 2) := by ring
        _ ≤ _ := mul_le_mul (Nat.le_ceil _) h1 (by positivity) (by positivity)
    · rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul]
      have h1 := a4 _ ((LiftSchedule.isSchedule_uninformed g y hε
        (φ := 0) ⟨le_rfl, zero_le_one⟩).one_le_level (g.doubling.t (k + 1))
          (by have := g.doubling.two_le_t (show 1 ≤ k + 1 by omega); omega)) a1
      refine h1.trans_le (le_trans ?_ (half_le_card_uninformed φ hε (by omega)))
      simp only [Function.comp_apply, one_mul] at a5
      rw [g.doubling.exp_logEnd (by omega)] at a5
      simp only [Function.comp_apply]
      linarith
  · -- (S3)
    intro δ hδ
    change ∀ᶠ k in atTop, g.doubling.logEnd (k + 2) ≤
      (1 + δ * φ) * (LiftSchedule.uninformed g y ε φ).testLevel k
    have hc : 1 < (1 + δ * φ) * (1 + ε) := by
      have : 0 < ε + δ * φ := by
        rcases h with h | h
        · have := mul_nonneg hδ.le hφ
          linarith
        · have := mul_pos hδ h
          linarith
      have := mul_nonneg (mul_nonneg hδ.le hφ) hε
      linarith
    set c := (1 + δ * φ) * (1 + ε)
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    obtain ⟨s, hs1, hs2⟩ := exists_between hb1
    -- the ratios are at most `√s x`, and `s x² ≤ b y_k²`
    have hsx : x < √s * x := by
      have : 1 < √s := Real.lt_sqrt_of_sq_lt (by linarith)
      nlinarith
    have hyb : ∀ᶠ k in atTop, s * x ^ 2 ≤ b * y k ^ 2 :=
      ((hy.pow 2).const_mul b).eventually_const_le (by
        have : 0 < x ^ 2 := by positivity
        gcongr)
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hyb, (tendsto_add_atTop_nat 2).eventually (hr _ hsx),
      (tendsto_add_atTop_nat 3).eventually (hr _ hsx), eventually_ge_atTop 1,
      (hR.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (c * Real.log 2 / (c - b))]
      with k h1 h2 h3 hk h4
    simp only [Function.comp_apply] at h4
    rw [div_le_iff₀ (by linarith)] at h4
    have hRk := g.doubling.logEnd_nonneg (k + 1)
    have hsx0 : 0 ≤ √s * x := by positivity
    calc g.doubling.logEnd (k + 1 + 2)
        = g.doubling.ratio (k + 3) * (g.doubling.ratio (k + 2) * g.doubling.logEnd (k + 1)) := by
          rw [← g.doubling.logEnd_succ_eq (by omega), ← g.doubling.logEnd_succ_eq (by omega)]
      _ ≤ √s * x * (√s * x * g.doubling.logEnd (k + 1)) := by
          have := g.doubling.one_le_ratio (k + 2)
          gcongr
      _ = s * x ^ 2 * g.doubling.logEnd (k + 1) := by
          have := Real.sq_sqrt (show 0 ≤ s by linarith)
          linear_combination x ^ 2 * g.doubling.logEnd (k + 1) * this
      _ ≤ b * y k ^ 2 * g.doubling.logEnd (k + 1) := by gcongr
      _ = y k ^ 2 * (g.doubling.logEnd (k + 1) * b) := by ring
      _ ≤ y k ^ 2 * (c * (g.doubling.logEnd (k + 1) - Real.log 2)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (1 + δ * φ) * ((1 + ε) * y k ^ 2 * (g.doubling.logEnd (k + 1) - Real.log 2)) := by ring
      _ ≤ _ := by
          have := mul_nonneg hδ.le hφ
          exact mul_le_mul_of_nonneg_left (le_testLevel_uninformed φ hε hk) (by linarith)

end Levels

/-! ### The learners without future ends -/

/-- **Lemma `lem:levels`(iii)** [INC-P019]: the schedule of `Lift_0^{X,ε}` is admissible, on the
grids with `limsup x_ℓ ≤ X`, with `λ_t ∼ (1 + ε) X² log t`, and `Lift_0^{X,ε} ∈ 𝓜_0`. -/
@[nolint unusedArguments]
theorem levels_zero_factor {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {X : ℝ} (hX : 1 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    InfoModel (0 : ℕ∞) (liftZeroFactor e box β₀ X ε) ∧
      ∀ g : Grid (Fintype.card α), limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ≤ X →
        (LiftSchedule.uninformed g (fun _ ↦ X) ε 0).IsSchedule g ∧
        (LiftSchedule.uninformed g (fun _ ↦ X) ε 0).IsAdmissible (Fintype.card α) β₀ ∧
        Tendsto (fun t : ℕ ↦ ((LiftSchedule.uninformed g (fun _ ↦ X) ε 0).level t : ℝ) /
          Real.log t) atTop (nhds ((1 + ε) * X ^ 2)) := by
  refine ⟨infoModel_liftZeroFactor e box β₀ X hε.le, fun g hg ↦
    ⟨LiftSchedule.isSchedule_uninformed g _ hε.le ⟨le_rfl, zero_le_one⟩,
      isAdmissible_uninformed hβ₀ hX (fun _ ↦ hX) tendsto_const_nhds (fun c hc ↦ ?_) hε.le le_rfl
        (Or.inl hε), tendsto_uninformedLevel_div hX hε.le tendsto_const_nhds⟩⟩
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  refine eventually_ratio_doubling_le ?_ hb2
  filter_upwards [eventually_lt_of_limsup_lt (hg.trans_lt (EReal.coe_lt_coe_iff.2 hb1))] with ℓ hℓ
  exact (EReal.coe_lt_coe_iff.1 hℓ).le

/-- **Lemma `lem:levels`(iv)** [INC-P019]: the schedule of `Lift_0^ε` is admissible, on the grids
with `x_ℓ → x`, with `limsup λ_t / log t ≤ (1 + ε) x²`, and `Lift_0^ε ∈ 𝓜_0`. -/
@[nolint unusedArguments]
theorem levels_zero {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {ε : ℝ} (hε : 0 < ε) :
    InfoModel (0 : ℕ∞) (liftZero e box β₀ ε) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        (LiftSchedule.uninformed g g.doubling.ratio ε 0).IsSchedule g ∧
        (LiftSchedule.uninformed g g.doubling.ratio ε 0).IsAdmissible (Fintype.card α) β₀ ∧
        limsup (fun t : ℕ ↦ ENNReal.ofReal
          (((LiftSchedule.uninformed g g.doubling.ratio ε 0).level t : ℝ) / Real.log t)) atTop ≤
            ENNReal.ofReal ((1 + ε) * x ^ 2) := by
  refine ⟨infoModel_liftZero e box β₀ hε.le, fun x hx g hg ↦ ?_⟩
  have hr := tendsto_ratio_doubling hg
  exact ⟨LiftSchedule.isSchedule_uninformed g _ hε.le ⟨le_rfl, zero_le_one⟩,
    isAdmissible_uninformed hβ₀ hx g.doubling.one_le_ratio hr
      (fun _ hc ↦ hr.eventually_le_const hc) hε.le le_rfl (Or.inl hε),
    (ENNReal.tendsto_ofReal (tendsto_uninformedLevel_div hx hε.le hr)).limsup_eq.le⟩

/-- **Lemma `lem:levels`(v)** [INC-P019]: the schedule of `Lift_0^Ψ` is admissible, on the grids
with `x_ℓ → x`, with `limsup λ_t / log t ≤ x²`, and `Lift_0^Ψ ∈ 𝓜_0`. -/
@[nolint unusedArguments]
theorem levels_zero_guard {F : Set (Measure ℝ)} (_hF : IsLawClass F)
    {Ψ : TwoSampleStatistic} (_hΨ : IsGuard F Ψ) {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (0 : ℕ∞) (liftZeroGuard e box β₀ Ψ) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        (LiftSchedule.uninformed g g.doubling.ratio 0 1).IsSchedule g ∧
        (LiftSchedule.uninformed g g.doubling.ratio 0 1).IsAdmissible (Fintype.card α) β₀ ∧
        limsup (fun t : ℕ ↦ ENNReal.ofReal
          (((LiftSchedule.uninformed g g.doubling.ratio 0 1).level t : ℝ) / Real.log t)) atTop ≤
            ENNReal.ofReal (x ^ 2) := by
  refine ⟨infoModel_liftZeroGuard e box β₀ Ψ, fun x hx g hg ↦ ?_⟩
  have hr := tendsto_ratio_doubling hg
  have hlim := tendsto_uninformedLevel_div (g := g) hx le_rfl hr
  rw [add_zero, one_mul] at hlim
  exact ⟨LiftSchedule.isSchedule_uninformed g _ le_rfl ⟨zero_le_one, le_rfl⟩,
    isAdmissible_uninformed hβ₀ hx g.doubling.one_le_ratio hr
      (fun _ hc ↦ hr.eventually_le_const hc) le_rfl zero_le_one (Or.inr one_pos),
    (ENNReal.tendsto_ofReal hlim).limsup_eq.le⟩

end Incognita.P019
