/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PrepareRun
public import Incognita.P014.TwoAheadLeader

/-! # P014, `lem:prep-leader`: played arm and reference of Prepare

* `Prepare.eventually_mul_le_net`: the rates of the nets, [INC-P014, (`eq:nets`)].
* `Prepare.subopt_played_cases`, `Prepare.subopt_reference_cases`: the pathwise part of
  [INC-P014, Lemma `lem:prep-leader`].
* `Prepare.exists_measure_subopt_played_le`: the probabilities of the two causes, at one rank.
* `prepare_leader_rare`: [INC-P014, Lemma `lem:prep-leader`], the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P014

namespace Prepare

/-- [INC-P014, (`eq:nets`)] For a plan that fits the grid, `V_ℓ / ψ_ℓ → ∞` and
`V⁻_ℓ / log t_{ℓ+1} → ∞`: from some rank on, `V_ℓ ≥ M ψ_ℓ` and `V⁻_ℓ ≥ M log t_{ℓ+1}`. -/
lemma eventually_mul_le_net {K : ℕ} (hK : 0 < K) {g : Grid K} {ψ γ : ℕ → ℝ} {k₀ : ℕ}
    (hfit : g.PlanFits ψ γ k₀) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ ℓ in atTop, M * ψ ℓ ≤ (Prepare.gridInput g ψ γ k₀).net K ℓ ∧
      M * Real.log (g.t (ℓ + 1)) ≤ (Prepare.gridInput g ψ γ k₀).hurriedNet K ℓ := by
  have hlog : ∀ᶠ ℓ in atTop, 1 ≤ Real.log (g.t (ℓ + 1)) :=
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1
  filter_upwards [hfit.tendsto_speed.eventually_ge_atTop M,
    hfit.tendsto_length_div.eventually_ge_atTop (2 * K * (M + 1)), hlog, eventually_ge_atTop k₀,
    eventually_ge_atTop 2] with ℓ hγ hB hl hk h2
  have hψ := hfit.log_le_horizon ℓ hk
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hnet : M * ψ ℓ ≤ (Prepare.gridInput g ψ γ k₀).net K ℓ := by
    rw [Prepare.Input.net, ite_eq_right (by omega)]
    refine le_trans ?_ (Nat.cast_le.mpr (le_max_right _ _))
    rw [Nat.cast_min]
    refine le_min ((mul_le_mul_of_nonneg_right hγ (by linarith)).trans (Nat.le_ceil _)) ?_
    rw [le_div_iff₀ (by linarith)] at hB
    have h3 := Nat.lt_mul_div_succ (g.t ℓ - g.t (ℓ - 1)) (show 0 < 2 * K by omega)
    have h4 : ((g.t ℓ - g.t (ℓ - 1) : ℕ) : ℝ) <
        2 * K * (((g.t ℓ - g.t (ℓ - 1)) / (2 * K) : ℕ) + 1) := by exact_mod_cast h3
    rw [Nat.cast_sub (g.strictMono.monotone (Nat.sub_le ℓ 1))] at h4
    have h5 : (M + 1) * ψ ℓ < ((g.t ℓ - g.t (ℓ - 1)) / (2 * K) : ℕ) + 1 := by
      refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 2 * (K : ℝ) by positivity)
      calc 2 * (K : ℝ) * ((M + 1) * ψ ℓ) = 2 * K * (M + 1) * ψ ℓ := by ring
        _ < _ := hB.trans_lt h4
    have h6 : M * ψ ℓ ≤ ((g.t ℓ - g.t (ℓ - 1)) / (2 * K) : ℕ) := by linarith
    exact h6
  refine ⟨hnet, ?_⟩
  rw [Prepare.Input.hurriedNet, ite_eq_right (by omega), Nat.cast_min]
  exact le_min ((mul_le_mul_of_nonneg_left hψ hM).trans hnet)
    ((mul_le_mul_of_nonneg_right hγ (by linarith)).trans (Nat.le_ceil _))

section Run

variable {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] {P : Prepare.Input}
  {e : Fin K ≃ α} {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ} {m : α → ℝ} {ms Δ L N : ℝ}

omit [Nonempty α] in
/-- Two arms, `c` optimal and `b` sub-optimal, with at least `N` pulls each are misordered at a
cutoff `s` if the empirical mean of `b` is at least that of `c`; then one of these means is at
distance more than `12Δ/25` from its expectation. -/
private lemma inaccurate_of_misordered (hgap : ∀ c, m c < ms → Δ ≤ ms - m c) {s : ℕ} {b c : α}
    (hb : m b < ms) (hc : m c = ms) (hbN : N ≤ pullCount IT.action b s ω)
    (hcN : N ≤ pullCount IT.action c s ω)
    (hle : HY.pseudoMean 0 (IT.hist s ω) s c ≤ HY.pseudoMean 0 (IT.hist s ω) s b) :
    ∃ c, ∃ s ∈ Set.univ, N ≤ pullCount IT.action c s ω ∧
      12 / 25 * Δ < |HY.pseudoMean 0 (IT.hist s ω) s c - m c| := by
  by_contra! hcon
  have h1 := abs_le.mp (hcon b s (Set.mem_univ _) hbN)
  have h2 := abs_le.mp (hcon c s (Set.mem_univ _) hcN)
  linarith [hgap b hb, h1.2, h2.1]

variable [Finite α]

/-- [INC-P014, proof of Lemma `lem:prep-leader`, Steps 1 to 3] Let `m` be means with maximum `ms`,
attained at `c'`, `Δ` at most the positive gaps and `ℓ ≥ k₀`. Let `N` be at most `V⁻_{ℓ+2}` and, if
`t_{ℓ+1}` is not hurried, at most `V_{ℓ+1}`, and then let `L ≤ ψ_{ℓ+1}`. If the played arm at
`t_{ℓ+2}` is sub-optimal, then either an arm with at least `N` pulls has an empirical mean at
distance more than `12Δ/25` from its mean, or `n 𝒦_inf(ν̂_{c'}, ms - Δ/2) ≥ L` at some cutoff with
`1 ≤ n ≤ N` pulls of `c'`. -/
lemma subopt_played_cases (hω : P.Follows e ω) (hmono : Monotone P.t)
    (hY : ∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) (hℓ : P.k₀ ≤ ℓ) (hΔ : 0 < Δ) (hms : ms < 1)
    (hm : ∀ c, m c ≤ ms) (hgap : ∀ c, m c < ms → Δ ≤ ms - m c) {c' : α} (hc' : m c' = ms)
    (hL : 0 < L) (hN : N ≤ P.hurriedNet K (ℓ + 2))
    (hcalm : ℓ + 1 ∉ P.hurried → L ≤ P.ψ (ℓ + 1) ∧ N ≤ P.net K (ℓ + 1))
    (hsub : m (P.played e (ℓ + 2) (IT.hist (P.t (ℓ + 2)) ω)) < ms) :
    (∃ c, ∃ s ∈ Set.univ, N ≤ pullCount IT.action c s ω ∧
      12 / 25 * Δ < |HY.pseudoMean 0 (IT.hist s ω) s c - m c|) ∨
    ∃ n ∈ Finset.Icc 1 ⌊N⌋₊, ∃ s, pullCount IT.action c' s ω = n ∧
      ENNReal.ofReal L ≤ n * HY.pseudoKinf 0 (IT.hist s ω) s c' (ms - Δ / 2) := by
  have hℓ1 : P.k₀ ≤ ℓ + 1 := hℓ.trans ℓ.le_succ
  by_cases hh : ℓ + 1 ∈ P.hurried
  · -- Step 1: every arm has many pulls, and the played arm has the largest mean
    have h1 (c : α) : N ≤ pullCount IT.action c (P.t (ℓ + 2)) ω :=
      hN.trans (Nat.cast_le.mpr (hurriedNet_le_pullCount hω hℓ1 hmono hh c))
    have h2 : P.played e (ℓ + 2) (IT.hist (P.t (ℓ + 2)) ω) =
        firstArgmax e (HY.pseudoMean 0 (IT.hist (P.t (ℓ + 2)) ω) (P.t (ℓ + 2))) := by
      rw [Prepare.Input.played, ite_eq_right]
      rintro (h | h)
      · omega
      · exact h hh
    rw [h2] at hsub
    exact Or.inl (inaccurate_of_misordered hgap hsub hc' (h1 _) (h1 _) (firstArgmax_spec e _ _))
  obtain ⟨hLψ, hN1⟩ := hcalm hh
  have hN2 : N ≤ P.net K (ℓ + 2) := hN.trans (Nat.cast_le.mpr (P.hurriedNet_le_net K _))
  have h2 : P.played e (ℓ + 2) (IT.hist (P.t (ℓ + 2)) ω) =
      P.reference e (ℓ + 2) (IT.hist (P.t (ℓ + 2)) ω) := by
    exact ite_eq_left (show ℓ + 2 = P.k₀ ∨ ℓ + 2 - 1 ∉ P.hurried from Or.inr hh)
  rw [h2] at hsub
  obtain ⟨hR1, -⟩ := reference_succ_spec hω hℓ hmono
  obtain ⟨hR2, hmax⟩ := reference_succ_spec hω hℓ1 hmono
  by_cases hopt : ∃ c, m c = ms ∧ P.net K (ℓ + 2) ≤ pullCount IT.action c (P.t (ℓ + 2)) ω
  · -- Step 2: two arms with a net of pulls are misordered
    obtain ⟨c, hc, hcV⟩ := hopt
    exact Or.inl (inaccurate_of_misordered hgap hsub hc (hN2.trans (Nat.cast_le.mpr hR2))
      (hN2.trans (Nat.cast_le.mpr hcV)) (hmax c hcV))
  -- Step 3: `c'` was rejected at `t_{ℓ+1}` against a sub-optimal reference
  obtain ⟨⟨-, hrej⟩, -⟩ := (net_le_or_isRejected hω hℓ1 hmono c').resolve_left
    fun h ↦ hopt ⟨c', hc', h⟩
  set R := P.reference e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) with hR
  have hRsub : m R < ms := lt_of_le_of_ne (hm _) fun h ↦ hopt ⟨R, h,
    (net_le_or_isRejected hω hℓ1 hmono R).resolve_right
      fun h' ↦ P.not_isRejected_reference e h'.1⟩
  by_cases hr : ms - Δ / 2 < HY.pseudoMean 0 (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) R
  · refine Or.inl ⟨R, _, Set.mem_univ _, hN1.trans (Nat.cast_le.mpr hR1), lt_abs.mpr (Or.inl ?_)⟩
    linarith [hgap _ hRsub]
  have hcount := HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) (ω := ω)
    (le_refl (P.t (ℓ + 1))) c'
  rw [IT.history_obs_action_feedback] at hcount
  have hY' : ∀ i, (IT.hist (P.t (ℓ + 1)) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  rw [Prepare.Input.kinfHat, empKinf, ← hR, ite_eq_left (by linarith), hcount] at hrej
  set n := pullCount IT.action c' (P.t (ℓ + 1)) ω with hn
  have hn1 : 1 ≤ n := one_le_pullCount hω hℓ1 hmono c'
  have hrej' : ENNReal.ofReal L ≤
      n * HY.pseudoKinf 0 (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) c' (ms - Δ / 2) := by
    refine (ENNReal.ofReal_le_ofReal hLψ).trans (hrej.trans ?_)
    gcongr
    exact HY.pseudoKinf_mono le_rfl (HY.pseudoMean_nonneg le_rfl hY' _) (not_lt.mp hr)
      (by linarith) hY'
  rcases le_or_gt (n : ℝ) N with hnN | hnN
  · exact Or.inr ⟨n, mem_Icc.mpr ⟨hn1, Nat.le_floor hnN⟩, _, rfl, hrej'⟩
  -- a large sample with a mean below `ms - Δ / 2`
  refine Or.inl ⟨c', _, Set.mem_univ _, hnN.le, lt_abs.mpr (Or.inr ?_)⟩
  by_contra! hcon
  rw [HY.pseudoKinf_eq_zero_of_le_pseudoMean le_rfl (by linarith) (fun i ↦ (hY' i).2)
    (by rw [hcount, add_zero]; exact_mod_cast hn1) (by linarith), mul_zero, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hrej'
  linarith

/-- [INC-P014, proof of Lemma `lem:prep-leader`, Step 4] If the reference at `t_{ℓ+1}` is
sub-optimal, then the played arm at `t_ℓ` is sub-optimal, or two arms with a net of pulls are
misordered at `t_{ℓ+1}`. This holds whether `t_ℓ` is hurried or not. -/
lemma subopt_reference_cases (hω : P.Follows e ω) (hmono : Monotone P.t) (hℓ : P.k₀ ≤ ℓ)
    (hm : ∀ c, m c ≤ ms) (hgap : ∀ c, m c < ms → Δ ≤ ms - m c) (hN : N ≤ P.net K (ℓ + 1))
    (hsub : m (P.reference e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω)) < ms) :
    m (P.played e ℓ (IT.hist (P.t ℓ) ω)) < ms ∨
      ∃ c, ∃ s ∈ Set.univ, N ≤ pullCount IT.action c s ω ∧
        12 / 25 * Δ < |HY.pseudoMean 0 (IT.hist s ω) s c - m c| := by
  obtain ⟨hR, hmax⟩ := reference_succ_spec hω hℓ hmono
  have hd := net_le_pullCount_played hω hℓ hmono
  rcases (hm (P.played e ℓ (IT.hist (P.t ℓ) ω))).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (inaccurate_of_misordered hgap hsub h (hN.trans (Nat.cast_le.mpr hR))
      (hN.trans (Nat.cast_le.mpr hd)) (hmax _ hd))

end Run

section Law

variable {α : Type*} [Finite α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- [INC-P014, proof of Lemma `lem:prep-leader`] There is a constant `A`, which depends on the
instance only, such that for every learner and `L > 0`, with `N = 4L / Δ²`, each of these two events
has probability at most `A e^(-(1 + Δ/3) L)`: some arm with at least `N` pulls has an empirical mean
at distance more than `12Δ/25` from its mean; `n 𝒦_inf(ν̂_{c'}, m⋆ - Δ/2) ≥ L` at some cutoff with
`1 ≤ n ≤ N` pulls of the optimal arm `c'`. -/
lemma exists_measure_causes_le {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ c, 0 < gap ν c) {c' : α} (hc' : ∫ y, id y ∂(ν c') = ⨆ b, ∫ y, id y ∂(ν b)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (alg : Algorithm Unit α ℝ) (L : ℝ), 0 < L →
      trajMeasure alg (Environment.bandit ν) {ω | ∃ c, ∃ s ∈ Set.univ,
          4 / minGap ν ^ 2 * L ≤ pullCount IT.action c s ω ∧
          12 / 25 * minGap ν < |HY.pseudoMean 0 (IT.hist s ω) s c - ∫ y, id y ∂(ν c)|} ≤
        ENNReal.ofReal (A * Real.exp (-((1 + minGap ν / 3) * L))) ∧
      trajMeasure alg (Environment.bandit ν) {ω | ∃ n ∈ Finset.Icc 1 ⌊4 / minGap ν ^ 2 * L⌋₊,
          ∃ s, pullCount IT.action c' s ω = n ∧ ENNReal.ofReal L ≤
            n * HY.pseudoKinf 0 (IT.hist s ω) s c' ((⨆ b, ∫ y, id y ∂(ν b)) - minGap ν / 2)} ≤
        ENNReal.ofReal (A * Real.exp (-((1 + minGap ν / 3) * L))) := by
  have := Fintype.ofFinite α
  obtain ⟨hΔ, hΔ1⟩ := TwoAhead.minGap_pos_le_one hν hsub
  have hr0 : 0 ≤ (⨆ b, ∫ y, id y ∂(ν b)) - minGap ν / 2 := by
    obtain ⟨c, hc, hcΔ⟩ := exists_gap_eq_minGap hsub
    obtain ⟨h1, h2, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν c
    linarith [h2.1]
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  have hms1 : ms < 1 := hν.2
  set Δ := minGap ν
  set q := 1 - Real.exp (-(2 * (12 / 25 * Δ) ^ 2)) with hq
  have hq0 : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (by positivity)))
  set D := (4 + 2 * Real.log (1 / (1 - (ms - Δ / 2)))) * Real.exp (2 * (1 + 2 * (Δ / 4)))
  have hD : 0 < D := by
    have : 0 ≤ Real.log (1 / (1 - (ms - Δ / 2))) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    positivity
  set F := (((3 : ℕ) : ℝ) / (Δ / 6 * Real.exp 1)) ^ 3
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card α * (2 / q) + D * ((4 / Δ ^ 2) ^ 3 * F), by positivity,
    fun alg L hL ↦ ⟨?_, ?_⟩⟩
  · -- Hoeffding's inequality
    refine (measure_exists_mem_le_pullCount_abs_sub_gt_le (alg := alg) hν Set.univ
      (show 0 < 4 / Δ ^ 2 * L by positivity) (show 0 < 12 / 25 * Δ by positivity)).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(2 * (12 / 25 * Δ) ^ 2 * (4 / Δ ^ 2 * L))) ≤
        Real.exp (-((1 + Δ / 3) * L)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, show 2 * (12 / 25 * Δ) ^ 2 * (4 / Δ ^ 2 * L) =
        1152 / 625 * L by field_simp; norm_num]
      gcongr
      linarith
    calc _ ≤ Fintype.card α * (2 * Real.exp (-((1 + Δ / 3) * L)) / q) := by gcongr
      _ = Fintype.card α * (2 / q) * Real.exp (-((1 + Δ / 3) * L)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · -- the gain of `lem:single`, and a union bound over the count
    have h1 (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊4 / Δ ^ 2 * L⌋₊) :=
      measure_exists_pullCount_eq_le_mul_pseudoKinf_le (alg := alg) hν c'
        (mem_Icc.mp hn).1 hr0 (η := Δ / 4) (by linarith : ms - Δ / 2 < ∫ y, id y ∂(ν c'))
        (by positivity) (by nlinarith) L
    refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_biUnion_finset_le
      (Finset.Icc 1 ⌊4 / Δ ^ 2 * L⌋₊) _).trans ((sum_le_sum h1).trans ?_))
    · obtain ⟨n, hn, h⟩ := hω
      exact Set.mem_iUnion₂.mpr ⟨n, hn, h⟩
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    set N := 4 / Δ ^ 2 * L with hN
    have hN0 : 0 ≤ N := by positivity
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (n : ℝ) ^ 2 ≤ N ^ 3 := by
      have h4 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN0
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊N⌋₊, N ^ 2 := sum_le_sum fun n hn ↦ by
            have : (n : ℝ) ≤ N := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans h4
            gcongr
        _ = ⌊N⌋₊ * N ^ 2 := by simp
        _ ≤ N * N ^ 2 := by gcongr
        _ = N ^ 3 := by ring
    have h3 : L ^ 3 * Real.exp (-(Δ / 6 * L)) ≤ F := by
      have h := rpow_mul_exp_neg_mul_le (s := L) (c := Δ / 6) (p := (3 : ℕ)) hL.le
        (by positivity) (by norm_num)
      rwa [Real.rpow_natCast, Real.rpow_natCast] at h
    calc _ = D * (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (n : ℝ) ^ 2) * Real.exp (-(1 + 2 * (Δ / 4)) * L) := by
          rw [mul_sum, sum_mul]
      _ ≤ D * N ^ 3 * Real.exp (-(1 + 2 * (Δ / 4)) * L) := by gcongr
      _ = D * ((4 / Δ ^ 2) ^ 3 * (L ^ 3 * Real.exp (-(Δ / 6 * L)))) *
          Real.exp (-((1 + Δ / 3) * L)) := by
          rw [show -(1 + 2 * (Δ / 4)) * L = -(Δ / 6 * L) + -((1 + Δ / 3) * L) by ring,
            Real.exp_add, hN]
          ring
      _ ≤ D * ((4 / Δ ^ 2) ^ 3 * F) * Real.exp (-((1 + Δ / 3) * L)) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end Law

end Prepare

/-- **The played arm and the reference are rarely wrong** [INC-P014, Lemma `lem:prep-leader`]: from
some rank on, `Prepare.subopt_played_cases` and `Prepare.subopt_reference_cases` with
`L = log t_{ℓ+1}` and the bounds of `Prepare.exists_measure_causes_le`; the first ranks enter the
constant. -/
@[nolint unusedArguments]
theorem prepare_leader_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (_hplan : IsPlan ψ γ) {k₀ : ℕ} (_hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (alg : Algorithm Unit α ℝ),
      IsBatched alg g →
      (∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) →
      ∀ ℓ, k₀ ≤ ℓ →
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | 0 < gap ν (P.played e ℓ (IT.hist (g.t ℓ) ω))} ≤
          C * (g.t (ℓ + 1) : ℝ) ^ (-(1 + minGap ν / 3)) ∧
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | 0 < gap ν (P.reference e ℓ (IT.hist (g.t ℓ) ω))} ≤
          C * (g.t ℓ : ℝ) ^ (-(1 + minGap ν / 3)) := by
  subst hP
  obtain ⟨hΔ, hΔ1⟩ := TwoAhead.minGap_pos_le_one hν hsub
  obtain ⟨c', hc'⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ ∫ y, id y ∂(ν b))
  obtain ⟨A, hA, hcause⟩ := Prepare.exists_measure_causes_le hν hsub hc'
  have hm (c : α) : ∫ y, id y ∂(ν c) ≤ ⨆ b, ∫ y, id y ∂(ν b) :=
    le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c
  have hgap (c : α) (hc : ∫ y, id y ∂(ν c) < ⨆ b, ∫ y, id y ∂(ν b)) :
      minGap ν ≤ (⨆ b, ∫ y, id y ∂(ν b)) - ∫ y, id y ∂(ν c) := minGap_le (sub_pos.mpr hc)
  have hmono : Monotone (Prepare.gridInput g ψ γ k₀).t := g.strictMono.monotone
  obtain ⟨E, hE⟩ := eventually_atTop.mp ((Prepare.eventually_mul_le_net Fintype.card_pos hfit
    (show 0 ≤ 4 / minGap ν ^ 2 by positivity)).and (eventually_ge_atTop k₀))
  set Δ := minGap ν
  set p := 1 + Δ / 3 with hp
  have hp0 : 0 < p := by positivity
  have hpow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Real.exp (-(p * Real.log (g.t ℓ))) = (g.t ℓ : ℝ) ^ (-p) := by
    rw [Real.rpow_def_of_pos (g.t_pos hℓ)]
    ring_nf
  refine ⟨3 * A + (g.t (E + 4) : ℝ) ^ p, by have := g.t_pos (ℓ := E + 4) (by omega); positivity,
    fun e alg _ hfol ↦ ?_⟩
  have hrun := hfol.and (ae_feedback_mem_Icc (alg := alg) hν)
  set Q := trajMeasure alg (Environment.bandit ν)
  -- the played arm, from rank `E + 2` on
  have hplay (ℓ : ℕ) (hℓ : E ≤ ℓ) :
      Q {ω | 0 < gap ν ((Prepare.gridInput g ψ γ k₀).played e (ℓ + 2)
        (IT.hist (g.t (ℓ + 2)) ω))} ≤ ENNReal.ofReal (2 * A * (g.t (ℓ + 3) : ℝ) ^ (-p)) := by
    have hL : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
    obtain ⟨h1, h2⟩ := hcause alg _ hL
    rw [← hpow (by omega), show 2 * A * Real.exp (-(p * Real.log (g.t (ℓ + 3)))) =
      A * Real.exp (-(p * Real.log (g.t (ℓ + 3)))) + A * Real.exp (-(p * Real.log (g.t (ℓ + 3))))
        by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
    filter_upwards [hrun] with ω ⟨hω, hY⟩ h
    refine Prepare.subopt_played_cases hω hmono hY ((hE ℓ hℓ).2) hΔ hν.2 hm hgap hc' hL
      (hE (ℓ + 2) (by omega)).1.2 (fun hcalm ↦ ?_) (sub_pos.mp h)
    have h3 : Real.log (g.t (ℓ + 3)) ≤ ψ (ℓ + 1) := not_lt.mp hcalm
    exact ⟨h3, (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (hE (ℓ + 1) (by omega)).1.1⟩
  -- the reference, from rank `E + 3` on
  have href (ℓ : ℕ) (hℓ : E ≤ ℓ) :
      Q {ω | 0 < gap ν ((Prepare.gridInput g ψ γ k₀).reference e (ℓ + 3)
        (IT.hist (g.t (ℓ + 3)) ω))} ≤ ENNReal.ofReal (3 * A * (g.t (ℓ + 3) : ℝ) ^ (-p)) := by
    have hL : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
    have h1 := (hcause alg _ hL).1
    rw [hpow (by omega)] at h1
    rw [show 3 * A * (g.t (ℓ + 3) : ℝ) ^ (-p) =
      2 * A * (g.t (ℓ + 3) : ℝ) ^ (-p) + A * (g.t (ℓ + 3) : ℝ) ^ (-p) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add (hplay ℓ hℓ) h1))
    filter_upwards [hfol] with ω hω h
    have h2 : 4 / Δ ^ 2 * Real.log (g.t (ℓ + 3)) ≤
        (Prepare.gridInput g ψ γ k₀).net (Fintype.card α) (ℓ + 3) :=
      (mul_le_mul_of_nonneg_left (g.logEnd_monotone (by omega)) (by positivity)).trans
        ((hE (ℓ + 3) (by omega)).1.2.trans
          (Nat.cast_le.mpr (Prepare.Input.hurriedNet_le_net _ _ _)))
    exact (Prepare.subopt_reference_cases (ℓ := ℓ + 2) hω hmono ((hE (ℓ + 2) (by omega)).2) hm
      hgap h2 (sub_pos.mp h)).imp_left sub_pos.mpr
  -- the first ranks
  have hfirst (S : Set (ℕ → Round Unit α ℝ)) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ E + 4) :
      Q.real S ≤ (3 * A + (g.t (E + 4) : ℝ) ^ p) * (g.t ℓ : ℝ) ^ (-p) := by
    have h0 := g.t_pos h1
    have h3 : (g.t ℓ : ℝ) ^ p ≤ (g.t (E + 4) : ℝ) ^ p :=
      Real.rpow_le_rpow h0.le (g.t_le_t h2) hp0.le
    calc Q.real S ≤ (g.t ℓ : ℝ) ^ p * (g.t ℓ : ℝ) ^ (-p) := by
          rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
          exact measureReal_le_one
      _ ≤ _ := by gcongr; linarith
  have hlast {S : Set (ℕ → Round Unit α ℝ)} {b : ℝ} {ℓ : ℕ} (hb : b ≤ 3 * A)
      (hS : Q S ≤ ENNReal.ofReal (b * (g.t ℓ : ℝ) ^ (-p))) (hb0 : 0 ≤ b) :
      Q.real S ≤ (3 * A + (g.t (E + 4) : ℝ) ^ p) * (g.t ℓ : ℝ) ^ (-p) := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hS).trans ?_
    gcongr
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  intro ℓ hℓ
  constructor
  · rcases Nat.lt_or_ge ℓ (E + 2) with h | h
    · exact hfirst _ (by omega) (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ ℓ by omega)
      exact hlast (by linarith) (hplay j (by omega)) (by positivity)
  · rcases Nat.lt_or_ge ℓ (E + 3) with h | h
    · exact hfirst _ (by omega) (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ ℓ by omega)
      exact hlast le_rfl (href j (by omega)) (by positivity)

end Incognita.P014
