/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.UpperBoundAssembly
public import Incognita.P014.UninformedFit

/-! # P014, `thm:conv`: the uninformed learners at every round, and convergent ratios

* `eventually_factorLevel_le`: `lev_t ≤ c log t` for large `t` when `y_k² ≤ c` for large `k`.
* `eventually_integral_pullCount_taThinned_div_lt`: then `limsup_t E_ν[N_a(t)] / log t ≤ c / 𝒦_a`.
* `exists_ratio_factorThin_lastRatio_le`: the factors of `TA₀` are bounded [INC-P014, proof of
  Theorem `thm:conv`, Step 1].
* `convergent_uninformed`: the frozen statement of [INC-P014, Theorem `thm:conv`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

section Levels

variable {K : ℕ} {g : Grid K} {y : (k : ℕ) → (Fin k → ℕ) → ℝ}

/-- [INC-P014, proof of Theorem `thm:conv`, Step 2] If the factors are bounded and `y_k² ≤ c` for
large `k`, the level at the round `t` is at most `c log t` for large `t`. -/
lemma eventually_factorLevel_le (hK : 0 < K) {D c : ℝ}
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D)
    (hc : ∀ᶠ k in atTop, y k (fun i ↦ g.factorSeq y (i + 1)) ^ 2 ≤ c) :
    ∀ᶠ t : ℕ in atTop, g.factorLevel y hK t ≤ c * Real.log t := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hc
  have hc1 : 1 ≤ c :=
    (one_le_pow₀ (hy1 (max J 1) (le_max_right _ _))).trans (hJ _ (le_max_left _ _))
  have hs := g.factorSeq_strictMono y hK
  have hlog : Tendsto (fun t : ℕ ↦ Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (g.factorSeq y 1), hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (D ^ 2 * Real.log (g.factorSeq y J))] with t h1 h2 h3
  have hle : Real.log t ≤ c * Real.log t := le_mul_of_one_le_left (by linarith) hc1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ((g.factorThin y hK).one_le_batchOf (t - 1))
  have hk2 : t - 1 < g.factorSeq y (k + 1) := ((g.factorThin y hK).batchOf_eq_iff.mp hk).2
  have hk0 : k ≠ 0 := by rintro rfl; rw [zero_add] at hk2; omega
  rw [Grid.factorLevel, hk, Nat.add_sub_cancel, levelOn, ite_eq_right hk0]
  refine (Finset.fold_max_le _).mpr ⟨by linarith, fun j hj ↦ ?_⟩
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
  have hpos (i : ℕ) (hi : 1 ≤ i) : 0 < g.factorSeq y i := by simpa using hs hi
  have hmin : 0 < min t (g.factorSeq y (j + 1)) := lt_min (by omega) (hpos _ (by omega))
  have hlog0 (n : ℕ) : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rcases le_or_gt J j with h | h
  · refine mul_le_mul (hJ j h) (Real.log_le_log (by exact_mod_cast hmin)
      (by exact_mod_cast min_le_left _ _)) (hlog0 _) (by linarith)
  · refine le_trans (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (hy1 j hj1)) (hy j hj1) 2)
      (Real.log_le_log (by exact_mod_cast hmin) ?_) (hlog0 _) (sq_nonneg D)) (h3.trans hle)
    exact_mod_cast (min_le_right _ _).trans (hs.monotone h)

end Levels

/-- [INC-P014, proofs of Theorems `thm:conv` and `thm:price`(ii)] Let the ratios of `g` and the
factors be bounded, with the hypothesis of Lemma `lem:thinned`(ii). If `y_k² ≤ c` for large `k`,
the uninformed learner satisfies `limsup_t E_ν[N_a(t)] / log t ≤ c / 𝒦_a`. -/
lemma eventually_integral_pullCount_taThinned_div_lt {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (e : Fin (Fintype.card α) ≃ α) {g : Grid (Fintype.card α)}
    {y : (k : ℕ) → (Fin k → ℕ) → ℝ} {D c : ℝ}
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D)
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlim : ∀ c < (1 : ℝ), ∀ᶠ k in atTop,
        c < y (k - 1) (fun i ↦ g.factorSeq y (i + 1)) ^ 2 * Real.log (g.factorSeq y k) /
          Real.log (g.factorSeq y (k + 2)))
    (hc : ∀ᶠ k in atTop, y k (fun i ↦ g.factorSeq y (i + 1)) ^ 2 ≤ c)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∀ c' > c / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ t : ℕ in atTop, (∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (taThinned e y g) (Environment.bandit ν))) / Real.log t < c' := by
  have hK := pos_of_equiv e
  have hc0 : 0 < c := by
    obtain ⟨k, h1, h2⟩ := (hc.and (eventually_ge_atTop 1)).exists
    exact (one_pos.trans_le (one_le_pow₀ (hy1 k h2))).trans_le h1
  obtain ⟨X, hX, i₀, hi₀, hfit⟩ := exists_levelFits_factorLevel hK
    ((hy1 1 le_rfl).trans (hy 1 le_rfl)) hy1 hy hratio hlim
    (TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩).1
  intro c' hc'
  have h1 := TwoAhead.eventually_integral_pullCount_div_lt hν ha e (isInput_factorLevel g y hK) hX
    hi₀ hfit (c' / c) ((lt_div_iff₀ hc0).2 (by rwa [one_div_mul_eq_div]))
  have hc'0 : 0 < c' := lt_of_le_of_lt (by positivity) hc'
  filter_upwards [h1, eventually_factorLevel_le hK hy1 hy hc, eventually_ge_atTop 2]
    with t h2 h3 h4
  have h5 : 0 < g.factorLevel y hK t := one_pos.trans_le (one_le_levelOn _ _ _ _)
  rw [div_lt_iff₀ (Real.log_pos (by exact_mod_cast h4))]
  calc _ < c' / c * g.factorLevel y hK t := (div_lt_iff₀ h5).mp h2
    _ ≤ c' / c * (c * Real.log t) := by gcongr
    _ = c' * Real.log t := by field_simp

/-- [INC-P014, proof of Theorem `thm:conv`, Step 1] On a grid with bounded ratios the factors of
`TA₀`, which are the ratios of its own thinned grid, are bounded: a bound `D` of the first ones
gives the bound `X (1 + O(1 + log D))` for the next one, which is at most `D` if `D` is large. -/
lemma exists_ratio_factorThin_lastRatio_le {K : ℕ} (hK : 0 < K) {g : Grid K} {X : ℝ}
    (hX : ∀ ℓ, g.ratio ℓ ≤ X) : ∃ D : ℝ, ∀ k, (g.factorThin lastRatio hK).ratio k ≤ D := by
  have hX1 : 1 ≤ X := (g.one_le_ratio 1).trans (hX 1)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have ho : (fun D : ℝ ↦ X * (1 + (Real.log (19 * K) + 4 * Real.log D) / Real.log 2)) =o[atTop]
      (id : ℝ → ℝ) :=
    ((Asymptotics.isLittleO_const_id_atTop (X * (1 + Real.log (19 * K) / Real.log 2))).add
      (Real.isLittleO_log_id_atTop.const_mul_left (X * 4 / Real.log 2))).congr_left
        fun D ↦ by ring
  obtain ⟨D, hD, hD1⟩ := ((ho.bound one_pos).and (eventually_ge_atTop 1)).exists
  rw [one_mul, id_eq, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ D)] at hD
  replace hD := (Real.le_norm_self _).trans hD
  refine ⟨D, fun k ↦ ?_⟩
  set G := g.factorThin lastRatio hK
  have hG (k : ℕ) : lastRatio k (fun i ↦ g.factorSeq lastRatio (i + 1)) = G.ratio k :=
    lastRatio_eq_ratio G k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rw [Grid.ratio, ite_eq_left (by omega)]; exact hD1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    have hk1 : 1 ≤ k := by omega
    have hs0 : (0 : ℝ) < g.factorSeq lastRatio k := G.t_pos hk1
    have hs1 : (1 : ℝ) ≤ g.factorSeq lastRatio k := by
      exact_mod_cast (G.two_le_t hk1).trans' one_le_two
    obtain ⟨m, hm1, hm2, -, hm4⟩ := exists_t_factorSeq_succ g lastRatio hK hk1
    set L := Real.log (g.factorSeq lastRatio k) with hL
    have hL2 : Real.log 2 ≤ L := G.log_two_le_logEnd hk1
    have hL0 : 0 < L := hlog2.trans_le hL2
    have hLs : L ^ 2 ≤ 2 * g.factorSeq lastRatio k := by
      have := Real.quadratic_le_exp_of_nonneg hL0.le
      rw [hL, Real.exp_log hs0, ← hL] at this
      linarith
    -- the net
    have hlev : levelOn lastRatio (g.factorSeq lastRatio) (k - 1) (g.factorSeq lastRatio k) ≤
        2 * (D ^ 2 * L) := by
      refine (levelOn_le_max (s := g.factorSeq lastRatio)
        ((g.factorSeq_strictMono lastRatio hK).monotone hk1)
        (fun j _ _ ↦ (hG j).symm ▸ zero_le_one.trans (G.one_le_ratio j))
        fun j _ hj ↦ (hG j).symm ▸ ih j (by omega)).trans (max_le ?_ (by nlinarith [sq_nonneg D]))
      have h1 : 1 ≤ 2 * L := by linarith [Real.log_two_gt_d9]
      nlinarith [one_le_pow₀ (n := 2) hD1]
    have hU : (⌈levelOn lastRatio (g.factorSeq lastRatio) (k - 1)
        (g.factorSeq lastRatio k) ^ 2⌉₊ : ℝ) ≤ 9 * D ^ 4 * g.factorSeq lastRatio k := by
      refine (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans ?_
      have h1 := pow_le_pow_left₀ (zero_le_one.trans (one_le_levelOn _ _ _ _)) hlev 2
      have h2 : 1 ≤ D ^ 4 * g.factorSeq lastRatio k :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) hs1
      calc _ ≤ (2 * (D ^ 2 * L)) ^ 2 + D ^ 4 * g.factorSeq lastRatio k := add_le_add h1 h2
        _ = 4 * D ^ 4 * L ^ 2 + D ^ 4 * g.factorSeq lastRatio k := by ring
        _ ≤ 4 * D ^ 4 * (2 * g.factorSeq lastRatio k) + D ^ 4 * g.factorSeq lastRatio k := by
            gcongr
        _ = _ := by ring
    -- the end of `g` before `s_{k+1}`
    have htm : (g.t m : ℝ) ≤ 19 * K * D ^ 4 * g.factorSeq lastRatio k := by
      have h1 : (g.t m : ℝ) ≤ g.factorSeq lastRatio k + 2 * K * ⌈levelOn lastRatio
        (g.factorSeq lastRatio) (k - 1) (g.factorSeq lastRatio k) ^ 2⌉₊ := by exact_mod_cast hm4.le
      have h2 : 1 ≤ K * D ^ 4 := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ hD1)
      calc _ ≤ _ := h1
        _ ≤ K * D ^ 4 * g.factorSeq lastRatio k +
            2 * K * (9 * D ^ 4 * g.factorSeq lastRatio k) := by
            gcongr
            exact le_mul_of_one_le_left hs0.le h2
        _ = _ := by ring
    have hlogm : Real.log (g.t m) ≤ Real.log (19 * K) + 4 * Real.log D + L := by
      refine (Real.log_le_log (g.t_pos hm1) htm).trans_eq ?_
      rw [Real.log_mul (by positivity) hs0.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      norm_cast
    have hA : 0 ≤ Real.log (19 * K) + 4 * Real.log D :=
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by norm_num) (Real.log_nonneg hD1))
    rw [G.ratio_of_two_le hk, Nat.add_sub_cancel]
    change Real.log (g.factorSeq lastRatio (k + 1)) / L ≤ D
    have h3 : Real.log (g.factorSeq lastRatio (k + 1)) = g.ratio (m + 1) * Real.log (g.t m) := by
      rw [hm2]; exact g.logEnd_succ_eq hm1
    rw [h3, div_le_iff₀ hL0]
    calc g.ratio (m + 1) * Real.log (g.t m)
        ≤ X * (Real.log (19 * K) + 4 * Real.log D + L) :=
          mul_le_mul (hX _) hlogm (g.logEnd_nonneg m) (by linarith)
      _ = X * (1 + (Real.log (19 * K) + 4 * Real.log D) / L) * L := by field_simp; ring
      _ ≤ X * (1 + (Real.log (19 * K) + 4 * Real.log D) / Real.log 2) * L := by gcongr
      _ ≤ D * L := by gcongr

/-- **Convergent ratios, no knowledge of the grid** [INC-P014, Theorem `thm:conv`]. -/
theorem convergent_uninformed {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (nhds x)) :
    IsConsistentAtBatchEnds (ta0Adaptive e g) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        (∀ c > x ^ 2 /
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in atTop, (∫ ω, (pullCount IT.action a t ω : ℝ)
            ∂(trajMeasure (ta0Adaptive e g) (Environment.bandit ν))) / Real.log t < c) ∧
        Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta0Adaptive e g) (Environment.bandit ν))) / Real.log (g.t ℓ)) atTop
          (nhds (x ^ 2 /
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  have hK0 : 0 < Fintype.card α := two_pos.trans_le hK
  obtain ⟨X, hX⟩ := hg.bddAbove_range
  replace hX (ℓ : ℕ) : g.ratio ℓ ≤ X := hX ⟨ℓ, rfl⟩
  obtain ⟨D, hD⟩ := exists_ratio_factorThin_lastRatio_le hK0 hX
  set G := g.factorThin lastRatio hK0
  have hG (k : ℕ) : lastRatio k (fun i ↦ g.factorSeq lastRatio (i + 1)) = G.ratio k :=
    lastRatio_eq_ratio G k
  have hy1 (k : ℕ) (_ : 1 ≤ k) : 1 ≤ lastRatio k fun i ↦ g.factorSeq lastRatio (i + 1) :=
    (hG k).symm ▸ G.one_le_ratio k
  have hy (k : ℕ) (_ : 1 ≤ k) : lastRatio k (fun i ↦ g.factorSeq lastRatio (i + 1)) ≤ D :=
    (hG k).symm ▸ hD k
  have hD1 : 1 ≤ D := (G.one_le_ratio 1).trans (hD 1)
  -- the ratios of the thinned grid tend to `x`
  have hGx : Tendsto G.ratio atTop (𝓝 x) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    refine (tendsto_log_factorSeq_succ_div hK0 hD1 hy1 hy hg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [G.ratio_of_two_le (by omega), Nat.add_sub_cancel]
    rfl
  have hx2 : x ^ 2 ≠ 0 := by positivity
  have hlim : ∀ c < (1 : ℝ), ∀ᶠ k in atTop,
      c < lastRatio (k - 1) (fun i ↦ g.factorSeq lastRatio (i + 1)) ^ 2 *
        Real.log (g.factorSeq lastRatio k) / Real.log (g.factorSeq lastRatio (k + 2)) := by
    intro c hc
    have h1 := ((hGx.comp (tendsto_sub_atTop_nat 1)).pow 2).mul
      ((G.tendsto_log_t_add_two_div_log_t hGx).inv₀ hx2)
    rw [mul_inv_cancel₀ hx2] at h1
    filter_upwards [h1.eventually_const_lt hc] with k hk
    rw [hG, mul_div_assoc]
    simp only [Function.comp_apply, inv_div] at hk
    exact hk
  have hup : ∀ ν ∈ unitBandits α, ∀ [IsMarkovKernel ν], ∀ a : α, 0 < gap ν a →
      ∀ c > x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ t : ℕ in atTop, (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure (ta0Adaptive e g) (Environment.bandit ν))) / Real.log t < c := by
    intro ν hν _ a ha c hc
    have hd := P000.toReal_dInf_pos hν ha
    obtain ⟨b, hb1, hb2⟩ := exists_between ((div_lt_iff₀ hd).mp hc)
    refine eventually_integral_pullCount_taThinned_div_lt e hy1 hy ⟨X, Eventually.of_forall hX⟩
      hlim (c := b) ?_ hν ha c ((div_lt_iff₀ hd).mpr hb2)
    filter_upwards [(hGx.pow 2).eventually_lt_const hb1] with k hk
    rw [hG]
    exact hk.le
  have hup' : ∀ ν ∈ unitBandits α, ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a →
      ∀ c > x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta0Adaptive e g) (Environment.bandit ν))) / Real.log (g.t ℓ) < c :=
    fun ν hν _ a ha c hc ↦ g.strictMono.tendsto_atTop.eventually (hup ν hν a ha c hc)
  exact ⟨isConsistentAtBatchEnds_of_upper g hup', fun ν _ hν a ha ↦ ⟨hup ν hν a ha,
    tendsto_div_log_t_of_upper g hx hg (isBatched_taThinned e _ g) hup' hν ha⟩⟩

end Incognita.P014
