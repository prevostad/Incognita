/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.ThinnedGrid

/-! # P014, `lem:thinned`: the levels of the uninformed learners fit the thinned grid

* `exists_levelFits_factorLevel`: [INC-P014, Lemma `lem:thinned`(ii)], the conditions (C1)-(C4).
* `uninformed_fit`: the frozen statement of [INC-P014, Lemma `lem:thinned`]. It is marked
  `nolint unusedArguments`: its signature is fixed by the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

variable {K : ℕ} {g : Grid K} {y : (k : ℕ) → (Fin k → ℕ) → ℝ}

/-- The level at a round of batch `k + 1` of the thinned grid. -/
lemma factorLevel_of_mem_batch (hK : 0 < K) {k v : ℕ} (h1 : g.factorSeq y k < v)
    (h2 : v ≤ g.factorSeq y (k + 1)) :
    g.factorLevel y hK v = levelOn y (g.factorSeq y) k v := by
  have h3 : (g.factorThin y hK).batchOf (v - 1) = k + 1 := by
    refine (g.factorThin y hK).batchOf_eq_iff.mpr ?_
    change g.factorSeq y k ≤ v - 1 ∧ v - 1 < g.factorSeq y (k + 1)
    omega
  rw [Grid.factorLevel, h3, Nat.add_sub_cancel]

/-- The net `U_{k+1} = ⌈h_k²⌉`, `k ≥ 1`. -/
lemma factorNet_succ (hK : 0 < K) {k : ℕ} (hk : 1 ≤ k) :
    g.factorNet y hK (k + 1) =
      ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ := by
  rw [Grid.factorNet, ite_eq_right (by omega), Nat.add_sub_cancel, factorLevel_factorSeq y g hK hk]

/-- [INC-P014, Lemma `lem:thinned`(ii)] If the ratios of `g` and the factors are bounded, and
`liminf_k y_{k-1}² log s_k / log s_{k+2} ≥ 1`, the levels and the nets of the uninformed learner fit
the thinned grid, for some `X ≥ 1` and some rank. -/
lemma exists_levelFits_factorLevel (hK : 0 < K) {D : ℝ} (hD : 1 ≤ D)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D)
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlim : ∀ c < (1 : ℝ), ∀ᶠ k in atTop,
        c < y (k - 1) (fun i ↦ g.factorSeq y (i + 1)) ^ 2 * Real.log (g.factorSeq y k) /
          Real.log (g.factorSeq y (k + 2))) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧
      TwoAhead.LevelFits (g.factorThin y hK) (g.factorLevel y hK) (g.factorNet y hK) Δ X i₀ := by
  obtain ⟨X, hX⟩ := hratio
  have hX1 : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hX.exists
    exact (g.one_le_ratio ℓ).trans h
  have hs := g.factorSeq_strictMono y hK
  have hlog : Tendsto (fun k ↦ Real.log (g.factorSeq y k)) atTop atTop :=
    (g.factorThin y hK).tendsto_logEnd_atTop
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((eventually_log_factorSeq_succ_le hK hD hy1 hy hX
    (lt_add_one X)).and ((hlim (1 - Δ / 8) (by linarith)).and
      ((eventually_mul_net_sq_le hK hD hy1 hy (A := 2 * K * D ^ 2) (by positivity)).and
        ((hlog.eventually_ge_atTop (7 * (D ^ 2 * (X + 1)) / Δ ^ 2)).and
          (hlog.eventually_ge_atTop 1)))))
  -- the levels at the ends
  set h : ℕ → ℝ := fun k ↦ levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) with h_def
  have hle (k : ℕ) (hk : max i₀ 2 ≤ k) : h k ≤ D ^ 2 * Real.log (g.factorSeq y k) := by
    refine (levelOn_le_max (s := g.factorSeq y) (hs.monotone (by omega))
      (fun j hj _ ↦ zero_le_one.trans (hy1 j hj)) fun j hj _ ↦ hy j hj).trans_eq (max_eq_right ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (hi₀ k (by omega)).2.2.2.2
  have hge (k : ℕ) (hk : max i₀ 2 ≤ k) :
      y (k - 1) (fun i ↦ g.factorSeq y (i + 1)) ^ 2 * Real.log (g.factorSeq y k) ≤ h k := by
    have h1 := sq_mul_log_le_levelOn (y := y) (s := g.factorSeq y) (t := g.factorSeq y k)
      (show 1 ≤ k - 1 by omega) le_rfl
    rwa [show k - 1 + 1 = k by omega, min_self] at h1
  have hge' (k : ℕ) (hk : max i₀ 2 ≤ k) : Real.log (g.factorSeq y k) ≤ h k :=
    (le_mul_of_one_le_left (Real.log_natCast_nonneg _)
      (one_le_pow₀ (hy1 (k - 1) (by omega)))).trans (hge k hk)
  -- (C1)
  have hC1 (k : ℕ) (hk : max i₀ 2 ≤ k) : h (k + 1) ≤ D ^ 2 * (X + 1) * h k := by
    calc h (k + 1) ≤ D ^ 2 * Real.log (g.factorSeq y (k + 1)) := hle _ (by omega)
      _ ≤ D ^ 2 * ((X + 1) * Real.log (g.factorSeq y k)) := by
          gcongr; exact (hi₀ k (by omega)).1
      _ ≤ D ^ 2 * ((X + 1) * h k) := by gcongr; exact hge' k hk
      _ = _ := by ring
  refine ⟨D ^ 2 * (X + 1), one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (by linarith),
    max i₀ 2, by omega, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun k hk v hv1 hv2 hv3 ↦ ?_⟩
  · change g.factorLevel y hK (g.factorSeq y (k + 1)) ≤
      D ^ 2 * (X + 1) * g.factorLevel y hK (g.factorSeq y k)
    rw [factorLevel_factorSeq y g hK (by omega), factorLevel_factorSeq y g hK (by omega)]
    exact hC1 k hk
  · change (1 - Δ / 8) * Real.log (g.factorSeq y (k + 2)) ≤ g.factorLevel y hK (g.factorSeq y k)
    rw [factorLevel_factorSeq y g hK (by omega)]
    refine le_trans ?_ (hge k hk)
    exact ((lt_div_iff₀ ((g.factorThin y hK).logEnd_pos (ℓ := k + 2) (by omega))).mp
      (hi₀ k (by omega)).2.1).le
  · change 7 * g.factorLevel y hK (g.factorSeq y (k + 1)) / Δ ^ 2 ≤ _
    rw [factorLevel_factorSeq y g hK (by omega), factorNet_succ hK (by omega)]
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 := (hi₀ k (by omega)).2.2.2.1.trans (hge' k hk)
    have h0 : 0 ≤ h k := (Real.log_natCast_nonneg _).trans (hge' k hk)
    calc 7 * h (k + 1) / Δ ^ 2 ≤ 7 * (D ^ 2 * (X + 1) * h k) / Δ ^ 2 := by
          gcongr; exact hC1 k hk
      _ = 7 * (D ^ 2 * (X + 1)) / Δ ^ 2 * h k := by ring
      _ ≤ h k * h k := by gcongr
      _ = _ := (sq _).symm
  · rw [factorNet_succ hK (by omega)]
    exact Nat.le_sub_of_add_le' (g.le_factorSeq_succ y (by omega : 1 ≤ k))
  · -- (C4)
    change g.factorSeq y k < v at hv1
    change v ≤ g.factorSeq y (k + 1) at hv2
    change g.factorSeq y (k + 1) ≤ v + K * _ at hv3
    change g.factorLevel y hK (g.factorSeq y (k + 1)) ≤ _
    have h2K := g.le_factorSeq_succ y (by omega : 1 ≤ k)
    have h3 := (hi₀ k (by omega)).2.2.1
    have hU1 : 1 ≤ ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ :=
      Nat.ceil_pos.mpr (by have := one_le_levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k)
                           positivity)
    rw [factorNet_succ hK (by omega)] at hv3 ⊢
    rw [factorLevel_of_mem_batch hK hv1 hv2,
      factorLevel_of_mem_batch hK (hs (Nat.lt_succ_self k)) le_rfl]
    set U := ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊
    set S := g.factorSeq y (k + 1)
    have hv0 : 0 < v := by omega
    have hv0' : (0 : ℝ) < v := by exact_mod_cast hv0
    have hU0 : (0 : ℝ) < U := by exact_mod_cast hU1
    have h4 := levelOn_le_add_log_div (y := y) (s := g.factorSeq y) (k := k) (D := D) (by omega)
      hv0 hv2 (fun j hj ↦ by simpa using hs hj) (fun j hj _ ↦ zero_le_one.trans (hy1 j hj))
      fun j hj _ ↦ hy j hj
    have h5 : Real.log ((S : ℝ) / v) ≤ K * U / v := by
      refine (Real.log_le_sub_one_of_pos (div_pos (by exact_mod_cast hv0.trans_le hv2)
        hv0')).trans ?_
      rw [div_sub_one hv0'.ne']
      have : (S : ℝ) ≤ v + K * U := by exact_mod_cast hv3
      gcongr
      linarith
    have h6 : D ^ 2 * (K * U / v) ≤ 2 / U := by
      have h7 : (g.factorSeq y k : ℝ) < v := by exact_mod_cast hv1
      rw [← mul_div_assoc, div_le_div_iff₀ hv0' hU0]
      nlinarith
    calc _ ≤ _ := h4
      _ ≤ levelOn y (g.factorSeq y) k v + 2 / U := by
          gcongr; exact (mul_le_mul_of_nonneg_left h5 (sq_nonneg D)).trans h6
      _ ≤ levelOn y (g.factorSeq y) k v + 2 / U * levelOn y (g.factorSeq y) k v := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) (one_le_levelOn _ _ _ _)
      _ = _ := by ring

/-- **The levels of the uninformed learners fit the thinned grid** [INC-P014, Lemma
`lem:thinned`]. -/
@[nolint unusedArguments]
theorem uninformed_fit {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (y : (k : ℕ) → (Fin k → ℕ) → ℝ)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∃ yb : ℝ, ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ yb) :
    (limsup (fun k ↦ ((Real.log (g.factorSeq y (k + 1)) / Real.log (g.factorSeq y k) : ℝ) : EReal))
        atTop ≤ limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ∧
      ∀ x : ℝ, Tendsto g.ratio atTop (nhds x) →
        Tendsto (fun k ↦ Real.log (g.factorSeq y (k + 1)) / Real.log (g.factorSeq y k)) atTop
          (nhds x)) ∧
    ((∀ c < (1 : ℝ), ∀ᶠ k in atTop,
        c < y (k - 1) (fun i ↦ g.factorSeq y (i + 1)) ^ 2 * Real.log (g.factorSeq y k) /
          Real.log (g.factorSeq y (k + 2))) →
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧
          TwoAhead.LevelFits (g.factorThin y (two_pos.trans_le hK))
            (g.factorLevel y (two_pos.trans_le hK)) (g.factorNet y (two_pos.trans_le hK))
            (minGap ν) X i₀) := by
  have hK0 : 0 < Fintype.card α := two_pos.trans_le hK
  obtain ⟨D, hD⟩ := hy
  have hD1 : 1 ≤ D := (hy1 1 le_rfl).trans (hD 1 le_rfl)
  refine ⟨⟨le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_,
    fun x hx ↦ tendsto_log_factorSeq_succ_div hK0 hD1 hy1 hD hx⟩, fun hlim ν _ hν hsub ↦
      exists_levelFits_factorLevel hK0 hD1 hy1 hD hratio hlim
        (TwoAhead.minGap_pos_le_one hν hsub).1⟩
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  obtain ⟨b', hb3, hb4⟩ := EReal.lt_iff_exists_real_btwn.mp hb1
  have h1 : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ b' :=
    (eventually_lt_of_limsup_lt hb3).mono fun _ h ↦ (EReal.coe_lt_coe_iff.1 h).le
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hb2.le
  filter_upwards [eventually_ge_atTop 1, eventually_log_factorSeq_succ_le hK0 hD1 hy1 hD h1
    (EReal.coe_lt_coe_iff.1 hb4)] with k h2 h3
  exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ ((g.factorThin y hK0).logEnd_pos h2)).mpr h3)

end Incognita.P014
