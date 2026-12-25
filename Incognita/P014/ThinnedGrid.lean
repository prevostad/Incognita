/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.InformedFit
public import Incognita.P014.Membership

/-! # P014, `lem:thinned`: the thinned grid and the levels of the uninformed learners

`s` is the thinned grid `g.factorSeq y`, `y` the factors.

* `levelOn_le_max`, `sq_mul_log_le_levelOn`, `levelOn_le_add_log_div`: the size and the growth of
  the levels.
* `exists_t_factorSeq_succ`: the end of `g` just before `s_{k+1}` is in `[s_k, s_k + 2 K U_{k+1})`.
* `eventually_log_factorSeq_succ_le`, `tendsto_log_factorSeq_succ_div`: [INC-P014, Lemma
  `lem:thinned`(i)].

The nets of these learners are read as `⌈levelOn y s (k - 1) s_k ^ 2⌉` (`factorLevel_factorSeq`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

/-! ### The levels -/

section Levels

variable {y : (k : ℕ) → (Fin k → ℕ) → ℝ} {s : ℕ → ℕ} {k t : ℕ}

/-- If the factors read by the level at a round `t ≥ s_1` are in `[0, D]`, the level is at most
`max 1 (D² log t)`. -/
lemma levelOn_le_max {D : ℝ} (ht : s 1 ≤ t)
    (hy0 : ∀ j, 1 ≤ j → j ≤ max k 1 → 0 ≤ y j fun i ↦ s (i + 1))
    (hy : ∀ j, 1 ≤ j → j ≤ max k 1 → y j (fun i ↦ s (i + 1)) ≤ D) :
    levelOn y s k t ≤ max 1 (D ^ 2 * Real.log t) := by
  have key (j u : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ max k 1) (hu : u ≤ t) :
      y j (fun i ↦ s (i + 1)) ^ 2 * Real.log u ≤ D ^ 2 * Real.log t := by
    have h3 : Real.log u ≤ Real.log t := by
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · simpa using Real.log_natCast_nonneg t
      · exact Real.log_le_log (by exact_mod_cast hu0) (by exact_mod_cast hu)
    exact mul_le_mul (pow_le_pow_left₀ (hy0 j h1 h2) (hy j h1 h2) 2) h3
      (Real.log_natCast_nonneg _) (sq_nonneg _)
  unfold levelOn
  split_ifs with hk
  · exact max_le_max le_rfl (key 1 _ le_rfl (le_max_right _ _) ht)
  · refine (Finset.fold_max_le _).mpr ⟨le_max_left _ _, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact le_max_of_le_right (key j _ h1 (h2.trans (le_max_left _ _)) (min_le_left _ _))

/-- Each term of the maximum that defines the level is at most the level. -/
lemma sq_mul_log_le_levelOn {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k) :
    y j (fun i ↦ s (i + 1)) ^ 2 * Real.log (min t (s (j + 1)) : ℕ) ≤ levelOn y s k t := by
  unfold levelOn
  rw [ite_eq_right (by omega)]
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨h1, h2⟩, le_rfl⟩)

/-- [INC-P014, proof of Lemma `lem:thinned`, Step 3] In a batch the level grows at most like
`D² log t`, if the factors are in `[0, D]`. -/
lemma levelOn_le_add_log_div {D : ℝ} {v : ℕ} (hk : 1 ≤ k) (hv : 0 < v) (hvt : v ≤ t)
    (hs : ∀ j, 1 ≤ j → 0 < s j) (hy0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ y j fun i ↦ s (i + 1))
    (hy : ∀ j, 1 ≤ j → j ≤ k → y j (fun i ↦ s (i + 1)) ≤ D) :
    levelOn y s k t ≤ levelOn y s k v + D ^ 2 * Real.log ((t : ℝ) / v) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hvt' : (v : ℝ) ≤ t := by exact_mod_cast hvt
  have hlog : 0 ≤ Real.log ((t : ℝ) / v) := Real.log_nonneg ((one_le_div hv').mpr hvt')
  nth_rewrite 1 [levelOn]
  rw [ite_eq_right (by omega)]
  refine (Finset.fold_max_le _).mpr ⟨?_, fun j hj ↦ ?_⟩
  · linarith [one_le_levelOn y s k v, mul_nonneg (sq_nonneg D) hlog]
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have ha : (0 : ℝ) < s (j + 1) := by exact_mod_cast hs (j + 1) (by omega)
    have h3 : Real.log (min t (s (j + 1)) : ℕ) ≤
        Real.log (min v (s (j + 1)) : ℕ) + Real.log ((t : ℝ) / v) := by
      rw [Nat.cast_min, Nat.cast_min, ← Real.log_mul (lt_min hv' ha).ne'
        (div_pos (hv'.trans_le hvt') hv').ne']
      refine Real.log_le_log (lt_min (hv'.trans_le hvt') ha) ?_
      rw [← mul_div_assoc, le_div_iff₀ hv']
      rcases le_total (v : ℝ) (s (j + 1)) with h | h
      · rw [min_eq_left h, mul_comm]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hv'.le
      · rw [min_eq_right h]
        exact mul_le_mul (min_le_right _ _) hvt' hv'.le ha.le
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (y j fun i ↦ s (i + 1)))
    have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy0 j h1 h2) (hy j h1 h2) 2) hlog
    have h6 := sq_mul_log_le_levelOn (y := y) (s := s) (t := v) h1 h2
    linarith

end Levels

/-! ### The thinned grid -/

section Thinned

variable {K : ℕ} (g : Grid K) (y : (k : ℕ) → (Fin k → ℕ) → ℝ)

/-- [INC-P014, proof of Lemma `lem:thinned`, Step 1] The end `t_m` of `g` just before
`s_{k+1} = t_{m+1}` satisfies `s_k ≤ t_m < s_k + 2 K U_{k+1}`. -/
lemma exists_t_factorSeq_succ (hK : 0 < K) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m, 1 ≤ m ∧ g.factorSeq y (k + 1) = g.t (m + 1) ∧ g.factorSeq y k ≤ g.t m ∧
      g.t m < g.factorSeq y k +
        2 * K * ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ := by
  have hpos : 0 < g.factorSeq y k := by simpa using g.factorSeq_strictMono y hK hk
  have hlt := g.factorSeq_strictMono y hK (Nat.lt_succ_self k)
  have hstep := g.factorSeq_succ y hk
  unfold Grid.factorStep Grid.endFrom at hstep
  set M := g.factorSeq y k + 2 * K * ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊
  have h1 := fun i ↦ Nat.find_min (g.exists_le_t (M : ℝ)) (m := i)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.find_spec (g.exists_le_t (M : ℝ))).1
  rw [hm] at hstep h1
  obtain ⟨p, hp⟩ := g.factorSeq_mem_range y k
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (g.strictMono.lt_iff_lt.mp (hp ▸ hstep ▸ hlt))
  have hp1 : p ≠ 0 := by rintro rfl; rw [g.t_zero] at hp; omega
  refine ⟨m, by omega, hstep, hp ▸ g.strictMono.monotone hpm, ?_⟩
  by_contra! h2
  exact h1 m (Nat.lt_succ_self m) ⟨by omega, by exact_mod_cast h2⟩

variable {g y}

/-- If the factors are bounded, any power of the logarithm of `s_k` being `o(s_k)`, the squares of
the nets are `o(s_k)`. -/
lemma eventually_mul_net_sq_le (hK : 0 < K) {D : ℝ} (hD : 1 ≤ D)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ k in atTop, A * (⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ : ℝ) ^ 2 ≤
      g.factorSeq y k := by
  have hs : Tendsto (fun k ↦ (g.factorSeq y k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (g.factorSeq_strictMono y hK).tendsto_atTop
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto hs
  filter_upwards [h1.bound (show 0 < 1 / (4 * D ^ 8 * (A + 1)) by positivity),
    (Real.tendsto_log_atTop.comp hs).eventually_ge_atTop 1, eventually_ge_atTop 1] with k h2 h3 h4
  simp only [Function.comp_apply, id_eq] at h2 h3
  set L := Real.log (g.factorSeq y k)
  have hle : levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ≤ D ^ 2 * L := by
    refine (levelOn_le_max (s := g.factorSeq y)
      ((g.factorSeq_strictMono y hK).monotone h4) (fun j hj _ ↦ zero_le_one.trans (hy1 j hj))
      fun j hj _ ↦ hy j hj).trans_eq (max_eq_right ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) h3
  have h0 := one_le_levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k)
  have hU : (⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ : ℝ) ≤
      2 * D ^ 4 * L ^ 2 := by
    have h5 := (Nat.ceil_lt_add_one
      (sq_nonneg (levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k)))).le
    have h6 := pow_le_pow_left₀ (by linarith) hle 2
    have h7 := one_le_pow₀ (n := 2) h0
    calc _ ≤ _ := h5
      _ ≤ 2 * (D ^ 2 * L) ^ 2 := by linarith
      _ = _ := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at h2
  calc A * _ ^ 2 ≤ A * (2 * D ^ 4 * L ^ 2) ^ 2 := by gcongr
    _ = L ^ 4 * (4 * D ^ 8 * A) := by ring
    _ ≤ L ^ 4 * (4 * D ^ 8 * (A + 1)) := by gcongr; linarith
    _ ≤ _ := h2

/-- The nets are at least 1, hence `A U_{k+1} ≤ s_k` too. -/
lemma eventually_mul_net_le (hK : 0 < K) {D : ℝ} (hD : 1 ≤ D)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D) :
    ∀ᶠ k in atTop, 2 * K * ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ ≤
      g.factorSeq y k := by
  filter_upwards [eventually_mul_net_sq_le hK hD hy1 hy (A := 2 * K) (by positivity)] with k h
  have h2 : 2 * K * ⌈levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) ^ 2⌉₊ ^ 2 ≤
      g.factorSeq y k := by exact_mod_cast h
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)).trans h2

/-- [INC-P014, Lemma `lem:thinned`(i)] If `x_ℓ ≤ X` for large `ℓ`, then for every `c > X`,
`log s_{k+1} ≤ c log s_k` for large `k`. -/
lemma eventually_log_factorSeq_succ_le (hK : 0 < K) {D : ℝ} (hD : 1 ≤ D)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D) {X c : ℝ}
    (hratio : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (hc : X < c) :
    ∀ᶠ k in atTop, Real.log (g.factorSeq y (k + 1)) ≤ c * Real.log (g.factorSeq y k) := by
  have hX : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hratio.exists
    exact (g.one_le_ratio ℓ).trans h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hratio
  have hlog : Tendsto (fun k ↦ Real.log (g.factorSeq y k)) atTop atTop :=
    (g.factorThin y hK).tendsto_logEnd_atTop
  filter_upwards [eventually_mul_net_le hK hD hy1 hy, eventually_ge_atTop 1,
    (g.factorSeq_strictMono y hK).tendsto_atTop.eventually_ge_atTop (g.t N),
    hlog.eventually_ge_atTop (X * Real.log 2 / (c - X))] with k h1 h2 h3 h4
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := exists_t_factorSeq_succ g y hK h2
  have h5 : N ≤ m := g.strictMono.le_iff_le.mp (h3.trans hm3)
  have hs : (0 : ℝ) < g.factorSeq y k := (g.factorThin y hK).t_pos h2
  have h6 : Real.log (g.t m) ≤ Real.log 2 + Real.log (g.factorSeq y k) := by
    rw [← Real.log_mul two_ne_zero hs.ne']
    exact Real.log_le_log (g.t_pos hm1) (by exact_mod_cast (show g.t m ≤ 2 * g.factorSeq y k by
      omega))
  rw [div_le_iff₀ (by linarith)] at h4
  calc Real.log (g.factorSeq y (k + 1)) = g.ratio (m + 1) * Real.log (g.t m) := by
        rw [hm2]; exact g.logEnd_succ_eq hm1
    _ ≤ X * (Real.log 2 + Real.log (g.factorSeq y k)) :=
        mul_le_mul (hN _ (by omega)) h6 (g.logEnd_nonneg m) (by linarith)
    _ ≤ c * Real.log (g.factorSeq y k) := by linarith

/-- [INC-P014, Lemma `lem:thinned`(i)] If `x_ℓ → x`, then `log s_{k+1} / log s_k → x`. -/
lemma tendsto_log_factorSeq_succ_div (hK : 0 < K) {D : ℝ} (hD : 1 ≤ D)
    (hy1 : ∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1))
    (hy : ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ D) {x : ℝ}
    (hx : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto (fun k ↦ Real.log (g.factorSeq y (k + 1)) / Real.log (g.factorSeq y k)) atTop
      (𝓝 x) := by
  have hpos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.log (g.factorSeq y k) :=
    (g.factorThin y hK).logEnd_pos hk
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually_const_lt hc)
    filter_upwards [eventually_ge_atTop 1,
      (g.factorSeq_strictMono y hK).tendsto_atTop.eventually_ge_atTop (g.t N)] with k h2 h3
    obtain ⟨m, hm1, hm2, hm3, -⟩ := exists_t_factorSeq_succ g y hK h2
    have h5 : N ≤ m := g.strictMono.le_iff_le.mp (h3.trans hm3)
    have h6 : Real.log (g.factorSeq y k) ≤ Real.log (g.t m) :=
      Real.log_le_log ((g.factorThin y hK).t_pos h2) (by exact_mod_cast hm3)
    have h7 : Real.log (g.factorSeq y (k + 1)) = g.ratio (m + 1) * Real.log (g.t m) := by
      rw [hm2]; exact g.logEnd_succ_eq hm1
    rw [lt_div_iff₀ (hpos h2), h7]
    calc c * Real.log (g.factorSeq y k) < g.ratio (m + 1) * Real.log (g.factorSeq y k) :=
          mul_lt_mul_of_pos_right (hN _ (by omega)) (hpos h2)
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans (g.one_le_ratio _))
  · obtain ⟨b, hb1, hb2⟩ := exists_between hc
    obtain ⟨b', hb3, hb4⟩ := exists_between hb2
    filter_upwards [eventually_ge_atTop 1, eventually_log_factorSeq_succ_le hK hD hy1 hy
      ((hx.eventually_lt_const hb1).mono fun _ h ↦ h.le) hb3] with k h1 h2
    exact ((div_le_iff₀ (hpos h1)).mpr h2).trans_lt hb4

end Thinned

end Incognita.P014
