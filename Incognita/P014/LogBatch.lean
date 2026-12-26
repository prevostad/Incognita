/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Approach
public import Incognita.P014.AllGridsLower
public import Incognita.P014.AllGridsUpper

/-! # P014, `cor:logbatch`: one short batch between long ones

* `sharingValue_le_mul_add`: the value of a program with one constraint is Lipschitz, up to a
  scaling.
* `exists_ratio_logBatchGrid_le`: the ratios of the grid are bounded.
* `tendsto_benchmark_logBatchGrid`: `Γ_ℓ(ϑ) / log u_n → v(ν)` at `t_ℓ = u_n`, for a window
  `ϑ_ℓ ≤ 1 + log t_ℓ`.
* `logbatch`: Corollary `cor:logbatch`, the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

/-- [INC-P014, proof of Corollary `cor:logbatch`, "the function `G` is Lipschitz"] If the data of a
program with one constraint are at most those of a second program increased by `τ`, all multiplied
by `L`, then so is its value, with `2 τ ∑ w_a` in the place of `τ`. -/
lemma sharingValue_le_mul_add {α : Type*} {S : Finset α} {w lo m lo' m' : α → ℝ} {D D' L τ : ℝ}
    (hw : ∀ a ∈ S, 0 < w a) (hlo : ∀ a ∈ S, 0 ≤ lo a) (hlo' : ∀ a ∈ S, 0 ≤ lo' a) (hD : 0 ≤ D)
    (hD' : 0 ≤ D') (hL : 0 ≤ L) (hτ : 0 ≤ τ) (h1 : ∀ a ∈ S, lo' a ≤ L * (lo a + τ))
    (h2 : ∀ a ∈ S, m' a ≤ L * (m a + τ)) (h3 : L * (D - τ) ≤ D') :
    sharingValue S w lo' (fun (_ : Unit) ↦ m') (fun _ ↦ D') ≤
      L * (sharingValue S w lo (fun (_ : Unit) ↦ m) (fun _ ↦ D) + 2 * τ * ∑ a ∈ S, w a) := by
  classical
  obtain ⟨κ, ⟨hκ, hκ'⟩, hval⟩ := (isLeast_sharingValue (S := S) (w := w) (lo := lo)
    (m := fun (_ : Unit) ↦ m) (D := fun _ ↦ D) hw hlo ⟨fun a ↦ max (lo a) (m a),
      fun a _ ↦ le_max_left _ _, fun _ ↦ (Finset.sum_nonpos fun a _ ↦
        max_le (sub_nonpos.2 (le_max_right _ _)) le_rfl).trans hD⟩).1
  replace hκ' := hκ' ()
  have hmem : (fun a ↦ L * (κ a + 2 * τ)) ∈
      sharingSet S lo' (fun (_ : Unit) ↦ m') (fun _ ↦ D') := by
    refine ⟨fun a ha ↦ (h1 a ha).trans (mul_le_mul_of_nonneg_left (by linarith [hκ a ha]) hL),
      fun _ ↦ ?_⟩
    have h4 (a : α) (ha : a ∈ S) : max (m' a - L * (κ a + 2 * τ)) 0 ≤
        L * max (m a - κ a - τ) 0 := by
      refine max_le ?_ (mul_nonneg hL (le_max_right _ _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hL)
      linarith [h2 a ha]
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum]
    by_cases h5 : ∃ a ∈ S, 0 < m a - κ a - τ
    · -- the sum decreases by at least `τ`
      obtain ⟨b, hb, hb'⟩ := h5
      refine (mul_le_mul_of_nonneg_left ?_ hL).trans h3
      have h6 : ∑ a ∈ S, max (m a - κ a - τ) 0 + τ ≤ ∑ a ∈ S, max (m a - κ a) 0 := by
        rw [← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase _ _ hb, max_eq_left hb'.le,
          max_eq_left (by linarith : 0 ≤ m b - κ b)]
        have h7 : ∑ a ∈ S.erase b, max (m a - κ a - τ) 0 ≤ ∑ a ∈ S.erase b, max (m a - κ a) 0 :=
          Finset.sum_le_sum fun a _ ↦ max_le_max (by linarith) le_rfl
        linarith
      linarith
    · push Not at h5
      rw [Finset.sum_eq_zero fun a ha ↦ max_eq_right (h5 a ha), mul_zero]
      exact hD'
  refine ((isLeast_sharingValue hw hlo' ⟨_, hmem⟩).2 ⟨_, hmem, rfl⟩).trans_eq ?_
  rw [← hval, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

section Grid

variable {K : ℕ} {g : Grid K} {c x : ℝ} {m : ℕ → ℕ}

/-- The rank of `u_n` is at least `n`. -/
lemma le_rank_logBatchGrid (hm : m 1 = 1) (hblock : ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n) {n : ℕ}
    (hn : 1 ≤ n) : n ≤ m n := by
  induction n, hn using Nat.le_induction with
  | base => exact hm.ge
  | succ n hn ih => rw [hblock n hn]; omega

/-- Every rank `ℓ ≥ 1` is in a block. -/
lemma exists_block_logBatchGrid (hm : m 1 = 1)
    (hblock : ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ n, 1 ≤ n ∧ ∃ i < n + 3, ℓ = m n + i := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact ⟨1, le_rfl, 0, by omega, by omega⟩
  | succ ℓ hℓ ih =>
    obtain ⟨n, hn, i, hi, rfl⟩ := ih
    by_cases h : i + 1 < n + 3
    · exact ⟨n, hn, i + 1, h, by omega⟩
    · exact ⟨n + 1, by omega, 0, by omega, by rw [hblock n hn]; omega⟩

/-- The short batch: `v = u + ⌈c log u⌉ ≤ (c + 2) u`. -/
lemma add_ceil_mul_log_le (hc : 0 < c) {u : ℕ} (hu : 2 ≤ u) :
    ((u + ⌈c * Real.log u⌉₊ : ℕ) : ℝ) ≤ (c + 2) * u := by
  have h1 : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
  have h2 := (Nat.ceil_lt_add_one (mul_nonneg hc.le (Real.log_natCast_nonneg u))).le
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_self (zero_le_one.trans h1)) hc.le
  push_cast
  linarith

/-- [INC-P014, proof of Corollary `cor:logbatch`] "The ratios of `g` are bounded." -/
lemma exists_ratio_logBatchGrid_le (hc : 0 < c) (hx : 1 < x) (hm : m 1 = 1)
    (hblock : ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n ∧
      g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
      g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
      g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊ ∧
      ∀ i < n, g.t (m n + 4 + i) = 2 * g.t (m n + 3 + i)) :
    ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 ≤ Real.log (c + 2) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  refine ⟨Real.log (c + 2) / Real.log 2 + x + 1, eventually_atTop.2 ⟨2, fun ℓ hℓ ↦ ?_⟩⟩
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
  have hL := g.logEnd_pos (show 1 ≤ ℓ by omega)
  have hL2 := g.log_two_le_logEnd (show 1 ≤ ℓ by omega)
  rw [g.ratio_of_two_le hℓ, Nat.add_sub_cancel, div_le_iff₀ hL]
  -- a factor `M` of the end adds `log M / log 2` to the ratio
  have hmul {M : ℝ} (hM : 1 ≤ M) (h : (g.t (ℓ + 1) : ℝ) ≤ M * g.t ℓ) :
      g.logEnd (ℓ + 1) ≤ (Real.log M / Real.log 2 + 1) * g.logEnd ℓ := by
    have h1 := Real.log_le_log (g.t_pos (by omega)) h
    rw [Real.log_mul (by linarith) (g.t_pos (by omega)).ne'] at h1
    have h2 : Real.log M ≤ Real.log M / Real.log 2 * g.logEnd ℓ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hL2 (Real.log_nonneg hM)
    change g.logEnd (ℓ + 1) ≤ _ + g.logEnd ℓ at h1
    linarith
  have hpow (h : g.t (ℓ + 1) = ⌈(g.t ℓ : ℝ) ^ x⌉₊) : g.logEnd (ℓ + 1) ≤ (x + 1) * g.logEnd ℓ := by
    have h1 := (P011.ceil_rpow_bounds (g.two_le_t (show 1 ≤ ℓ by omega)) hx).2.2
    rw [← h] at h1
    refine (div_le_iff₀ hL).1 (h1.trans (add_le_add_right ?_ x))
    exact (div_le_one hL).2 hL2
  obtain ⟨n, hn, i, hi, rfl⟩ := exists_block_logBatchGrid hm (fun n hn ↦ (hblock n hn).1)
    (show 1 ≤ ℓ by omega)
  obtain ⟨-, b1, b2, b3, b4⟩ := hblock n hn
  have hle {y : ℝ} (h : g.logEnd (m n + i + 1) ≤ y * g.logEnd (m n + i))
      (hy : y ≤ Real.log (c + 2) / Real.log 2 + x + 1) :=
    h.trans (mul_le_mul_of_nonneg_right hy hL.le)
  match i, hi with
  | 0, _ => exact hle (hmul (M := c + 2) (by linarith) (by
      rw [add_zero, b1]
      exact add_ceil_mul_log_le hc (g.two_le_t (by omega)))) (by linarith)
  | 1, _ => exact hle (hpow b2) (by linarith)
  | 2, _ => exact hle (hpow b3) (by linarith)
  | i + 3, hi => exact hle (hmul (M := 2) one_le_two (by
      have := b4 i (by omega)
      rw [show m n + (i + 3) + 1 = m n + 4 + i by omega, this,
        show m n + (i + 3) = m n + 3 + i by omega]
      push_cast
      exact le_rfl)) (by rw [div_self hlog2.ne']; linarith)

/-- For `x > 1` and `v` large, `v + (1 + log v) log v < v ^ x` and `2 v < v ^ x`. -/
lemma eventually_add_log_lt_rpow (hx : 1 < x) :
    ∀ᶠ v : ℝ in atTop, v + (1 + Real.log v) * Real.log v < v ^ x ∧ 2 * v < v ^ x := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hx)).eventually_gt_atTop 3,
    Real.isLittleO_log_id_atTop.def one_pos,
    (Real.isLittleO_pow_log_id_atTop (n := 2)).def one_pos, eventually_gt_atTop 0]
    with v h1 h2 h3 h4
  rw [id_eq, Real.norm_of_nonneg h4.le, one_mul] at h2 h3
  have h5 := (le_abs_self _).trans h2
  have h6 := (le_abs_self _).trans h3
  have h7 : v ^ x = v ^ (x - 1) * v := by
    rw [← Real.rpow_add_one h4.ne', sub_add_cancel]
  have h8 := mul_lt_mul_of_pos_right h1 h4
  rw [h7]
  constructor <;> nlinarith

end Grid

section Benchmark

variable {α : Type*} [Fintype α] [MeasurableSpace α] {g : Grid (Fintype.card α)} {c x : ℝ}
  {m : ℕ → ℕ}

/-- [INC-P014, proof of Corollary `cor:logbatch`] At `t_ℓ = u_n`, only the constraints of the ranks
`ℓ` and `ℓ + 1` matter: for `n` large, `Γ_ℓ(ϑ)` is the value of the program with
`κ_a ≥ log w_n / 𝒦_a`, `log ⌈w_n ^ x⌉ / 𝒦_a` at the next end and `⌈c log u_n⌉` rounds. -/
lemma eventually_benchmark_logBatchGrid_eq (hK : 2 ≤ Fintype.card α) (hx : 1 < x)
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (hmt : Tendsto m atTop atTop)
    (hblock : ∀ n, 1 ≤ n →
      g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
      g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
      g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊)
    {θ : ℕ → ℝ} (hθ : g.IsWindow θ) (hθ1 : ∀ ℓ, 1 ≤ ℓ → θ ℓ ≤ 1 + Real.log (g.t ℓ))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
    ∀ᶠ n in atTop, benchmark g ν θ (m n) =
      sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
        (fun a ↦ Real.log (g.t (m n + 2)) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
        (fun (_ : Unit) a ↦ Real.log (g.t (m n + 3)) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
        (fun _ ↦ (⌈c * Real.log (g.t (m n))⌉₊ : ℝ)) := by
  obtain ⟨-, -, -, hlast⟩ := benchmark_properties hK g hratio ν hν hsub hθ
  have ht (i : ℕ) : Tendsto (fun n ↦ (g.t (m n + i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (g.strictMono.tendsto_atTop.comp
      ((tendsto_add_atTop_nat i).comp hmt))
  filter_upwards [hmt.eventually hlast, (ht 1).eventually (eventually_add_log_lt_rpow hx),
    (ht 2).eventually (eventually_add_log_lt_rpow hx), eventually_ge_atTop 1]
    with n h1 h2 h3 hn
  obtain ⟨b1, b2, b3⟩ := hblock n hn
  set d : α → ℝ := fun a ↦ (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  set S := Finset.univ.filter fun a ↦ 0 < gap ν a
  have hS {a : α} (ha : a ∈ S) : 0 < gap ν a := (Finset.mem_filter.1 ha).2
  have hle2 : (g.t (m n + 1) : ℝ) ^ x ≤ g.t (m n + 2) := b2 ▸ Nat.le_ceil _
  have hle3 : (g.t (m n + 2) : ℝ) ^ x ≤ g.t (m n + 3) := b3 ▸ Nat.le_ceil _
  -- the windows that start at `v_n` and at `w_n` contain no other end
  have hwin (i : ℕ) (h : (g.t (m n + i + 1) : ℝ) + (1 + Real.log (g.t (m n + i + 1))) *
      Real.log (g.t (m n + i + 1)) < g.t (m n + i + 2)) :
      g.windowLevel θ (m n + i) = Real.log (g.t (m n + i + 2)) := by
    refine g.windowLevel_eq_log_t_add_two (hθ.pos _ (by omega)).le (lt_of_le_of_lt ?_ h)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hθ1 _ (by omega))
      (g.logEnd_nonneg _)) _
  have w1 : g.windowLevel θ (m n) = Real.log (g.t (m n + 2)) := hwin 0 (h2.1.trans_le hle2)
  have w2 : g.windowLevel θ (m n + 1) = Real.log (g.t (m n + 3)) := hwin 1 (h3.1.trans_le hle3)
  have hD : (g.t (m n + 1) : ℝ) - g.t (m n) = ⌈c * Real.log (g.t (m n))⌉₊ := by
    rw [b1]
    push_cast
    ring
  have hset : sharingSet S 0 (fun (j : Set.Ici (m n)) a ↦ g.windowLevel θ j / d a)
      (fun j ↦ (g.t j : ℝ) - g.t (m n)) =
      sharingSet S (fun a ↦ Real.log (g.t (m n + 2)) / d a)
        (fun (_ : Unit) a ↦ Real.log (g.t (m n + 3)) / d a)
        (fun _ ↦ (⌈c * Real.log (g.t (m n))⌉₊ : ℝ)) := by
    ext κ
    constructor
    · rintro ⟨-, hκ⟩
      refine ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩
      · have h4 := (Finset.single_le_sum (f := fun a ↦ max (g.windowLevel θ (m n) / d a - κ a) 0)
          (fun _ _ ↦ le_max_right _ _) ha).trans (hκ ⟨m n, Set.self_mem_Ici⟩)
        have h5 := (le_max_left _ _).trans h4
        simp only [w1] at h5
        linarith
      · have h4 := hκ ⟨m n + 1, Set.mem_Ici.2 (Nat.le_succ _)⟩
        simp only [w2, hD] at h4
        exact h4
    · rintro ⟨hκ, hκ'⟩
      have h0 (a : α) (ha : a ∈ S) : 0 ≤ κ a :=
        (div_nonneg (g.logEnd_nonneg (m n + 2)) ENNReal.toReal_nonneg).trans (hκ a ha)
      refine ⟨h0, fun ⟨j, hj⟩ ↦ ?_⟩
      rcases (show m n = j ∨ m n + 1 = j ∨ m n + 2 ≤ j by
        have : m n ≤ j := hj; omega) with rfl | rfl | h4
      · simp only [w1, sub_self]
        exact Finset.sum_nonpos fun a ha ↦ max_le (sub_nonpos.2 (hκ a ha)) le_rfl
      · simp only [w2, hD]
        exact hκ' ()
      · refine h1 κ (fun a ha ↦ h0 a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)) j hj ?_
        have h5 := g.t_le_t h4
        have h6 := g.t_le_t (Nat.le_succ (m n))
        have h7 : (2 : ℝ) * g.t (m n) ≤ g.t j := by linarith [h2.2]
        exact_mod_cast h7
  unfold benchmark sharingValue
  exact congrArg (fun s ↦ sInf ((fun κ : α → ℝ ↦ ∑ a ∈ S, gap ν a * κ a) '' s)) hset

/-- [INC-P014, proof of Corollary `cor:logbatch`] `Γ_ℓ(ϑ) / log u_n → v(ν)` at `t_ℓ = u_n`, for a
window with `ϑ_ℓ ≤ 1 + log t_ℓ`. -/
lemma tendsto_benchmark_logBatchGrid (hK : 2 ≤ Fintype.card α) (hc : 0 < c) (hx : 1 < x)
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (hmt : Tendsto m atTop atTop)
    (hblock : ∀ n, 1 ≤ n →
      g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
      g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
      g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊)
    {θ : ℕ → ℝ} (hθ : g.IsWindow θ) (hθ1 : ∀ ℓ, 1 ≤ ℓ → θ ℓ ≤ 1 + Real.log (g.t ℓ))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
    Tendsto (fun n ↦ benchmark g ν θ (m n) / Real.log (g.t (m n))) atTop
      (𝓝 (sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
        (fun a ↦ x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
        (fun (_ : Unit) a ↦
          x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
        (fun _ ↦ c))) := by
  have hL : Tendsto (fun n ↦ Real.log (g.t (m n))) atTop atTop := g.tendsto_logEnd_atTop.comp hmt
  have hm1 := (tendsto_add_atTop_nat 1).comp hmt
  have hm2 := (tendsto_add_atTop_nat 2).comp hmt
  -- the three limits
  have l0 : Tendsto (fun n ↦ (⌈c * Real.log (g.t (m n))⌉₊ : ℝ) / Real.log (g.t (m n))) atTop
      (𝓝 c) := (tendsto_nat_ceil_mul_div_atTop hc.le).comp hL
  have l1 : Tendsto (fun n ↦ Real.log (g.t (m n + 1)) / Real.log (g.t (m n))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ Real.log (c + 2) / Real.log (g.t (m n)) + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop hL).add_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_ <;>
      filter_upwards [hL.eventually_gt_atTop 0, hmt.eventually_ge_atTop 1, eventually_ge_atTop 1]
        with n h1 h2 h3
    · exact (one_le_div h1).2 (g.logEnd_monotone (Nat.le_succ _))
    · rw [div_add_one h1.ne', ← Real.log_mul (by linarith) (g.t_pos h2).ne']
      refine div_le_div_of_nonneg_right (Real.log_le_log (g.t_pos (by omega)) ?_) h1.le
      rw [(hblock n h3).1]
      exact add_ceil_mul_log_le hc (g.two_le_t h2)
  have l2 : Tendsto (fun n ↦ Real.log (g.t (m n + 2)) / Real.log (g.t (m n))) atTop (𝓝 x) := by
    have h := ((P011.tendsto_log_ceil_rpow_div g hx).comp hm1).mul l1
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n h1
    simp only [Function.comp_apply]
    rw [← (hblock n h1).2.1]
    exact div_mul_div_cancel₀ (g.logEnd_pos (by omega : 1 ≤ m n + 1)).ne'
  have l3 : Tendsto (fun n ↦ Real.log (g.t (m n + 3)) / Real.log (g.t (m n))) atTop
      (𝓝 (x ^ 2)) := by
    have h := ((P011.tendsto_log_ceil_rpow_div g hx).comp hm2).mul l2
    rw [← sq] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n h1
    simp only [Function.comp_apply]
    rw [← (hblock n h1).2.2]
    exact div_mul_div_cancel₀ (g.logEnd_pos (by omega : 1 ≤ m n + 2)).ne'
  set d : α → ℝ := fun a ↦ (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  set S := Finset.univ.filter fun a ↦ 0 < gap ν a
  have hS (a : α) (ha : a ∈ S) : 0 < gap ν a := (Finset.mem_filter.1 ha).2
  have hd (a : α) : 0 ≤ d a := ENNReal.toReal_nonneg
  set B := ∑ a ∈ S, gap ν a
  have hB : 0 ≤ B := Finset.sum_nonneg fun a ha ↦ (hS a ha).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  set τ := ε / (2 * (B + 1))
  have hτ : 0 < τ := by positivity
  have hτB : 2 * τ * B < ε := by
    have h1 : 2 * τ * (B + 1) = ε := by simp only [τ]; field_simp
    linarith
  -- a limit of the data, divided by `d a`, for all the arms at once
  have hdata {f : ℕ → ℝ} {y : ℝ} (h : Tendsto f atTop (𝓝 y)) :
      ∀ᶠ n in atTop, ∀ a ∈ S, |f n / d a - y / d a| ≤ τ :=
    (Finset.eventually_all S).2 fun a _ ↦ ((Metric.tendsto_nhds.1 (h.div_const (d a))) τ hτ).mono
      fun n h ↦ (Real.dist_eq _ _ ▸ h).le
  filter_upwards [eventually_benchmark_logBatchGrid_eq hK hx hratio hmt hblock hθ hθ1 hν hsub,
    hdata l2, hdata l3, (Metric.tendsto_nhds.1 l0) τ hτ, hL.eventually_gt_atTop 0]
    with n h1 h2 h3 h4 h5
  rw [Real.dist_eq] at h4 ⊢
  rw [h1]
  set L := Real.log (g.t (m n))
  have e (z y : ℝ) : L * (z / L / y) = z / y := by field_simp
  have e' (z y : ℝ) : 1 / L * (z / y + τ * L) = z / L / y + τ := by field_simp
  have hz (i : ℕ) (a : α) : 0 ≤ Real.log (g.t (m n + i)) / d a :=
    div_nonneg (g.logEnd_nonneg _) (hd a)
  have hx0 (a : α) : 0 ≤ x / d a := div_nonneg (by linarith) (hd a)
  have hceil : L * ((⌈c * L⌉₊ : ℝ) / L) = ⌈c * L⌉₊ := mul_div_cancel₀ _ h5.ne'
  obtain ⟨h6, h7⟩ := abs_lt.1 h4
  have up := sharingValue_le_mul_add (w := gap ν) (S := S) (lo := fun a ↦ x / d a)
    (m := fun a ↦ x ^ 2 / d a) (D := c) (D' := ⌈c * L⌉₊) (L := L) (τ := τ) hS (fun a _ ↦ hx0 a)
    (fun a _ ↦ hz 2 a) hc.le (Nat.cast_nonneg _) h5.le hτ.le
    (fun a ha ↦ by
      rw [← e (Real.log (g.t (m n + 2)))]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (h2 a ha)).2]) h5.le)
    (m' := fun a ↦ Real.log (g.t (m n + 3)) / d a)
    (fun a ha ↦ by
      rw [← e (Real.log (g.t (m n + 3)))]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (h3 a ha)).2]) h5.le)
    (by
      rw [← hceil]
      exact mul_le_mul_of_nonneg_left (by linarith) h5.le)
  have low := sharingValue_le_mul_add (w := gap ν) (S := S) (lo' := fun a ↦ x / d a)
    (m' := fun a ↦ x ^ 2 / d a) (D' := c) (D := ⌈c * L⌉₊) (L := 1 / L) (τ := τ * L) hS
    (fun a _ ↦ hz 2 a) (fun a _ ↦ hx0 a) (Nat.cast_nonneg _) hc.le (by positivity) (by positivity)
    (fun a ha ↦ by
      rw [e']
      linarith [(abs_le.1 (h2 a ha)).1])
    (m := fun a ↦ Real.log (g.t (m n + 3)) / d a)
    (fun a ha ↦ by
      rw [e']
      linarith [(abs_le.1 (h3 a ha)).1])
    (by
      rw [show 1 / L * ((⌈c * L⌉₊ : ℝ) - τ * L) = (⌈c * L⌉₊ : ℝ) / L - τ by field_simp]
      linarith)
  rw [← div_le_iff₀' h5] at up
  rw [one_div_mul_eq_div, add_div, show 2 * (τ * L) * B / L = 2 * τ * B by field_simp] at low
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end Benchmark

/-- **One short batch between long ones** [INC-P014, Corollary `cor:logbatch`]: the paper's proof,
from `allgrids_lower` with the window `1` and `allgrids_upper` with the window `log t_ℓ`. The value
of `u_1` is not used. -/
@[nolint unusedArguments]
theorem logbatch {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {c x : ℝ} (hc : 0 < c) (hx : 1 < x) (g : Grid (Fintype.card α))
    {m : ℕ → ℕ} (hm : m 1 = 1) (_hu : g.t 1 = max (Fintype.card α) 8)
    (hblock : ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n ∧
      g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
      g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
      g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊ ∧
      ∀ i < n, g.t (m n + 4 + i) = 2 * g.t (m n + 3 + i)) :
    (∀ alg : Algorithm Unit α ℝ, IsBatched alg g → IsConsistentAtBatchEnds alg g (unitBandits α) →
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
        ∀ c' < sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
            (fun a ↦ x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (fun (_ : Unit) a ↦
              x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (fun _ ↦ c),
          ∀ᶠ n in atTop, c' < (∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t (m n)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (m n))) ∧
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧ IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) ∧
        ((∃ a : α, 0 < gap ν a) →
          Tendsto (fun n ↦ (∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t (m n)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (m n))) atTop
            (nhds (sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
              (fun a ↦ x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
              (fun (_ : Unit) a ↦
                x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
              (fun _ ↦ c)))) := by
  have hratio := exists_ratio_logBatchGrid_le hc hx hm hblock
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono
    fun n hn ↦ le_rank_logBatchGrid hm (fun n hn ↦ (hblock n hn).1) hn) tendsto_id
  let v : Kernel α ℝ → ℝ := fun ν ↦ sharingValue (Finset.univ.filter fun a ↦ 0 < gap ν a) (gap ν)
    (fun a ↦ x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
    (fun (_ : Unit) a ↦
      x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal) (fun _ ↦ c)
  have hlim {θ : ℕ → ℝ} (hθ : g.IsWindow θ) (hθ1 : ∀ ℓ, 1 ≤ ℓ → θ ℓ ≤ 1 + Real.log (g.t ℓ))
      {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
      Tendsto (fun n ↦ benchmark g ν θ (m n) / Real.log (g.t (m n))) atTop (𝓝 (v ν)) :=
    tendsto_benchmark_logBatchGrid hK hc hx hratio hmt (fun n hn ↦ ⟨(hblock n hn).2.1,
      (hblock n hn).2.2.1, (hblock n hn).2.2.2.1⟩) hθ hθ1 hν hsub
  have hbpos {θ : ℕ → ℝ} (hθ : g.IsWindow θ) {ν : Kernel α ℝ} [IsMarkovKernel ν]
      (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) : ∃ s : ℝ, 0 < s ∧
        ∀ ℓ, 1 ≤ ℓ → s * Real.log (g.t ℓ) ≤ benchmark g ν θ ℓ := by
    obtain ⟨-, h, -, -⟩ := benchmark_properties hK g hratio ν hν hsub hθ
    refine ⟨_, ?_, fun ℓ hℓ ↦ (h ℓ hℓ).2⟩
    obtain ⟨a, ha⟩ := hsub
    exact Finset.sum_pos (fun b hb ↦ div_pos (Finset.mem_filter.1 hb).2
      (P000.toReal_dInf_pos hν (Finset.mem_filter.1 hb).2))
      ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
  have hlogpos : ∀ᶠ n in atTop, 0 < Real.log (g.t (m n)) :=
    (g.tendsto_logEnd_atTop.comp hmt).eventually_gt_atTop 0
  -- the lower bound, with the constant window `1`
  have hlow (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
      (hcons : IsConsistentAtBatchEnds alg g (unitBandits α)) (ν : Kernel α ℝ) [IsMarkovKernel ν]
      (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a)
      (hreg : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) :
      ∀ c' < v ν, ∀ᶠ n in atTop, c' < (∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t (m n)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (m n)) := by
    have h1 := allgrids_lower hK g hratio alg hb hcons ν hν hsub hreg one_pos
    have h2 := hlim (g.isWindow_const one_pos)
      (fun ℓ _ ↦ le_add_of_nonneg_right (g.logEnd_nonneg ℓ)) hν hsub
    obtain ⟨s, hs, hs'⟩ := hbpos (g.isWindow_const one_pos) hν hsub
    have hv : 0 < v ν := hs.trans_le (ge_of_tendsto h2 (by
      filter_upwards [hlogpos, hmt.eventually_ge_atTop 1] with n h3 h4
      exact (le_div_iff₀ h3).2 (hs' _ h4)))
    intro c' hc'
    obtain ⟨q, hq1, hq2⟩ := exists_between ((div_lt_one hv).2 (max_lt hc' hv))
    have hq : c' < q * v ν :=(le_max_left _ _).trans_lt ((div_lt_iff₀ hv).1 hq1)
    filter_upwards [hmt.eventually (h1 q hq2), (tendsto_order.1 (h2.const_mul q)).1 c' hq, hlogpos,
      hmt.eventually_ge_atTop 1] with n h3 h4 h5 h6
    have h7 := (mul_pos hs h5).trans_le (hs' _ h6)
    refine h4.trans ?_
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right ((lt_div_iff₀ h7).1 h3) h5
  refine ⟨fun alg hb hcons ν _ hν hsub hreg ↦ hlow alg hb hcons ν hν hsub hreg, ?_⟩
  -- the learner, with the window `log t_ℓ`
  obtain ⟨alg, hb, hcons, hup⟩ := allgrids_upper hK g hratio g.isWindow_logEnd
    g.tendsto_logEnd_atTop
  refine ⟨alg, hb, hcons, fun ν _ hν ↦ ?_⟩
  by_cases hsub : ∃ a : α, 0 < gap ν a
  swap
  · refine ⟨⟨0, Eventually.of_forall fun ℓ ↦ ?_⟩, fun h ↦ absurd h hsub⟩
    push Not at hsub
    rw [zero_mul]
    exact Finset.sum_nonpos fun a _ ↦ by simp [le_antisymm (hsub a) gap_nonneg]
  obtain ⟨s, hs, hs'⟩ := hbpos g.isWindow_logEnd hν hsub
  have hreg : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ b, gap ν b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ) := by
    obtain ⟨-, -, ⟨C, hC⟩, -⟩ := benchmark_properties hK g hratio ν hν hsub g.isWindow_logEnd
    refine ⟨2 * C, ?_⟩
    filter_upwards [hup ν hν hsub 2 one_lt_two, hC, eventually_ge_atTop 1] with ℓ h1 h2 h3
    rw [div_lt_iff₀ ((mul_pos hs (g.logEnd_pos h3)).trans_le (hs' ℓ h3))] at h1
    linarith
  refine ⟨hreg, fun _ ↦ tendsto_order.2 ⟨hlow alg hb hcons ν hν hsub hreg, fun c' hc' ↦ ?_⟩⟩
  have h2 := hlim g.isWindow_logEnd (fun ℓ _ ↦ le_add_of_nonneg_left zero_le_one) hν hsub
  -- `q > 1` with `q v(ν) < c'`
  obtain ⟨q, hq1, hq⟩ : ∃ q > (1 : ℝ), q * v ν < c' := by
    have h3 := ((continuous_mul_const (v ν)).tendsto 1).eventually_lt_const
      (by rw [one_mul]; exact hc')
    exact ((eventually_mem_nhdsWithin (s := Set.Ioi 1)).and
      (h3.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [hmt.eventually (hup ν hν hsub q hq1),
    (tendsto_order.1 (h2.const_mul q)).2 c' hq, hlogpos, hmt.eventually_ge_atTop 1]
    with n h3 h4 h5 h6
  have h7 := (mul_pos hs h5).trans_le (hs' _ h6)
  refine lt_trans ?_ h4
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right ((div_lt_iff₀ h7).1 h3) h5

end Incognita.P014
