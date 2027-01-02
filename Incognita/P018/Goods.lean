/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.FractionalBidding
public import Incognita.P018.PurchaseSet

/-! # P018, `lem:goods`: the values of `Γ_d`

The bounds `Γ_d ≤ Γ_{d+1} ≤ e` are in `Incognita.P018.PurchaseSet`.

## Main statements

* `le_priceOfGoods_of_bidding`: the lower bound of online bidding (Step 3 of the paper).
* `exists_pair_purchase`: two horizons cost at most `4/3`, in any dimension (Step 4).
* `priceOfGoods_two_le`: `Γ_2 ≤ 4/3` (Step 5).
* `goods_values` [INC-P018, lem:goods].
* `pair_price` [INC-P018, lem:goods, Step 4]: the price of two horizons. -/

@[expose] public section

open Finset Incognita.TransferBandits

open scoped ENNReal NNReal Pointwise

namespace Incognita.P018

variable {m d : ℕ}

section Lower

/-- [INC-P018, lem:goods, Step 3] The points `p_a = γ^a e_a` on the axes, `a ∈ [d]`, give the lower
bound of online bidding for `Γ_d`. -/
lemma le_priceOfGoods_of_bidding (hd : 1 ≤ d) {γ ι : ℝ} (hγ : 1 < γ) (hι0 : 0 ≤ ι)
    (hι : ∀ n : ℕ, 1 ≤ n → ι * n ≤ γ ^ n) :
    ENNReal.ofReal (d * ι / ((γ - 1) * d + 1)) ≤ priceOfGoods d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hγ0 : 0 < γ := by linarith
  let p : Fin (n + 1) → Fin (n + 1) → ℝ := fun a ↦ Pi.single a (γ ^ ((a : ℕ) + 1))
  have hp0 : 0 ≤ p := fun a ↦ Pi.single_nonneg.2 (by positivity)
  have hsum : ∀ a, ∑ k, p a k = γ ^ ((a : ℕ) + 1) := fun a ↦ by simp [p]
  refine le_trans (le_iInf₂ fun β hβ ↦ ?_) (purchasePrice_le_priceOfGoods hp0 fun a b hab ↦ ?_)
  · obtain ⟨-, z, hz⟩ := hβ
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    refine div_le_of_bidding hd hγ hι (q := fun k a ↦ (γ ^ ((k : ℕ) + 1))⁻¹ * z a k)
      (fun k a ↦ mul_nonneg (by positivity) (nonneg_of_mem_purchaseSet hp0 (hz.mem a) k))
      (fun k a b hab ↦ mul_le_mul_of_nonneg_left (hz.monotone hab k) (by positivity))
      (fun a ↦ ?_) (fun a ↦ ?_) hι0
    · -- the constraint holds for `p_a, …, p_d`, and it is linear with nonnegative coefficients
      let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
        ∑ k ∈ Ici a, (γ ^ ((k : ℕ) + 1))⁻¹ • LinearMap.proj k
      have hL : ∀ x, L x = ∑ k ∈ Ici a, (γ ^ ((k : ℕ) + 1))⁻¹ * x k := fun x ↦ by simp [L]
      have h := purchaseSet_subset (S := {x | 1 ≤ L x}) (p := p) (i := a)
        (convex_halfSpace_ge L.isLinear 1) ?_ (fun j hj ↦ ?_) (hz.mem a)
      · simpa [hL] using h
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_ofPred_eq, map_add] at hx ⊢
        refine hx.trans (le_add_of_nonneg_right ?_)
        rw [hL]
        exact sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (Set.mem_Ici.1 hy k)
      · rw [Set.mem_ofPred_eq, hL, sum_eq_single_of_mem j (mem_Ici.2 hj)
          fun k _ hk ↦ by simp [p, hk]]
        simp only [p, Pi.single_eq_same]
        rw [inv_mul_cancel₀ (by positivity)]
    · have h := hz.sum_le a
      rw [hsum] at h
      refine (sum_congr rfl fun k _ ↦ ?_).trans_le h
      rw [mul_inv_cancel_left₀ (by positivity)]
  · simp only [hsum]
    exact pow_le_pow_right₀ hγ.le (by simpa using hab)

/-- [INC-P018, lem:goods, Step 3] `Γ_d ≥ max {2d / (d + 1), e (1 - 3 / (2 √d))}`. -/
lemma max_le_priceOfGoods (hd : 1 ≤ d) :
    ENNReal.ofReal (max (2 * d / (d + 1)) (Real.exp 1 * (1 - 3 / (2 * √d)))) ≤ priceOfGoods d := by
  rcases max_choice (2 * (d : ℝ) / (d + 1)) (Real.exp 1 * (1 - 3 / (2 * √d))) with h | h <;> rw [h]
  · convert le_priceOfGoods_of_bidding hd (γ := 2) (ι := 2) one_lt_two zero_le_two
      (fun n hn ↦ ?_) using 2
    · ring
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
      rw [pow_succ']
      linarith
  · have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    set s := √(d : ℝ) with hs
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hd0
    have hsd : (d : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hs0 : 0 < s := by linarith
    have hlog0 : 0 ≤ Real.log (1 + 1 / s) := Real.log_nonneg (by simp [hs0.le])
    have hlog : 2 / (2 * s + 1) ≤ Real.log (1 + 1 / s) := by
      refine le_trans (le_of_eq ?_) (Real.le_log_one_add_of_nonneg (x := 1 / s) (by positivity))
      field_simp
      ring
    refine (ENNReal.ofReal_le_ofReal ?_).trans (le_priceOfGoods_of_bidding hd (γ := 1 + 1 / s)
      (ι := Real.exp 1 * Real.log (1 + 1 / s)) (by simp [hs0]) (by positivity) fun n _ ↦ ?_)
    · have h1 : 1 - 3 / (2 * s) ≤ s ^ 2 * (2 / (2 * s + 1)) / (s + 1) := by
        rw [one_sub_div (by positivity), mul_div_assoc', div_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      calc Real.exp 1 * (1 - 3 / (2 * s))
          ≤ Real.exp 1 * (s ^ 2 * (2 / (2 * s + 1)) / (s + 1)) := by gcongr
        _ ≤ Real.exp 1 * (s ^ 2 * Real.log (1 + 1 / s) / (s + 1)) := by gcongr
        _ = d * (Real.exp 1 * Real.log (1 + 1 / s)) / ((1 + 1 / s - 1) * d + 1) := by
            rw [hsd, show (1 + 1 / s - 1) * s ^ 2 + 1 = s + 1 by field_simp; ring]
            ring
    · have h3 : (1 + 1 / s) ^ n = Real.exp (Real.log (1 + 1 / s) * n) := by
        rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by positivity)]
      rw [h3, mul_assoc]
      exact Real.exp_one_mul_le_exp

end Lower

section Two

/-- Between two vectors there is one of each intermediate cost. -/
lemma exists_between_sum_eq {z z' : Fin d → ℝ} (h : z ≤ z') {s : ℝ} (h1 : ∑ k, z k ≤ s)
    (h2 : s ≤ ∑ k, z' k) : ∃ y, z ≤ y ∧ y ≤ z' ∧ ∑ k, y k = s := by
  rcases h1.eq_or_lt with h1 | h1
  · exact ⟨z, le_rfl, h, h1⟩
  have h3 : 0 < ∑ k, z' k - ∑ k, z k := by linarith
  set τ := (s - ∑ k, z k) / (∑ k, z' k - ∑ k, z k) with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith) h3.le
  have hτ1 : τ ≤ 1 := (div_le_one h3).2 (by linarith)
  refine ⟨fun k ↦ z k + τ * (z' k - z k), fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hτ0 (sub_nonneg.2 (h k)))
  · nlinarith [h k]
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hτ, div_mul_cancel₀ _ h3.ne']
    ring

/-- With at least one good, a vector can be increased to any larger cost. -/
lemma exists_ge_sum_eq (hd : 1 ≤ d) (z : Fin d → ℝ) {s : ℝ} (h : ∑ k, z k ≤ s) :
    ∃ y, z ≤ y ∧ ∑ k, y k = s := by
  refine ⟨z + Pi.single ⟨0, hd⟩ (s - ∑ k, z k),
    le_add_of_nonneg_right (Pi.single_nonneg.2 (by linarith)), ?_⟩
  simp [sum_add_distrib]

/-- [INC-P018, lem:goods, Step 4] In any dimension, two horizons cost at most `4/3`: for `i ≤ j`
there are `z ≤ z'` in `P_i` and `P_j` of costs `(4/3) c_i` and `(4/3) c_j`. With
`s = c_i² / (c_i² - c_i c_j + c_j²)`, `z` comes from `(1 - s) p_i + s p_j`, and `z'` from
`p_j + (1 - s) p_i`, which is larger than the maximum of the paper and has the same bound. -/
lemma exists_pair_purchase (hd : 1 ≤ d) {p : Fin m → Fin d → ℝ} (h0 : 0 ≤ p)
    (hp : Monotone fun i ↦ ∑ k, p i k) {i j : Fin m} (hij : i ≤ j) :
    ∃ z ∈ purchaseSet p i, ∃ z' ∈ purchaseSet p j, z ≤ z' ∧
      ∑ k, z k = 4 / 3 * ∑ k, p i k ∧ ∑ k, z' k = 4 / 3 * ∑ k, p j k := by
  have hab : ∑ k, p i k ≤ ∑ k, p j k := hp hij
  have ha0 : 0 ≤ ∑ k, p i k := sum_nonneg fun k _ ↦ h0 i k
  set a := ∑ k, p i k with ha
  set b := ∑ k, p j k with hb
  -- it is enough to have costs at most `(4/3) c_i` and `(4/3) c_j`
  suffices h : ∃ z ∈ purchaseSet p i, ∃ z' ∈ purchaseSet p j, z ≤ z' ∧
      ∑ k, z k ≤ 4 / 3 * a ∧ ∑ k, z' k ≤ 4 / 3 * b by
    obtain ⟨z, hz, z', hz', hzz, h1, h2⟩ := h
    obtain ⟨y', hy', hs'⟩ := exists_ge_sum_eq hd z' h2
    obtain ⟨y, hy, hyy, hs⟩ := exists_between_sum_eq (hzz.trans hy') h1
      (by rw [hs']; linarith)
    exact ⟨y, mem_purchaseSet_of_le hz hy, y', mem_purchaseSet_of_le hz' hy', hyy, hs, hs'⟩
  rcases ha0.eq_or_lt with ha' | ha'
  · have hpi : p i = 0 := by
      ext k
      exact (sum_eq_zero_iff_of_nonneg fun k _ ↦ h0 i k).1 (ha.symm.trans ha'.symm) k (mem_univ k)
    exact ⟨p i, self_mem_purchaseSet p i, p j, self_mem_purchaseSet p j, hpi ▸ h0 j,
      by linarith, by linarith⟩
  have hD : 0 < b ^ 2 - a * b + a ^ 2 := by nlinarith
  set s := a ^ 2 / (b ^ 2 - a * b + a ^ 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hD).2 (by nlinarith)
  have hsD : s * (b ^ 2 - a * b + a ^ 2) = a ^ 2 := div_mul_cancel₀ _ hD.ne'
  -- the two costs, by `(b - 2a)² ≥ 0`
  have h1 : s * (b - a) ≤ a / 3 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [mul_nonneg ha'.le (sq_nonneg (b - 2 * a))]
  have h2 : (1 - s) * a ≤ b / 3 := by
    rw [hs, one_sub_div hD.ne', div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [mul_nonneg (ha'.le.trans hab) (sq_nonneg (b - 2 * a))]
  refine ⟨(1 - s) • p i + s • p j, convex_purchaseSet p i (self_mem_purchaseSet p i)
    (mem_purchaseSet_of_index_le hij) (by linarith) hs0 (by ring), p j + (1 - s) • p i,
    mem_purchaseSet_of_le (self_mem_purchaseSet p j)
      (le_add_of_nonneg_right (smul_nonneg (by linarith) (h0 i))), fun k ↦ ?_, ?_, ?_⟩
  · have h3 : 0 ≤ p j k := h0 j k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, ← ha, ← hb]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, ← ha, ← hb]
    linarith

/-- [INC-P018, lem:goods, Step 5] `Γ_2 ≤ 4/3`: in dimension two, the purchases of `P_i` of cost
`(4/3) c_i` form an interval, and the pairs of horizons decide for all of them. -/
lemma priceOfGoods_two_le : priceOfGoods 2 ≤ 4 / 3 := by
  refine iSup_le fun n ↦ iSup₂_le fun p hp ↦ ?_
  obtain ⟨h0, hp⟩ := hp
  set c : Fin (n + 1) → ℝ := fun i ↦ ∑ k, p i k with hc
  let v : Fin (n + 1) → ℝ → Fin 2 → ℝ := fun i x ↦ ![x, 4 / 3 * c i - x]
  let I : Fin (n + 1) → Set ℝ := fun i ↦ v i ⁻¹' purchaseSet p i
  have hvc : ∀ i, Continuous (v i) := fun i ↦ by
    refine continuous_pi fun k ↦ ?_
    fin_cases k <;> simp only [v] <;> fun_prop
  have hIclosed : ∀ i, IsClosed (I i) := fun i ↦ (isClosed_purchaseSet p i).preimage (hvc i)
  have hIsub : ∀ i, I i ⊆ Set.Icc 0 (4 / 3 * c i) := fun i x hx ↦ by
    have h := nonneg_of_mem_purchaseSet h0 (Set.mem_preimage.1 hx)
    have h1 := h 0
    have h2 := h 1
    simp only [v, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    exact ⟨h1, by linarith⟩
  have hIcomp : ∀ i, IsCompact (I i) := fun i ↦
    isCompact_Icc.of_isClosed_subset (hIclosed i) (hIsub i)
  have hIconv : ∀ i, Convex ℝ (I i) := fun i x hx y hy a b ha hb hab ↦ by
    have h := convex_purchaseSet p i (Set.mem_preimage.1 hx) (Set.mem_preimage.1 hy) ha hb hab
    refine Set.mem_preimage.2 ?_
    convert h using 1
    ext k
    fin_cases k
    · simp [v]
    · simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (-(4 / 3 * c i)) * hab
  -- the pairs of horizons
  have hpair : ∀ i j, i ≤ j → ∃ x ∈ I i, ∃ x' ∈ I j, x ≤ x' ∧ x' ≤ x + 4 / 3 * (c j - c i) := by
    intro i j hij
    obtain ⟨z, hz, z', hz', hzz, h1, h2⟩ := exists_pair_purchase one_le_two h0 hp hij
    rw [Fin.sum_univ_two] at h1 h2
    have hzv : v i (z 0) = z := by
      ext k; fin_cases k
      · simp [v]
      · simp only [v, hc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    have hzv' : v j (z' 0) = z' := by
      ext k; fin_cases k
      · simp [v]
      · simp only [v, hc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    refine ⟨z 0, by rwa [Set.mem_preimage, hzv], z' 0, by rwa [Set.mem_preimage, hzv'], hzz 0, ?_⟩
    have h3 := hzz 1
    simp only [hc]
    linarith
  have hIne : ∀ i, (I i).Nonempty := fun i ↦ by
    obtain ⟨x, hx, -⟩ := hpair i i le_rfl
    exact ⟨x, hx⟩
  let l : Fin (n + 1) → ℝ := fun i ↦ sInf (I i)
  let r : Fin (n + 1) → ℝ := fun i ↦ sSup (I i)
  have hl : ∀ i x, x ∈ I i → l i ≤ x := fun i x hx ↦ csInf_le (hIcomp i).bddBelow hx
  have hr : ∀ i x, x ∈ I i → x ≤ r i := fun i x hx ↦ le_csSup (hIcomp i).bddAbove hx
  let φ : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦ l i - 4 / 3 * max (c i - c j) 0
  have hφr : ∀ i j, φ i j ≤ r j := fun i j ↦ by
    rcases le_total i j with hij | hij
    · obtain ⟨x, hx, x', hx', h1, -⟩ := hpair i j hij
      have h2 : 0 ≤ max (c i - c j) 0 := le_max_right _ _
      simp only [φ]
      linarith [hl i x hx, hr j x' hx']
    · obtain ⟨x, hx, x', hx', -, h1⟩ := hpair j i hij
      have h2 : c i - c j ≤ max (c i - c j) 0 := le_max_left _ _
      simp only [φ]
      linarith [hl i x' hx', hr j x hx]
  let x : Fin (n + 1) → ℝ := fun j ↦ univ.sup' univ_nonempty fun i ↦ φ i j
  have hxI : ∀ j, x j ∈ I j := fun j ↦ by
    refine (hIconv j).ordConnected.out ((hIcomp j).sInf_mem (hIne j))
      ((hIcomp j).sSup_mem (hIne j)) ⟨?_, sup'_le _ _ fun i _ ↦ hφr i j⟩
    refine le_trans (le_of_eq ?_) (le_sup' (fun i ↦ φ i j) (mem_univ j))
    simp [φ, l]
  have hx1 : ∀ i j, i ≤ j → x i ≤ x j := fun i j hij ↦ sup'_mono_fun fun k _ ↦ by
    have h1 : c i ≤ c j := hp hij
    have h2 : max (c k - c j) 0 ≤ max (c k - c i) 0 := max_le_max_right _ (by linarith)
    simp only [φ]
    linarith
  have hx2 : ∀ i j, i ≤ j → x j ≤ x i + 4 / 3 * (c j - c i) := fun i j hij ↦
    sup'_le _ _ fun k _ ↦ by
      have h1 : c i ≤ c j := hp hij
      have h2 : max (c k - c i) 0 ≤ max (c k - c j) 0 + (c j - c i) :=
        max_le (by linarith [le_max_left (c k - c j) 0]) (by linarith [le_max_right (c k - c j) 0])
      have h3 := le_sup' (fun i' ↦ φ i' i) (mem_univ k)
      simp only [φ, x] at h3 ⊢
      linarith
  refine (iInf₂_le (4 / 3 : ℝ≥0) ⟨by rw [le_div_iff₀] <;> norm_num, fun j ↦ v j (x j),
    fun i j hij k ↦ ?_, hxI, fun j ↦ ?_⟩).trans_eq (by simp [ENNReal.coe_div])
  · fin_cases k
    · simpa [v] using hx1 i j hij
    · simp only [v, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hx2 i j hij]
  · rw [Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc]
    push_cast
    linarith

end Two

/-- [INC-P018, Lemma `lem:goods`; Theorem `thm:price`(iii)] `Γ_1 = 1`, `Γ_2 = 4/3`, and `Γ_d` is
nondecreasing in `d`, with `max {2d / (d + 1), e (1 - 3 / (2 √d))} ≤ Γ_d ≤ e` for every `d ≥ 1`. -/
theorem goods_values : priceOfGoods 1 = 1 ∧ priceOfGoods 2 = 4 / 3 ∧
    ∀ d : ℕ, 1 ≤ d → priceOfGoods d ≤ priceOfGoods (d + 1) ∧
      ENNReal.ofReal (max (2 * d / (d + 1)) (Real.exp 1 * (1 - 3 / (2 * √d)))) ≤ priceOfGoods d ∧
      priceOfGoods d ≤ ENNReal.ofReal (Real.exp 1) := by
  refine ⟨priceOfGoods_one, le_antisymm priceOfGoods_two_le ?_, fun d hd ↦
    ⟨priceOfGoods_le_succ d, max_le_priceOfGoods hd, priceOfGoods_le_exp d⟩⟩
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans
    (max_le_priceOfGoods one_le_two))
  rw [show 2 * ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1) = 4 / 3 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- [INC-P018, Lemma `lem:goods`, Step 4 of its proof, and the sentence "A pair never costs more
than `4/3`, in any dimension" of the open question on the price for four arms] Let `d ≥ 1` and
`p_1, p_2 ∈ [0, ∞)^d` with `|p_1|_1 ≤ |p_2|_1`. Then `Γ(p_1, p_2) ≤ 4/3`: there are `z_1 ≤ z_2`,
coordinatewise, with `z_i ∈ P_i` and `|z_i|_1 ≤ (4/3) |p_i|_1`.

Form: the horizons are numbered from 0, so `p_1` and `p_2` are `p 0` and `p 1`. The price is an
infimum in `[0, ∞]`, so the path is a claim of its own. Step 4 is about two points `p_i`, `p_j` of a
longer family: this is the pair `(p_i, p_j)`, whose sets are contained in those of the family. -/
theorem pair_price {d : ℕ} (hd : 1 ≤ d) {p : Fin 2 → Fin d → ℝ} (h0 : 0 ≤ p)
    (hp : ∑ k, p 0 k ≤ ∑ k, p 1 k) :
    purchasePrice p ≤ 4 / 3 ∧ ∃ z, IsPurchasePath p (4 / 3) z := by
  have hm : Monotone fun i ↦ ∑ k, p i k := Fin.monotone_iff_le_succ.2 fun i ↦ by
    simpa [Subsingleton.elim i 0] using hp
  obtain ⟨z, hz, z', hz', hzz, h1, h2⟩ := exists_pair_purchase hd h0 hm (Fin.zero_le 1)
  have hpath : IsPurchasePath p (4 / 3) ![z, z'] := by
    refine ⟨Fin.monotone_iff_le_succ.2 fun i ↦ ?_, Fin.forall_fin_two.2 ⟨hz, hz'⟩,
      Fin.forall_fin_two.2 ⟨h1.le, h2.le⟩⟩
    simpa [Subsingleton.elim i 0] using hzz
  refine ⟨(iInf₂_le (4 / 3 : ℝ≥0) ⟨by rw [le_div_iff₀] <;> norm_num, ![z, z'], ?_⟩).trans_eq
    (by simp [ENNReal.coe_div]), _, hpath⟩
  simpa using hpath

end Incognita.P018
