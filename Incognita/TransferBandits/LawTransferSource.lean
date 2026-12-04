/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferSubKL

/-! # The source sample of the optimal arm

[INC-P002, lem:source] (paper `P002-transfer-drift-between-laws`): for the empirical vector `p̂'`
of `n` independent draws from `p' ∈ 𝒫_S` and `η ∈ (0, 1]`, the source cost
`Λ = n inf {KL(p̂', q') : q' ∈ 𝒫_S, d(p', q') ≤ η / 2}` has
`E e^Λ ≤ 1 + (n + 1)^|S| exp (-n (η / 2) (η / 2)² / 2)`.

## Main statements

* `ipm_le_one`, `ipm_smul_add_smul_le`: `d ≤ 1` on `𝒫_S`, and `d(p, (1 - t) p + t r) ≤ t`.
* `mul_iInf_vecKL_le`: the source cost, pointwise: `0` if `d(p', p̂') ≤ η / 2`, at most
  `(1 - η / 2) n KL(p̂', p')` otherwise.
* `lintegral_exp_mul_iInf_vecKL_le`: [INC-P002, lem:source].

## Implementation notes

The paper's `q̄'` (`p̂'` itself when `d(p̂', p') ≤ η / 2`, the mixture `(1 - η/2) p' + (η/2) p̂'`
otherwise) is replaced by the infimum over the ball `{q' : d(p', q') ≤ η / 2}`, of which both are
points; the minimiser exists by compactness (`exists_mem_vecKL_eq_iInf`), so that the source cost
of lem:optimal-arm is a function of the sample. As in lem:deviation, the rate `κ_{p'}(η / 2)` is
replaced by its Pinsker lower bound `(η / 2)² / 2` (here in `ℓ¹`: `d(p', r) ≤ ∑_y |r(y) - p'(y)|`).
The paper's bound `sup_n (n + 1)^|S| exp (-n (η/2) κ)` is kept at the size `n`; the caller bounds
it by the finite sum `tsum_add_one_pow_mul_exp_neg_ne_top`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ}

/-- An integral probability metric between two probability vectors is at most `1`. -/
lemma ipm_le_one {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {q q' : S → ℝ} (hq : q ∈ probVecs S)
    (hq' : q' ∈ probVecs S) : ipm 𝓕 q q' ≤ 1 := by
  refine (ipm_mono (show 𝓕 ⊆ tvClass S from fun f hf ↦ h𝓕.2 f hf) h𝓕.1 (fun _ hf ↦ hf) q
    q').trans ?_
  rw [ipm_tvClass (by rw [hq.2, hq'.2])]
  refine (sum_le_sum fun y _ ↦ ?_).trans_eq hq.2
  exact max_le (by linarith [hq'.1 y]) (hq.1 y)

/-- Mixing `r` into `p` with weight `t ≥ 0` moves it by at most `t`: `d(p, (1 - t) p + t r) ≤ t`
for probability vectors. -/
lemma ipm_smul_add_smul_le {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {p r : S → ℝ}
    (hp : p ∈ probVecs S) (hr : r ∈ probVecs S) {t : ℝ} (ht0 : 0 ≤ t) :
    ipm 𝓕 p ((1 - t) • p + t • r) ≤ t := by
  have h := ipm_mix_eq h𝓕 p r p (t := 1 - t) (by linarith)
  have e1 : (1 - (1 - t)) • p + (1 - t) • p = p := by rw [← add_smul, sub_add_cancel, one_smul]
  have e2 : (1 - (1 - t)) • r + (1 - t) • p = (1 - t) • p + t • r := by
    rw [sub_sub_cancel, add_comm]
  rw [e1, e2, sub_sub_cancel] at h
  rw [h]
  calc t * ipm 𝓕 p r ≤ t * 1 := mul_le_mul_of_nonneg_left (ipm_le_one h𝓕 hp hr) ht0
    _ = t := mul_one t

/-- The infimum of `KL(r, ·)` over the ball `{q' ∈ 𝒫_S : d(p', q') ≤ ϱ}` is attained, for
`r, p' ∈ 𝒫_S` and `ϱ ≥ 0`. -/
lemma exists_mem_vecKL_eq_iInf {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {p' r : S → ℝ}
    (hp' : p' ∈ probVecs S) (hr : r ∈ probVecs S) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∃ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ ϱ},
      vecKL r q' = ⨅ q'' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ ϱ}, vecKL r q'' := by
  have hB : IsCompact {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ ϱ} := isCompact_probVecs.inter_right
    (isClosed_le ((continuous_ipm h𝓕).comp (continuous_const.prodMk continuous_id))
      continuous_const)
  have hne : ({q' ∈ probVecs S | ipm 𝓕 p' q' ≤ ϱ} : Set (S → ℝ)).Nonempty :=
    ⟨p', hp', by rw [ipm_self]; exact hϱ⟩
  obtain ⟨q', hq', hmin⟩ := hB.exists_isMinOn hne
    ((continuousOn_vecKL hr).mono fun q (hq : q ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ ϱ}) ↦ hq.1)
  exact ⟨q', hq', le_antisymm (le_iInf₂ fun q hq ↦ hmin hq) (biInf_le _ hq')⟩

/-- **The source cost, pointwise** [INC-P002, proof of lem:source]. For `p' ∈ 𝒫_S`, `η ∈ (0, 1]`
and `r ∈ 𝒫_S` with `supp r ⊆ supp p'`, the cost
`n inf {KL(r, q') : q' ∈ 𝒫_S, d(p', q') ≤ η / 2}` is `0` if `d(p', r) ≤ η / 2` (take `q' = r`), and
at most `n (1 - η / 2) KL(r, p')` (a finite number) otherwise (take the mixture
`(1 - η / 2) p' + (η / 2) r`, by convexity). -/
lemma mul_iInf_vecKL_le {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {p' r : S → ℝ}
    (hp' : p' ∈ probVecs S) (hr : r ∈ probVecs S) (hrp : ∀ y, 0 < r y → 0 < p' y) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    (n : ℝ≥0∞) * ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2}, vecKL r q' ≤
      if ipm 𝓕 p' r ≤ η / 2 then 0 else
        ENNReal.ofReal (n * (1 - η / 2) * (vecKL r p').toReal) := by
  split_ifs with hnear
  · have h0 : ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2}, vecKL r q' = 0 :=
      le_antisymm ((biInf_le (fun q' ↦ vecKL r q')
        (show r ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2} from ⟨hr, hnear⟩)).trans_eq
          vecKL_self) bot_le
    rw [h0, mul_zero]
  have hmem : (1 - η / 2) • p' + (η / 2) • r ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2} :=
    ⟨smul_add_smul_mem_probVecs hp' hr (by positivity) (by linarith),
      ipm_smul_add_smul_le h𝓕 hp' hr (by positivity)⟩
  have hKL : vecKL r p' = ENNReal.ofReal (vecKL r p').toReal :=
    (ENNReal.ofReal_toReal (vecKL_ne_top hrp)).symm
  calc (n : ℝ≥0∞) * ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2}, vecKL r q'
  _ ≤ n * vecKL r ((1 - η / 2) • p' + (η / 2) • r) := by
    gcongr
    exact biInf_le (fun q' ↦ vecKL r q') hmem
  _ ≤ n * (ENNReal.ofReal (1 - η / 2) * vecKL r p') := by
    gcongr
    exact vecKL_mix_le_mul r p' (by positivity) (by linarith)
  _ = ENNReal.ofReal (n * (1 - η / 2) * (vecKL r p').toReal) := by
    conv_lhs => rw [hKL]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- If every value `x j` is a point of `S` charged by `p`, the empirical vector of the first `n`
values charges only points charged by `p`. -/
lemma pos_of_empVec_pos {x : ℕ → ℝ} {p : S → ℝ} (hx : ∀ j, ∃ y : S, x j = y ∧ 0 < p y) {n : ℕ}
    {y : S} (hy : 0 < empVec (fun z : S ↦ ∑ j ∈ range n, if x j = (z : ℝ) then 1 else 0) n y) :
    0 < p y := by
  have hcy : (∑ j ∈ range n, if x j = (y : ℝ) then 1 else 0) ≠ 0 := by
    intro h0
    have h1 : empVec (fun z : S ↦ ∑ j ∈ range n, if x j = (z : ℝ) then 1 else 0) n y =
        ((∑ j ∈ range n, if x j = (y : ℝ) then 1 else 0 : ℕ) : ℝ) / n := rfl
    rw [h1, h0] at hy
    simp at hy
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcy
  have hxj : x j = (y : ℝ) := by
    by_contra hne
    simp [hne] at hj
  obtain ⟨y', hy', hpos⟩ := hx j
  rwa [show y = y' from Subtype.ext (hxj.symm.trans hy')]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **Exponential moment of the source of the optimal arm** [INC-P002, lem:source]. For independent
draws `X j` of a law `P` carried by `S`, `p' = lawVec S P`, `η ∈ (0, 1]` and `n ∈ ℕ`, the cost
`Λ = n inf {KL(p̂'_n, q') : q' ∈ 𝒫_S, d(p', q') ≤ η / 2}` of the empirical vector `p̂'_n` of the
first `n` draws has `E e^Λ ≤ 1 + (n + 1)^|S| exp (-n (η / 2) (η / 2)² / 2)`. -/
lemma lintegral_exp_mul_iInf_vecKL_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((n * ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 (lawVec S P) q' ≤ η / 2},
      vecKL (empVec (fun y : S ↦ ∑ j ∈ range n, if X j ω = (y : ℝ) then 1 else 0) n) q').toReal))
        ∂μ ≤
    1 + (n + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(n * (η / 2 * ((η / 2) ^ 2 / 2))))) := by
  classical
  set p' := lawVec S P with hp'_def
  have hp' : p' ∈ probVecs S := lawVec_mem_probVecs hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set cnt : Ω → S → ℕ := fun ω y ↦ ∑ j ∈ range n, if X j ω = (y : ℝ) then 1 else 0 with hcnt
  have hcntm : Measurable cnt := measurable_pi_iff.2 fun y ↦ Finset.measurable_sum _ fun j _ ↦
    Measurable.ite ((hX j) (measurableSet_singleton _)) measurable_const measurable_const
  -- the types `c / n` and the weights of the far ones
  set rc : (S → Fin (n + 1)) → S → ℝ := fun c ↦ empVec (fun y ↦ (c y : ℕ)) n with hrc
  set w : (S → Fin (n + 1)) → ℝ≥0∞ := fun c ↦ if rc c ∈ probVecs S ∧ η / 2 < ipm 𝓕 p' (rc c)
    then ENNReal.ofReal (Real.exp (n * (1 - η / 2) * (vecKL (rc c) p').toReal)) else 0 with hw
  set E : (S → Fin (n + 1)) → Set Ω := fun c ↦ {ω | empVec (cnt ω) n = rc c} with hE
  have hEm (c : S → Fin (n + 1)) : MeasurableSet (E c) :=
    (Set.to_countable {c' : S → ℕ | empVec c' n = rc c}).measurableSet.preimage hcntm
  -- pointwise, almost surely: `e^Λ ≤ 1 + w(type)`
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp ((n * ⨅ q' ∈ {q' ∈ probVecs S |
      ipm 𝓕 p' q' ≤ η / 2}, vecKL (empVec (cnt ω) n) q').toReal)) ≤
        1 + ∑ c, (E c).indicator (fun _ ↦ w c) ω := by
    filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω
    set r := empVec (cnt ω) n with hr_def
    have hr : r ∈ probVecs S := empVec_mem_probVecs hn.ne' fun j ↦ (hω j).imp fun _ h ↦ h.1
    have hrp : ∀ y, 0 < r y → 0 < p' y := fun y hy ↦ pos_of_empVec_pos (x := fun j ↦ X j ω) hω hy
    -- the type of `ω`
    have hcle (y : S) : cnt ω y < n + 1 := by
      refine Nat.lt_succ_of_le ((sum_le_sum fun j _ ↦ ?_).trans
        (by simp : ∑ _j ∈ range n, (1 : ℕ) ≤ n))
      split_ifs <;> simp
    set c : S → Fin (n + 1) := fun y ↦ ⟨cnt ω y, hcle y⟩ with hc_def
    have hc : rc c = r := rfl
    refine le_trans ?_ (add_le_add le_rfl
      (single_le_sum (f := fun c ↦ (E c).indicator (fun _ ↦ w c) ω) (fun _ _ ↦ bot_le)
        (mem_univ c)))
    rw [Set.indicator_of_mem (show ω ∈ E c from hc.symm)]
    change ENNReal.ofReal (Real.exp (((n : ℝ≥0∞) * ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2},
      vecKL r q').toReal)) ≤ 1 + w c
    have hle := mul_iInf_vecKL_le h𝓕 hp' hr hrp hη hη1 n
    split_ifs at hle with hnear
    · rw [nonpos_iff_eq_zero.1 hle, ENNReal.toReal_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
    · have hwc : w c = ENNReal.ofReal (Real.exp (n * (1 - η / 2) * (vecKL r p').toReal)) := by
        simp only [hw, hc, hr, not_le.1 hnear, and_self, ↓reduceIte]
      rw [hwc]
      refine le_trans ?_ le_add_self
      gcongr
      exact ENNReal.toReal_le_of_le_ofReal (by
        have : 0 ≤ 1 - η / 2 := by linarith
        positivity) hle
  -- the weight of a type is at most `exp (-n (η / 2) (η / 2)² / 2)`, by the method of types
  have hterm (c : S → Fin (n + 1)) : w c * μ (E c) ≤
      ENNReal.ofReal (Real.exp (-(n * (η / 2 * ((η / 2) ^ 2 / 2))))) := by
    by_cases hcf : rc c ∈ probVecs S ∧ η / 2 < ipm 𝓕 p' (rc c)
    swap
    · simp [hw, hcf]
    have hwc : w c = ENNReal.ofReal (Real.exp (n * (1 - η / 2) * (vecKL (rc c) p').toReal)) := by
      simp only [hw, hcf, and_self, ↓reduceIte]
    rw [hwc]
    by_cases htop : vecKL (rc c) p' = ∞
    · -- an impossible type: `μ (E c) ≤ exp (-n K)` for every `K`
      have hμ := measure_empVec_eq_le hP hX hlaw hind n hcf.1
        (K := η / 2 * ((η / 2) ^ 2 / 2)) (by rw [htop]; exact le_top)
      rw [htop, ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      exact hμ
    set k := (vecKL (rc c) p').toReal with hk
    have hkKL : ENNReal.ofReal k = vecKL (rc c) p' := ENNReal.ofReal_toReal htop
    have hμ := measure_empVec_eq_le hP hX hlaw hind n hcf.1 hkKL.le
    -- Pinsker: `k ≥ (η / 2)² / 2`
    have hfar : η / 2 < ∑ y, |rc c y - p' y| := by
      refine hcf.2.trans_le ((ipm_mono (fun f hf ↦ h𝓕.2 f hf) h𝓕.1 (fun _ hf ↦ hf) _ _).trans
        ((ipm_tvClass_le_sum_abs hp' hcf.1).trans_eq (sum_congr rfl fun y _ ↦ abs_sub_comm _ _)))
    have hpin : (η / 2) ^ 2 / 2 ≤ k := by
      have h := ofReal_sq_sum_abs_sub_div_two_le_vecKL hcf.1 hp'
      rw [← hkKL, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
      have := pow_le_pow_left₀ (by positivity) hfar.le 2
      linarith
    calc ENNReal.ofReal (Real.exp (n * (1 - η / 2) * k)) * μ (E c)
    _ ≤ ENNReal.ofReal (Real.exp (n * (1 - η / 2) * k)) *
        ENNReal.ofReal (Real.exp (-(n * k))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(n * (η / 2 * k)))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (-(n * (η / 2 * ((η / 2) ^ 2 / 2))))) := by
      gcongr
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((n * ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2},
      vecKL (empVec (cnt ω) n) q').toReal)) ∂μ
  _ ≤ ∫⁻ ω, (1 + ∑ c, (E c).indicator (fun _ ↦ w c) ω) ∂μ := lintegral_mono_ae hpt
  _ = 1 + ∑ c, w c * μ (E c) := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
      lintegral_finsetSum _ fun c _ ↦ measurable_const.indicator (hEm c)]
    simp only [lintegral_indicator_const (hEm _)]
  _ ≤ 1 + ∑ _c : S → Fin (n + 1),
      ENNReal.ofReal (Real.exp (-(n * (η / 2 * ((η / 2) ^ 2 / 2))))) := by
    gcongr with c
    exact hterm c
  _ = _ := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
    push_cast
    rfl

end Incognita.TransferBandits
