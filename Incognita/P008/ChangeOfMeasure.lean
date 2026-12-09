/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.KLLower
public import Incognita.P002.Lower
public import Incognita.TransferBandits.Relations
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # P008, `prop:fixed`: change of measure with a source

Proof of the frozen statement `Incognita.Statements.P008.change_of_measure`
[INC-P008, Proposition `prop:fixed`], following the paper: the fundamental inequality with a source
[INC-P003, Corollary `cor:fundamental`] (`Incognita.P003.fundamental_inequality`) applied to the
test variable `Z = N_a(T) / T`, then the bound `kl(p, q) ≥ (1 - p) ln (1 / (1 - q)) - ln 2`
[INC-P008, Lemma `lem:kl`].

## Main statements

* `kl_ber_lower_bound`: the frozen statement of [INC-P008, Lemma `lem:kl`], in `EReal`, with
  `ln (1 / 0) = ∞` and `0 · ∞ = 0`, from the same bound of [INC-P002, Lemma `lem:kl-lower`]
  (`Incognita.P002.kl_lower`) at `(1 - p, 1 - q)`; `ereal_mul_log_sub_log_two_le_klBer` is a
  deprecated alias of it.
* `change_of_measure`: the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P008

/-- [INC-P008, Lemma `lem:kl`] For `p, q ∈ [0, 1]`,
`kl(p, q) ≥ (1 - p) ln (1 / (1 - q)) - ln 2`, in `EReal`, with `ln (1 / 0) = ∞` (here
`ENNReal.log 0⁻¹ = ⊤`) and `0 · ∞ = 0`.

The same folklore bound as [INC-P002, Lemma `lem:kl-lower`] (`Incognita.P002.kl_lower`,
`kl(p, p̃) ≥ p ln (1 / p̃) - ln 2`), at `(1 - p, 1 - q)`, since `kl(1 - p, 1 - q) = kl(p, q)`
(`Incognita.TransferBandits.Relations.kl_ber_lower_bound_of_kl_lower`). -/
theorem kl_ber_lower_bound {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ((ENNReal.ofReal (1 - p) : ℝ≥0∞) : EReal) * ENNReal.log (ENNReal.ofReal (1 - q))⁻¹ -
      (Real.log 2 : EReal) ≤ (LMLExplore.klBer p q : EReal) :=
  Relations.kl_ber_lower_bound_of_kl_lower (fun hp hq ↦ P002.kl_lower hp hq) hp hq

@[deprecated (since := "2026-12-09")]
alias ereal_mul_log_sub_log_two_le_klBer := kl_ber_lower_bound

section Counts

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {T : ℕ}

/-- The expected count `E[N_k(T)]` in `ℝ≥0∞` is the real expectation, under a probability measure
on the game. -/
lemma lintegral_onlineCount_eq_ofReal (k : α) (Q : Measure (Source α × (Fin T → α × ℝ)))
    [IsProbabilityMeasure Q] :
    ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂Q = ENNReal.ofReal (∫ x, (onlineCount k x.2 : ℝ) ∂Q) := by
  rw [ofReal_integral_eq_lintegral_ofReal (P002.integrable_onlineCount k Q)
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  simp

/-- `E[N_k(T)] ≤ T`, under a probability measure on the game. -/
lemma integral_onlineCount_le (k : α) (Q : Measure (Source α × (Fin T → α × ℝ)))
    [IsProbabilityMeasure Q] : ∫ x, (onlineCount k x.2 : ℝ) ∂Q ≤ T :=
  (integral_mono (P002.integrable_onlineCount k Q) (integrable_const (T : ℝ))
    fun x ↦ by exact_mod_cast P002.onlineCount_le k x.2).trans (by simp)

/-- `1 - E[N_k(T)] / T`, computed in `ℝ≥0∞`, is the real number `1 - E[N_k(T)] / T`, for
`T ≥ 1`. -/
lemma one_sub_lintegral_onlineCount_div (hT : 1 ≤ T) (k : α)
    (Q : Measure (Source α × (Fin T → α × ℝ))) [IsProbabilityMeasure Q] :
    (1 - (∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂Q) / (T : ℝ≥0∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 - (∫ x, (onlineCount k x.2 : ℝ) ∂Q) / T) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  rw [lintegral_onlineCount_eq_ofReal k Q, ← ENNReal.ofReal_natCast T,
    ← ENNReal.ofReal_div_of_pos hT0,
    ENNReal.ofReal_sub _ (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hT0.le),
    ENNReal.ofReal_one]

end Counts

/-- [INC-P008, Proposition `prop:fixed`] Let `K ≥ 2`, `N'` a size rule, `π` a transfer learner,
`T ≥ 1`, `a` an arm, and `(ν, ν')`, `(ν₂, ν₂')` two pairs of `𝒫^K × 𝒫^K` agreeing on every arm
`k ≠ a`, with `E_{ν'}[N'_k] < ∞` for every `k`. Then
`E_{ν'}[N'_a] KL(ν'_a, ν₂'_a) + E[N_a(T)] KL(ν_a, ν₂_a)`
`≥ (1 - E[N_a(T)] / T) ln(T / ∑_{k ≠ a} Ẽ[N_k(T)]) - ln 2`, in `EReal`.

Following the paper: [INC-P003, Corollary `cor:fundamental`] with `Z = N_a(T) / T`, whose
left-hand side reduces to the terms of arm `a`, then [INC-P008, Lemma `lem:kl`]
(`kl_ber_lower_bound`), with `1 - Ẽ[N_a(T)] / T = ∑_{k ≠ a} Ẽ[N_k(T)] / T`. -/
theorem change_of_measure {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N) (π : TransferAlgorithm α)
    {T : ℕ} (hT : 1 ≤ T) (a : α)
    {ν ν' ν₂ ν₂' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    (hν₂ : ν₂ ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α)
    (hdiff : ∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k)
    (hfin : ∀ k, ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) :
    ((1 - (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) / (T : ℝ≥0∞) : ℝ≥0∞) :
        EReal) *
      ENNReal.log ((T : ℝ≥0∞) /
        ∑ k ∈ Finset.univ.erase a,
          ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' N ν₂ π T)) -
      (Real.log 2 : EReal) ≤
    (((∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) * klDiv (ν' a) (ν₂' a) +
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) *
        klDiv (ν a) (ν₂ a) : ℝ≥0∞) : EReal) := by
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  have : IsMarkovKernel ν₂ := hν₂.1
  have : IsMarkovKernel ν₂' := hν₂'.1
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set P := gameMeasure ν' N ν π T with hP
  set P₂ := gameMeasure ν₂' N ν₂ π T with hP₂
  -- Step 2: the test variable `Z = N_a(T) / T`, with values in `[0, 1]`.
  have hc : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ) :=
    measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)
  set Z : Source α × (Fin T → α × ℝ) → ℝ := fun x ↦ (onlineCount a x.2 : ℝ) / T with hZdef
  have hZ : Measurable Z := hc.div_const _
  have hZ01 : ∀ x, Z x ∈ Set.Icc 0 1 := fun x ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hT0.le,
      (div_le_one hT0).2 (by exact_mod_cast P002.onlineCount_le a x.2)⟩
  have hfund := P003.fundamental_inequality hK hN π T hν hν' hν₂ hν₂' hfin hZ hZ01
  rw [← LMLExplore.klBer_def] at hfund
  -- Step 1: only the arm `a` contributes to the two sums.
  rw [Finset.sum_eq_single a (fun k _ hk ↦ by rw [(hdiff k hk).2, klDiv_self, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single a (fun k _ hk ↦ by rw [(hdiff k hk).1, klDiv_self, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h)] at hfund
  -- Step 3: the means of `Z` and the expected counts.
  have hEZ : ∀ Q : Measure (Source α × (Fin T → α × ℝ)),
      ∫ x, Z x ∂Q = (∫ x, (onlineCount a x.2 : ℝ) ∂Q) / T := fun Q ↦ by
    rw [hZdef, integral_div]
  set E := ∫ x, (onlineCount a x.2 : ℝ) ∂P with hE
  set E₂ := ∫ x, (onlineCount a x.2 : ℝ) ∂P₂ with hE₂
  have hE0 : 0 ≤ E := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hE₂0 : 0 ≤ E₂ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  -- `∑_{k ≠ a} Ẽ[N_k(T)] = T - Ẽ[N_a(T)]`.
  have hsum : ∑ k ∈ Finset.univ.erase a, ∫ x, (onlineCount k x.2 : ℝ) ∂P₂ = T - E₂ := by
    have h : ∑ k, ∫ x, (onlineCount k x.2 : ℝ) ∂P₂ = T := by
      rw [← integral_finsetSum _ fun k _ ↦ P002.integrable_onlineCount k P₂]
      simp_rw [← Nat.cast_sum, P002.sum_onlineCount, integral_const, probReal_univ, one_smul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
    rw [hE₂]
    linarith
  have hS : ∑ k ∈ Finset.univ.erase a, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂P₂ =
      ENNReal.ofReal (T - E₂) := by
    rw [← hsum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _]
    exact Finset.sum_congr rfl fun k _ ↦ lintegral_onlineCount_eq_ofReal k P₂
  have hTr : (T : ℝ≥0∞) = ENNReal.ofReal T := (ENNReal.ofReal_natCast T).symm
  -- The left-hand side of the claim is that of `lem:kl` at `p = E / T`, `q = E₂ / T`.
  have hp : E / T ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hE0 hT0.le, (div_le_one hT0).2 (integral_onlineCount_le a P)⟩
  have hq : E₂ / T ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hE₂0 hT0.le, (div_le_one hT0).2 (integral_onlineCount_le a P₂)⟩
  have h1 := one_sub_lintegral_onlineCount_div hT a P
  have h2 : (T : ℝ≥0∞) / ∑ k ∈ Finset.univ.erase a, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂P₂ =
      (ENNReal.ofReal (1 - E₂ / T))⁻¹ := by
    rw [hS, hTr, ← ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (by simp; omega)),
      ← ENNReal.ofReal_div_of_pos hT0, sub_div, div_self hT0.ne']
  rw [h1, h2]
  refine (kl_ber_lower_bound hp hq).trans ?_
  rw [← hEZ P, ← hEZ P₂]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hfund

end Incognita.P008
