/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Exact
public import Incognita.StochasticBandits.KLUCBKurt
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P005, Lemma `lem:termB`: counting the suboptimal pulls

Proof of the frozen statement `Incognita.Statements.P005.klucbKurt_termB` ([INC-P005, Lemma
`lem:termB`]), following the paper. With `k = 𝒦_a - ε ∈ (0, 1)` and
`n_T(ε) = max {n : n k ≤ g(T, n)}`:

* the split: an `s` counted in `B` either has `𝒦(P̂_{a,s}, m⋆ - δ) ≤ 𝒦_a - ε` (it is counted in
  `C`) or has `s k ≤ g(T, s)`, hence `s ≤ n_T(ε)`;
* the bound on `n_T(ε)` (`le_of_mul_le_add_two_log`): the tangent bound of `log` at `4 / k` gives
  `n ≤ n̄ = 2 (L_T + 2 log (4/k)) / k`, then `n k ≤ L_T + 2 log (1 + n̄)`;
* the `limsup` (`eventually_nT_bound_le`): the bound is `(u + O(log u)) / k` in `u = log T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, proof of Lemma `lem:termB`, the bound on `n_T(ε)`] Let `0 < k ≤ 4`, `L ∈ ℝ` and
`n ∈ ℕ` with `n k ≤ L + 2 log (1 + n)`. Then `n ≤ (L + 2 log (1 + n̄)) / k` with
`n̄ = 2 (L + 2 log (4/k)) / k`: by the tangent bound `log y ≤ log c + y / c - 1` at `c = 4 / k`,
`n ≤ n̄`, and then `n k ≤ L + 2 log (1 + n̄)`. The paper takes `k < 1`; `k ≤ 4` is what the
proof uses. -/
lemma le_of_mul_le_add_two_log {k L : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) {n : ℕ}
    (hn : (n : ℝ) * k ≤ L + 2 * log (1 + n)) :
    (n : ℝ) ≤ (L + 2 * log (1 + 2 * (L + 2 * log (4 / k)) / k)) / k := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 0 < 1 + (n : ℝ) := by linarith
  have h4k : 0 < 4 / k := div_pos (by norm_num) hk
  have htan : log (1 + n) ≤ log (4 / k) + (1 + n) * k / 4 - 1 := by
    have h := log_le_sub_one_of_pos (div_pos h1 h4k)
    rw [log_div h1.ne' h4k.ne'] at h
    have he : (1 + (n : ℝ)) / (4 / k) = (1 + n) * k / 4 := by field_simp
    linarith
  have hbar : (n : ℝ) ≤ 2 * (L + 2 * log (4 / k)) / k := by
    rw [le_div_iff₀ hk]
    nlinarith
  have hlog : log (1 + n) ≤ log (1 + 2 * (L + 2 * log (4 / k)) / k) :=
    log_le_log h1 (by linarith)
  rw [le_div_iff₀ hk]
  linarith

/-- [INC-P005, proof of Lemma `lem:termB`, the `limsup`] Let `0 < k ≤ 4` and `c > 1 / k`. With
`L_T = log T + 2 log log T + 1`, eventually `(L_T + 2 log (1 + 2 (L_T + 2 log (4/k)) / k)) / k ≤
c log T`: in `u = log T`, the numerator is `u + O(log u)` and `log u = o(u)`. -/
lemma eventually_nT_bound_le {k c : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hc : 1 / k < c) :
    ∀ᶠ T : ℕ in atTop,
      (log T + 2 * log (log T) + 1 +
          2 * log (1 + 2 * (log T + 2 * log (log T) + 1 + 2 * log (4 / k)) / k)) / k ≤
        c * log T := by
  have hρ : 0 < c * k - 1 := by
    rw [div_lt_iff₀ hk] at hc
    linarith
  set ρ := c * k - 1
  have hlog4 : 0 ≤ log (4 / k) := log_nonneg (by rw [le_div_iff₀ hk]; linarith)
  set A := 4 + 2 * log (4 / k)
  set a := 2 * A / k
  have ha : 0 ≤ a := div_nonneg (by positivity) hk.le
  set C := 1 + 2 * log (1 + a)
  have key : ∀ᶠ u : ℝ in atTop,
      u + 2 * log u + 1 + 2 * log (1 + 2 * (u + 2 * log u + 1 + 2 * log (4 / k)) / k) ≤
        c * k * u := by
    filter_upwards [eventually_ge_atTop 1,
      isLittleO_log_id_atTop.bound (c := ρ / 8) (by positivity),
      eventually_ge_atTop (2 * C / ρ)] with u hu1 hlo hCu
    have hlu0 : 0 ≤ log u := log_nonneg hu1
    have hlu : log u ≤ ρ / 8 * u := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hlu0, abs_of_nonneg (zero_le_one.trans hu1)] using hlo
    have hCu' : C ≤ ρ / 2 * u := by
      rw [div_le_iff₀ hρ] at hCu
      linarith
    have hnbar0 : 0 ≤ 2 * (u + 2 * log u + 1 + 2 * log (4 / k)) / k :=
      div_nonneg (by linarith) hk.le
    have hnbar : 2 * (u + 2 * log u + 1 + 2 * log (4 / k)) / k ≤ a * u := by
      rw [div_le_iff₀ hk]
      have : u + 2 * log u + 1 + 2 * log (4 / k) ≤ A * u := by
        have := log_le_self (zero_le_one.trans hu1)
        nlinarith
      have : a * u * k = 2 * A * u := by
        rw [mul_right_comm, div_mul_cancel₀ _ hk.ne']
      linarith
    have hlog : log (1 + 2 * (u + 2 * log u + 1 + 2 * log (4 / k)) / k) ≤ log (1 + a) + log u := by
      rw [← log_mul (by linarith) (by linarith)]
      exact log_le_log (by linarith) (by nlinarith)
    nlinarith
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually key] with T hT
  rw [div_le_iff₀ hk]
  simp only [Function.comp_apply] at hT
  linarith

/-- [INC-P005, Lemma `lem:termB`] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm,
`𝒦_a = 𝒦(ν_a, m⋆)` and `ε ∈ (0, 𝒦_a)`. For every `δ > 0`, every `T ≥ 3` and every run, with `B` as
in Lemma `lem:decomp` for this `δ`, `B ≤ n_T(ε) + C` where
`C = ∑_{s ≥ 1} 1{𝒦(P̂_{a,s}, m⋆ - δ) ≤ 𝒦_a - ε}`; and, with `k_ε = 𝒦_a - ε` and
`L_T = log T + 2 log log T + 1`,
`n_T(ε) ≤ (L_T + 2 log (1 + 2 (L_T + 2 log (4/k_ε))/k_ε))/k_ε` and
`limsup_{T → ∞} n_T(ε) / log T ≤ 1/k_ε`, where `n_T(ε) = max {n ≥ 0 : n (𝒦_a - ε) ≤ g(T, n)}`.
The proof follows the paper (`le_of_mul_le_add_two_log`, `eventually_nT_bound_le`); `k_ε < 1`
comes from `𝒦_a ≤ 𝒦_∞(κ) < 1 / κ` (`prop:kinfty`(ii) and (iv)). The hypothesis `Δ_a > 0` is not
used (`ε < 𝒦_a` is), nor the instances on the arms. -/
@[nolint unusedArguments]
theorem klucbKurt_termB {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (_ha : 0 < Bandits.gap ν a) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε < (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
      (⨆ b, ∫ x, id x ∂(ν b))).toReal) :
    (∀ δ : ℝ, 0 < δ → ∀ T : ℕ, 3 ≤ T → ∀ ω : Bandits.ArrayModel.ProbSpace α ℝ,
      ((((Finset.Icc 1 T).filter fun s : ℕ ↦
          (s : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
            ((⨆ b, ∫ x, id x ∂(ν b)) - δ) ≤
          ENNReal.ofReal (Incognita.StochasticBandits.klucbKurtThreshold T s)).card : ℕ) : ℕ∞) ≤
        ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
            (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
            Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℕ∞) +
          {s : ℕ | 1 ≤ s ∧
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
              ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))}.encard) ∧
    (∀ T : ℕ, 3 ≤ T →
      BddAbove {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
          (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
          (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
          Incognita.StochasticBandits.klucbKurtThreshold T n} ∧
      ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
          (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
          (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
          Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℝ) ≤
        (Real.log T + 2 * Real.log (Real.log T) + 1 +
            2 * Real.log (1 + 2 * (Real.log T + 2 * Real.log (Real.log T) + 1 +
              2 * Real.log (4 / ((LMLExplore.Bandits.dInf
                (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
                (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε))) /
              ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
                (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε))) /
          ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε)) ∧
    ∀ c : ℝ, 1 / ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
        (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) < c →
      ∀ᶠ T : ℕ in Filter.atTop,
        ((sSup {n : ℕ | (n : ℝ) * ((LMLExplore.Bandits.dInf
            (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))).toReal - ε) ≤
            Incognita.StochasticBandits.klucbKurtThreshold T n} : ℕ) : ℝ) ≤ c * Real.log T := by
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  set K := LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) m
  have hKle : K ≤ ENNReal.ofReal (kurtKinfInfty κ) := kinf_le_kinfInfty hκ (ν a) (hν a).2.1 m
  have hKtop : K ≠ ⊤ := (hKle.trans_lt ENNReal.ofReal_lt_top).ne
  set k := K.toReal - ε
  have hk : 0 < k := by simp only [k]; linarith
  have hk4 : k ≤ 4 := by
    have h1 : K.toReal ≤ kurtKinfInfty κ :=
      ENNReal.toReal_le_of_le_ofReal (kurtKinfInfty_pos hκ).le hKle
    have h2 : kurtKinfInfty κ * κ < 1 := by
      have h := (kinfInfty_bounds.1 κ hκ).1
      rwa [lt_div_iff₀ (kurtKinfInfty_pos hκ), mul_comm] at h
    have h3 : kurtKinfInfty κ < 1 := by nlinarith [kurtKinfInfty_pos hκ]
    simp only [k]
    linarith
  have hthr : ∀ T : ℕ, 3 ≤ T → ∀ n : ℕ, klucbKurtThreshold T n =
      log T + 2 * log (log T) + 1 + 2 * log (1 + n) := by
    intro T hT n
    rw [klucbKurtThreshold, max_eq_left hT]
    ring
  have hS : ∀ T : ℕ, 3 ≤ T → ∀ n : ℕ, (n : ℝ) * k ≤ klucbKurtThreshold T n →
      (n : ℝ) ≤ (log T + 2 * log (log T) + 1 +
        2 * log (1 + 2 * (log T + 2 * log (log T) + 1 + 2 * log (4 / k)) / k)) / k := by
    intro T hT n hn
    rw [hthr T hT] at hn
    exact le_of_mul_le_add_two_log hk hk4 hn
  have hbdd : ∀ T : ℕ, 3 ≤ T →
      BddAbove {n : ℕ | (n : ℝ) * k ≤ klucbKurtThreshold T n} := fun T hT ↦
    ⟨_, fun n hn ↦ Nat.cast_le.1 ((hS T hT n hn).trans (Nat.le_ceil _))⟩
  have hsup : ∀ T : ℕ, 3 ≤ T →
      ((sSup {n : ℕ | (n : ℝ) * k ≤ klucbKurtThreshold T n} : ℕ) : ℝ) ≤
        (log T + 2 * log (log T) + 1 +
          2 * log (1 + 2 * (log T + 2 * log (log T) + 1 + 2 * log (4 / k)) / k)) / k :=
    fun T hT ↦ hS T hT _ (Nat.sSup_mem ⟨0, by
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_mul]
      linarith [klucbKurtThreshold_ge_one T 0]⟩ (hbdd T hT))
  refine ⟨fun δ hδ T hT ω ↦ ?_, fun T hT ↦ ⟨hbdd T hT, hsup T hT⟩, fun c hc ↦ ?_⟩
  · set d : ℕ → ℝ≥0∞ := fun s ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (ω.2 l a)) (m - δ)
    set N := sSup {n : ℕ | (n : ℝ) * k ≤ klucbKurtThreshold T n}
    have hsub : (((Finset.Icc 1 T).filter fun s : ℕ ↦
        (s : ℝ≥0∞) * d s ≤ ENNReal.ofReal (klucbKurtThreshold T s)) : Set ℕ) ⊆
        Set.Icc 1 N ∪ {s : ℕ | 1 ≤ s ∧ d s + ENNReal.ofReal ε ≤ K} := by
      intro s hs
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hs
      obtain ⟨⟨hs1, -⟩, hsd⟩ := hs
      by_cases h : d s + ENNReal.ofReal ε ≤ K
      · exact Or.inr ⟨hs1, h⟩
      refine Or.inl ⟨hs1, le_csSup (hbdd T hT) ?_⟩
      have hkd : ENNReal.ofReal k ≤ d s := by
        rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_toReal hKtop, tsub_le_iff_right]
        exact (not_le.1 h).le
      have h2 : ENNReal.ofReal ((s : ℝ) * k) ≤ ENNReal.ofReal (klucbKurtThreshold T s) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg s), ENNReal.ofReal_natCast]
        exact (by gcongr : (s : ℝ≥0∞) * ENNReal.ofReal k ≤ s * d s).trans hsd
      exact (ENNReal.ofReal_le_ofReal_iff
        (zero_le_one.trans (klucbKurtThreshold_ge_one T s))).1 h2
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]
  · filter_upwards [eventually_nT_bound_le hk hk4 hc, eventually_ge_atTop 3] with T hT hT3
    exact (hsup T hT3).trans hT

end Incognita.P005
