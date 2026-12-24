/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.OptimalArmRound
public import Incognita.TransferBandits.LawTransferRate

/-! # P013: the optimal arm

* `optimal_arm_bonus` [INC-P013, Lemma `lem:opt-fast`]: with the exploration bonus, on every
  nondecreasing sequence of grids, `P(U_{i⋆}(t) < μ⋆ - ε) ≤ C⋆ e^{-δ_t}` and
  `E 𝒜_T ≤ C⋆ (1 + log log T)`.
* `fast_optimal_arm` [INC-P013, Theorem `thm:fast`, last claim]: the constant depends only on `ε`,
  `ψ` and the margin of the optimal arm.

The proofs are those of the paper: one round is `exists_sourceCost`; with the bonus the factor
`C₁(m) (1 + C₂(m)) = e^{(m+1) A}` is paid by `e^{-(m+1) ψ(m)}` at each round.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P013

/-- The constant `C⋆ = sup_{m ≥ 1} e^{(m+1)(A - ψ(m))}` of [INC-P013, Lemma `lem:opt-fast`] is
finite: the exponent is nonpositive as soon as `ψ(m) ≥ A`. -/
lemma iSup_exp_bonus_lt_top {ψ : ℕ → ℝ} (hψ : IsBonus ψ) (A : ℝ) :
    ⨆ m : ℕ, ENNReal.ofReal (Real.exp (((m + 1 : ℕ) + 1) * (A - ψ (m + 1)))) < ∞ := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (hψ.tendsto_atTop.eventually_ge_atTop A)
  refine (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (?_ :
    _ ≤ ((m₀ : ℝ) + 1) * |A|))).trans_lt ENNReal.ofReal_lt_top
  rcases le_total m₀ (m + 1) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hm₀ _ h))).trans
      (by positivity)
  · have h1 : ((m + 1 : ℕ) : ℝ) ≤ m₀ := by exact_mod_cast h
    have h2 : A - ψ (m + 1) ≤ |A| :=
      (sub_le_self _ (hψ.nonneg _ (Nat.le_add_left 1 m))).trans (le_abs_self A)
    calc (((m + 1 : ℕ) : ℝ) + 1) * (A - ψ (m + 1))
    _ ≤ (((m + 1 : ℕ) : ℝ) + 1) * |A| := by gcongr
    _ ≤ ((m₀ : ℝ) + 1) * |A| := by gcongr

/-- If `d ≤ Λ`, then `1 ≤ e^Λ e^{-d}`. -/
private lemma one_le_exp_mul_exp_neg {d : ℝ} {Λ : ℝ≥0∞} (h : ENNReal.ofReal d ≤ Λ) :
    1 ≤ EReal.exp ((Λ : ℝ≥0∞) : EReal) * ENNReal.ofReal (Real.exp (-d)) := by
  have hle : ((d : ℝ) : EReal) ≤ ((Λ : ℝ≥0∞) : EReal) := by
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp d) * ENNReal.ofReal (Real.exp (-d)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          ENNReal.ofReal_one]
    _ ≤ _ := by
        gcongr
        rw [← EReal.exp_coe]
        exact EReal.exp_monotone hle

/-- [INC-P013, proof of Lemma `lem:opt-fast`] With the bonus, the constants of the round `t` are
absorbed: `C₁(m) (1 + C₂(m)) e^{-δ⁺_t} = e^{(m+1)(A - ψ(m))} e^{-δ_t}` with `m = M_t`. -/
private lemma bonus_absorbs {b₁ b₂ A : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hA : A = Real.log (1 / ((1 - Real.exp (-b₁)) * (1 - Real.exp (-b₂))))) (ψ : ℕ → ℝ)
    (M : ℕ → ℕ) (t : ℕ) :
    1 / (1 - Real.exp (-b₁)) ^ (M t + 1) *
        (Real.exp (-bonusRate ψ M t) * (1 / (1 - Real.exp (-b₂)) ^ (M t + 1))) =
      Real.exp (((M t : ℝ) + 1) * (A - ψ (M t))) * Real.exp (-explorationRate t) := by
  have h₁ : 0 < 1 - Real.exp (-b₁) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hb₁))
  have h₂ : 0 < 1 - Real.exp (-b₂) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hb₂))
  have hexpA : Real.exp (((M t : ℝ) + 1) * A) =
      1 / (1 - Real.exp (-b₁)) ^ (M t + 1) * (1 / (1 - Real.exp (-b₂)) ^ (M t + 1)) := by
    have h : ((M t : ℝ) + 1) * A = ((M t + 1 : ℕ) : ℝ) * A := by push_cast; ring
    rw [h, Real.exp_natCast_mul, hA, Real.exp_log (by positivity), one_div_pow, mul_pow,
      one_div_mul_one_div]
  rw [mul_left_comm, ← hexpA, ← Real.exp_add, ← Real.exp_add, bonusRate]
  congr 1
  ring

/-- [INC-P013, Lemma `lem:opt-fast`] With the exploration bonus, on every nondecreasing sequence of
grids, `P(U_{i⋆}(t) < μ⋆ - ε) ≤ C⋆ e^{-δ_t}` for `t ≥ K` and `E 𝒜_T ≤ C⋆ (1 + log log T)` for
`T ≥ 3`, with `C⋆ < ∞`. `K ≥ 2`, `L > 0` and the monotonicity of `(M_t)` are not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem optimal_arm_bonus {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {ψ : ℕ → ℝ} (hψ : IsBonus ψ) {M : ℕ → ℕ} (_hM : MonotoneOn M (Set.Ici 1))
    (hM1 : ∀ t, 1 ≤ t → 1 ≤ M t) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {η θ A : ℝ}
    (hη : η = min 1 (L i - unitIpm 𝓕 (ν i) (ν' i))) (hθ : θ = min ε (η / 2))
    (hA : A = Real.log (1 / ((1 - Real.exp (-(η ^ 3 / 4))) * (1 - Real.exp (-(2 * θ ^ 3))))))
    {C : ℝ≥0∞} (hC : C = ⨆ m : ℕ, ENNReal.ofReal
      (Real.exp (((m + 1 : ℕ) + 1) * (A - ψ (m + 1))))) :
    C < ∞ ∧
    (∀ t : ℕ, Fintype.card α ≤ t → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) t
          {x | gridIndex 𝓕 L M (bonusRate ψ M) w t x i < ((bestMean ν - ε : ℝ) : EReal)}
        ∂(seedMeasure α) ≤ C * ENNReal.ofReal (Real.exp (-explorationRate t))) ∧
    ∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M (bonusRate ψ M) w i (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) T) ∂(seedMeasure α) ≤
      C * ENNReal.ofReal (1 + Real.log (Real.log T)) := by
  obtain ⟨hνm, hνS⟩ := hν
  obtain ⟨hν'm, hν'S⟩ := hν'
  have hη0 : 0 < η := hη ▸ lt_min one_pos (sub_pos.2 hid)
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hd : unitIpm 𝓕 (ν i) (ν' i) ≤ L i - η := by
    have := hη.trans_le (min_le_right 1 (L i - unitIpm 𝓕 (ν i) (ν' i)))
    linarith
  have hθ0 : 0 < θ := hθ ▸ lt_min hε.1 (half_pos hη0)
  have hK1 : 1 ≤ Fintype.card α := Fintype.card_pos
  -- one round, for a game of any horizon `T ≥ t`
  have hround (N : SourceSpace α → α → ℕ) (hN : Measurable N) (T t : ℕ) (ht : t ≤ T)
      (htK : Fintype.card α ≤ t) :
      ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) T
          {x | gridIndex 𝓕 L M (bonusRate ψ M) w t (x.1, Fin.take t ht x.2) i <
            ((bestMean ν - ε : ℝ) : EReal)} ∂(seedMeasure α) ≤
        C * ENNReal.ofReal (Real.exp (-explorationRate t)) := by
    obtain ⟨Λ, -, hmom, hΛ⟩ := exists_sourceCost (M := M) (δ := bonusRate ψ M) (L := L) h𝓕
      (hνS i) (hν'S i) hN hε hη0 hη1 hd hθ
    have hm : 1 ≤ M t := hM1 t (hK1.trans htK)
    have hC₂ := one_le_one_div_one_sub_exp_pow (M t) (b := 2 * θ ^ 3) (by positivity)
    rw [← hi]
    refine (hΛ T t ht hm).trans ?_
    calc _ ≤ ∫⁻ p, EReal.exp ((Λ (M t) p : ℝ≥0∞) : EReal) * ENNReal.ofReal
          (Real.exp (-bonusRate ψ M t) * (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (M t + 1))) ∂_ := by
          refine lintegral_mono fun p ↦ ?_
          have hsplit : Real.exp (-bonusRate ψ M t) *
              (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (M t + 1)) = Real.exp (-bonusRate ψ M t) +
                Real.exp (-bonusRate ψ M t) *
                  (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (M t + 1) - 1) := by ring
          rw [hsplit, ENNReal.ofReal_add (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hC₂)), mul_add]
          refine add_le_add ?_ le_rfl
          split_ifs with h
          · exact one_le_exp_mul_exp_neg h
          · exact bot_le
      _ ≤ ENNReal.ofReal (1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (M t + 1)) * ENNReal.ofReal
          (Real.exp (-bonusRate ψ M t) * (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (M t + 1))) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hmom (M t) hm
      _ = ENNReal.ofReal (Real.exp (((M t : ℝ) + 1) * (A - ψ (M t)))) *
          ENNReal.ofReal (Real.exp (-explorationRate t)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← bonus_absorbs (by positivity)
            (by positivity) hA]
          exact (ENNReal.ofReal_mul' (mul_nonneg (Real.exp_pos _).le
            (zero_le_one.trans hC₂))).symm
      _ ≤ C * ENNReal.ofReal (Real.exp (-explorationRate t)) := by
          gcongr
          obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le' hm
          rw [hC, hm']
          exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal
            (Real.exp (((m + 1 : ℕ) + 1) * (A - ψ (m + 1))))) m
  refine ⟨hC ▸ iSup_exp_bonus_lt_top hψ A, fun t htK N hN ↦ hround N hN t t le_rfl htK,
    fun T hT N hN ↦ ?_⟩
  refine (lintegral_lowIndexCount_le hN _ fun t ht htK ↦ hround N hN T t ht htK).trans ?_
  rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  gcongr
  exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hK1)
    fun _ _ _ ↦ (Real.exp_pos _).le).trans (sum_exp_neg_explorationRate_le hT)

/-- [INC-P013, Theorem `thm:fast`, last claim] With the exploration bonus, the expected number of
rounds at which the index of the optimal arm is below `μ⋆ - ε` is at most `C (1 + log log T)`, with
`C` depending only on `ε`, `ψ` and the margin `g` of the optimal arm: `C` is the constant `C⋆` of
`optimal_arm_bonus`, where `η = min (1, g)`. -/
theorem fast_optimal_arm {ψ : ℕ → ℝ} (hψ : IsBonus ψ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {g : ℝ}
    (hg : 0 < g) :
    ∃ C : ℝ, ∀ {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α], 2 ≤ Fintype.card α → ∀ 𝓕 ∈ unitDistanceClasses,
      ∀ L : α → ℝ, (∀ k, 0 < L k) → ∀ ν ∈ unitBandits α, ∀ ν' ∈ unitBandits α,
      ∀ i : α, (ν i)[id] = bestMean ν → L i - unitIpm 𝓕 (ν i) (ν' i) = g →
      ∀ M : ℕ → ℕ, IsFastGridSchedule ψ M → ∀ T : ℕ, 3 ≤ T →
      ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M (bonusRate ψ M) w i (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M (bonusRate ψ M) w) T) ∂(seedMeasure α) ≤
      ENNReal.ofReal (C * (1 + Real.log (Real.log T))) := by
  set A := Real.log (1 / ((1 - Real.exp (-(min 1 g ^ 3 / 4))) *
    (1 - Real.exp (-(2 * min ε (min 1 g / 2) ^ 3))))) with hA
  set C := ⨆ m : ℕ, ENNReal.ofReal (Real.exp (((m + 1 : ℕ) + 1) * (A - ψ (m + 1)))) with hC
  refine ⟨C.toReal, fun {α} _ _ _ _ hK 𝓕 h𝓕 L hL ν hν ν' hν' i hi hgi M hM T hT N hN ↦ ?_⟩
  have h := (optimal_arm_bonus hK h𝓕 hL hν hν' hi (sub_pos.1 (hgi ▸ hg)) hψ hM.monotoneOn hM.one_le
    hε (by rw [hgi]) rfl hA hC).2.2 T hT N hN
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (iSup_exp_bonus_lt_top hψ A).ne]

end Incognita.P013
