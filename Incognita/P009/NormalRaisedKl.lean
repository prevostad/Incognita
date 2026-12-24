/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.VarianceEstimate
public import Incognita.P009.NormalKl

/-! # P009, `lem:normal-raised-kl`: the normal cost with the raise, restricted index

`normal_raised_kl` [INC-P009, Lemma `lem:normal-raised-kl`]:
`I(θ_a, w) E G_a(w) ≤ ℓ + c_ζ + 6.82 r` for the index at the raised level
`Λ(ℓ, n) = ℓ + ϑ log₊(ℓ / n)`, `ℓ ≥ 4 Ī`.

As in the paper, `G_a(w)` counts at most the `n` with `Y_n ≤ Λ(ℓ, n)`, `Y` the walk of the
log-likelihood ratios of `θ_a` against `w`, and the raise is at most `c_ζ` once `n ≥ ℓ / (e Ī)`.
Difference of route: the paper follows `Y` from its first passage above `ℓ + c_ζ` after the count
`ℓ / (e Ī)` (strong Markov property, Wald's identity and Lorden's inequality given the past). Here
the visits of `(-∞, ℓ + c_ζ]` by `Y` are those of `lem:normal-kl` (`llr_walk_passage_visits`), of
cost `ℓ + c_ζ + 6 r`, and the other counts are `n ≤ ℓ / (e I)` with `Y_n > ℓ`, of cost at most
`0.82 r` by Chebyshev's inequality (`sum_chebyshev_le`). -/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.P009

/-- The sum over the counts `n ≤ N`, `N I ≤ 0.368 ℓ`, of Chebyshev's bounds
`n (2 r I) / (ℓ - n I)²` is at most `0.82 r / I` when `ℓ ≥ 4 I`. -/
lemma sum_chebyshev_le {ℓ I r : ℝ} (hI : 0 < I) (hℓ : 4 * I ≤ ℓ) (hr : 0 ≤ r) {N : ℕ}
    (hN : N * I ≤ 0.368 * ℓ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * (2 * r * I) / (ℓ - (k + 1 : ℕ) * I) ^ 2 ≤
      0.82 * r / I := by
  have hℓ0 : 0 < ℓ := by linarith
  have hsum : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) = N * (N + 1) / 2 := by
    clear hN
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc _ ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * (2 * r * I / (0.632 * ℓ) ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h1 : ((k + 1 : ℕ) : ℝ) * I ≤ N * I :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 hk)) hI.le
        rw [mul_div_assoc]
        gcongr
        linarith
    _ = (N * I) * (N * I + I) * r / ((0.632 * ℓ) ^ 2 * I) := by
        rw [← Finset.sum_mul, hsum]
        field_simp
    _ ≤ (0.368 * ℓ) * (0.368 * ℓ + ℓ / 4) * r / ((0.632 * ℓ) ^ 2 * I) := by
        gcongr
        linarith
    _ ≤ 0.82 * r / I := by
        rw [div_le_div_iff₀ (by positivity) hI]
        have : 0 ≤ r * I * ℓ ^ 2 := by positivity
        nlinarith

section Walk

open InformationTheory Real

open ProbabilityTheory (cgf integrableExpSet HasLaw iIndepFun variance_eq_sub)

variable {𝔪 : Measure ℝ} {a₁ a₂ θa w vm vp : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
  {X : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Lemma `lem:normal-raised-kl`] Chebyshev's inequality for the walk `Y` of the
log-likelihood ratios of `θ_a` against `w` under `P_{θ_a}`: for `n I < ℓ`,
`P(Y_n > ℓ) ≤ n (2 r I) / (ℓ - n I)²`, `I = I(θ_a, w)`, `r = v₊ / v₋`. -/
lemma measure_lt_llr_walk_le [NeZero 𝔪] [IsProbabilityMeasure ℙ]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) = vp)
    (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂)
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θa) ℙ) (hXind : iIndepFun X ℙ) {ℓ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hnℓ : n * (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal < ℓ) :
    let I := (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal
    ℙ {ω | ℓ < ∑ i ∈ Finset.range n, ((θa - w) * X i ω + (cgf id 𝔪 w - cgf id 𝔪 θa))} ≤
      ENNReal.ofReal (n * (2 * (vp / vm) * I) / (ℓ - n * I) ^ 2) := by
  intro I
  obtain ⟨hφ2, hφ1, hφsq⟩ := llr_step_moments h𝔪 hA hvm hvp hθa hw
  set φ : ℝ → ℝ := fun x ↦ (θa - w) * x + (cgf id 𝔪 w - cgf id 𝔪 θa)
  have hφm : Measurable φ := by fun_prop
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc : 0 < ℓ / n - I := by rw [sub_pos, lt_div_iff₀' hn0]; exact hnℓ
  have hU : ∀ i : Fin n, MemLp (φ ∘ X i) 2 ℙ := fun i ↦ (hX i).memLp_comp hφ2
  have hmean : ∀ i : Fin n, ∫ ω, (φ ∘ X i) ω ∂ℙ = I := fun i ↦
    ((hX i).integral_comp hφm.aestronglyMeasurable).trans hφ1
  have hvar : ∀ i : Fin n, ProbabilityTheory.variance (φ ∘ X i) ℙ ≤ 2 * (vp / vm) * I := fun i ↦ by
    rw [variance_eq_sub (hU i), hmean i]
    have h1 := (hX i).integral_comp (f := φ ^ 2) (hφm.pow_const 2).aestronglyMeasurable
    rw [Pi.pow_comp] at h1
    rw [h1]
    exact sub_le_iff_le_add'.2 hφsq
  have h := P001.measure_le_abs_mean_sub_le hn hU
    ((hXind.comp (fun _ ↦ φ) fun _ ↦ hφm).precomp Fin.val_injective) hmean hvar hc
  refine (measure_mono fun ω hω ↦ ?_).trans (h.trans_eq ?_)
  · have h1 : ∑ i : Fin n, (φ ∘ X i) ω = ∑ i ∈ Finset.range n, φ (X i ω) :=
      Fin.sum_univ_eq_sum_range (fun i ↦ φ (X i ω)) n
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [h1, one_div_mul_eq_div]
    refine le_trans (sub_le_sub_right ?_ I) (le_abs_self _)
    gcongr
  · congr 1
    field_simp

end Walk

/-- [INC-P009, Lemma `lem:normal-raised-kl`] Let `𝒜 = [a₁, a₂]` be compact, `ϑ ∈ (0, 1]`,
`θ_a < w` in `𝒜`, `I = I(θ_a, w)`, `ℓ ≥ 4 Ī` with `Ī = max_{θ, λ ∈ 𝒜} I(θ, λ)`, and let arm `a`,
of parameter `θ_a`, have the frozen index `I_a(n) = U^{Λ(ℓ, n)}_{a,n}` at the raised level
`Λ(ℓ, n) = ℓ + ϑ log₊(ℓ / n)`, and `G_a(w) = #{n ≥ 1 : I_a(n) ≥ w}`. Then
`I E G_a(w) ≤ ℓ + c_ζ + 6.82 r`, where `c_ζ = ϑ log₊(e Ī)` and `r = v₊ / v₋`.

A count `n` of `G_a(w)` has `Y_n ≤ Λ(ℓ, n)`; either `Y_n ≤ ℓ + c_ζ`, or `Y_n > ℓ` and
`n ≤ ℓ / (e I)`. `ϑ ≤ 1`, `SigmaFinite 𝔪` and the measurability of the samples, of the frozen type,
are not used. -/
@[nolint unusedArguments]
theorem normal_raised_kl (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (_hϑ₁ : ϑ ≤ 1)
    {θa w : ℝ} (hθa : θa ∈ Set.Icc a₁ a₂) (hw : w ∈ Set.Icc a₁ a₂) (hθw : θa < w) {ℓ : ℝ}
    (hℓ : 4 * sSup ((fun p : ℝ × ℝ ↦
      (InformationTheory.klDiv (𝔪.expFamily id p.1) (𝔪.expFamily id p.2)).toReal) ''
        (Set.Icc a₁ a₂ ×ˢ Set.Icc a₁ a₂)) ≤ ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (_hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θa) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let Ibar := sSup ((fun p : ℝ × ℝ ↦
      (InformationTheory.klDiv (𝔪.expFamily id p.1) (𝔪.expFamily id p.2)).toReal) ''
        (Set.Icc a₁ a₂ ×ˢ Set.Icc a₁ a₂))
    let cζ := ϑ * Real.posLog (Real.exp 1 * Ibar)
    let G : Ω → ℕ∞ := fun ω ↦ {n : ℕ | 1 ≤ n ∧
      w ≤ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * Real.posLog (ℓ / n)) n
        ((∑ i ∈ Finset.range n, X i ω) / n)}.encard
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        ∫⁻ ω, (G ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (ℓ + cζ + 6.82 * (vmax / vmin)) := by
  intro ψ vmin vmax Ibar cζ G
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  have hvp : 0 ≤ vmax := by
    have := iteratedDeriv_two_cgf_mem_Icc hA (vm := vmin) (vp := vmax) rfl rfl hθa
    exact hv0.le.trans (this.1.trans this.2)
  set I := (InformationTheory.klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal with hIdef
  have hd : 0 < w - θa := sub_pos.2 hθw
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) (hquad θa hθa w hw).1
  -- `I ≤ Ī ≤ ℓ / 4`
  have hIbar : I ≤ Ibar := by
    refine le_csSup ⟨vmax * (a₂ - a₁) ^ 2 / 2, ?_⟩ ⟨(θa, w), ⟨hθa, hw⟩, rfl⟩
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    refine (hquad _ h1 _ h2).2.trans ?_
    have h3 : (p.2 - p.1) ^ 2 ≤ (a₂ - a₁) ^ 2 :=
      sq_le_sq' (by linarith [h1.2, h2.1]) (by linarith [h1.1, h2.2])
    gcongr
  have hℓ4 : 4 * I ≤ ℓ := (mul_le_mul_of_nonneg_left hIbar (by norm_num)).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hcζ : 0 ≤ cζ := mul_nonneg hϑ.le Real.posLog_nonneg
  have he := Real.exp_pos 1
  set Y : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ((θa - w) * X i ω + (ψ w - ψ θa))
  set N := ⌊ℓ / (Real.exp 1 * I)⌋₊
  have hNI : N * I ≤ 0.368 * ℓ := by
    have h1 : (N : ℝ) ≤ ℓ / (Real.exp 1 * I) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le (by positivity : 0 ≤ N * I)
    linarith
  -- the counts at which the index is at least `w`
  have hG : ∀ ω, (G ω : ℝ≥0∞) ≤
      ∑' n : ℕ, ({ω | Y (n + 1) ω ≤ ℓ + cζ}.indicator (fun _ ↦ 1) ω +
        {ω | n < N ∧ ℓ < Y (n + 1) ω}.indicator (fun _ ↦ 1) ω) := by
    intro ω
    have h1 : {n : ℕ | 1 ≤ n ∧ w ≤ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂
        (ℓ + ϑ * Real.posLog (ℓ / n)) n ((∑ i ∈ Finset.range n, X i ω) / n)} ⊆
        Nat.succ '' {n : ℕ | Y (n + 1) ω ≤ ℓ + cζ ∨ (n < N ∧ ℓ < Y (n + 1) ω)} := by
      rintro n ⟨hn, hwn⟩
      refine ⟨n - 1, ?_, by simp only [Nat.succ_eq_add_one]; omega⟩
      simp only [Set.mem_ofPred_eq, Nat.sub_add_cancel hn]
      have hY : Y n ω ≤ ℓ + ϑ * Real.posLog (ℓ / n) := by
        by_contra! h
        exact (glrIndex_lt_of_lt_llr hA hθa hw hθw
          (add_nonneg hℓ0.le (mul_nonneg hϑ.le Real.posLog_nonneg)) hn (fun i ↦ X i ω) h).not_ge hwn
      refine (le_or_gt (Y n ω) (ℓ + cζ)).imp_right fun h ↦ ⟨?_, by linarith⟩
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h2 : Real.exp 1 * Ibar < ℓ / n := by
        by_contra! h3
        have h4 := mul_le_mul_of_nonneg_left (Real.monotoneOn_posLog
          (Set.mem_Ici.2 (by linarith [div_pos hℓ0 hn0]))
          (Set.mem_Ici.2 (by linarith [div_pos hℓ0 hn0])) h3) hϑ.le
        linarith
      have h5 : n ≤ N := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ hn0]
        exact (mul_le_mul_of_nonneg_left hIbar he.le).trans h2.le
      omega
    have h2 := (Set.encard_le_encard h1).trans_eq (Nat.succ_injective.encard_image _)
    refine (ENat.toENNReal_le.2 h2).trans ?_
    rw [← ENNReal.tsum_indicator_one]
    refine tsum_le_tsum fun n ↦ ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  have hYm : ∀ n, AEMeasurable (Y n) ℙ := fun n ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hX i).aemeasurable.const_mul _).add_const _
  have hm1 : ∀ n, NullMeasurableSet {ω | Y (n + 1) ω ≤ ℓ + cζ} ℙ := fun n ↦
    nullMeasurableSet_le (hYm _) aemeasurable_const
  have hm2 : ∀ n, NullMeasurableSet {ω | n < N ∧ ℓ < Y (n + 1) ω} ℙ := fun n ↦
    (NullMeasurableSet.const (n < N)).inter (nullMeasurableSet_lt aemeasurable_const (hYm _))
  -- the counts at which only the raise keeps the index above `w`: Chebyshev's inequality
  have hearly : ∑' n : ℕ, ℙ {ω | n < N ∧ ℓ < Y (n + 1) ω} ≤
      ENNReal.ofReal (0.82 * (vmax / vmin) / I) := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      simp only [Finset.mem_range] at hn
      simp [hn]]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal
      (sum_chebyshev_le hI0 hℓ4 (div_nonneg hvp hv0.le) hNI))
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    refine Finset.sum_le_sum fun n hn ↦ (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦
      hω.2)).trans (measure_lt_llr_walk_le h𝔪 hA rfl rfl hθa hw hX hXind (Nat.succ_pos n) ?_)
    have h1 : ((n + 1 : ℕ) : ℝ) * I ≤ N * I :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 hn)) hI0.le
    linarith
  have h1 : ∫⁻ ω, (G ω : ℝ≥0∞) ∂ℙ ≤ ENNReal.ofReal ((ℓ + cζ + 6.82 * (vmax / vmin)) / I) := by
    refine (lintegral_mono hG).trans ?_
    rw [lintegral_tsum fun n ↦ (aemeasurable_const.indicator₀ (hm1 n)).fun_add
      (aemeasurable_const.indicator₀ (hm2 n))]
    simp_rw [lintegral_add_left' (aemeasurable_const.indicator₀ (hm1 _)),
      lintegral_indicator_const₀ (hm1 _), lintegral_indicator_const₀ (hm2 _), one_mul]
    rw [tsum_add]
    refine (add_le_add (tsum_measure_llr_walk_le h𝔪 hA rfl rfl hθa hw hθw
      (by positivity) hX hXind) hearly).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left h1 zero_le).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hI0.le, mul_div_cancel₀ _ hI0.ne']

end Incognita.P009
