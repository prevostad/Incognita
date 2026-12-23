/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Ma3Decomp
public import Incognita.P009.Ma3Tail
public import Incognita.P009.Ucb2l

/-! # P009, `thm:ma3`(ii): the second and third orders of `MA-3`

With `L = log T` and `ℓ_T = L - (3/2) log L - log log L - y` (for `T` large):

* `ma3_cost_le` (Step 1 of the paper's proof, for every `T ≥ 3`): `ma3_decomp` with the tails of
  `lem:ma3-tail`;
* `ma3_second_term_le` (Step 4): for the gaps `Δ` with `√(2 ℓ_T) Δ ≤ 8 log log L`, the second term
  of `Ψ` is at most `L - 2 log L + 2 log log log L + O(1)`, about `(log L) / 2` below `ℓ_T`. It
  covers the band and the tiny gaps of the paper (Steps 4 and 5) together, since the exit count is
  computed at the largest of these gaps;
* `eventually_ma3_conditions`: the conditions "`log T` large";
* `ma3_cost_le_of_conditions`: the three regimes at a horizon `T` that satisfies them, with an error
  `δ`;
* `ma3_upper_third`: the frozen statement of [INC-P009, Theorem `thm:ma3`(ii)]. The sequence `ε_T`
  is not explicit: it is the smallest admissible error
  (`exists_tendsto_zero_of_forall_eventually`).
-/

@[expose] public section

open MeasureTheory Filter Topology Learning Bandits Incognita.StochasticBandits

open Real (exp log exp_pos)

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf HasLaw iIndepFun)

namespace Incognita.P009

/-- If a closed condition `P T δ` on the error `δ` holds eventually for every `δ > 0`, it holds
eventually for a sequence of errors `ε_T → 0`. -/
lemma exists_tendsto_zero_of_forall_eventually {P : ℕ → ℝ → Prop}
    (hcl : ∀ T, IsClosed {δ | P T δ}) (h : ∀ δ, 0 < δ → ∀ᶠ T in atTop, P T δ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ T in atTop, P T (ε T) := by
  have hbdd : ∀ T, BddBelow {δ | 0 ≤ δ ∧ P T δ} := fun T ↦ ⟨0, fun δ hδ ↦ hδ.1⟩
  refine ⟨fun T ↦ sInf {δ | 0 ≤ δ ∧ P T δ}, ?_, ?_⟩
  · refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun T ↦
      hc.trans_le (Real.sInf_nonneg fun δ hδ ↦ hδ.1), fun c hc ↦ ?_⟩
    filter_upwards [h (c / 2) (half_pos hc)] with T hT
    exact (csInf_le (hbdd T) ⟨(half_pos hc).le, hT⟩).trans_lt (half_lt_self hc)
  · filter_upwards [h 1 one_pos] with T hT
    exact ((isClosed_Ici.inter (hcl T)).csInf_mem ⟨1, zero_le_one, hT⟩ (hbdd T)).2

/-- [INC-P009, proof of Theorem `thm:ma3`(ii), Step 1] For `MA-3` at a horizon `T ≥ 3`, a
sub-optimal arm `a` of gap `Δ` and `η ∈ (0, 1)`: with `ψ` at most each of the three terms of the
cost function of `lem:ma3-normal`(ii), `b = √(2 ℓ_T)`, `F = T φ(b) / b³` and
`χ(u) = (u²/2 + u + 1) e^{-u}`,
`𝒦_inf (E N_a(T) - 1) ≤ ψ (1 + (2/η³) (n_p φ(b)/b + 2 √(62 k_M K e^{-c_M} / T) / Δ))
+ (F χ(b (1 - η) Δ) + 31 k_M K e^{-c_M}) / (1 - η)²`. -/
lemma ma3_cost_le {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ)
    (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1) (hy : exp y < 2 * √Real.pi) {T : ℕ}
    (hT : Fintype.card α ≤ T) (hT3 : 3 ≤ T) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg
      (gaussianIndex fun _ N ↦ ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N))
    (θ : α → ℝ) {a : α} (ha : θ a < ⨆ k, θ k) {η : ℝ} (hη : η ∈ Set.Ioo 0 1) :
    let K := Fintype.card α
    let Δ := (⨆ k, θ k) - θ a
    let Λ : ℕ → ℝ := fun n ↦ ma3Level kM cM γ Y₀ y ϑ K T n
    let b := √(2 * ma3Plateau cM y T)
    let np : ℝ := T / (kM * K * (exp (ma3Plateau cM y T - cM) - 1))
    ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ ≤ ma3Plateau cM y T + 5.2 ∧
      ψ ≤ 1 / 2 + Λ (max {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - √(2 * Λ s) <
        -√(2 * log (log T))}.ncard 1) + Λ 1 * cdf (gaussianReal 0 1) (-√(2 * log (log T))) ∧
      ψ ≤ 1 + (cM + γ * log (1 + Y₀)) + log (1 + T * Δ ^ 2 / (kM * K)) ∧
      (expFamilyKinf (gaussianReal 0 1) θ a).toReal *
        (∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
        ψ * (1 + 2 / η ^ 3 * (np * (gaussianPDFReal 0 1 b / b) +
          2 * √(62 * kM * K * exp (-cM) / T) / Δ)) +
        (T * gaussianPDFReal 0 1 b / b ^ 3 * (((b * ((1 - η) * Δ)) ^ 2 / 2 +
          b * ((1 - η) * Δ) + 1) * exp (-(b * ((1 - η) * Δ)))) + 31 * kM * K * exp (-cM)) /
            (1 - η) ^ 2 := by
  intro K Δ Λ b np
  have hK2 : 2 ≤ K := Fintype.one_lt_card
  have hΔ : 0 < Δ := sub_pos.2 ha
  have h1η : 0 < 1 - η := by linarith [hη.2]
  have hx : 0 < (1 - η) * Δ := mul_pos h1η hΔ
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdec := ma3_decomp hkM hcM hγ hY₀ hϑ hy hT hT3 alg halg θ a ha hη hξ hξind
  have hsplit := ma3_fall_split (y := y) hkM hcM hγ hY₀ hϑ hy hK2 hT3 hξ hξind
  have hp := ma3_fall_plateau hkM hcM hγ hY₀ hϑ hy hK2 hT3 hξ hξind hx hΔ
  have hb := ma3_fall_branch (y := y) hkM hcM hγ hY₀ hϑ hy hK2 hT3 hξ hξind hx hΔ
  have hψ0 := (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦
    ProbabilityTheory.cdf_nonneg _ _)).trans (ma3_normal_sum_le (y := y) (K := K) (T := T)
      hkM hcM hγ hY₀ hϑ (by omega) (by omega) hΔ).2
  simp only at hdec hsplit hp hb hψ0
  set S : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
  set term : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ -((∑ i ∈ Finset.range k, ξ i ω) / k) -
    √(2 * min (ma3Plateau cM y T) (cM + log (1 + T / (kM * K * k))) / k)
  have htm : ∀ k, Measurable fun ω ↦ (term k ω : EReal) := fun k ↦
    measurable_coe_real_ereal.comp (by fun_prop)
  set D : (ℕ → ℝ) → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T,
    (-((∑ i ∈ Finset.range k, ξ i ω) / k) - √(2 * ma3Level kM cM γ Y₀ y ϑ K T k) / √((k : ℕ) : ℝ))
  set Dp : (ℕ → ℝ) → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ np}, (term k ω : EReal)
  set Db : (ℕ → ℝ) → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | np < k ∧ k ≤ T}, (term k ω : EReal)
  have hDpm : Measurable Dp := Measurable.biSup _ (Set.to_countable _) fun k _ ↦ htm k
  have hDbm : Measurable Db := Measurable.biSup _ (Set.to_countable _) fun k _ ↦ htm k
  -- the mean of the truncated fall
  have hint : ∀ X : (ℕ → ℝ) → EReal, Measurable X →
      Integrable (fun ω ↦ (min (max (X ω) 0) (Δ : EReal)).toReal) P := by
    intro X hX
    refine Integrable.of_bound ((hX.max measurable_const).min
      measurable_const).ereal_toReal.aestronglyMeasurable Δ (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨h1, h2, -⟩ := toReal_min_max_mem (X := X ω) hΔ
    rwa [Real.norm_of_nonneg h1]
  have hE : ∫ ω, min (max (D ω) 0) Δ ∂P ≤ Δ * np * gaussianPDFReal 0 1 b / b +
      2 * √(62 * kM * K * exp (-cM) / T) := by
    refine le_trans ?_ (add_le_add hp.2 hb.2)
    rw [← integral_add (hint Dp hDpm) (hint Db hDbm)]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ le_min (le_max_right _ _) hΔ.le)
      ((hint Dp hDpm).add (hint Db hDbm)) ?_
    filter_upwards [hsplit] with ω hω
    have hcoe : ((min (max (D ω) 0) Δ : ℝ) : EReal) = min (max (D ω : EReal) 0) Δ := by
      rw [EReal.coe_strictMono.monotone.map_min, EReal.coe_strictMono.monotone.map_max,
        EReal.coe_zero]
    have hmono : ∀ X : EReal, (D ω : EReal) ≤ X →
        min (max (D ω) 0) Δ ≤ (min (max X 0) (Δ : EReal)).toReal := by
      intro X hX
      have h0 : (0 : EReal) ≤ min (max X 0) Δ :=
        le_min (le_max_right _ _) (by exact_mod_cast hΔ.le)
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top Δ) (min_le_right _ _))
        (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0), hcoe]
      exact min_le_min_right _ (max_le_max_right _ hX)
    have h1 := (toReal_min_max_mem (X := Dp ω) hΔ).1
    have h2 := (toReal_min_max_mem (X := Db ω) hΔ).1
    rcases le_max_iff.1 hω with h | h
    · exact (hmono _ h).trans (le_add_of_nonneg_right h2)
    · exact (hmono _ h).trans (le_add_of_nonneg_left h1)
  -- the tail of the fall
  have hTx : 0 < T * ((1 - η) * Δ) ^ 2 := by
    have : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    positivity
  have htail : ∀ (X : (ℕ → ℝ) → EReal) (B : ℝ), 0 ≤ B →
      ENNReal.ofReal (T * ((1 - η) * Δ) ^ 2) * P {ω | (((1 - η) * Δ : ℝ) : EReal) < X ω} ≤
        ENNReal.ofReal B →
      T * ((1 - η) * Δ) ^ 2 * P.real {ω | (((1 - η) * Δ : ℝ) : EReal) < X ω} ≤ B := by
    intro X B hB h
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hTx.le, ENNReal.toReal_ofReal hB] at this
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith [ma3Plateau_pos hcM y T])
  have hφ := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  have h1 := htail Dp _ (by positivity) hp.1
  have h2 := htail Db _ (by positivity) hb.1
  have h3 : P.real {ω | (1 - η) * Δ < D ω} ≤
      P.real {ω | (((1 - η) * Δ : ℝ) : EReal) < Dp ω} +
        P.real {ω | (((1 - η) * Δ : ℝ) : EReal) < Db ω} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsplit] with ω hω hD
    exact lt_max_iff.1 ((EReal.coe_lt_coe_iff.2 hD).trans_le hω)
  refine ⟨_, hψ0, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, hdec.trans (add_le_add ?_ ?_)⟩
  · refine mul_le_mul_of_nonneg_left ?_ hψ0
    have hη3 : 0 ≤ 2 / η ^ 3 := by have := hη.1; positivity
    rw [mul_div_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hη3)
    rw [div_le_iff₀ hΔ]
    refine hE.trans_eq ?_
    field_simp
  · rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h3 hTx.le
    calc _ = T * ((1 - η) * Δ) ^ 2 * P.real {ω | (1 - η) * Δ < D ω} / 2 := by ring
      _ ≤ _ := by linarith

/-- [INC-P009, proof of Theorem `thm:ma3`(ii), Step 4, the exit count] Let `L = log T`,
`a = log L`, `c = log a` and `ℓ = ℓ_T`. A gap `Δ` with `√(2ℓ) Δ ≤ 8 c` stays above the boundary up
to the count `s₀ = ⌊ℓ² / (32 c²)⌋`, where the level is at most `L - 2 a + 2 log c + O(1)`: the
second term of the cost function `Ψ` is at most this. -/
lemma ma3_second_term_le {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ)
    (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1) {K T : ℕ} (hK : 1 ≤ K) {L a c ℓ Δ : ℝ}
    (hL : L = log T) (ha : a = log L) (hc : c = log a) (hℓ : ℓ = ma3Plateau cM y T)
    (hc1 : 1 ≤ c) (ha2 : 2 ≤ a) (haL : 100 * a ≤ L) (hℓL : 3 / 4 * L ≤ ℓ) (hℓL' : ℓ ≤ L)
    (hM : log (kM * K) + 2 * a ≤ L / 4) (hΔ : 0 < Δ) (hΔc : √(2 * ℓ) * Δ ≤ 8 * c) :
    let Λ : ℕ → ℝ := fun n ↦ ma3Level kM cM γ Y₀ y ϑ K T n
    1 / 2 + Λ (max {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - √(2 * Λ s) <
        -√(2 * log (log T))}.ncard 1) + Λ 1 * cdf (gaussianReal 0 1) (-√(2 * log (log T))) ≤
      L - 2 * a + 2 * log c + (3 / 2 + (cM + γ * log (1 + Y₀)) + log (1 + 1 / (kM * K)) +
        log 256) := by
  intro Λ
  have hca : c ≤ a := by
    rw [hc]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < a)]
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hM0 : 0 < kM * K := by positivity
  have hT0 : (0 : ℝ) < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have hTL : exp L = T := by rw [hL, Real.exp_log hT0]
  have haL' : exp a = L := by rw [ha, Real.exp_log hL0]
  have hΛmono : ∀ n n', 1 ≤ n → n ≤ n' → Λ n' ≤ Λ n := fun n n' hn hnn ↦
    ma3Level_le_of_le hkM hcM hγ hY₀ hϑ.1 hK hn hnn
  rw [← hL, ← ha]
  -- the count `s₀`
  set q : ℝ := ℓ ^ 2 / (32 * c ^ 2) with hq
  have hq1 : 1 ≤ q := by
    rw [hq, one_le_div (by positivity)]
    have := pow_le_pow_left₀ (by positivity) (by linarith : 6 * c ≤ ℓ) 2
    linarith [sq_nonneg c]
  set s₀ : ℕ := ⌊q⌋₊
  have hs1 : 1 ≤ s₀ := (Nat.one_le_floor_iff _).2 hq1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hsq : (s₀ : ℝ) ≤ q := Nat.floor_le (by positivity)
  have hsq' : q / 2 ≤ s₀ := by
    have h1 : q < s₀ + 1 := Nat.lt_floor_add_one q
    have h2 : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs1
    linarith
  -- the level at `s₀`, from below
  have hlow : 0.72 * ℓ ≤ Λ s₀ := by
    refine le_trans (le_min (by rw [← hℓ]; linarith) ?_)
      (lower_le_ma3Level (y := y) hkM hγ hY₀ hϑ.1 s₀)
    have h1 : log (T / (kM * K * s₀)) = L - (log (kM * K) + log s₀) := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul hM0.ne' hs0.ne', hL]
    have h2 : log s₀ ≤ 2 * a := by
      rw [ha, ← Real.log_rpow hL0]
      refine Real.log_le_log hs0 (hsq.trans ?_)
      rw [Real.rpow_two, hq, div_le_iff₀ (by positivity)]
      exact (pow_le_pow_left₀ hℓ0.le hℓL' 2).trans (le_mul_of_one_le_right (by positivity)
        (by linarith [one_le_pow₀ hc1 (n := 2)]))
    have h3 : log (T / (kM * K * s₀)) ≤ log (1 + T / (kM * K * s₀)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  -- the gap is below the boundary at `s₀`
  have hexit : Δ * √(s₀ : ℝ) - √(2 * Λ s₀) < -√(2 * a) := by
    have h1 : Δ * √(s₀ : ℝ) ≤ √ℓ := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hs0.le]
      have h2 : 2 * ℓ * Δ ^ 2 ≤ 64 * c ^ 2 := by
        have h3 := pow_le_pow_left₀ (by positivity) hΔc 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
        linarith
      calc Δ ^ 2 * s₀ ≤ Δ ^ 2 * q := by gcongr
        _ = 2 * ℓ * Δ ^ 2 * ℓ / (64 * c ^ 2) := by rw [hq]; ring
        _ ≤ 64 * c ^ 2 * ℓ / (64 * c ^ 2) := by gcongr
        _ = ℓ := by field_simp
    have h2 : 1.2 * √ℓ ≤ √(2 * Λ s₀) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hℓ0.le]
      linarith
    have h3 : √(2 * a) < 0.2 * √ℓ := by
      rw [Real.sqrt_lt' (by positivity), mul_pow, Real.sq_sqrt hℓ0.le]
      linarith
    linarith
  have hcount := (le_ncard_iff_sub_lt (β := fun s ↦ √(2 * Λ s)) (fun n n' hn hnn ↦
    Real.sqrt_le_sqrt (by linarith [hΛmono n n' hn hnn])) hΔ _ hs1).2 hexit
  have h1 := hΛmono _ _ hs1 (hcount.trans (le_max_left _ 1))
  -- the level at `s₀`, from above
  have h2 : Λ s₀ ≤ cM + γ * log (1 + Y₀) + log (1 + T / (kM * K * s₀)) :=
    ma3Level_le_upper hkM hγ hY₀ s₀
  have h3 : log (1 + T / (kM * K * s₀)) ≤
      log (1 + 1 / (kM * K)) + L + log 256 + 2 * log c - 2 * a := by
    have h4 : log ((1 + 1 / (kM * K)) * (T * 256 * c ^ 2 / L ^ 2)) =
        log (1 + 1 / (kM * K)) + L + log 256 + 2 * log c - 2 * a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul hT0.ne' (by norm_num), Real.log_pow, Real.log_pow, ← hL, ← ha]
      push_cast
      ring
    rw [← h4]
    refine Real.log_le_log (by positivity) ?_
    have h5 : 1 ≤ T * 256 * c ^ 2 / L ^ 2 := by
      rw [one_le_div (by positivity)]
      have h6 : L ^ 2 ≤ T * 256 := by
        have h7 := Real.quadratic_le_exp_of_nonneg hL0.le
        rw [hTL] at h7
        linarith [sq_nonneg L]
      exact h6.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc1))
    have h6 : T / (kM * K * s₀) ≤ 1 / (kM * K) * (T * 256 * c ^ 2 / L ^ 2) := by
      have h7 : L ^ 2 / (256 * c ^ 2) ≤ s₀ := by
        refine le_trans ?_ hsq'
        rw [hq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h8 := pow_le_pow_left₀ hL0.le (by linarith : L ≤ 2 * ℓ) 2
        have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ 64 * c ^ 2)
        linarith
      calc _ ≤ T / (kM * K * (L ^ 2 / (256 * c ^ 2))) := by gcongr
        _ = _ := by field_simp
    rw [add_mul, one_mul]
    exact add_le_add h5 h6
  -- the tail term
  have h5 : Λ 1 * cdf (gaussianReal 0 1) (-√(2 * a)) ≤ 1 := by
    have h6 : Λ 1 ≤ 2 * L := by
      refine (ma3Level_le_plateau hϑ.2 1).trans ?_
      rw [← hℓ, Nat.cast_one, div_one, one_mul,
        Real.posLog_eq_log (by rw [abs_of_pos hℓ0]; linarith)]
      linarith [Real.log_le_sub_one_of_pos hℓ0]
    have h7 : cdf (gaussianReal 0 1) (-√(2 * a)) ≤ 1 / (2 * L) := by
      have h8 : 1 ≤ √(2 * a) := Real.one_le_sqrt.2 (by linarith)
      refine (cdf_neg_le_gaussianPDFReal_div (by linarith)).trans ((div_le_self
        (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) h8).trans ?_)
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt (by linarith),
        mul_div_cancel_left₀ _ two_ne_zero, Real.exp_neg, haL', one_div, mul_inv]
      gcongr
      exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    calc _ ≤ 2 * L * (1 / (2 * L)) := by
          gcongr
          exact ProbabilityTheory.cdf_nonneg _ _
      _ = 1 := by field_simp
  linarith

/-- [INC-P009, proof of Theorem `thm:ma3`(ii), "`log T` large"] The conditions on `L = log T` used
in `ma3_cost_le_of_conditions`, with `a = log L`, `c = log a` and `ℓ = L - (3/2) a - c - y`. -/
lemma eventually_ma3_conditions {E δ : ℝ} (hE : E < 1 / 2) (hδ : 0 < δ) (y m l₀ k₁ k₂ B C₁ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ a c ℓ : ℝ, a = log L → c = log a → ℓ = L - 3 / 2 * a - c - y →
      (1 ≤ c ∧ 2 ≤ a ∧ 100 * a ≤ L) ∧ (3 / 4 * L ≤ ℓ ∧ ℓ ≤ L ∧ l₀ ≤ ℓ) ∧ m + 2 * a ≤ L / 4 ∧
        k₁ * (L ^ 4 * exp (-(1 / 2) * L)) ≤ δ / 4 ∧ k₂ * a ^ 3 ≤ √√L ∧
        B / (1 - 1 / a) ^ 2 ≤ B + δ / 4 ∧ 2 / a ≤ δ / 4 ∧
        E * (L / ℓ) ^ (3 / 2 : ℝ) / (1 - 1 / a) ^ 2 ≤ (E + 1 / 2) / 2 ∧
        2 * log c + c + C₁ + y ≤ (1 / 2 - E) / 2 * a := by
  have hla := Real.tendsto_log_atTop
  have hlc := hla.comp hla
  have hdiv : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hη : Tendsto (fun L : ℝ ↦ (1 - 1 / log L) ^ 2) atTop (𝓝 1) := by
    simpa using ((hinv.comp hla).const_sub 1).pow 2
  -- the ratio `L / ℓ_T`
  have hratio : Tendsto (fun L : ℝ ↦ L / (L - 3 / 2 * log L - log (log L) - y)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℝ ↦ (1 - 3 / 2 * (log L / L) - log (log L) / log L * (log L / L) -
        y * (1 / L))⁻¹) atTop (𝓝 1) := by
      have := ((((hdiv.const_mul (3 / 2)).const_sub 1).sub ((hdiv.comp hla).mul hdiv)).sub
        (hinv.const_mul y)).inv₀ (by norm_num)
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hla.eventually_gt_atTop 0] with L h2 h3
    rw [← one_div, div_eq_div_iff_comm, ← sub_eq_zero]
    field_simp
    ring
  have hlim : Tendsto (fun L : ℝ ↦ E * (L / (L - 3 / 2 * log L - log (log L) - y)) ^ (3 / 2 : ℝ) /
      (1 - 1 / log L) ^ 2) atTop (𝓝 E) := by
    have h := ((hratio.rpow_const (p := 3 / 2) (Or.inl one_ne_zero)).const_mul E).div hη
      one_ne_zero
    rw [Real.one_rpow, mul_one, div_one] at h
    exact h
  have hB : Tendsto (fun L : ℝ ↦ B / (1 - 1 / log L) ^ 2) atTop (𝓝 B) := by
    have h := (tendsto_const_nhds (x := B)).div hη one_ne_zero
    rw [div_one] at h
    exact h
  have hexp : Tendsto (fun L : ℝ ↦ k₁ * (L ^ 4 * exp (-(1 / 2) * L))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1 / 2) (by norm_num)).const_mul k₁
  have hpow : ∀ᶠ L : ℝ in atTop, k₂ * log L ^ 3 ≤ √√L := by
    have hk : 0 < 1 / (|k₂| + 1) ^ 4 := by positivity
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 12)).def hk, eventually_ge_atTop 1]
      with L h1 h2
    have h3 := Real.log_nonneg h2
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by linarith),
      one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    have h4 : (|k₂| + 1) * log L ^ 3 ≤ √√L := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [show √√L ^ 4 = (√√L ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
      exact le_trans (le_of_eq (by ring)) h1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h4
    linarith [le_abs_self k₂]
  have hκ : 0 < (1 / 2 - E) / 12 := by linarith
  have hc : ∀ᶠ x : ℝ in atTop, log x ≤ (1 / 2 - E) / 12 * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.def hκ, eventually_ge_atTop 0] with x h1 h2
    rw [id, Real.norm_of_nonneg h2] at h1
    exact (le_abs_self _).trans h1
  have h100 : ∀ᶠ x : ℝ in atTop, 100 * log x ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (by norm_num : (0 : ℝ) < 1 / 100),
      eventually_ge_atTop 0] with x h1 h2
    rw [id, Real.norm_of_nonneg h2] at h1
    linarith [(le_abs_self _).trans h1]
  filter_upwards [hlc.eventually_ge_atTop 1, hla.eventually_ge_atTop 2, h100,
    eventually_ge_atTop (10 * |y| + 10 * |m| + 2 * |l₀|), hla.eventually_ge_atTop |y|,
    hexp.eventually_le_const (by positivity : 0 < δ / 4), hpow,
    hB.eventually_le_const (by linarith : B < B + δ / 4),
    ((hinv.comp hla).const_mul 2).eventually_le_const (by simpa using hδ : 2 * 0 < δ / 4),
    hlim.eventually_le_const (by linarith : E < (E + 1 / 2) / 2), hla.eventually hc,
    hla.eventually_ge_atTop ((|C₁| + |y|) / ((1 / 2 - E) / 4))]
    with L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rintro a c ℓ rfl rfl rfl
  simp only [Function.comp_apply] at h1 h9
  have hca := Real.log_le_sub_one_of_pos (by linarith : 0 < log L)
  have hcc := Real.log_le_sub_one_of_pos (by linarith : 0 < log (log L))
  rw [div_le_iff₀ (by linarith)] at h12
  have := le_abs_self y
  have := neg_abs_le y
  have := le_abs_self m
  have := le_abs_self l₀
  have := le_abs_self C₁
  have := abs_nonneg m
  have := abs_nonneg l₀
  have := abs_nonneg y
  refine ⟨⟨h1, h2, h3⟩, ⟨by linarith, by linarith, by linarith⟩, by linarith, h6, h7, h8,
    by rwa [mul_one_div] at h9, h10, by linarith⟩

/-- [INC-P009, proof of Theorem `thm:ma3`(ii), Step 1, the branch correction] If
`ψ ≤ C + log (1 + v² / M)` and `v ≥ s² ≥ 1`, then `ψ / v ≤ (C + log (1 + 1 / M) + 4) / s`. -/
lemma div_le_of_le_add_log {ψ C M v s : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hs : 1 ≤ s)
    (hsv : s ^ 2 ≤ v) (hψ : ψ ≤ C + log (1 + v ^ 2 / M)) :
    ψ / v ≤ (C + log (1 + 1 / M) + 4) / s := by
  have hv1 : 1 ≤ v := (one_le_pow₀ hs).trans hsv
  have hv0 : 0 < v := by linarith
  have hr1 : s ≤ √v := Real.le_sqrt_of_sq_le hsv
  have hr0 : 0 < √v := by linarith
  have hrv : √v * √v = v := Real.mul_self_sqrt hv0.le
  have h1 : log (1 + v ^ 2 / M) ≤ log (1 + 1 / M) + 4 * √v := by
    have h2 : log (1 + v ^ 2 / M) ≤ log ((1 + 1 / M) * √v ^ 4) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show √v ^ 4 = (√v * √v) ^ 2 by ring, hrv, add_mul, one_mul, one_div_mul_eq_div]
      exact add_le_add (one_le_pow₀ hv1) le_rfl
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_le_sub_one_of_pos hr0]
  have h3 : 0 ≤ C + log (1 + 1 / M) := add_nonneg hC (Real.log_nonneg (by
    have : 0 ≤ 1 / M := by positivity
    linarith))
  have h4 : ψ ≤ (C + log (1 + 1 / M) + 4) * √v := by
    have := mul_le_mul_of_nonneg_left (hs.trans hr1) h3
    linarith
  calc ψ / v ≤ (C + log (1 + 1 / M) + 4) * √v / v := by gcongr
    _ = (C + log (1 + 1 / M) + 4) / √v := by
        rw [div_eq_div_iff hv0.ne' hr0.ne', mul_assoc, hrv]
    _ ≤ _ := by gcongr

/-- [INC-P009, Appendix `sec:pf-ma3`, (M4)] The failure cost at the plateau: for
`ℓ = L - (3/2) log L - log log L - y > 0`, `L = log T`,
`T φ(√(2ℓ)) / (2ℓ)^{3/2} = e^y / (4 √π) · log L · (L / ℓ)^{3/2}`. -/
lemma mul_gaussianPDFReal_div_plateau_eq {T : ℕ} {L ℓ y : ℝ} (hL : L = log T) (hL1 : 1 < L)
    (hℓ : ℓ = L - 3 / 2 * log L - log (log L) - y) (hℓ0 : 0 < ℓ) :
    T * gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ) ^ 3 =
      log L * (exp y / (4 * √Real.pi) * (L / ℓ) ^ (3 / 2 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have ha : 0 < log L := Real.log_pos hL1
  have hT0 : (0 : ℝ) < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have hTexp : T * exp (-ℓ) = L ^ (3 / 2 : ℝ) * log L * exp y := by
    rw [Real.rpow_def_of_pos hL0]
    nth_rw 1 [← Real.exp_log hT0]
    nth_rw 2 [← Real.exp_log ha]
    rw [← hL, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hℓ]
    congr 1
    ring
  rw [mul_gaussianPDFReal_div_eq_ucb2lFun T hℓ0, ucb2lFun, hTexp,
    Real.div_rpow hL0.le hℓ0.le]
  field_simp

/-- [INC-P009, proof of Theorem `thm:ma3`(ii), Step 1, the plateau correction] If
`3/4 log T ≤ ℓ` and `c_M + 1 ≤ ℓ`, then
`n_p φ(√(2ℓ)) / √(2ℓ) ≤ (2 e^{c_M} / M) e^{-(log T) / 2}`. -/
lemma plateau_correction_le {T : ℕ} (hT : 1 ≤ T) {M cM ℓ : ℝ} (hM : 0 < M) (hcM : 0 ≤ cM)
    (hℓ : 3 / 4 * log T ≤ ℓ) (hℓ1 : cM + 1 ≤ ℓ) :
    T / (M * (exp (ℓ - cM) - 1)) * (gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ)) ≤
      2 * exp cM / M * exp (-(1 / 2) * log T) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hφ : gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ) ≤ exp (-ℓ) := by
    refine (div_le_self (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
      (Real.one_le_sqrt.2 (by linarith))).trans ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt (by linarith),
      mul_div_cancel_left₀ _ two_ne_zero]
    exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])))
  have he : exp (ℓ - cM) / 2 ≤ exp (ℓ - cM) - 1 := by linarith [Real.add_one_le_exp (ℓ - cM)]
  calc _ ≤ T / (M * (exp (ℓ - cM) / 2)) * exp (-ℓ) := by
        gcongr
        exact div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) (Real.sqrt_nonneg _)
    _ = 2 * exp cM / M * exp (log T - 2 * ℓ) := by
        rw [Real.exp_sub, show 2 * ℓ = ℓ + ℓ by ring, Real.exp_sub, Real.exp_add,
          Real.exp_log hT0, Real.exp_neg]
        field_simp
    _ ≤ _ := by
        gcongr
        linarith

/-- [INC-P009, proof of Theorem `thm:ma3`(ii), Steps 1 to 5] The cost of `MA-3` at a horizon `T`
satisfying the conditions of `eventually_ma3_conditions`, with an error `δ`. -/
lemma ma3_cost_le_of_conditions {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {kM cM γ Y₀ y ϑ δ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : exp y < 2 * √Real.pi) (hδ : 0 < δ) {T : ℕ} (hT : Fintype.card α ≤ T) (hT3 : 3 ≤ T)
    {L a c ℓ M B C₁ C₃ E : ℝ} (hL : L = log T) (ha : a = log L) (hc : c = log a)
    (hℓ : ℓ = L - 3 / 2 * a - c - y) (hMdef : M = kM * Fintype.card α)
    (hB : B = 31 * kM * Fintype.card α * exp (-cM)) (hE : E = exp y / (4 * √Real.pi))
    (hC₁ : C₁ = 3 / 2 + (cM + γ * log (1 + Y₀)) + log (1 + 1 / M) + log 256)
    (hC₃ : C₃ = 1 + (cM + γ * log (1 + Y₀)))
    (h1 : 1 ≤ c ∧ 2 ≤ a ∧ 100 * a ≤ L) (h2 : 3 / 4 * L ≤ ℓ ∧ ℓ ≤ L ∧ cM + 1 ≤ ℓ)
    (h3 : log M + 2 * a ≤ L / 4)
    (h4 : 8 * exp cM / M * (L ^ 4 * exp (-(1 / 2) * L)) ≤ δ / 4)
    (h5 : 16 * √(2 * B) * (C₃ + log (1 + 1 / M) + 4) / δ * a ^ 3 ≤ √√L)
    (h6 : B / (1 - 1 / a) ^ 2 ≤ B + δ / 4) (h7 : 2 / a ≤ δ / 4)
    (h8 : E * (L / ℓ) ^ (3 / 2 : ℝ) / (1 - 1 / a) ^ 2 ≤ (E + 1 / 2) / 2)
    (h9 : 2 * log c + c + C₁ + y ≤ (1 / 2 - E) / 2 * a) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg
      (gaussianIndex fun _ N ↦ ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N))
    (θ : α → ℝ) {i : α} (hi : θ i < ⨆ k, θ k) :
    (expFamilyKinf (gaussianReal 0 1) θ i).toReal *
        (∫ ω, (pullCount IT.action i T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ℓ + 5.2 + B + δ := by
  obtain ⟨hc1, ha2, haL⟩ := h1
  obtain ⟨hℓ1, hℓ2, hℓ3⟩ := h2
  have hK0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hL0 : 200 ≤ L := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have ha0 : 0 < a := by linarith
  have hE0 : 0 < E := by rw [hE]; positivity
  have hE1 : E < 1 / 2 := by
    rw [hE, div_lt_iff₀ (by positivity)]
    linarith
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    have := mul_nonneg hγ (Real.log_nonneg (by linarith : 1 ≤ 1 + Y₀))
    linarith
  have hplat : ma3Plateau cM y T = ℓ := by
    rw [ma3Plateau, ← hL, ← ha, Real.posLog_eq_log (by rw [abs_of_pos ha0]; linarith), ← hc, ← hℓ]
    exact max_eq_right (by linarith)
  set Δ := (⨆ k, θ k) - θ i with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 hi
  -- the small gaps
  rcases le_or_gt (Δ ^ 2 / 2 * T) (ℓ + 5.2) with hsmall | hbig
  · have hN : ∫ ω, (pullCount IT.action i T ω : ℝ) ∂(trajMeasure alg
        (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤ T := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
        (integrable_const (T : ℝ)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
      exact Nat.cast_le.2 (pullCount_le i T ω)
    rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef]
    have := mul_le_mul_of_nonneg_left (by linarith : _ - 1 ≤ (T : ℝ))
      (by positivity : 0 ≤ Δ ^ 2 / 2)
    linarith
  -- the other gaps, with the split `η = 1 / a`
  have hη : 1 / a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one ha0]; linarith⟩
  have hη2 : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos ha2
  have hη3 : 0 < (1 - 1 / a) ^ 2 := pow_pos (by linarith) 2
  obtain ⟨ψ, hψ0, hψ1, hψ2, hψ3, hcost⟩ :=
    ma3_cost_le hkM hcM hγ hY₀ hϑ hy hT hT3 halg θ hi hη
  simp only [hplat, ← hΔdef, ← hMdef] at hψ1 hψ2 hψ3 hcost
  rw [← hC₃] at hψ3
  rw [← hB] at hcost
  have hF := mul_gaussianPDFReal_div_plateau_eq hL (by linarith) (by rw [← ha, ← hc]; exact hℓ)
    (by linarith : 0 < ℓ)
  rw [← ha, ← hE] at hF
  set u := √(2 * ℓ) * ((1 - 1 / a) * Δ) with hu
  have hu0 : 0 ≤ u := by
    have : 0 ≤ 1 - 1 / a := by linarith
    positivity
  -- the correction terms
  have hη4 : 2 / (1 / a) ^ 3 = 2 * a ^ 3 := by field_simp
  have hcorr1 : ψ * (2 * a ^ 3 * (T / (M * (exp (ℓ - cM) - 1)) *
      (gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ)))) ≤ δ / 4 := by
    have h := plateau_correction_le (by omega : 1 ≤ T) hM0 hcM (hL ▸ hℓ1) hℓ3
    rw [← hL] at h
    have h0 : 0 ≤ T / (M * (exp (ℓ - cM) - 1)) * (gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ)) := by
      have h1 : 0 ≤ exp (ℓ - cM) - 1 := by linarith [Real.add_one_le_exp (ℓ - cM)]
      have h2 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 √(2 * ℓ)
      positivity
    calc _ ≤ 2 * L * (2 * L ^ 3 * (2 * exp cM / M * exp (-(1 / 2) * L))) := by
          refine mul_le_mul (by linarith) (mul_le_mul ?_ h h0 (by positivity))
            (mul_nonneg (by positivity) h0) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith) 3) zero_le_two
      _ = 8 * exp cM / M * (L ^ 4 * exp (-(1 / 2) * L)) := by ring
      _ ≤ _ := h4
  have hcorr2 : ψ * (2 * a ^ 3 * (2 * √(62 * kM * Fintype.card α * exp (-cM) / T) / Δ)) ≤
      δ / 4 := by
    set v := Δ * √(T : ℝ) with hv
    have hv2 : v ^ 2 = T * Δ ^ 2 := by rw [hv, mul_pow, Real.sq_sqrt hT0.le]; ring
    have hs : 1 ≤ √√L := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (by linarith))
    have hsv : √√L ^ 2 ≤ v := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by rw [hv2]; linarith⟩
    have h := div_le_of_le_add_log (ψ := ψ) hM0 hC₃0 hs hsv (by rwa [hv2])
    have hv0 : 0 < v := by positivity
    rw [show 62 * kM * Fintype.card α * exp (-cM) = 2 * B by rw [hB]; ring,
      Real.sqrt_div' _ hT0.le]
    set C := C₃ + log (1 + 1 / M) + 4
    calc _ = 4 * √(2 * B) * a ^ 3 * (ψ / v) := by rw [hv]; field_simp; ring
      _ ≤ 4 * √(2 * B) * a ^ 3 * (C / √√L) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 16 * √(2 * B) * C / δ * a ^ 3 / √√L * (δ / 4) := by field_simp; ring
      _ ≤ 1 * (δ / 4) := by
          gcongr
          exact div_le_one_of_le₀ h5 (by positivity)
      _ = _ := one_mul _
  -- the failure term
  set χ := (u ^ 2 / 2 + u + 1) * exp (-u) with hχ
  have hχ0 : 0 ≤ χ := by positivity
  have hfail : (T * gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ) ^ 3 * χ + B) / (1 - 1 / a) ^ 2 ≤
      (E + 1 / 2) / 2 * a * χ + (B + δ / 4) := by
    rw [hF, add_div]
    refine add_le_add ?_ h6
    calc _ = E * (L / ℓ) ^ (3 / 2 : ℝ) / (1 - 1 / a) ^ 2 * a * χ := by ring
      _ ≤ _ := by gcongr
  have htotal : (expFamilyKinf (gaussianReal 0 1) θ i).toReal *
      (∫ ω, (pullCount IT.action i T ω : ℝ) ∂(trajMeasure alg
        (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ψ + (E + 1 / 2) / 2 * a * χ + B + 3 / 4 * δ := by
    rw [hη4] at hcost
    linarith
  refine htotal.trans ?_
  rcases le_or_gt (8 * c) (√(2 * ℓ) * Δ) with hlarge | hband
  · -- the large gaps: `χ ≤ 4 e^{-u / 2} ≤ 4 / a²`
    have hu4 : 4 * c ≤ u := by
      have h := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - 1 / a)
        (by positivity : 0 ≤ √(2 * ℓ) * Δ)
      rw [hu]
      linarith
    have hχ1 : χ ≤ 4 / a ^ 2 := by
      have e1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 2)
      have e2 : exp (-u) = exp (-(u / 2)) * exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e3 : exp (u / 2) * exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
      have e4 : exp (-(u / 2)) ≤ 1 / a ^ 2 := by
        rw [one_div, ← Real.exp_log (by positivity : 0 < a ^ 2), ← Real.exp_neg, Real.log_pow,
          ← hc]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
      calc χ ≤ 4 * exp (u / 2) * (exp (-(u / 2)) * exp (-(u / 2))) := by
            rw [hχ, e2]
            gcongr
            linarith
        _ = 4 * (exp (u / 2) * exp (-(u / 2))) * exp (-(u / 2)) := by ring
        _ ≤ 4 * 1 * (1 / a ^ 2) := by rw [e3]; gcongr
        _ = _ := by ring
    have h10 : (E + 1 / 2) / 2 * a * χ ≤ δ / 4 := by
      calc _ ≤ 1 / 2 * a * (4 / a ^ 2) := by gcongr; linarith
        _ = 2 / a := by field_simp; ring
        _ ≤ _ := h7
    linarith
  · -- the band and the tiny gaps: the exit count
    have hχ1 : χ ≤ 1 := by
      have e1 := Real.quadratic_le_exp_of_nonneg hu0
      calc χ ≤ exp u * exp (-u) := by
            rw [hχ]
            gcongr
            linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have h10 := ma3_second_term_le (y := y) hkM hcM hγ hY₀ hϑ (Fintype.card_pos (α := α)) hL ha hc
      hplat.symm hc1 ha2 haL hℓ1 hℓ2 (by rwa [← hMdef]) hΔ hband.le
    rw [← hMdef, ← hC₁] at h10
    have h11 : (E + 1 / 2) / 2 * a * χ ≤ (E + 1 / 2) / 2 * a :=
      mul_le_of_le_one_right (by positivity) hχ1
    have h12 := hψ2.trans h10
    linarith

/-- **[INC-P009, Theorem `thm:ma3`(ii)]** For the Gaussian family, every `K ≥ 2` and the parameters
`k_M > 0`, `c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`, `ϑ ∈ [0, 1]` and `y` with `e^y < 2 √π`, there are a
threshold `T₀` and a sequence `ε_T → 0` such that for every `T ≥ T₀`, `MA-3` satisfies, for every
instance `θ ∈ ℝ^K` and every sub-optimal arm `a`,
`E_θ[N_a(T)] ≤ (log T - (3/2) log log T - log log log T - y + 5.2 + 31 k_M K e^{-c_M} + ε_T)
/ 𝒦_inf + 1`. -/
theorem ma3_upper_third {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {kM cM γ Y₀ y ϑ : ℝ}
    (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) :
    ∃ T₀ : ℕ, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (fun _ N ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - y +
                5.2 + 31 * kM * Fintype.card α * Real.exp (-cM) + ε T) /
              (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal + 1 := by
  have hE1 : exp y / (4 * √Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlog : Tendsto (fun T : ℕ ↦ log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨ε, hε, hP⟩ := exists_tendsto_zero_of_forall_eventually
    (P := fun T δ ↦ ∀ alg : Algorithm Unit α ℝ, IsIndexPolicy alg
        (gaussianIndex fun _ N ↦ ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N) →
      ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        (expFamilyKinf (gaussianReal 0 1) θ a).toReal *
          (∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
            (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
        log T - 3 / 2 * log (log T) - log (log (log T)) - y + 5.2 +
          31 * kM * Fintype.card α * exp (-cM) + δ)
    (fun T ↦ by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop))
    (fun δ hδ ↦ by
      filter_upwards [hlog.eventually (eventually_ma3_conditions hE1 hδ y _ _ _ _ _ _),
        eventually_ge_atTop (max 3 (Fintype.card α))] with T hT hT3 alg halg θ a ha
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hT _ _ _ rfl rfl rfl
      exact ma3_cost_le_of_conditions hkM hcM hγ hY₀ hϑ hy hδ ((le_max_right _ _).trans hT3)
        ((le_max_left _ _).trans hT3) rfl rfl rfl rfl rfl rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8
        h9 halg θ ha)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hP
  refine ⟨T₀, ε, hε, fun T hT alg halg θ a ha ↦ ?_⟩
  have hΔ : 0 < (⨆ k, θ k) - θ a := sub_pos.2 ha
  have hK : 0 < (expFamilyKinf (gaussianReal 0 1) θ a).toReal := by
    rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
    positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ hK, mul_comm]
  exact hT₀ T hT alg halg θ a ha

end Incognita.P009
