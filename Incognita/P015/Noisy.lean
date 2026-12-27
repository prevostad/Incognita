/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.Leader
public import Incognita.P015.UpperBound

/-! # P015, `lem:noisy`: noisy paths

Proof of the frozen statement `Incognita.Statements.P015.noisy_paths` [INC-P015, Lemma `lem:noisy`].

* `measureReal_noisy_le`: a noisy rank has a probability of at most `e^{Kℓ} t_ℓ^{-η/2}` (Step 1).
* `indicator_exp_le`: the splitting that replaces Hölder's inequality in Step 2. A term
  `X = e^{m - γ L}` of the unrolled bound is at most `e^s`, or its power `1 + ε` is at most `e^m`.
* `exists_summable_le`: the remaining factors are absorbed by a power of `t_ℓ`, and the sum over the
  ranks is finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, Lemma `lem:noisy`, Step 1] The probability of a noisy rank. -/
lemma measureReal_noisy_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 x))
    (e : Fin (Fintype.card α) ≃ α) {β ω : ℕ → ℝ} (hs : NAP.IsSchedule x β ω)
    {μ : α → ℝ} (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).real
        {ω' | η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ} ≤
      Real.exp (Fintype.card α * ℓ - η / 2 * Real.log (g.t ℓ)) := by
  set P := trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  obtain ⟨h1, h2⟩ := (noise_exp_moment hK hx g hg e hs hμ hℓ).1 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 := measure_ge_le_exp_mul_mgf (η * Real.log (g.t ℓ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) h1
  have h4 : (1 - 1 / 2 : ℝ) ^ (-((Fintype.card α : ℝ) * ℓ / 2)) ≤
      Real.exp (Fintype.card α * ℓ) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp,
      show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    have h5 : (0 : ℝ) ≤ Fintype.card α * ℓ := by positivity
    nlinarith [Real.log_two_lt_d9]
  calc P.real {ω' | η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ}
      ≤ P.real {ω' | η * Real.log (g.t ℓ) ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ} :=
        measureReal_mono fun _ h ↦ (Set.mem_ofPred_eq ▸ h : _ < _).le
    _ ≤ Real.exp (-(1 / 2) * (η * Real.log (g.t ℓ))) * Real.exp (Fintype.card α * ℓ) :=
        h3.trans (mul_le_mul_of_nonneg_left (h2.trans h4) (Real.exp_pos _).le)
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- [INC-P015, Lemma `lem:noisy`, Step 2] The splitting of one term `e^{m - G}` of the unrolled
bound on an event `E`, at the level `e^s`. The hypothesis is `m ≤ R` with `ε R ≤ G`. -/
lemma indicator_exp_le {Ω : Type*} (E : Set Ω) (y : Ω) {m G s ε : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hm : ε * m ≤ G) :
    E.indicator (fun _ ↦ Real.exp (m - G)) y ≤
      Real.exp s * E.indicator 1 y + Real.exp (-(ε * s)) * Real.exp m := by
  by_cases hy : y ∈ E
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one, ← Real.exp_add]
    rcases le_total (m - G) s with h | h
    · exact (Real.exp_le_exp.2 h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h hε, mul_nonneg hε hG]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_add]
    positivity

/-- [INC-P015, Lemma `lem:noisy`, Step 2] A power of `1 / t_ℓ` absorbs the factors
`exp(C (log log(16 t_{ℓ+1}))²)` and `e^{kℓ}`, and it is summable. -/
lemma exists_summable_le {K : ℕ} {g : Grid K} {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {A k c : ℝ} (C : ℝ) (hA : 0 ≤ A) (hk : 0 ≤ k) (hc : 0 < c) :
    ∃ q : ℕ → ℝ, Summable q ∧ ∀ ℓ, 1 ≤ ℓ →
      A * Real.exp (C * Real.log (Real.log (16 * g.t (ℓ + 1))) ^ 2 + k * ℓ -
        c * Real.log (g.t ℓ)) ≤ q ℓ := by
  obtain ⟨B, hB0, hB⟩ := exists_rank_le_log_log hx hg
  obtain ⟨M, hM⟩ := hg.bddAbove_range
  have hM1 : ∀ ℓ, g.ratio ℓ ≤ M := fun ℓ ↦ hM ⟨ℓ, rfl⟩
  have hM0 : 0 < M := zero_lt_one.trans_le ((g.one_le_ratio 0).trans (hM1 0))
  obtain ⟨D, hD⟩ := exists_exp_log_log_sq_le_rpow g (C + k * B)
    (show 0 < c / (2 * M) by positivity)
  have hsum := P012.Grid.summable_rpow_mul_exp_neg g hx hg (half_pos hc) one_pos 0
  simp only [Real.rpow_zero, Real.rpow_one, one_mul] at hsum
  refine ⟨_, hsum.mul_left (A * D), fun ℓ hℓ ↦ ?_⟩
  have hu := one_le_log_log g (ℓ := ℓ + 1) (by omega)
  have h1 := hB (ℓ + 1) (by omega)
  have h2 := hD (ℓ + 1) (by omega)
  set u := Real.log (Real.log (16 * g.t (ℓ + 1)))
  have h3 : (ℓ : ℝ) ≤ B * u ^ 2 := by
    push_cast at h1
    nlinarith [mul_nonneg hB0 (mul_nonneg (zero_le_one.trans hu) (sub_nonneg.2 hu))]
  have h4 : Real.log (g.t (ℓ + 1)) ≤ M * Real.log (g.t ℓ) := by
    have h5 := g.logEnd_succ_eq hℓ
    rw [Grid.logEnd, Grid.logEnd] at h5
    rw [h5]
    exact mul_le_mul_of_nonneg_right (hM1 _) (g.logEnd_nonneg ℓ)
  have h6 : (g.t (ℓ + 1) : ℝ) ^ (c / (2 * M)) ≤ Real.exp (c / 2 * Real.log (g.t ℓ)) := by
    rw [Real.rpow_def_of_pos (g.t_pos (by omega)), Real.exp_le_exp]
    have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ c / (2 * M) by positivity)
    refine h7.trans_eq ?_
    field_simp
  have hD0 : 0 ≤ D := by
    by_contra h
    have h8 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
      (Real.rpow_nonneg (Nat.cast_nonneg (g.t (ℓ + 1))) (c / (2 * M)))
    linarith [Real.exp_pos ((C + k * B) * u ^ 2)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ Real.exp ((C + k * B) * u ^ 2) * Real.exp (-(c * Real.log (g.t ℓ))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left h3 hk]
    _ ≤ D * Real.exp (c / 2 * Real.log (g.t ℓ)) * Real.exp (-(c * Real.log (g.t ℓ))) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h6 hD0)
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, Grid.logEnd]
        congr 2
        ring

/-- [INC-P015, Lemma `lem:noisy`, Step 2] The sum of the bounds, for real numbers: `p` is the
probability of a noisy rank, `Q` the product of the factors, `I` the mean of the unrolled sum. -/
lemma noisy_arith {E F y l H p M Q I T G : ℝ} (hE : 1 ≤ E) (hF : 1 ≤ F) (hy : l + 1 ≤ y)
    (hl : 0 ≤ l) (hH : 0 < H) (h1 : p ≤ F * H) (h2 : M * p ≤ F * H) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ E) (hI : I ≤ E) (hT : 0 ≤ T) (hG : 0 ≤ G) :
    p + (Q * (T + G * (l * M)) * p + G * H * I) ≤ (1 + T + 2 * G) * (E * (y * (F * H))) := by
  have hFH : 0 < F * H := by positivity
  have hy1 : 1 ≤ y := by linarith
  have h3 : F * H ≤ y * (F * H) := le_mul_of_one_le_left hFH.le hy1
  have h4 : y * (F * H) ≤ E * (y * (F * H)) := le_mul_of_one_le_left (by positivity) hE
  have h5 : T * p + G * (l * (M * p)) ≤ T * (y * (F * H)) + G * (y * (F * H)) :=
    add_le_add (mul_le_mul_of_nonneg_left (h1.trans h3) hT) (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h2 hl).trans
        (mul_le_mul_of_nonneg_right (by linarith) hFH.le)) hG)
  have h6 : Q * (T * p + G * (l * (M * p))) ≤ E * (T * (y * (F * H)) + G * (y * (F * H))) :=
    (mul_le_mul_of_nonneg_left h5 hQ0).trans (mul_le_mul_of_nonneg_right hQ (by positivity))
  have h7 : H * I ≤ E * (y * (F * H)) := by
    calc H * I ≤ H * E := mul_le_mul_of_nonneg_left hI hH.le
      _ = E * (1 * H) := by ring
      _ ≤ E * (y * (F * H)) := by
          gcongr
          exact le_mul_of_one_le_left hH.le hF
  linarith [mul_le_mul_of_nonneg_left h7 hG, h1.trans (h3.trans h4)]

/-- [INC-P015, Lemma `lem:noisy`] Noisy paths. -/
theorem noisy_paths {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) {g₀ : ℝ} (hg₀ : g₀ ∈ Set.Ioc 0 1) {η : ℝ} (hη : 0 < η) (b w : ℝ) :
    ∃ q : ℕ → ℝ, Summable q ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) →
      ∀ c, μ c < ⨆ i, μ i →
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i))) →
      ∀ ℓ, ℓ₀ ≤ ℓ → β ℓ = b → ω ℓ = w →
        (trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).real
            {ω' | η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ} +
          ∫ ω', {ω' | η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ}.indicator
              (fun ω' ↦ (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ)) ω'
            ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤ q ℓ := by
  -- a pair that no schedule has
  by_cases hbw : w ∈ Set.Ioc 0 1 ∧ (1 + w) * x ≤ b
  swap
  · refine ⟨0, summable_zero, fun e β ω hs μ _ _ c _ _ ℓ hℓ hb hw ↦ (hbw ?_).elim⟩
    rw [← hb, ← hw]
    exact ⟨⟨hs.margin_pos ℓ (by omega), hs.margin_le_one ℓ (by omega)⟩,
      hs.mul_le (by linarith) (by omega)⟩
  obtain ⟨⟨hw0, hw1⟩, hbx⟩ := hbw
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hbx
  set γ := NAP.driftRate x b w with hγdef
  have hγ : 0 < γ := by rw [hγdef, NAP.driftRate]; positivity
  -- the exponent `ε`, with `ε R_i ≤ γ log t_i`
  obtain ⟨B, hB1, hB⟩ := exists_ceiling_le_log hg
  obtain ⟨ε, hε0, hε1, hεB⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (5 * B) ≤ γ := by
    refine ⟨min 1 (γ / (5 * B)), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hεR : ∀ v ≤ 1, ∀ i, 1 ≤ i → ε * NAP.ceiling g v i ≤ γ * Real.log (g.t i) :=
    fun v hv i hi ↦ by
      have ht : (2 : ℝ) ≤ g.t i := by exact_mod_cast g.two_le_t hi
      have h1 : Real.log (16 * g.t i) ≤ 5 * Real.log (g.t i) := by
        rw [Real.log_mul (by norm_num) (by linarith), show (16 : ℝ) = 2 ^ 4 by norm_num,
          Real.log_pow]
        have := Real.log_le_log two_pos ht
        push_cast
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ B)
      have h3 := mul_le_mul_of_nonneg_left
        (show NAP.ceiling g v i ≤ B * (5 * Real.log (g.t i)) by linarith [hB v hv i hi]) hε0.le
      have h4 := mul_le_mul_of_nonneg_right hεB (g.logEnd_nonneg i)
      rw [Grid.logEnd] at h4
      linarith
  obtain ⟨C₁, hC₁⟩ := unroll_batches hK hx g hg hℓ₀
  obtain ⟨C₂, hC₂⟩ := exists_integral_unrolled_le hK hx g hg hℓ₀
  set G₀ := g₀ ^ (-2 * b)
  have hG₀ : 0 < G₀ := Real.rpow_pos_of_pos hg₀.1 _
  obtain ⟨q, hq, hqle⟩ := exists_summable_le hx hg (A := 1 + g.t ℓ₀ + 2 * G₀)
    (k := Fintype.card α + 1) (c := ε * (η / 4)) (max C₂ 0) (by positivity) (by positivity)
    (by positivity)
  refine ⟨q, hq, fun e β ω hs μ hμ hgap c hc hone ℓ hℓ hb hw ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := hℓ₀.trans hℓ
  refine le_trans ?_ (hqle ℓ hℓ1)
  have hP := measureReal_noisy_le hK hx g hg e hs hμ η hℓ1
  obtain ⟨hprod, hint⟩ := hC₂ (ℓ + 1) (by omega)
  have hrun := (hC₁ e β ω hs μ hμ c hc hone (ℓ + 1) (by omega)).1
  rw [Nat.add_sub_cancel, hb, hw, ← hγdef] at hrun
  have hE := hint e β ω hs μ hμ
  set P := trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  set N := {ω' : ℕ → Round Unit α ℝ |
    η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ}
  have hN : MeasurableSet N :=
    measurableSet_lt measurable_const (measurable_information_hist g ℓ μ)
  set Q := ∏ i ∈ Finset.Ico ℓ₀ (ℓ + 1), 3 * Real.log (2 * g.t (i + 1)) ^ 2
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun i _ ↦ by positivity
  set u := Real.log (Real.log (16 * g.t (ℓ + 1)))
  set L := Real.log (g.t ℓ)
  have hL : 0 ≤ L := g.logEnd_nonneg ℓ
  let S : (ℕ → Round Unit α ℝ) → ℝ := fun ω' ↦ ∑ i ∈ Finset.Ico ℓ₀ (ℓ + 1),
    Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i))
  have hS0 : ∀ ω', 0 ≤ S ω' := fun ω' ↦ Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hSint : Integrable S P := by
    refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound
      (C := Real.exp (NAP.ceiling g (ω i) i))
      ((measurable_information_hist g i μ).min measurable_const).exp.aestronglyMeasurable
      (ae_of_all _ fun ω' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (min_le_right _ _)
  have hSE : ∫ ω', Q * S ω' ∂P ≤ Real.exp (C₂ * u ^ 2) := by
    refine (hE (fun ω' ↦ Q * S ω') (fun _ ↦ 1) 1 (fun ω' ↦ mul_nonneg hQ0 (hS0 ω')) le_rfl
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (ae_of_all _ fun ω' ↦ ?_)).trans_eq (one_mul _)
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hQ0
  have hΔ : ((⨆ i, μ i) - μ c) ^ (-2 * b) ≤ G₀ :=
    Real.rpow_le_rpow_of_nonpos hg₀.1 (hgap c hc) (by linarith)
  -- the pointwise bound
  have hpt : ∀ᵐ ω' ∂P, N.indicator (fun ω' ↦ (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ)) ω' ≤
      Q * (g.t ℓ₀ + G₀ * (ℓ * Real.exp (η / 4 * L))) * N.indicator 1 ω' +
        G₀ * Real.exp (-(ε * (η / 4 * L))) * (Q * S ω') := by
    filter_upwards [hrun] with ω' h
    have h1 : ∑ i ∈ Finset.Ico ℓ₀ (ℓ + 1), N.indicator (fun _ ↦ Real.exp (min (NAP.information g i
          (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i) - γ * Real.log (g.t i))) ω' ≤
        ℓ * Real.exp (η / 4 * L) * N.indicator 1 ω' + Real.exp (-(ε * (η / 4 * L))) * S ω' := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (b := ∑ i ∈ Finset.Ico ℓ₀ (ℓ + 1),
        (Real.exp (η / 4 * L) * N.indicator 1 ω' + Real.exp (-(ε * (η / 4 * L))) *
          Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)))) ?_
      · have hi1 : 1 ≤ i := hℓ₀.trans (Finset.mem_Ico.1 hi).1
        exact indicator_exp_le N ω' hε0.le (mul_nonneg hγ.le (g.logEnd_nonneg i))
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) hε0.le).trans
            (hεR _ (hs.margin_le_one i hi1) i hi1))
      · rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Nat.card_Ico, nsmul_eq_mul,
          mul_assoc (ℓ : ℝ)]
        have h2 : ((ℓ + 1 - ℓ₀ : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (by omega : ℓ + 1 - ℓ₀ ≤ ℓ)
        exact add_le_add_left (mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))) _
    by_cases hy : ω' ∈ N
    · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one] at h1 ⊢
      refine h.trans ?_
      have h4 : ∑ i ∈ Finset.Ico ℓ₀ (ℓ + 1), Real.exp (min (NAP.information g i
          (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) * (g.t i : ℝ) ^ (-γ) =
          ∑ i ∈ Finset.Ico ℓ₀ (ℓ + 1), Real.exp (min (NAP.information g i
          (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i) - γ * Real.log (g.t i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Real.rpow_def_of_pos (g.t_pos (hℓ₀.trans (Finset.mem_Ico.1 hi).1)), ← Real.exp_add]
        congr 1
        ring
      rw [h4]
      have h5 := mul_le_mul hΔ h1 (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le) hG₀.le
      have h6 := mul_le_mul_of_nonneg_left h5 hQ0
      linarith
    · simp only [Set.indicator_of_notMem hy, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (mul_nonneg hQ0 (hS0 ω'))
  have hNint : Integrable (N.indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    (integrable_const 1).indicator hN
  have hexp : _ ≤ ∫ ω', (Q * (g.t ℓ₀ + G₀ * (ℓ * Real.exp (η / 4 * L))) * N.indicator 1 ω' +
      G₀ * Real.exp (-(ε * (η / 4 * L))) * (Q * S ω')) ∂P :=
    integral_mono_of_nonneg (ae_of_all _ fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦
      Nat.cast_nonneg _) _) ((hNint.const_mul _).add ((hSint.const_mul Q).const_mul _)) hpt
  rw [integral_add (hNint.const_mul _) ((hSint.const_mul Q).const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator_one hN] at hexp
  refine (add_le_add_right hexp _).trans ?_
  -- the numerical bound
  have hCu : Real.exp (C₂ * u ^ 2) ≤ Real.exp (max C₂ 0 * u ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg u))
  have hηL : 0 ≤ η * L := by positivity
  have hεL : ε * (η / 4 * L) ≤ η / 4 * L := mul_le_of_le_one_left (by positivity) hε1
  have hsplit : Real.exp (max C₂ 0 * u ^ 2 + (Fintype.card α + 1) * ℓ - ε * (η / 4) * L) =
      Real.exp (max C₂ 0 * u ^ 2) * (Real.exp ℓ *
        (Real.exp (Fintype.card α * ℓ) * Real.exp (-(ε * (η / 4 * L))))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hP1 : P.real N ≤ Real.exp (Fintype.card α * ℓ) * Real.exp (-(ε * (η / 4 * L))) := by
    refine hP.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hP2 : Real.exp (η / 4 * L) * P.real N ≤
      Real.exp (Fintype.card α * ℓ) * Real.exp (-(ε * (η / 4 * L))) := by
    refine (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  rw [hsplit]
  exact noisy_arith (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity))
    (Real.add_one_le_exp _) (Nat.cast_nonneg _) (Real.exp_pos _) hP1 hP2 hQ0 (hprod.trans hCu)
    (hSE.trans hCu) (Nat.cast_nonneg _) hG₀.le

end Incognita.P015
