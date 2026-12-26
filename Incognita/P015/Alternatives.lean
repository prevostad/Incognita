/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Ranks
public import Incognita.P015.PathMeasure
public import Incognita.P015.Poor
public import Incognita.P015.Springs

/-! # P015, `lem:alt`: two alternatives for a sub-optimal arm

Proof of the frozen statement `Incognita.Statements.P015.two_alternatives` [INC-P015, Lemma
`lem:alt`], in the five steps of the paper.

* `le_information_of_well_sampled`, `le_evidence_of_well_sampled`: two arms with at least `A / Δ²`
  pulls each create a noise, or an evidence, of at least `A / 16` (Step 2).
* `mul_sq_le_one_of_isPlanCapped`: a plan that was capped at `t_k`, for an arm that is poorly
  sampled at `t_{k+1}`, bounds the count at `t_k` (Step 5).
* `eventually_mul_log_t_le_rpow`: `(log t_ℓ)^{3/2}` is larger than every multiple of `log t_ℓ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

section Lemmas

variable {K : ℕ} {α : Type*} [DecidableEq α] {n : ℕ}

/-! ### Two well sampled arms -/

/-- The effective size of two arms with at least `A` pulls each is at least `A / 2`. -/
lemma half_le_effSize (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) {a c : α} {A : ℝ} (hA : 0 < A)
    (ha : A ≤ HY.count h (g.t ℓ) a) (hc : A ≤ HY.count h (g.t ℓ) c) :
    A / 2 ≤ NAP.effSize g ℓ h a c := by
  rw [NAP.effSize, div_le_div_iff₀ two_pos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right ha (hA.le.trans hc),
    mul_le_mul_of_nonneg_left hc (hA.le.trans ha)]

variable [Fintype α]

/-- [INC-P015, proof of Lemma `lem:alt`, Step 2] Two well sampled arms whose empirical means do not
show half of their gap: the noise is large. -/
lemma le_information_of_well_sampled (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {μ : α → ℝ} {a c : α} (hμ : μ c < μ a) {A : ℝ} (hA : 0 < A)
    (ha : A / (μ a - μ c) ^ 2 ≤ HY.count h (g.t ℓ) a)
    (hc : A / (μ a - μ c) ^ 2 ≤ HY.count h (g.t ℓ) c)
    (hd : HY.pseudoMean 0 h (g.t ℓ) a - HY.pseudoMean 0 h (g.t ℓ) c ≤ (μ a - μ c) / 2) :
    A / 16 ≤ NAP.information g ℓ h μ := by
  have hΔ : 0 < μ a - μ c := sub_pos.2 hμ
  have h1 := half_le_effSize g ℓ h (by positivity) ha hc
  have h2 := dispersion_add_le_information g h hℓ μ (b := a) (c := c)
    (by rintro rfl; exact hμ.false)
  have h3 : ((μ a - μ c) / 2) ^ 2 ≤
      (HY.pseudoMean 0 h (g.t ℓ) a - HY.pseudoMean 0 h (g.t ℓ) c - (μ a - μ c)) ^ 2 := by
    nlinarith
  have h4 := mul_le_mul h1 h3 (by positivity) (NAP.effSize_nonneg g ℓ h a c)
  have h5 : A / (μ a - μ c) ^ 2 / 2 * ((μ a - μ c) / 2) ^ 2 = A / 8 := by
    field_simp
    norm_num
  linarith [dispersion_nonneg g ℓ h]

/-- [INC-P015, proof of Lemma `lem:alt`, Step 2] Two well sampled arms whose empirical means show
half of their gap: the evidence against the worse one is large. -/
lemma le_evidence_of_well_sampled (g : Grid K) (h : Hist Unit α ℝ n) (ℓ : ℕ)
    {μ : α → ℝ} {a c : α} (hμ : μ c < μ a) {A : ℝ} (hA : 0 < A)
    (ha : A / (μ a - μ c) ^ 2 ≤ HY.count h (g.t ℓ) a)
    (hc : A / (μ a - μ c) ^ 2 ≤ HY.count h (g.t ℓ) c)
    (hd : (μ a - μ c) / 2 ≤ HY.pseudoMean 0 h (g.t ℓ) a - HY.pseudoMean 0 h (g.t ℓ) c) :
    A / 16 ≤ NAP.evidence g ℓ h c := by
  have hΔ : 0 < μ a - μ c := sub_pos.2 hμ
  have h1 := half_le_effSize g ℓ h (by positivity) hc ha
  have h2 := le_ciSup (f := fun i ↦ 1 / 2 * NAP.effSize g ℓ h c i *
    max (HY.pseudoMean 0 h (g.t ℓ) i - HY.pseudoMean 0 h (g.t ℓ) c) 0 ^ 2)
    (Set.finite_range _).bddAbove a
  have h3 : ((μ a - μ c) / 2) ^ 2 ≤
      max (HY.pseudoMean 0 h (g.t ℓ) a - HY.pseudoMean 0 h (g.t ℓ) c) 0 ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hd.trans (le_max_left _ _)) 2
  have h4 := mul_le_mul h1 h3 (by positivity) (NAP.effSize_nonneg g ℓ h c a)
  have h5 : A / (μ a - μ c) ^ 2 / 2 * ((μ a - μ c) / 2) ^ 2 = A / 8 := by
    field_simp
    norm_num
  rw [NAP.evidence]
  linarith [dispersion_nonneg g ℓ h]

/-! ### Capped plans -/

/-- [INC-P015, proof of Lemma `lem:alt`, Step 5] If a plan of `a` was capped at `t_k` and is at most
a count `N < A / Δ²`, where `A ≤ (log (t_{k+1} / 2))²`, then `N_a(t_k) Δ² ≤ 1`. -/
lemma mul_sq_le_one_of_isPlanCapped [Nonempty α] {e : Fin K ≃ α} {g : Grid K} {k : ℕ}
    {h : Hist Unit α ℝ n} {a : α} {r lam N A Δ : ℝ} (hcap : NAP.IsPlanCapped e g k h a r lam)
    (hN : NAP.plan e g k h a (g.t (k + 1) / 2) r lam ≤ N) (hΔ : 0 < Δ) (hA : 0 < A)
    (hNA : N < A / Δ ^ 2) (hAT : A ≤ Real.log (g.t (k + 1) / 2) ^ 2) :
    HY.count h (g.t k) a * Δ ^ 2 ≤ 1 := by
  have hT : (2 : ℝ) ≤ g.t (k + 1) := by exact_mod_cast g.two_le_t (by omega)
  rw [hcap.plan_eq, NAP.planCap] at hN
  have h1 := hAT.trans (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    (le_max_left (Real.log (g.t (k + 1) / 2)) 1) 2)
  have h2 := (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg (α := ℝ) (HY.count h (g.t k) a))).trans_lt (hN.trans_lt hNA)
  rw [lt_div_iff₀ (by positivity)] at h2
  refine le_of_mul_le_mul_right ?_ hA
  linarith

omit [DecidableEq α] [Fintype α] in
/-- `C log t_ℓ ≤ (log t_ℓ)^{3/2}` for every `C` and every large `ℓ`. -/
lemma eventually_mul_log_t_le_rpow (g : Grid K) (C : ℝ) :
    ∀ᶠ ℓ in atTop, C * Real.log (g.t ℓ) ≤ Real.log (g.t ℓ) ^ (3 / 2 : ℝ) := by
  filter_upwards [g.eventually_le_mul_logEnd_rpow (β := 3 / 2) (by norm_num) one_pos C,
    eventually_ge_atTop 1] with ℓ h1 hℓ
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  rwa [Grid.logEnd, one_mul, Real.rpow_sub_one hL.ne', le_div_iff₀ hL] at h1

omit [DecidableEq α] [Fintype α] in
/-- What "`ℓ` large" guarantees in the proof of Lemma `lem:alt`, with `A = (log t_ℓ)^{3/2}`: the
ceiling is below `A / 16`, and `32 x² log t_ℓ ≤ A ≤ (log (t_ℓ / 2))²`. -/
lemma eventually_rank_alternatives {x : ℝ} {g : Grid K} (hg : Tendsto g.ratio atTop (𝓝 x))
    (w : ℝ) : ∀ᶠ ℓ in atTop, NAP.ceiling g w ℓ ≤ Real.log (g.t ℓ) ^ (3 / 2 : ℝ) / 16 ∧
      32 * x ^ 2 * Real.log (g.t ℓ) ≤ Real.log (g.t ℓ) ^ (3 / 2 : ℝ) ∧
      Real.log (g.t ℓ) ^ (3 / 2 : ℝ) ≤ Real.log (g.t ℓ / 2) ^ 2 := by
  filter_upwards [(tendsto_ceiling_div_log_t hg w).eventually_lt_const
      (lt_add_one ((1 + w / 4) * x ^ 2)),
    eventually_mul_log_t_le_rpow g (16 * ((1 + w / 4) * x ^ 2 + 1)),
    eventually_mul_log_t_le_rpow g (32 * x ^ 2), eventually_mul_log_t_le_rpow g 4,
    g.tendsto_logEnd_atTop.eventually_ge_atTop (2 * Real.log 2), eventually_ge_atTop 1]
    with ℓ hR hA1 hA2 hA3 hL2 hℓ
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  rw [div_lt_iff₀ hL] at hR
  refine ⟨by linarith, hA2, ?_⟩
  have hA0 : 0 < Real.log (g.t ℓ) ^ (3 / 2 : ℝ) := by positivity
  have h1 : (Real.log (g.t ℓ) ^ (3 / 2 : ℝ)) ^ 2 = Real.log (g.t ℓ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    norm_num
  have h2 : 4 * Real.log (g.t ℓ) ^ (3 / 2 : ℝ) ≤ Real.log (g.t ℓ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hL
    nlinarith [mul_le_mul_of_nonneg_right hA3 hA0.le]
  rw [Grid.logEnd] at hL2
  rw [Real.log_div (g.t_pos hℓ).ne' two_ne_zero]
  nlinarith

end Lemmas

/-- [INC-P015, proof of Lemma `lem:alt`, Step 5] The end of the proof: an evidence of at most
`κ Z + C`, `κ = 1 + w / 4`, in the two bounds of Lemma `lem:poor`, divided by `κ`. -/
lemma le_add_of_evidence_le {x L w w' I Z C G G' d : ℝ} (hw : 0 < w) (hww : w ≤ w') (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hG : 0 ≤ G) (hG' : 0 ≤ G') (hI : I ≤ (1 + w / 4) * Z + C)
    (h1 : (1 + w / 4) * x * L - d ≤ I + G) (h2 : (1 / 2 - w' / 8) * L - d ≤ I + G') :
    x * L - (d + C) ≤ Z + G ∧ (1 / 2 - w' / 4) * L - (d + C) ≤ Z + G' := by
  have h3 : 0 ≤ w / 4 * (d + C) := by positivity
  constructor <;> refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + w / 4)
  · nlinarith [mul_nonneg hw.le hG]
  · have h4 : (1 + w / 4) * (1 / 2 - w' / 4) ≤ 1 / 2 - w' / 8 := by
      nlinarith [mul_pos hw (hw.trans_le hww)]
    nlinarith [mul_nonneg hw.le hG', mul_le_mul_of_nonneg_right h4 hL]

/-- [INC-P015, Lemma `lem:alt`] along one run. Here `L = log t_{k+1}`, `A = L^{3/2}`,
`D = log Δ_c^{-2}`, and `d₁`, `d₂` are the errors of Lemmas `lem:poor` (hypothesis `hpoor`) and
`lem:spring` (hypothesis `hspring`, for an arm whose count at `t_k` excludes a capped plan). -/
lemma alternatives_of_run {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {e : Fin K ≃ α} {g : Grid K} {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Round Unit α ℝ} {μ : α → ℝ}
    {a c : α} {x b w w' L A D C d₁ d₂ : ℝ} (hx : 1 < x) (hw : w ∈ Set.Ioc 0 1) (hww : w ≤ w')
    (hxb : x ≤ b) (hL : 0 ≤ L) (hA : 0 < A) (hD : 0 ≤ D) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hC : C = 1 / 2 * (1 + 1 / (w / 4))) (hμa : ∀ i, μ i ≤ μ a) (hc : μ c < μ a)
    (hpoor : ∀ i, (pullCount IT.action i (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2 →
      (i = NAP.leader e g k (IT.hist (g.t k) ω) → L - d₁ ≤ D) ∧
      (1 + w / 4) * x * L - d₁ ≤ NAP.evidence g k (IT.hist (g.t k) ω) i + b * D ∧
      (1 / 2 - w' / 8) * L - d₁ ≤ NAP.evidence g k (IT.hist (g.t k) ω) i + 1 / 2 * D)
    (hspring : c ≠ NAP.leader e g k (IT.hist (g.t k) ω) →
      (pullCount IT.action c (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2 →
      ¬ HY.count (IT.hist (g.t k) ω) (g.t k) c * (μ a - μ c) ^ 2 ≤ 1 →
      (1 + w) * x ^ 2 * L - d₂ ≤ NAP.evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c +
          b * NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω) ∧
        1 / 2 * x * L - d₂ ≤ NAP.evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c +
          1 / 2 * NAP.dispersion g (k + 1) (IT.hist (g.t (k + 1)) ω))
    (hA2 : 32 * x ^ 2 * L ≤ A)
    (hZA : NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ < A / 16) :
    (x * L - (x * d₁ + 2 * d₂ + C) ≤
        NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ + b * D ∧
      (1 / 2 - w' / 4) * L - (x * d₁ + 2 * d₂ + C) ≤
        NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ + 1 / 2 * D) ∨
    ((1 + w) * x ^ 2 * L - (x * d₁ + 2 * d₂ + C) ≤
        NAP.evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c +
          b * NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ ∧
      x * L - (x * d₁ + 2 * d₂ + C) ≤
        2 * NAP.evidence g (k + 1) (IT.hist (g.t (k + 1)) ω) c +
          NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ) := by
  obtain ⟨hw0, hw1⟩ := hw
  have hb0 : 0 ≤ b := by linarith
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hdx := mul_le_mul_of_nonneg_right hx.le hd₁
  have hbD : 0 ≤ b * D := mul_nonneg hb0 hD
  have hZ0 := (dispersion_nonneg g (k + 1) (IT.hist (g.t (k + 1)) ω)).trans
    (dispersion_le_information g _ (by omega) μ)
  have hZZ : NAP.information g k (IT.hist (g.t k) ω) μ ≤
      NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ :=
    information_mono (O := IT.obs) (A := IT.action) (Y := IT.feedback) k.le_succ μ
  have hWZ := dispersion_le_information g (IT.hist (g.t (k + 1)) ω) (ℓ := k + 1) (by omega) μ
  -- an evidence of at most `κ Z + C` against a poorly sampled arm gives (a)
  have hend : ∀ i, (pullCount IT.action i (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2 →
      NAP.evidence g k (IT.hist (g.t k) ω) i ≤
        (1 + w / 4) * NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ + C →
      x * L - (x * d₁ + 2 * d₂ + C) ≤
          NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ + b * D ∧
        (1 / 2 - w' / 4) * L - (x * d₁ + 2 * d₂ + C) ≤
          NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ + 1 / 2 * D := fun i hi hI ↦ by
    obtain ⟨-, h1, h2⟩ := hpoor i hi
    obtain ⟨h3, h4⟩ := le_add_of_evidence_le hw0 hww hL hC0 hd₁ hbD
      (mul_nonneg one_half_pos.le hD) hI h1 h2
    constructor <;> linarith
  by_cases hpa : (pullCount IT.action a (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2
  · -- Step 1: the optimal arm is poorly sampled
    refine Or.inl (hend a hpa ?_)
    linarith [(evidence_le_information g (IT.hist (g.t k) ω) hk hμa).trans hZZ,
      mul_nonneg hw0.le hZ0]
  by_cases hpc : (pullCount IT.action c (g.t (k + 1)) ω : ℝ) < A / (μ a - μ c) ^ 2
  · rcases eq_or_ne c (NAP.leader e g k (IT.hist (g.t k) ω)) with h | h
    · -- Step 3: the arm `c` was the leader
      have h3 := (hpoor c hpc).1 h
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ x)
      have h5 := mul_le_mul_of_nonneg_right hxb hD
      have h6 := mul_nonneg (hw0.le.trans hww) hL
      exact Or.inl ⟨by linarith, by linarith⟩
    by_cases hcap : HY.count (IT.hist (g.t k) ω) (g.t k) c * (μ a - μ c) ^ 2 ≤ 1
    · -- Step 5: the count of `c` at `t_k` was small
      refine Or.inl (hend c hpc ?_)
      have h3 := evidence_le_mul_information_add g (IT.hist (g.t k) ω) hk μ c
        (by positivity : 0 < w / 4)
      rw [iSup_eq_of_forall_le hμa, ← hC, mul_assoc C] at h3
      linarith [mul_le_mul_of_nonneg_left hcap hC0,
        mul_le_mul_of_nonneg_left hZZ (by positivity : 0 ≤ 1 + w / 4)]
    · -- Step 4: no plan was capped
      obtain ⟨h3, h4⟩ := hspring h hpc hcap
      have h5 := mul_le_mul_of_nonneg_left hWZ hb0
      exact Or.inr ⟨by linarith, by linarith⟩
  -- Step 2: both arms are well sampled
  rw [not_lt, ← count_hist] at hpa hpc
  rcases le_total (HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) a -
    HY.pseudoMean 0 (IT.hist (g.t (k + 1)) ω) (g.t (k + 1)) c) ((μ a - μ c) / 2) with h | h
  · have h1 := le_information_of_well_sampled g _ (by omega) hc hA hpa hpc h
    linarith
  · have h1 := le_evidence_of_well_sampled g _ (k + 1) hc hA hpa hpc h
    have h2 : (1 + w) * x ^ 2 * L ≤ 2 * x ^ 2 * L := by gcongr; linarith
    have h3 : x * L ≤ x ^ 2 * L := by gcongr; nlinarith
    have h4 := mul_nonneg hb0 hZ0
    have h5 : 0 ≤ x ^ 2 * L := by positivity
    exact Or.inr ⟨by linarith, by linarith⟩

/-- [INC-P015, Lemma `lem:alt`] Two alternatives for a sub-optimal arm. -/
theorem two_alternatives {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ < NAP.ceiling g w ℓ →
          (x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ +
                b * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) ∧
            (1 / 2 - w' / 4) * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ +
                1 / 2 * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2)) ∨
          ((1 + w) * x ^ 2 * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                b * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ ∧
            x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              2 * NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) := by
  obtain ⟨k₀, hk₀, hserved⟩ := exists_served (α := α) hx hg b' w'
  obtain ⟨δ₁, hδ₁, ℓ₁, hpoor⟩ := poorly_sampled hK hx g hg b w b' w'
  obtain ⟨δ₂, hδ₂, ℓ₂, hspring⟩ := plan_springs hK hx g hg b w b' w'
  -- the constant of Step 5
  obtain ⟨C, hC⟩ : ∃ C, C = 1 / 2 * (1 + 1 / (w / 4)) := ⟨_, rfl⟩
  have hδ : Tendsto (fun ℓ ↦ x * |δ₁ ℓ| + 2 * |δ₂ ℓ| + C / Real.log (g.t ℓ)) atTop (𝓝 0) := by
    have h := ((hδ₁.abs.const_mul x).add (hδ₂.abs.const_mul 2)).add
      (g.tendsto_logEnd_atTop.const_div_atTop C)
    rw [abs_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    exact h
  obtain ⟨ℓ₃, hℓ₃⟩ := eventually_atTop.1 (eventually_rank_alternatives hg w)
  refine ⟨_, hδ, max (k₀ + 1) (max ℓ₁ (max ℓ₂ ℓ₃)),
    fun ℓ hℓ e β ω hs hb hw hb' hw' μ hμ c hc ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ0, hℓ1, hℓ2, hℓ3⟩ := hℓ
  obtain ⟨hR, hA2, hAT⟩ := hℓ₃ ℓ hℓ3
  have hpoor := hpoor ℓ hℓ1 e β ω hs hb hw hb' hw' μ hμ c hc
  have hspring := hspring ℓ hℓ2 e β ω hs hb hw hb' hw' μ hμ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨a, hac, ha⟩ := exists_ne_eq_iSup hc
  have hμa : ∀ i, μ i ≤ μ a := fun i ↦ ha ▸ le_ciSup (Set.finite_range μ).bddAbove i
  rw [← ha] at hc
  simp only [← ha] at hpoor ⊢
  have hw0 : 0 < w := hw ▸ hs.margin_pos (k + 1) (by omega)
  have hw1 : w ≤ 1 := hw ▸ hs.margin_le_one (k + 1) (by omega)
  have hw'1 : w' ≤ 1 := hw' ▸ hs.margin_le_one k hk
  have hww : w ≤ w' := hw ▸ hw' ▸ hs.margin_anti k (k + 1) hk k.le_succ
  have hbx : (1 + w) * x ≤ b := hb ▸ hw ▸ hs.mul_le (by linarith) (by omega)
  have hxb : x ≤ b := by nlinarith
  have hb0 : 0 < b := by linarith
  have hL : 0 < Real.log (g.t (k + 1)) := g.logEnd_pos (by omega)
  have hΔ : 0 < μ a - μ c := sub_pos.2 hc
  have hD : 0 ≤ Real.log (1 / (μ a - μ c) ^ 2) := Real.log_nonneg (one_le_one_div (by positivity)
    (pow_le_one₀ hΔ.le (by linarith [(hμ a).2, (hμ c).1])))
  have hA0 : 0 < Real.log (g.t (k + 1)) ^ (3 / 2 : ℝ) := by positivity
  have hδL : (x * |δ₁ (k + 1)| + 2 * |δ₂ (k + 1)| + C / Real.log (g.t (k + 1))) *
      Real.log (g.t (k + 1)) = x * (|δ₁ (k + 1)| * Real.log (g.t (k + 1))) +
        2 * (|δ₂ (k + 1)| * Real.log (g.t (k + 1))) + C := by
    field_simp
  simp only [hδL]
  have hδ1 := mul_le_mul_of_nonneg_right (le_abs_self (δ₁ (k + 1))) hL.le
  have hδ2 := mul_le_mul_of_nonneg_right (le_abs_self (δ₂ (k + 1))) hL.le
  have hd1 : 0 ≤ |δ₁ (k + 1)| * Real.log (g.t (k + 1)) := by positivity
  have hd2 : 0 ≤ |δ₂ (k + 1)| * Real.log (g.t (k + 1)) := by positivity
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
    (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic,
    hpoor, hspring] with ω' hrun hpoor hspring hZR
  have hserve := (hserved k (by omega) e β ω hs hb' hw' ω' hrun).1
  refine alternatives_of_run (e := e) hk hx ⟨hw0, hw1⟩ hww hxb hL.le hA0 hD hd1 hd2 hC hμa hc
    (fun i hi ↦ ?_) (fun h hpc hcap ↦ ?_) hA2 (hZR.trans_le hR)
  · obtain ⟨h0, h1, h2⟩ := hpoor i hi
    exact ⟨fun h ↦ (sub_le_sub_left hδ1 _).trans (h0 h), (sub_le_sub_left hδ1 _).trans h1,
      (sub_le_sub_left hδ1 _).trans h2⟩
  · have htgt := (hserve c h).1
    obtain ⟨h3, h4⟩ := hspring c h
    exact ⟨(sub_le_sub_left hδ2 _).trans (h3 fun h5 ↦ hcap (mul_sq_le_one_of_isPlanCapped h5
        (((le_max_right _ _).trans (le_max_left _ _)).trans htgt) hΔ hA0 hpc hAT)),
      (sub_le_sub_left hδ2 _).trans (h4 fun h5 ↦ hcap (mul_sq_le_one_of_isPlanCapped h5
        (((le_max_right _ _).trans (le_max_right _ _)).trans htgt) hΔ hA0 hpc hAT))⟩

end Incognita.P015
