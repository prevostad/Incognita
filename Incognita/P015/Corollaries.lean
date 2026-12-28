/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.UpperBound
public import Incognita.P006.KnownCases
public import Incognita.P015.LowerLimsup
public import LMLExplore.Probability.Distributions.ExponentialFamily.Bernoulli

/-! # P015: the constant `x²` excludes polynomial finite-time bounds

Proofs of the frozen statements `Incognita.Statements.P015.incompatible` and
`Incognita.Statements.P015.hy_remainder` [INC-P015, Corollaries `cor:incompatible` and `cor:hy`].

A bound `φ(t_ℓ) Δ^{-2q}` on the counts with `φ` subpolynomial makes the learner `q`-uniform, and
`lower_limsup` applies. HY has the constant `x² / kl(μ_a, μ⋆)` [INC-P000, Theorem `thm:main`(b)], so
it satisfies no such bound. The Bernoulli laws with means in `(0, 1)` are the exponential family of
`Ber(1/2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

open scoped Topology unitInterval

namespace Incognita.P015

/-- A function on `[2, ∞)` that is bounded on bounded sets and negligible with respect to `t ^ p` is
at most `C t ^ p` on `[2, ∞)`. -/
lemma exists_le_mul_rpow {φ : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hφ : Tendsto (fun t ↦ φ t / t ^ p) atTop (𝓝 0))
    (hφb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B) :
    ∃ C : ℝ, ∀ t, 2 ≤ t → φ t ≤ C * t ^ p := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hφ.eventually_lt_const one_pos)
  obtain ⟨B, hB⟩ := hφb T
  refine ⟨max B 1, fun t ht ↦ ?_⟩
  have h1 : 1 ≤ t ^ p := Real.one_le_rpow (by linarith) hp.le
  have h2 : 1 ≤ max B 1 := le_max_right _ _
  rcases le_total t T with h | h
  · exact ((hB t ⟨ht, h⟩).trans (le_max_left _ _)).trans (le_mul_of_one_le_right (by linarith) h1)
  · have h3 := (div_lt_one (by linarith)).1 (hT t h)
    exact h3.le.trans (le_mul_of_one_le_left (by linarith) h2)

/-- [INC-P015, proof of Corollary `cor:incompatible`] A learner whose counts are at most
`φ(t_ℓ) Δ_c^{-2q}` on `J^α`, with `φ` subpolynomial and bounded on bounded sets, is `q`-uniform. -/
lemma isGapUniform_of_le_subpolynomial {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {K : ℕ} {ρ : Measure ℝ} {J : Set ℝ}
    (hJ : J ⊆ ρ.expFamilyMeans id) {g : Grid K} {q : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (𝓝 0))
    (hφb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B) {alg : Algorithm Unit α ℝ}
    (hN : ∀ m : α → ℝ, (∀ c, m c ∈ J) → ∀ [IsMarkovKernel (meanBandit ρ m)],
      ∀ c, m c < ⨆ b, m b → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit ρ m))) ≤
            φ (g.t ℓ) * ((⨆ b, m b) - m c) ^ (-2 * q)) :
    IsGapUniform alg g (meanClass ρ J) q := by
  intro p hp
  obtain ⟨C, hC⟩ := exists_le_mul_rpow hp (hφ p hp) hφb
  refine ⟨C, ?_⟩
  rintro _ ⟨m, hm, rfl⟩ _ c hc ℓ hℓ
  rw [gap_meanBandit fun c ↦ hJ (hm c)] at hc ⊢
  refine (hN m hm c (sub_pos.1 hc) ℓ hℓ).trans ?_
  gcongr
  exact hC _ (by exact_mod_cast g.two_le_t hℓ)

/-- [INC-P015, Corollary `cor:incompatible`] A batched learner on a grid with `x_ℓ → x > 1` whose
counts are at most `φ(t_ℓ) Δ_c^{-2q}` on `J^α`, with `φ` subpolynomial, has an upper limit of
`E_μ[N_a(t_ℓ)] / log t_ℓ` larger than `x² / kl(μ_a, μ⋆)`. The hypothesis `φ ≥ 1` is not used (frozen
type). -/
@[nolint unusedArguments]
theorem incompatible {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {q : ℝ} (hq : 0 < q) {φ : ℝ → ℝ} (_hφ1 : ∀ t, 2 ≤ t → 1 ≤ φ t)
    (hφ : ∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (nhds 0))
    (hφb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hN : ∀ m : α → ℝ, (∀ c, m c ∈ Set.Icc j₀ j₁) → ∀ [IsMarkovKernel (meanBandit ρ m)],
      ∀ c, m c < ⨆ b, m b → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit ρ m))) ≤
            φ (g.t ℓ) * ((⨆ b, m b) - m c) ^ (-2 * q))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) :
    ∃ c > x ^ 2 / ρ.expFamilyDiv id (μ a) (⨆ c, μ c), ∃ᶠ ℓ in atTop,
      c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ)))) / Real.log (g.t ℓ) := by
  obtain ⟨h1, h2⟩ := lower_limsup hK ρ hj hJ hx g hg hq alg hb
    (isGapUniform_of_le_subpolynomial hJ hφ hφb hN) hμ hM ha
  obtain ⟨c, hc1, hc2⟩ := exists_between h2
  exact ⟨c, hc1, h1 c hc2⟩

/-- The instance with the means `m ∈ (0, 1)` in the exponential family of `Ber(1/2)` is the
Bernoulli instance with these means. -/
lemma meanBandit_bernoulliMeasure {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : α → ℝ} (hm : ∀ c, m c ∈ Set.Ioo (0 : ℝ) 1) :
    meanBandit (bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid 0)) m =
      LMLExplore.Bandits.bernoulliBandit fun c ↦ Set.projIcc 0 1 zero_le_one (m c) := by
  ext c : 1
  rw [meanBandit_apply, LMLExplore.Bandits.bernoulliBandit_projIcc_eq_expFamily_natParam 0 m c]
  rw [LMLExplore.expFamilyMeans_bernoulliMeasure_sigmoid]
  exact hm c

/-- [INC-P015, Corollary `cor:hy`] On a grid with `x_ℓ → x > 1`, for `q > 0` and `φ` subpolynomial,
the ratio `Δ_c^{2q} E_p[N_c(t_ℓ)] / φ(t_ℓ)` for HY is not bounded over the Bernoulli instances with
means in `[1/4, 3/4]`. -/
theorem hy_remainder {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) [Nonempty α]
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {q : ℝ} (hq : 0 < q) {φ : ℝ → ℝ} (hφ1 : ∀ t, 2 ≤ t → 1 ≤ φ t)
    (hφ : ∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (nhds 0))
    (hφb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B) :
    ∀ B : ℝ, ∃ (p : α → unitInterval) (c : α) (ℓ : ℕ),
      (∀ b, (p b : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧ (p c : ℝ) < ⨆ b, (p b : ℝ) ∧ 1 ≤ ℓ ∧
      B < ((⨆ b, (p b : ℝ)) - p c) ^ (2 * q) *
        (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (hy 1 2 g : Algorithm Unit α ℝ)
            (Environment.bandit (LMLExplore.Bandits.bernoulliBandit p)))) / φ (g.t ℓ) := by
  intro B
  by_contra! hcon
  set ρ := bernoulliMeasure (1 : ℝ) 0 (unitInterval.sigmoid 0) with hρ
  have hJ : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ ρ.expFamilyMeans id := fun y hy ↦ by
    rw [hρ, LMLExplore.expFamilyMeans_bernoulliMeasure_sigmoid]
    constructor <;> linarith [hy.1, hy.2]
  have hIoo : ∀ y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), y ∈ Set.Ioo (0 : ℝ) 1 := fun y hy ↦ by
    constructor <;> linarith [hy.1, hy.2]
  -- the Bernoulli instance with given means in `J`
  let P : (α → ℝ) → α → I := fun m c ↦ Set.projIcc 0 1 zero_le_one (m c)
  have hP : ∀ m : α → ℝ, (∀ c, m c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) → ∀ c, (P m c : ℝ) = m c :=
    fun m hm c ↦ by simp [P, Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self (hIoo _ (hm c)))]
  have hint : ∀ m : α → ℝ, (∀ c, m c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) →
      ∀ [IsMarkovKernel (meanBandit ρ m)], ∀ c t, ∫ ω, (pullCount IT.action c t ω : ℝ)
        ∂(trajMeasure (hy 1 2 g : Algorithm Unit α ℝ) (Environment.bandit (meanBandit ρ m))) =
      ∫ ω, (pullCount IT.action c t ω : ℝ) ∂(trajMeasure (hy 1 2 g : Algorithm Unit α ℝ)
        (Environment.bandit (LMLExplore.Bandits.bernoulliBandit (P m)))) := fun m hm _ c t ↦ by
    have key : ∀ (ν ν' : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel ν'], ν = ν' →
        ∫ ω, (pullCount IT.action c t ω : ℝ)
          ∂(trajMeasure (hy 1 2 g : Algorithm Unit α ℝ) (Environment.bandit ν)) =
        ∫ ω, (pullCount IT.action c t ω : ℝ)
          ∂(trajMeasure (hy 1 2 g : Algorithm Unit α ℝ) (Environment.bandit ν')) := by
      rintro ν _ _ _ rfl
      rfl
    exact key _ _ (meanBandit_bernoulliMeasure fun c ↦ hIoo _ (hm c))
  -- the instance with one arm of mean `1/2` and the others of mean `1/4`
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hK
  let μ : α → ℝ := fun c ↦ if c = b then 1 / 2 else 1 / 4
  have hμ : ∀ c, μ c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun c ↦ by
    by_cases hc : c = b <;> simp only [μ, hc, ↓reduceIte] <;> norm_num
  have hμa : μ a = 1 / 4 := by simp [μ, hab]
  have hsup : ⨆ c, μ c = 1 / 2 := by
    rw [iSup_eq_of_forall_le (b := b) fun c ↦ ?_]
    · simp [μ]
    · by_cases hc : c = b <;> simp only [μ, hc, ↓reduceIte] <;> norm_num
  have hne := neZero_of_Icc_subset (by norm_num) hJ
  have := isMarkovKernel_meanBandit (α := α) (μ := μ) fun c ↦ hJ (hμ c)
  -- HY would satisfy the hypothesis of `incompatible` with `max B 1 * φ`
  set D := max B 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  obtain ⟨c, hc, hfreq⟩ := incompatible hK ρ (by norm_num) hJ hx g hg hq (φ := fun t ↦ D * φ t)
    (fun t ht ↦ one_le_mul_of_one_le_of_one_le hD1 (hφ1 t ht))
    (fun p hp ↦ by simpa only [mul_div_assoc, mul_zero] using (hφ p hp).const_mul D)
    (fun T ↦ by
      obtain ⟨B', hB'⟩ := hφb T
      exact ⟨D * B', fun t ht ↦ mul_le_mul_of_nonneg_left (hB' t ht) (by linarith)⟩)
    (hy 1 2 g) (isBatched_hyAlg _ _ _ _ _ g) (fun m hm _ c hc ℓ hℓ ↦ by
      have h := hcon (P m) c ℓ (fun b ↦ by rw [hP m hm]; exact hm b)
        (by simpa only [hP m hm] using hc) hℓ
      simp only [hP m hm] at h
      have hφ0 : 0 < φ (g.t ℓ) :=
        one_pos.trans_le (hφ1 _ (by exact_mod_cast g.two_le_t hℓ))
      have hgap : 0 < (⨆ b, m b) - m c := sub_pos.2 hc
      rw [hint m hm, neg_mul, Real.rpow_neg hgap.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      rw [div_le_iff₀ hφ0] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hφ0.le))
    hμ (by rw [hsup]; norm_num) (a := a) (by rw [hsup, hμa]; norm_num)
  -- but its constant is `x² / kl(μ_a, μ⋆)`
  have hlt : ∀ c, (P μ c : ℝ) < 1 := fun c ↦ by rw [hP μ hμ]; exact (hIoo _ (hμ c)).2
  have hgap : 0 < gap (LMLExplore.Bandits.bernoulliBandit (P μ)) a := by
    simp only [gap, LMLExplore.Bandits.integral_id_bernoulliBandit, hP μ hμ, hsup, hμa]
    norm_num
  have hlim := Incognita.P000.hy_tendsto_count hK g hx.le hg zero_le_one le_rfl
    (LMLExplore.Bandits.bernoulliBandit (P μ)) (bernoulliBandit_mem_unitBandits_of_lt_one _ hlt)
    hgap
  rw [(Incognita.P006.KnownCases.kinf_bernoulliBandit (P μ) hlt hgap).1] at hlim
  simp only [hP μ hμ, hsup] at hlim hc
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  rw [LMLExplore.toReal_klBer (Set.Ioo_subset_Icc_self (hIoo _ (hμ a)))
    (Set.Ioo_subset_Icc_self h12) (LMLExplore.klBer_ne_top h12),
    ← LMLExplore.expFamilyDiv_bernoulliMeasure_sigmoid 0 (hIoo _ (hμ a)) h12] at hlim
  refine hfreq ((hlim.eventually_lt_const hc).mono fun ℓ hℓ ↦ ?_)
  beta_reduce
  rw [hint μ hμ]
  exact hℓ.not_gt

end Incognita.P015
