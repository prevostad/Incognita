/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.P011.Approach
public import Incognita.P015.PathMeasure

/-! # P015, `prop:threshold`: limits of all batched learners

Proofs of the frozen statements `Incognita.Statements.P015.uniform_degree` and
`Incognita.Statements.P015.worst_regret_lower` [INC-P015, Proposition `prop:threshold`].

A gap `σ = t_ℓ^{-(1+q)/2}` cannot be seen in the rewards before `t_ℓ`, so batch `ℓ + 1` is played
blindly: one of the two instances where an arm `a` has the mean `m ∓ σ`, and the other arms the
mean `m`, has at least `κ t_{ℓ+1}` expected pulls of arms of gap `σ` (`exists_blind_instance`). Both
items follow by comparing exponents.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits Incognita.P012

open scoped Topology

namespace Incognita.P015

/-- **A blind batch** [INC-P015, proof of Proposition `prop:threshold`, Steps 1 and 2]. For `q > 0`
there is `κ > 0` such that, for `ℓ` large, some instance with means in `J` has a set `S` of arms of
gap `t_ℓ^{-(1+q)/2}` whose expected number of pulls at `t_{ℓ+1}` is at least `κ t_{ℓ+1}`. -/
lemma exists_blind_instance {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {ρ : Measure ℝ} {j₀ j₁ : ℝ}
    (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g) {q : ℝ} (hq : 0 < q) :
    ∃ κ > (0 : ℝ), ∀ᶠ ℓ in atTop,
      ∃ (μ : α → ℝ) (_ : IsMarkovKernel (meanBandit ρ μ)) (S : Finset α),
      (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧
      (∀ c ∈ S, (⨆ b, μ b) - μ c = (g.t ℓ : ℝ) ^ (-((1 + q) / 2))) ∧
      κ * g.t (ℓ + 1) ≤ ∑ c ∈ S, ∫ ω, (pullCount IT.action c (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ))) := by
  have hne := neZero_of_Icc_subset hj hJ
  obtain ⟨C, hC, s, hs, hkl, hpath⟩ := exists_measureReal_le_exp_add (α := α) hj hJ
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hK
  set z := Real.log 4 / s with hz
  set m₀ := (j₀ + j₁) / 2 with hm₀
  have ht : Tendsto (fun ℓ ↦ (g.t ℓ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  have hσ0 : Tendsto (fun ℓ ↦ (g.t ℓ : ℝ) ^ (-((1 + q) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp ht
  have hcost : Tendsto (fun ℓ ↦ 4 * C * (1 + s) * (g.t ℓ : ℝ) ^ (-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hq).comp ht).const_mul (4 * C * (1 + s))
  refine ⟨min (1 / 4) (Real.exp (-(1 + z)) / 8), by positivity, ?_⟩
  filter_upwards [hσ0.eventually_le_const (show 0 < (j₁ - j₀) / 2 by linarith),
    hcost.eventually_le_const one_pos, eventually_ge_atTop 1] with ℓ h1 h2 hℓ
  have ht0 : (0 : ℝ) < g.t ℓ := g.t_pos hℓ
  set σ := (g.t ℓ : ℝ) ^ (-((1 + q) / 2)) with hσ
  have hσpos : 0 < σ := by positivity
  set M := g.t (ℓ + 1) with hM
  have hMpos : 0 < M := by
    have := g.two_le_t (show 1 ≤ ℓ + 1 by omega)
    omega
  have hMpos' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hmem : ∀ v ∈ Set.Icc j₀ j₁, ∀ c, Function.update (fun _ : α ↦ m₀) a v c ∈ Set.Icc j₀ j₁ :=
    fun v hv ↦ (Function.forall_update_iff _ fun _ y ↦ y ∈ Set.Icc j₀ j₁).2
      ⟨hv, fun _ _ ↦ by constructor <;> linarith⟩
  have hmk : ∀ v ∈ Set.Icc j₀ j₁,
      IsMarkovKernel (meanBandit ρ (Function.update (fun _ : α ↦ m₀) a v)) := fun v hv ↦
    isMarkovKernel_meanBandit fun c ↦ hJ (hmem v hv c)
  have hm : m₀ - σ ∈ Set.Icc j₀ j₁ := by constructor <;> linarith
  have hp : m₀ + σ ∈ Set.Icc j₀ j₁ := by constructor <;> linarith
  have := hmk _ hm
  have := hmk _ hp
  -- `a` is pulled in at least half of the rounds
  set D := {ω : ℕ → Round Unit α ℝ | (M : ℝ) ≤ 2 * (pullCount IT.action a M ω : ℝ)} with hD
  have hDm : MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback (g.t ℓ) M) inferInstance]
      Dᶜ := by
    refine (measurableSet_le measurable_const ?_).compl
    exact (measurable_from_nat (f := fun n : ℕ ↦ 2 * (n : ℝ))).comp
      (measurable_comap_pullCount_of_le a (g.t ℓ) le_rfl)
  have hDm' : MeasurableSet D := measurableSet_le measurable_const
    ((measurable_from_nat (f := fun n : ℕ ↦ 2 * (n : ℝ))).comp
      (measurable_pullCount IT.measurable_action a M))
  -- the change of measure from `m₀ - σ` to `m₀ + σ`
  have key := hpath alg (fun _ ↦ m₀) a (fun _ ↦ m₀ - σ) (fun _ ↦ m₀ + σ) (fun _ ↦ hm) (fun _ ↦ hp)
    (g.strictMono.monotone ℓ.le_succ) (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn) hs le_rfl hDm
    (G := 1) (fun ω _ ↦ ?_) z
  swap
  · have hsum := sum_Ico_ite_action IT.action a (Nat.zero_le (g.t ℓ))
      (ρ.expFamilyDiv id (m₀ - σ) (m₀ + σ) + C * s * (m₀ - σ - (m₀ + σ)) ^ 2) ω
    rw [← Finset.range_eq_Ico, pullCount_zero_apply, Nat.cast_zero, sub_zero] at hsum
    rw [hsum]
    have h3 := (hkl _ hm _ hp _ hp).2
    have h4 : (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ g.t ℓ := Nat.cast_le.2 (pullCount_le a _ ω)
    have h5 : σ ^ 2 * g.t ℓ = (g.t ℓ : ℝ) ^ (-q) := by
      rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      nth_rw 2 [← Real.rpow_one (g.t ℓ : ℝ)]
      rw [← Real.rpow_add ht0]
      congr 1
      push_cast
      ring
    calc _ ≤ (C * (m₀ - σ - (m₀ + σ)) ^ 2 + C * s * (m₀ - σ - (m₀ + σ)) ^ 2) * g.t ℓ := by
          gcongr
      _ = 4 * C * (1 + s) * (σ ^ 2 * g.t ℓ) := by ring
      _ ≤ 1 := by rwa [h5]
  have hexp : Real.exp (-(s * z)) = 1 / 4 := by
    rw [hz, mul_div_cancel₀ _ hs.ne', Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp] at key
  change (trajMeasure alg (Environment.bandit
    (meanBandit ρ (Function.update (fun _ ↦ m₀) a (m₀ - σ))))).real Dᶜ ≤ 1 / 4 + Real.exp (1 + z) *
    (trajMeasure alg (Environment.bandit
      (meanBandit ρ (Function.update (fun _ ↦ m₀) a (m₀ + σ))))).real Dᶜ at key
  by_cases hcase : (trajMeasure alg (Environment.bandit
      (meanBandit ρ (Function.update (fun _ ↦ m₀) a (m₀ - σ))))).real Dᶜ ≤ 1 / 2
  · -- `a` has the gap `σ` and is pulled too often
    refine ⟨_, ‹_›, {a}, hmem _ hm, fun c hc ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hc, iSup_eq_of_forall_le (b := b) fun c ↦ ?_]
      · simp [hab.symm]
      · by_cases hc : c = a
        · simp [hc, hab.symm, hσpos.le]
        · simp [hc, hab.symm]
    · rw [Finset.sum_singleton]
      have h3 := measureReal_le_two_mul_integral_pullCount_div alg (Environment.bandit
        (meanBandit ρ (Function.update (fun _ ↦ m₀) a (m₀ - σ)))) a hMpos
      rw [← hD, le_div_iff₀ hMpos'] at h3
      rw [probReal_compl_eq_one_sub hDm'] at hcase
      have h4 : min (1 / 4) (Real.exp (-(1 + z)) / 8) * (M : ℝ) ≤ 1 / 4 * M := by
        gcongr
        exact min_le_left _ _
      nlinarith
  · -- the other arms have the gap `σ` and are pulled too often
    refine ⟨_, ‹_›, Finset.univ.erase a, hmem _ hp, fun c hc ↦ ?_, ?_⟩
    · rw [iSup_eq_of_forall_le (b := a) fun c ↦ ?_]
      · simp [Finset.ne_of_mem_erase hc]
      · by_cases hc : c = a
        · simp [hc]
        · simp [hc, hσpos.le]
    · rw [sum_erase_integral_pullCount]
      have h3 := measureReal_compl_le_two_mul_sub_integral_pullCount_div alg (Environment.bandit
        (meanBandit ρ (Function.update (fun _ ↦ m₀) a (m₀ + σ)))) a hMpos
      rw [← hD, le_div_iff₀ hMpos'] at h3
      have h4 : Real.exp (-(1 + z)) / 4 ≤ (trajMeasure alg (Environment.bandit
          (meanBandit ρ (Function.update (fun _ ↦ m₀) a (m₀ + σ))))).real Dᶜ := by
        rw [Real.exp_neg, div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith
      have h5 : min (1 / 4) (Real.exp (-(1 + z)) / 8) * (M : ℝ) ≤ Real.exp (-(1 + z)) / 8 * M := by
        gcongr
        exact min_le_right _ _
      nlinarith

/-- [INC-P015, Proposition `prop:threshold`(i)] A `β`-uniform batched learner on a grid with
`x_ℓ → x` has `β ≥ x`. The hypotheses `x > 1` and `β > 0` are not used (frozen type). -/
@[nolint unusedArguments]
theorem uniform_degree {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (_hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (_hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass ρ (Set.Icc j₀ j₁)) β) :
    x ≤ β := by
  -- the comparison of exponents for a gap `t_ℓ^{-(1+q)/2}`
  have key : ∀ q > (0 : ℝ), (1 - q) * x ≤ (1 + q) * β := fun q hq ↦ by
    obtain ⟨κ, hκ, hev⟩ := exists_blind_instance hK hj hJ g alg hb hq
    obtain ⟨C, hC⟩ := hu q hq
    set c₀ := Real.log (Fintype.card α * (|C| + 1)) - Real.log κ with hc₀
    refine le_of_tendsto_of_tendsto ((Incognita.P011.tendsto_log_t_succ_div g hg).const_mul (1 - q))
      (show Tendsto (fun ℓ ↦ (1 + q) * β + c₀ / g.logEnd ℓ) atTop (𝓝 ((1 + q) * β)) by
        simpa using (g.tendsto_logEnd_atTop.const_div_atTop c₀).const_add ((1 + q) * β)) ?_
    filter_upwards [hev, eventually_ge_atTop 1] with ℓ ⟨μ, _, S, hμ, hS, hle⟩ hℓ
    have ht0 : (0 : ℝ) < g.t ℓ := g.t_pos hℓ
    have ht1 : (0 : ℝ) < g.t (ℓ + 1) := g.t_pos (by omega)
    have hL0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
    have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    have h1 : κ * g.t (ℓ + 1) ≤ Fintype.card α * (|C| + 1) *
        ((g.t (ℓ + 1) : ℝ) ^ q * (g.t ℓ : ℝ) ^ ((1 + q) * β)) := by
      have h2 : ∀ c ∈ S, ∫ ω, (pullCount IT.action c (g.t (ℓ + 1)) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ))) ≤
          (|C| + 1) * ((g.t (ℓ + 1) : ℝ) ^ q * (g.t ℓ : ℝ) ^ ((1 + q) * β)) := fun c hc ↦ by
        have hgap : gap (meanBandit ρ μ) c = (g.t ℓ : ℝ) ^ (-((1 + q) / 2)) := by
          rw [gap_meanBandit fun c ↦ hJ (hμ c), hS c hc]
        have h3 := hC _ (meanBandit_mem_meanClass hμ) c (by rw [hgap]; positivity) (ℓ + 1)
          (by omega)
        rw [hgap, ← Real.rpow_mul ht0.le,
          show -((1 + q) / 2) * (-2 * β) = (1 + q) * β by ring, mul_assoc] at h3
        refine h3.trans ?_
        gcongr
        linarith [le_abs_self C]
      refine (hle.trans (Finset.sum_le_card_nsmul S _ _ h2)).trans ?_
      rw [nsmul_eq_mul, mul_assoc]
      gcongr
      exact_mod_cast Finset.card_le_univ S
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hκ.ne' ht1.ne', Real.log_mul (x := Fintype.card α * (|C| + 1)) (by positivity)
      (by positivity), Real.log_mul (x := (g.t (ℓ + 1) : ℝ) ^ q) (by positivity) (by positivity),
      Real.log_rpow ht1, Real.log_rpow ht0] at h2
    change (1 - q) * (Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ)) ≤
      (1 + q) * β + c₀ / Real.log (g.t ℓ)
    rw [← mul_div_assoc, div_le_iff₀ hL0, add_mul, div_mul_cancel₀ _ hL0.ne', hc₀]
    linarith
  have h0 : Tendsto (fun q : ℝ ↦ q) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun q ↦ (1 - q) * x)
    (g := fun q ↦ (1 + q) * β) ?_ ?_ (eventually_nhdsWithin_of_forall key)
  · simpa using (h0.const_sub 1).mul_const x
  · simpa using (h0.const_add 1).mul_const β

/-- [INC-P015, Proposition `prop:threshold`(ii)] On a grid with `x_ℓ → x > 1`, every batched learner
has, for `ℓ` large, a regret at least `t_ℓ^{1 - 1/(2x) - p}` at some instance with means in `J`. -/
theorem worst_regret_lower {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g) {p : ℝ} (hp : 0 < p) :
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ → ∃ (μ : α → ℝ) (_ : IsMarkovKernel (meanBandit ρ μ)),
      (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧
      (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) - p) ≤
        ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ))) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨κ, hκ, hev⟩ := exists_blind_instance hK hj hJ g alg hb hp
  -- the exponents: `(1 + p)/2 < (1/(2x) + p) x`
  have hlim : Tendsto (fun ℓ ↦ (1 / (2 * x) + p) * (Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ)) +
      Real.log κ / g.logEnd ℓ) atTop (𝓝 ((1 / (2 * x) + p) * x)) := by
    simpa using ((Incognita.P011.tendsto_log_t_succ_div g hg).const_mul (1 / (2 * x) + p)).add
      (g.tendsto_logEnd_atTop.const_div_atTop (Real.log κ))
  have hexp : (1 + p) / 2 < (1 / (2 * x) + p) * x := by
    have h : (1 / (2 * x) + p) * x = 1 / 2 + p * x := by field_simp
    rw [h]
    nlinarith
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1
    ((hev.and (hlim.eventually_const_lt hexp)).and (eventually_ge_atTop 1))
  refine ⟨ℓ₀ + 1, fun ℓ' hℓ' ↦ ?_⟩
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ' = ℓ + 1 := ⟨ℓ' - 1, by omega⟩
  obtain ⟨⟨⟨μ, hμk, S, hμ, hS, hle⟩, h1⟩, hℓ⟩ := hℓ₀ ℓ (by omega)
  refine ⟨μ, hμk, hμ, ?_⟩
  have ht0 : (0 : ℝ) < g.t ℓ := g.t_pos hℓ
  have ht1 : (0 : ℝ) < g.t (ℓ + 1) := g.t_pos (by omega)
  have hL0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  have h2 : (g.t (ℓ + 1) : ℝ) ^ (1 - 1 / (2 * x) - p) ≤
      (g.t ℓ : ℝ) ^ (-((1 + p) / 2)) * (κ * g.t (ℓ + 1)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow ht1,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow ht0, Real.log_mul hκ.ne' ht1.ne']
    change (1 + p) / 2 < (1 / (2 * x) + p) * (Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ)) +
      Real.log κ / Real.log (g.t ℓ) at h1
    rw [← mul_div_assoc, ← add_div, lt_div_iff₀ hL0] at h1
    linarith
  refine h2.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun c hc ↦ by rw [← hS c hc]]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun c _ _ ↦ ?_
  exact mul_nonneg (sub_nonneg.2 (le_ciSup (Set.finite_range μ).bddAbove c))
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

end Incognita.P015
