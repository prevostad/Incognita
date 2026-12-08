/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.XOne
public import Incognita.BatchedBandits.HY.XSup
public import Incognita.BatchedBandits.UpperBoundAssembly
public import Incognita.P000.Constants
public import Incognita.P000.Grid

/-! # P000: the upper bounds for HY

Proofs of the three remaining frozen statements of [INC-P000, Theorem `thm:upper`]
(`hy_isConsistent`, `hy_tendsto_count`, `hy_tendsto_regret`), each with exactly the frozen type,
from the `x = 1` bound (`hy_eventually_div_logEnd_lt_of_eq_one`), the `x > 1` bound
(`hy_eventually_div_logEnd_lt_of_one_lt`) and the lemmas of `UpperBoundAssembly`. The
hypothesis `K ≥ 2` is not used (named `_hK`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open scoped Topology

namespace Incognita.P000

private lemma hy_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    (ν : Kernel α ℝ) (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) [IsMarkovKernel ν]
    (a : α) (ha : 0 < Bandits.gap ν a) (c : ℝ)
    (hc : x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b))).toReal < c) :
    ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (Incognita.BatchedBandits.hy w₀ β g : Algorithm Unit α ℝ)
        (Environment.bandit ν))) / Real.log (g.t ℓ) < c := by
  rcases hx.eq_or_lt with rfl | hx1
  · exact Incognita.BatchedBandits.hy_eventually_div_logEnd_lt_of_eq_one g hg hw₀ hβ hν ha
      (by simpa using hc)
  · exact Incognita.BatchedBandits.hy_eventually_div_logEnd_lt_of_one_lt g hx1 hg hw₀ hβ hν ha hc

/-- [INC-P000, Theorem `thm:upper`, consistency; Theorem `thm:main`(b)] HY with `w₀ ≥ 0`, `β ≥ 2`
and the default parameters is consistent on `𝒫` at the batch ends of every convergent grid with
limit `x ∈ [1, ∞)`. The hypothesis `K ≥ 2` is not used. -/
theorem hy_isConsistent {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds
      (Incognita.BatchedBandits.hy w₀ β g : Learning.Algorithm Unit α ℝ) g
      (Incognita.BatchedBandits.unitBandits α) :=
  Incognita.BatchedBandits.hy_isConsistent_of_upper g (x := x) fun ν hν _ a ha c hc ↦
    hy_upper g hx hg hw₀ hβ ν hν a ha c hc

/-- [INC-P000, Theorem `thm:upper`, counts; Theorem `thm:main`(b)] On a convergent grid with limit
`x ∈ [1, ∞)`, for every `w₀ ≥ 0`, `β ≥ 2`, `ν ∈ 𝒫` and sub-optimal arm `a`, HY attains
`lim_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ = x² / 𝒦_inf(ν_a, m⋆)`. The hypothesis `K ≥ 2` is not used. -/
theorem hy_tendsto_count {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) :
    Filter.Tendsto
      (fun ℓ ↦ (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy w₀ β g : Learning.Algorithm Unit α ℝ)
            (Learning.Environment.bandit ν))) /
          Real.log (g.t ℓ))
      Filter.atTop (nhds (x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal)) :=
  Incognita.BatchedBandits.hy_tendsto_count_of_upper g hx hg
    (fun ν' hν' _ a' ha' c hc ↦ hy_upper g hx hg hw₀ hβ ν' hν' a' ha' c hc) hν ha

/-- [INC-P000, Theorem `thm:upper`, regret; Theorem `thm:main`, regret] On a convergent grid with
limit `x ∈ [1, ∞)`, for every `w₀ ≥ 0`, `β ≥ 2` and `ν ∈ 𝒫`, HY attains
`lim_ℓ ℛ(t_ℓ) / log t_ℓ = x² ∑_{c : Δ_c > 0} Δ_c / 𝒦_inf(ν_c, m⋆)`. The hypothesis `K ≥ 2` is not
used. -/
theorem hy_tendsto_regret {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 ≤ x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) :
    Filter.Tendsto
      (fun ℓ ↦ (∑ c, Bandits.gap ν c *
          ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy w₀ β g : Learning.Algorithm Unit α ℝ)
            (Learning.Environment.bandit ν))) /
          Real.log (g.t ℓ))
      Filter.atTop (nhds (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
        Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal)) :=
  Incognita.BatchedBandits.hy_tendsto_regret_of_upper g hx hg
    (fun ν' hν' _ a' ha' c hc ↦ hy_upper g hx hg hw₀ hβ ν' hν' a' ha' c hc) hν

/-- [INC-P000, Proposition `prop:dyA`] On a grid with `x_ℓ → x > 1`, for every `w₀ ≥ 0`, `β ≥ 2`,
every `ϑ_ℓ → 0`, `γ_ℓ → 0` in their ranges, every `ν ∈ 𝒫` and every sub-optimal arm `a`, HY with
the dyadic margins satisfies `limsup_(t → ∞) E[N_a(t)] / log t ≤ x² / 𝒦_inf(ν_a, m⋆)` and
`E[N_a(t)] = O(log t)`. Combines `hyAlg_exists_integral_pullCount_le_of_one_lt` with Lemma `lem:H`
over all rounds (`tendsto_level_div_log`). The hypothesis `K ≥ 2` is not used. -/
theorem dyadic_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) :
    (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ t : ℕ in Filter.atTop,
        (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure
              (Incognita.BatchedBandits.hyAlg w₀ β g.hyOmega θ γ g : Learning.Algorithm Unit α ℝ)
              (Learning.Environment.bandit ν))) / Real.log t < c) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
        ∂(Learning.trajMeasure
          (Incognita.BatchedBandits.hyAlg w₀ β g.hyOmega θ γ g : Learning.Algorithm Unit α ℝ)
          (Learning.Environment.bandit ν)))
      (fun t : ℕ ↦ Real.log t) := by
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  set Δ := (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal
  set P := trajMeasure
    (Incognita.BatchedBandits.hyAlg w₀ β g.hyOmega θ γ g : Algorithm Unit α ℝ)
    (Environment.bandit ν)
  obtain ⟨hΔpos, hΔlow, -, hΔfin⟩ := Incognita.P006.kinf_bounds_of_gap_pos hν ha
  have hΔ0 : 0 < Δ := ENNReal.toReal_pos (hΔpos.trans_le hΔlow).ne' hΔfin
  have hlim : ∀ c > x ^ 2 / Δ, ∀ᶠ t : ℕ in atTop,
      (∫ ω, (pullCount IT.action a t ω : ℝ) ∂P) / Real.log t < c := by
    intro c hc
    set q := c * Δ / x ^ 2
    have hq1 : 1 < q := by
      rw [one_lt_div (by positivity)]
      have := (div_lt_iff₀ hΔ0).mp hc
      linarith
    set ξ := min 1 ((q - 1) / 3)
    have hξ0 : 0 < ξ := lt_min one_pos (by linarith)
    have hξ1 : ξ ≤ 1 := min_le_left _ _
    have hξq : ξ ≤ (q - 1) / 3 := min_le_right _ _
    set φ := (1 + ξ) * (1 + ξ / 4)
    have hφ_lt : φ * x ^ 2 / Δ < c := by
      have hφq : φ < q := by dsimp only [φ]; nlinarith
      rw [div_lt_iff₀ hΔ0]
      have := (lt_div_iff₀ (show 0 < x ^ 2 by positivity)).mp hφq
      linarith
    obtain ⟨i₀, K₀, hi₀1, hbd⟩ :=
      Incognita.BatchedBandits.hyAlg_exists_integral_pullCount_le_of_one_lt
        g hx hg hw₀ hβ hθ hγ hθ₀ hγ₀ hν ha hξ0
    have hlog_atTop : Tendsto (fun t : ℕ ↦ Real.log t) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have htend : Tendsto (fun t : ℕ ↦ K₀ / Real.log t + φ / Δ *
        ((if t ≤ g.t 1 then 0 else
            max (⨆ k : Finset.Icc 1 (g.batchOf (t - 1) - 1),
                g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k)
              (g.ratio (g.batchOf (t - 1) - 1) ^ 2 * Real.log t)) / Real.log t))
        atTop (𝓝 (0 + φ / Δ * x ^ 2)) :=
      (tendsto_const_nhds.div_atTop hlog_atTop).add
        ((tendsto_level_div_log g hg).const_mul (φ / Δ))
    rw [zero_add, div_mul_eq_mul_div] at htend
    filter_upwards [eventually_gt_atTop (g.t (i₀ + 3)), (tendsto_order.1 htend).2 c hφ_lt]
      with t ht hlt
    have ht_gt1 : g.t 1 < t := (g.strictMono (show 1 < i₀ + 3 by omega)).trans ht
    have hlog_pos : 0 < Real.log t :=
      Real.log_pos (by have := g.two_le_t le_rfl; exact_mod_cast (show 1 < t by omega))
    have hb_ge : i₀ + 3 ≤ g.batchOf (t - 1) - 1 := by
      have hlt_b := g.lt_t_batchOf (t - 1)
      by_contra hnot
      have hle : g.batchOf (t - 1) ≤ i₀ + 3 := by omega
      have := g.strictMono.monotone hle
      omega
    have ht1 : g.t (g.batchOf (t - 1) - 1 - 3 + 3) ≤ t := by
      rw [Nat.sub_add_cancel (by omega)]
      exact (g.t_batchOf_sub_one_le (t - 1)).trans (Nat.sub_le t 1)
    have ht2 : t ≤ g.t (g.batchOf (t - 1) - 1 - 3 + 4) := by
      rw [show g.batchOf (t - 1) - 1 - 3 + 4 = g.batchOf (t - 1) by omega]
      have := g.lt_t_batchOf (t - 1)
      omega
    have hbd_t := hbd (g.batchOf (t - 1) - 1 - 3) (by omega) t ht1 ht2
    rw [Nat.sub_add_cancel (by omega)] at hbd_t
    simp only [show ¬ t ≤ g.t 1 by omega, ite_false] at hlt
    calc (∫ ω, (pullCount IT.action a t ω : ℝ) ∂P) / Real.log t
        ≤ (K₀ + φ * max (⨆ r : Finset.Icc 1 (g.batchOf (t - 1) - 1),
              g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
            (g.ratio (g.batchOf (t - 1) - 1) ^ 2 * Real.log t) / Δ) / Real.log t :=
          div_le_div_of_nonneg_right hbd_t hlog_pos.le
      _ = K₀ / Real.log t + φ / Δ *
            (max (⨆ r : Finset.Icc 1 (g.batchOf (t - 1) - 1),
                g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
              (g.ratio (g.batchOf (t - 1) - 1) ^ 2 * Real.log t) / Real.log t) := by ring
      _ < c := hlt
  refine ⟨hlim, Asymptotics.isBigO_iff.mpr ⟨x ^ 2 / Δ + 1, ?_⟩⟩
  filter_upwards [hlim (x ^ 2 / Δ + 1) (by linarith), eventually_ge_atTop 2] with t ht ht2
  have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hint0 : 0 ≤ ∫ ω, (pullCount IT.action a t ω : ℝ) ∂P :=
    MeasureTheory.integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hint0, Real.norm_of_nonneg hlog.le]
  exact ((div_lt_iff₀ hlog).mp ht).le

/-- [INC-P000, Proposition `prop:fixedC`] On a grid with `x_ℓ → 1`, for every `w₀ ≥ 0`, `β ≥ 2`,
margins `ω_ℓ ∈ (0, 1]` tending to `0`, every `ν ∈ 𝒫`, every sub-optimal arm `a` and every tilt `θ`
of Lemma `lem:theta`(i) with the constants of Definition `def:constC`, HY with these margins and the
default `ϑ`, `γ` has, for every `ε ∈ (0, ε₀]`, a constant `R` with
`E[N_a(t_L)] ≤ log t_L / d_a + C₁ ε log t_L + R` for every `L ≥ 1`. The constants `η₀`, `δ` of
`def:constC` and the inequalities they satisfy come from Lemma `lem:constC` (`constants_xone`); the
bound is `hyAlg_exists_integral_pullCount_le_of_eq_one`, whose `R` holds for every `L`. The
monotonicity of the margins is not used. -/
theorem fixed_accuracy_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ C₁ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs))) (hC₁ : C₁ = 2 / da + 4 * cs / da ^ 2) :
    ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ R : ℝ, ∀ L : ℕ, 1 ≤ L →
      ∫ ω, (Learning.pullCount Learning.IT.action a (g.t L) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hyAlg w₀ β ωs g.hyTheta g.hyGamma g :
              Learning.Algorithm Unit α ℝ) (Learning.Environment.bandit ν)) ≤
        Real.log (g.t L) / da + C₁ * ε * Real.log (g.t L) + R := by
  intro ε ⟨hε0, hεε₀⟩
  set η₀ := min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
    ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀)))
  set δ := η₀ / (6 * (1 + 2 * η₀))
  obtain ⟨-, -, ⟨hε1, h2εms, hmaε, -, -, hmsε, -, -, hηr, hΦ, hΨ, hηδ4⟩,
      ⟨-, -, -, hη₀0, hδ0, hδ12, hδprod⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ (η₀ := η₀) (δ := δ) rfl rfl
      hC₁ hε0 hεε₀
  have hε₀Δ : ε₀ ≤ Δ / 5 := hε₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε₀d : ε₀ ≤ da / (4 * cs) := hε₀ ▸ min_le_right _ _
  obtain ⟨a', ha'⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ ∫ y, id y ∂(ν b))
  obtain ⟨⟨c₂, -, hc₂⟩, hΔle⟩ := hΔ
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  have hm₂0 : 0 ≤ ms - Δ := by
    linarith [hgap c₂,
      (Incognita.BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws (hν.1 c₂)).1]
  have hm₂_le : ∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) ≤ ms - Δ := fun c hc ↦ by
    linarith [hgap c, hΔle c (by rw [hgap c]; linarith)]
  have hηδ2 : 1 + η₀ ≤ (1 + 2 * η₀) * (1 - 2 * δ) :=
    hηδ4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  obtain ⟨R, hR⟩ := Incognita.BatchedBandits.hyAlg_exists_integral_pullCount_le_of_eq_one g hg
    hw₀ hβ hωs hωs_lim hν ha hms hda hcs (ha'.trans hms.symm) hm₂0 hm₂_le hη₀0 hδ0 hδ12
    hδprod hηδ4 hηδ2 hθ.1.le hε0 hε1 h2εms hmsε (by linarith) hmaε (hεε₀.trans hε₀d)
    (hηr.trans_eq (by ring)) hΦ (hΨ.trans_eq (by ring))
  refine ⟨R, fun L _ ↦ (hR L).trans_eq ?_⟩
  rw [hC₁]
  unfold Incognita.BatchedBandits.Grid.logEnd
  ring

end Incognita.P000
