/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Amb.Prob
public import Incognita.BatchedBandits.HY.Constants
public import Incognita.BatchedBandits.HY.XSup
public import Incognita.BatchedBandits.UpperBoundAssembly

/-! # Upper bound for HY when `x = 1`

[INC-P000, Proposition `prop:fixedC` and Theorem `thm:upper` for `x = 1`]: on a grid with
`x_ℓ → 1`, for every `w₀ ≥ 0`, `β ≥ 2`, every instance `ν ∈ 𝒫` and every sub-optimal arm `a`, HY
with the default parameters satisfies `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ 1 / 𝒦_inf(ν_a, m⋆)`.

* `hyAlg_exists_integral_pullCount_le_of_eq_one`: Proposition `prop:fixedC` for HY with margins
  `ω_ℓ ∈ (0, 1]` tending to `0` and the default `ϑ`, `γ`, given the constants of `lem:constC`:
  `E_ν[N_a(t_L)] ≤ (1/𝒦) log t_L + C₁ ε log t_L + R` for every `L`.
* `hy_eventually_div_logEnd_lt_of_eq_one`: the `limsup` bound at the batch ends in the order form
  `∀ c > 1 / 𝒦_inf(ν_a, m⋆), ∀ᶠ ℓ, E_ν[N_a(t_ℓ)] / log t_ℓ < c` expected by `UpperBoundAssembly`,
  from Proposition `prop:fixedC` (fixed accuracy) via `eventually_div_lt_of_forall_le_add`.
-/

@[expose] public section

open Learning Finset MeasureTheory ProbabilityTheory LMLExplore.Bandits Filter Real

open scoped ENNReal Topology

namespace Incognita.BatchedBandits

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-! ### Step 1: fixed constants (`lem:constC`(c)–(d)) and grid helpers -/

omit [Fintype α] [DecidableEq α] in
/-- [INC-P000, Definition `def:constC` and Lemma `lem:constC`(c)–(d)] Fixed constants `a'`, `θ`,
`m₂`, `ε₀`, `η₀`, `δ` for an instance `ν ∈ 𝒫` and a sub-optimal arm `a`. -/
private lemma exists_hy_xone_constants [Finite α] [Nonempty α] {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    let ms := ⨆ b, ∫ y, id y ∂(ν b)
    let Δ := (dInf unitLaws (ν a) ms).toReal
    let cs := (2 - ms) / (1 - ms)
    ∃ (a' : α) (θ m₂ ε₀ η₀ δ : ℝ),
      (∫ y, id y ∂(ν a')) = ms ∧ 0 < Δ ∧ 0 < cs ∧
      0 ≤ m₂ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < η₀ ∧ 0 < δ ∧ δ < 1 / 12 ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) ≤ m₂) ∧
      1 - 3 * δ ≤ (1 - δ) * (1 - 2 * δ) ∧
      1 + η₀ ≤ (1 + 2 * η₀) * (1 - 4 * δ) ∧
      1 + η₀ ≤ (1 + 2 * η₀) * (1 - 2 * δ) ∧
      ms + ε₀ < 1 ∧ 0 ≤ θ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ →
        2 * ε ≤ 1 - ms ∧ 2 * ε < ms ∧ m₂ + ε < ms - 2 * ε ∧
        (∫ y, id y ∂(ν a)) + ε < ms - 3 * ε ∧ ε ≤ Δ / (4 * cs) ∧
        2 * η₀ * (m₂ + ε) ≤ ms - (m₂ + ε) ∧
        Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 ∧
        Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 - (ms + ε) := by
  classical
  have := Fintype.ofFinite α
  intro ms Δ cs
  have hma_lt : (∫ y, id y ∂(ν a)) < ms := sub_pos.mp ha
  have hma0 : 0 ≤ ∫ y, id y ∂(ν a) := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1
  have hms0 : 0 < ms := lt_of_le_of_lt hma0 hma_lt
  have hms1 : ms < 1 := hν.2
  have hcs0 : 0 < cs := div_pos (by linarith) (by linarith)
  obtain ⟨hΔpos, hΔlow, -, hΔfin⟩ := Incognita.P006.kinf_bounds_of_gap_pos hν ha
  have hΔ0 : 0 < Δ := ENNReal.toReal_pos (hΔpos.trans_le hΔlow).ne' hΔfin
  obtain ⟨a', -, ha'_max⟩ :=
    Finset.exists_max_image Finset.univ (fun b ↦ ∫ y, id y ∂(ν b)) Finset.univ_nonempty
  have ha' : (∫ y, id y ∂(ν a')) = ms :=
    le_antisymm (le_ciSup (Finite.bddAbove_range (fun b ↦ ∫ y, id y ∂(ν b))) a')
      (ciSup_le fun b ↦ ha'_max b (Finset.mem_univ b))
  set sub := Finset.univ.filter fun c ↦ (∫ y, id y ∂(ν c)) < ms
  have hsub_ne : sub.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hma_lt⟩⟩
  set m₂ := sub.sup' hsub_ne fun c ↦ ∫ y, id y ∂(ν c)
  have hm₂_le : ∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) ≤ m₂ := fun c hc ↦
    Finset.le_sup' (f := fun c ↦ ∫ y, id y ∂(ν c)) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
  have hm₂_lt : m₂ < ms := (Finset.sup'_lt_iff _).mpr fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hm₂0 : 0 ≤ m₂ := hma0.trans (hm₂_le a hma_lt)
  obtain ⟨θ, cθ, εθ, hθ0, hcθ0, hεθ0, htilt⟩ := exists_tilt_moment_le (hν.1 a) hma_lt hms1
  set ε₀ := min (min (1 / 2 : ℝ) ((ms - m₂) / 5)) (min (min ((1 - ms) / 2) εθ) (Δ / (4 * cs)))
  have hε₀0 : 0 < ε₀ :=
    lt_min (lt_min (by norm_num) (by linarith)) (lt_min (lt_min (by linarith) hεθ0) (by positivity))
  have hε₀_half : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀_gap : ε₀ ≤ (ms - m₂) / 5 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀_1 : ε₀ ≤ (1 - ms) / 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₀_θ : ε₀ ≤ εθ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₀_Δ : ε₀ ≤ Δ / (4 * cs) := (min_le_right _ _).trans (min_le_right _ _)
  set κ₀ := Real.log (1 / (1 - (ms + ε₀)))
  have hκ₀0 : 0 < κ₀ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  set η₀ := min ((ms - (m₂ + ε₀)) / (2 * (m₂ + ε₀) + 1)) (cθ / (2 * κ₀))
  have hη₀0 : 0 < η₀ := lt_min (div_pos (by linarith) (by linarith)) (div_pos hcθ0 (by positivity))
  have hη₀_r : 2 * η₀ * (m₂ + ε₀) ≤ ms - (m₂ + ε₀) := by
    have h1 : η₀ * (2 * (m₂ + ε₀) + 1) ≤ ms - (m₂ + ε₀) :=
      (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
    nlinarith
  have hη₀_κ : 2 * η₀ * κ₀ ≤ cθ := by
    have h1 : η₀ * (2 * κ₀) ≤ cθ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  obtain ⟨hδ0, hδ12, hδprod, hηδ4, hηδ2⟩ := div_six_mul_bounds hη₀0
  refine ⟨a', θ, m₂, ε₀, η₀, η₀ / (6 * (1 + 2 * η₀)), ha', hΔ0, hcs0, hm₂0, hε₀0, hε₀_half, hη₀0,
    hδ0, hδ12, hm₂_le, hδprod, hηδ4, hηδ2, by linarith, hθ0.le, fun ε hε0 hεle ↦ ?_⟩
  have hκle : Real.log (1 / (1 - (ms + ε))) ≤ κ₀ :=
    Real.log_le_log (one_div_pos.mpr (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hma_m₂ : (∫ y, id y ∂(ν a)) ≤ m₂ := hm₂_le a hma_lt
  have hmt := htilt ε (hεle.trans hε₀_θ) (ms + ε) η₀ le_rfl hη₀0.le (by nlinarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, hεle.trans hε₀_Δ,
    by nlinarith, hmt.1, hmt.2⟩

/-- `g.netSize β` is nondecreasing from index `1` for `β ≥ 0`. -/
private lemma netSize_mono_one {K : ℕ} (g : Grid K) {β : ℝ} (hβ : 0 ≤ β) {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj : j₁ ≤ j₂) : g.netSize β j₁ ≤ g.netSize β j₂ := by
  rcases Nat.eq_or_lt_of_le hj₁ with rfl | hj₁'
  · rw [g.netSize_one]; exact g.one_le_netSize β j₂
  · rw [show j₁ = j₁ - 1 + 1 by omega, show j₂ = j₂ - 1 + 1 by omega,
      g.netSize_succ β (by omega), g.netSize_succ β (by omega)]
    exact Nat.ceil_le_ceil (Real.rpow_le_rpow (g.logEnd_nonneg _)
      (g.logEnd_monotone (by omega)) hβ)

/-- `Real.log (g.imedEnd g.hyTheta ℓ) ≤ 2 * g.logEnd ℓ` for `ℓ ≥ 1`. -/
private lemma log_imedEnd_hyTheta_le {K : ℕ} (g : Grid K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (g.imedEnd g.hyTheta ℓ) ≤ 2 * g.logEnd ℓ := by
  have ht1 : (1 : ℝ) ≤ g.t ℓ := by have := g.two_le_t hℓ; exact_mod_cast (show 1 ≤ g.t ℓ by omega)
  have ht0 : (0 : ℝ) < g.t ℓ := by linarith
  have hs0 : (0 : ℝ) < g.imedEnd g.hyTheta ℓ :=
    lt_of_lt_of_le ht0 (by exact_mod_cast g.t_le_imedEnd (g.hyTheta_mem ℓ).1.le)
  calc Real.log (g.imedEnd g.hyTheta ℓ)
      ≤ Real.log ((g.t ℓ : ℝ) ^ (2 : ℝ)) := Real.log_le_log hs0 ((Nat.floor_le
        (Real.rpow_nonneg ht0.le _)).trans (Real.rpow_le_rpow_of_exponent_le ht1
          (by linarith [(g.hyTheta_mem ℓ).2])))
    _ = 2 * g.logEnd ℓ := by rw [Real.log_rpow ht0]; rfl

/-! ### Step 2: the uniform rank `ℓ₄(ε)` (`def:amb`) -/

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- [INC-P000, Definition `def:amb`, rank `ℓ₄(ε)`] For fixed accuracy `ε ∈ (0, ε₀]`, every
condition of `lem:constC`(a) and `def:amb`(a)–(f) holds from some rank on. -/
private lemma eventually_hy_xone_rank (g : Grid (Fintype.card α))
    (hg : Tendsto g.ratio atTop (𝓝 1)) (w₀ β : ℝ) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs_lim : Tendsto ωs atTop (𝓝 0))
    {ms Δ ε η₀ δ κ cζ c₂ : ℝ} (hms0 : 0 < ms) (hms1 : ms < 1) (hmsε : ms + ε < 1)
    (hΔ0 : 0 < Δ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 12)
    (hκ : κ = Real.log (1 / (1 - (ms + ε)))) (hcζ : cζ = Δ * (1 - ms) / 64)
    (hc₂ : c₂ = (1 - δ) / (κ + 1)) :
    ∀ᶠ ℓ in atTop,
        Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) ∧
        16 ≤ g.logEnd ℓ ∧ 4 / (1 + η₀) ≤ g.logEnd ℓ ∧
        4 / δ ^ 2 ≤ g.logEnd ℓ ∧
        2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2)) ≤ g.logEnd ℓ ∧
        w₀ * κ / δ ≤ g.logEnd ℓ ∧ 2 * w₀ ≤ g.logEnd ℓ ∧
        g.ratio (ℓ - 1) ^ 2 ≤ 2 ∧
        (1 + ωs (ℓ - 1)) * g.ratio (ℓ - 1) ^ 2 ≤ 1 + ε ∧
        (g.netSize β (ℓ - 1) : ℝ) ≤ 2 * Real.exp ((1 - δ) * g.logEnd ℓ) ∧
        (1 + η₀) / ε ^ 2 * g.logEnd ℓ ≤ g.netSize β (ℓ - 1) ∧
        2 * w₀ / ε ≤ g.netSize β (ℓ - 1) ∧
        (Fintype.card α : ℝ) * g.netSize β (ℓ - 1) ≤ g.t (ℓ - 1) ∧
        32 / ε ^ 2 * g.logEnd ℓ ≤ g.netSize β ℓ ∧
        32 * Real.log (c₂ * g.logEnd ℓ) ≤ g.hyGamma ℓ * ε ^ 2 * (c₂ * g.logEnd ℓ) ∧
        Real.exp 1 ≤ c₂ * g.logEnd ℓ ∧
        2 * (cζ * g.hyGamma ℓ) ≤ min ε (min ms (1 - ms)) ∧
        2 * w₀ ≤ g.hyGamma ℓ * (cζ * g.netSize β ℓ) ∧
        w₀ * κ ≤ g.hyGamma ℓ * (Δ / 32 * c₂ * g.logEnd ℓ) := by
  have hκ0 : 0 ≤ κ := hκ ▸ Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hcζ0 : 0 < cζ := hcζ ▸ by positivity
  have hc₂0 : 0 < c₂ := hc₂ ▸ div_pos (by linarith) (by linarith)
  have ht_ev : ∀ᶠ ℓ in atTop, Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop).eventually_ge_atTop _
  have hL_ev := g.tendsto_logEnd_atTop.eventually_ge_atTop (max (max 16 (4 / (1 + η₀)))
    (max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
      (max (w₀ * κ / δ) (2 * w₀))))
  have hr2p : ∀ᶠ ℓ in atTop, g.ratio (ℓ - 1) ^ 2 ≤ 2 :=
    (tendsto_sub_atTop_nat 1).eventually ((hg.pow 2).eventually (ge_mem_nhds (by norm_num)))
  have hωr : ∀ᶠ ℓ in atTop, (1 + ωs (ℓ - 1)) * g.ratio (ℓ - 1) ^ 2 ≤ 1 + ε := by
    have ht : Tendsto (fun ℓ ↦ (1 + ωs ℓ) * g.ratio ℓ ^ 2) atTop (𝓝 ((1 + 0) * 1 ^ 2)) :=
      (tendsto_const_nhds.add hωs_lim).mul (hg.pow 2)
    rw [add_zero, one_pow, mul_one] at ht
    exact (tendsto_sub_atTop_nat 1).eventually (ht.eventually (ge_mem_nhds (by linarith)))
  have hcd1 : ∀ᶠ ℓ in atTop, 2 * (cζ * g.hyGamma ℓ) ≤ min ε (min ms (1 - ms)) := by
    have ht : Tendsto (fun ℓ ↦ 2 * (cζ * g.hyGamma ℓ)) atTop (𝓝 0) := by
      simpa using (g.tendsto_hyGamma.const_mul cζ).const_mul 2
    exact ht.eventually (ge_mem_nhds (lt_min hε0 (lt_min hms0 (by linarith))))
  filter_upwards [ht_ev, hL_ev, hr2p, hωr, g.eventually_netSize_bounds hg (β := β) (by linarith)
      (δ := δ) (by linarith) ((1 + η₀) / ε ^ 2) (2 * w₀ / ε) (Fintype.card α : ℝ),
    g.eventually_mul_logEnd_le_netSize hg (β := β) (by linarith) (C := 32 / ε ^ 2) (by positivity),
    g.eventually_log_le_hyGamma_mul hc₂0 (by positivity : 0 < ε ^ 2) 32, hcd1,
    g.eventually_le_hyGamma_mul_netSize hg (β := β) (by linarith) hcζ0 (2 * w₀),
    g.eventually_le_hyGamma_mul_logEnd (c := Δ / 32 * c₂) (by positivity) (w₀ * κ)]
    with ℓ ht hL hrp hω hnt h1 h2 h3 h4 h5
  simp only [max_le_iff] at hL
  exact ⟨ht, hL.1.1, hL.1.2, hL.2.1.1, hL.2.1.2, hL.2.2.1, hL.2.2.2, hrp, hω, hnt.1, hnt.2.1,
    hnt.2.2.1, hnt.2.2.2, h1, h2.1, h2.2, h3, h4, h5⟩

/-! ### Step 3: bad-event probability bound (`lem:controlC`(a)–(c)) -/

/-- [INC-P000, Lemma `lem:controlC`(a)–(c), combined bound `π(L_j)`] For `j ≥ 2` with `1 ≤ u_j`,
`u_j = (1 + η₀) L_j / (2 ε²)`, `(1 + η₀) ≤ (1 + 2 η₀)(1 - 4 δ)`, `δ < 1/12`, the union of the
traces of `𝒟_j`, `𝒱⋆_j`, and `𝒱_(a,j)` has measure at most
`(2K/(1 - e^(-2ε²)) + 32 C₀ (1 + u_j⁴)) e^(-(1 + η₀) L_j)`. -/
private lemma measure_bad_xone_le {alg : Algorithm Unit α ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (g : Grid (Fintype.card α)) {a' a : α} {ms m₂ θ ε η₀ δ : ℝ}
    (ha' : (∫ y, id y ∂(ν a')) = ms)
    (hm₂0 : 0 ≤ m₂) (hm₂1 : m₂ + ε < 1) (hms1 : ms + ε < 1) (hms0 : 0 < ms)
    (hθ0 : 0 ≤ θ) (hε0 : 0 < ε) (hη₀0 : 0 < η₀) (hδ12 : δ < 1 / 12)
    (hηδ4 : 1 + η₀ ≤ (1 + 2 * η₀) * (1 - 4 * δ))
    (hηr : 2 * η₀ * (m₂ + ε) ≤ ms - (m₂ + ε))
    (hΦ : Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
      ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1)
    (hΨ : Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
      ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 - (ms + ε))
    {C₀ : ℝ} (hC₀ : (4 + 2 * Real.log (1 / (1 - (ms + ε)))) * Real.exp (2 * (1 + 2 * η₀)) ≤ C₀)
    (hκle : Real.log (1 / (1 - (m₂ + ε))) ≤ Real.log (1 / (1 - (ms + ε))))
    {j : ℕ} (hj : 2 ≤ j) (hu1 : 1 ≤ (1 + η₀) * g.logEnd j / (2 * ε ^ 2)) :
    let u : ℝ := (1 + η₀) * g.logEnd j / (2 * ε ^ 2)
    let P := trajMeasure alg (Environment.bandit ν)
    P ({ω | ∃ c, ∃ k ≤ j - 1, u ≤ (pullCount IT.action c (g.t k) ω : ℝ) ∧
          ε < |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) c -
            ∫ y, id y ∂(ν c)|} ∪
       {ω | ∃ k ≤ j - 1, (pullCount IT.action a' (g.t k) ω : ℝ) < u ∧
          ENNReal.ofReal ((1 - 4 * δ) * g.logEnd j) ≤
            (pullCount IT.action a' (g.t k) ω : ℝ≥0∞) *
              HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) a'
                (m₂ + ε)} ∪
       {ω | (pullCount IT.action a (g.t (j - 1)) ω : ℝ) < u ∧
          (∃ k ≤ j - 1, ENNReal.ofReal ((1 - 4 * δ) * g.logEnd j) ≤
            (pullCount IT.action a (g.t k) ω : ℝ≥0∞) *
              HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) a (ms + ε)) ∧
          ms - 3 * ε ≤
            HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
              (g.t (j - 1)) a}) ≤
      ENNReal.ofReal ((2 * (Fintype.card α : ℝ) / (1 - Real.exp (-(2 * ε ^ 2))) +
        2 * (16 * C₀) * (1 + u ^ 4)) * Real.exp (-((1 + η₀) * g.logEnd j))) := by
  intro u P
  have hLj : 0 < g.logEnd j := g.logEnd_pos (by omega)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hz0 : 0 < (1 - 4 * δ) * g.logEnd j := mul_pos (by linarith) hLj
  have hU_le : (⌈u⌉₊ : ℝ) ≤ 2 * u := by linarith [(Nat.ceil_lt_add_one hu0.le).le]
  have hκ0 : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) hC₀
  have hexp_le : Real.exp (-(1 + 2 * η₀) * ((1 - 4 * δ) * g.logEnd j)) ≤
      Real.exp (-((1 + η₀) * g.logEnd j)) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hηδ4 hLj.le]
  refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans
    ((add_le_add (add_le_add ((measure_mono ?_).trans
      (measure_exists_mem_le_pullCount_abs_sub_gt_le (alg := alg) hν Set.univ hu0 hε0))
      ((measure_mono ?_).trans (measure_exists_mem_lt_mul_pseudoKinf_le (alg := alg) hν Set.univ a'
        (by linarith) hm₂1 hη₀0.le (by rwa [ha']) hz0 ⌈u⌉₊)))
      ((measure_mono ?_).trans (measure_exists_mem_lt_mul_pseudoKinf_and_le_le (alg := alg) hν
        Set.univ (g.t (j - 1)) a (by linarith) hms1 hθ0 hη₀0.le hΦ hΨ hz0 ⌈u⌉₊))).trans ?_))
  · rintro ω ⟨c, k, -, hku, hdev⟩; exact ⟨c, g.t k, Set.mem_univ _, hku, hdev⟩
  · rintro ω ⟨k, -, hlt, hK⟩; exact ⟨g.t k, Set.mem_univ _, Nat.lt_ceil.mpr hlt, hK⟩
  · rintro ω ⟨hlt, ⟨k, hk, hK⟩, hm⟩
    exact ⟨Nat.lt_ceil.mpr hlt, ⟨g.t k, Set.mem_univ _, g.strictMono.monotone hk, hK⟩, hm⟩
  have hden : 0 < 1 - Real.exp (-(2 * ε ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (by positivity)))
  have hκ2 : 0 ≤ Real.log (1 / (1 - (m₂ + ε))) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC' : (4 + 2 * Real.log (1 / (1 - (m₂ + ε)))) * Real.exp (2 * (1 + 2 * η₀)) ≤ C₀ :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans hC₀
  have h3 := mul_le_mul (mul_le_mul hC' (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le 3)
    (by positivity) hC₀0) hexp_le (Real.exp_pos _).le (by positivity)
  have h4 := mul_le_mul (mul_le_mul hC₀ (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le 4)
    (by positivity) hC₀0) hexp_le (Real.exp_pos _).le (by positivity)
  have hu34 : u ^ 3 ≤ 1 + u ^ 4 :=
    le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hu1 (by norm_num))
  have hpoly : C₀ * (2 * u) ^ 3 + C₀ * (2 * u) ^ 4 ≤ 2 * (16 * C₀) * (1 + u ^ 4) := by
    nlinarith [mul_le_mul_of_nonneg_left hu34 hC₀0, mul_nonneg hC₀0 (pow_nonneg hu0.le 4)]
  have heq : 2 * ε ^ 2 * u = (1 + η₀) * g.logEnd j := by dsimp only [u]; field_simp
  have hK : (Fintype.card α : ℝ) * (2 * Real.exp (-(2 * ε ^ 2 * u)) / (1 - Real.exp (-(2 * ε ^ 2))))
      = 2 * (Fintype.card α : ℝ) / (1 - Real.exp (-(2 * ε ^ 2))) *
        Real.exp (-((1 + η₀) * g.logEnd j)) := by rw [heq]; ring
  nlinarith [mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-((1 + η₀) * g.logEnd j))).le]

/-! ### Step 4: pointwise batch consequences outside `bad j` -/

open scoped Classical in
/-- [INC-P000, Lemmas `lem:optW`, `lem:fewC`, `lem:pullsC`(i), `lem:logcountC`, combined]
Along almost every run of HY (`w₀ ≥ 0`) on `ν ∈ 𝒫`, for a batch `j ≥ 2` with `M + 2` good high
batches and satisfying `lem:constC`(a) and `def:amb`(a), outside the trace of
`𝒟_j ∪ 𝒱⋆_j ∪ 𝒱_(a,j)`: an optimal arm is well sampled, the test level is in `[m⋆ - 2ε, m⋆ + ε]`,
`m̂_a(t_(j-1)) < m⋆ - 3ε`, `a ≠ ĉ_(j-1)`,
`ε² / 8 ≤ 𝒦_inf(ν̂_a, m⋆ - 2ε) ≤ K̂_(j-1)(a) ≤ K̃_(j-1)(a)`,
and `(1 - δ) L_j ≤ (κ + 1) N_a(t_(j-1))`. -/
private lemma hy_xone_ae_not_bad_step [Nonempty α] (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (ωs : ℕ → ℝ) (hw₀ : 0 ≤ w₀) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α)
    {a a' : α} {m₂ ε η₀ δ : ℝ} {M : ℕ}
    (ha' : (∫ y, id y ∂(ν a')) = ⨆ b, ∫ y, id y ∂(ν b))
    (ha_lt : (∫ y, id y ∂(ν a)) < ⨆ b, ∫ y, id y ∂(ν b))
    (hm₂_le : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) → (∫ y, id y ∂(ν c)) ≤ m₂)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη₀0 : 0 < η₀) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 12)
    (hδprod : 1 - 3 * δ ≤ (1 - δ) * (1 - 2 * δ))
    (hηδ2 : 1 + η₀ ≤ (1 + 2 * η₀) * (1 - 2 * δ))
    (hmsε : (⨆ b, ∫ y, id y ∂(ν b)) + ε < 1)
    (hm₂ε : m₂ + ε < (⨆ b, ∫ y, id y ∂(ν b)) - 2 * ε)
    (hmaε : (∫ y, id y ∂(ν a)) + ε < (⨆ b, ∫ y, id y ∂(ν b)) - 3 * ε)
    (hM : (1 + 2 * η₀) * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε))) / (2 * ε ^ 2) ≤
      ((1 - δ)⁻¹) ^ M)
    (hκ2_le : Real.log (1 / (1 - (m₂ + ε))) ≤ Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε)))) :
    let ms := ⨆ b, ∫ y, id y ∂(ν b)
    let κ := Real.log (1 / (1 - (ms + ε)))
    let u : ℕ → ℝ := fun j ↦ (1 + η₀) * g.logEnd j / (2 * ε ^ 2)
    ∀ᵐ ω ∂(trajMeasure (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)
        (Environment.bandit ν)),
      ∀ j, 2 ≤ j →
      4 / δ ^ 2 ≤ g.logEnd j →
      2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2)) ≤ g.logEnd j →
      w₀ * κ / δ ≤ g.logEnd j → 2 * w₀ ≤ g.logEnd j →
      (g.netSize β (j - 1) : ℝ) ≤ 2 * Real.exp ((1 - δ) * g.logEnd j) →
      (1 + η₀) / ε ^ 2 * g.logEnd j ≤ g.netSize β (j - 1) →
      2 * w₀ / ε ≤ g.netSize β (j - 1) →
      M + 2 ≤ ((Finset.Ico 2 j).filter fun i ↦ (∀ c,
        ((g.ratio (i - 1) ^ 2 * ((1 - δ) * g.logEnd j) : ℝ) : EReal) ≤
          HY.imedIndex w₀ (g.ratio (i - 1) ^ 2)
            (history IT.obs IT.action IT.feedback (g.t i) ω) (g.t (i - 1)) c) ∧
        u j ≤ pullCount IT.action
          (HY.leader w₀ (history IT.obs IT.action IT.feedback (g.t (i - 1)) ω) (g.t (i - 1)))
            (g.t (i - 1)) ω).card →
      (∀ c k, k ≤ j - 1 → u j ≤ (pullCount IT.action c (g.t k) ω : ℝ) →
        |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) c -
          ∫ y, id y ∂(ν c)| ≤ ε) →
      (∀ k, k ≤ j - 1 → (pullCount IT.action a' (g.t k) ω : ℝ) < u j →
        ¬ ENNReal.ofReal ((1 - 4 * δ) * g.logEnd j) ≤ (pullCount IT.action a' (g.t k) ω : ℝ≥0∞) *
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) a' (m₂ + ε)) →
      ¬ ((pullCount IT.action a (g.t (j - 1)) ω : ℝ) < u j ∧
        (∃ k ≤ j - 1, ENNReal.ofReal ((1 - 4 * δ) * g.logEnd j) ≤
          (pullCount IT.action a (g.t k) ω : ℝ≥0∞) *
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) a (ms + ε)) ∧
        ms - 3 * ε ≤ HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
          (g.t (j - 1)) a) →
      (∃ a'', (∫ y, id y ∂(ν a'')) = ms ∧
        g.netSize β (j - 1) ≤ 2 * pullCount IT.action a'' (g.t (j - 1)) ω) ∧
      ms - 2 * ε ≤ HY.pseudoMean w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
        (g.t (j - 1)) (HY.reference w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
          (g.t (j - 1)) (g.netSize β (j - 1))) ∧
      HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a <
        ms - 3 * ε ∧
      a ≠ HY.leader w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) ∧
      ENNReal.ofReal (ε ^ 2 / 8) ≤
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
          (ms - 2 * ε) ∧
      HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
        (ms - 2 * ε) ≤
        HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1))
          (g.netSize β (j - 1)) a ∧
      HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1))
        (g.netSize β (j - 1)) a ≤
        HY.imedKinf w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a ∧
      (1 - δ) * g.logEnd j ≤ (κ + 1) * pullCount IT.action a (g.t (j - 1)) ω := by
  intro ms κ u
  have hma0 : 0 ≤ ∫ y, id y ∂(ν a) := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1
  have hms0 : 0 < ms := lt_of_le_of_lt hma0 ha_lt
  have hκ0 : 0 < κ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hκ20 : 0 < Real.log (1 / (1 - (m₂ + ε))) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith [hm₂_le a ha_lt])
  filter_upwards [
    hyAlg_ae_pullCount_lt_and_exists_mem_le_mul_pseudoKinf_of_le_pseudoMean w₀ β hw₀
      ωs g.hyTheta g.hyGamma g hν,
    hyAlg_ae_integral_reference_eq_iSup w₀ β hw₀ ωs g.hyTheta g.hyGamma g hν,
    hyAlg_ae_le_mul_pullCount_of_le_imedIndex_leader w₀ β hw₀ ωs g.hyTheta g.hyGamma g hν,
    hyAlg_ae_one_le_pullCount w₀ β ωs g.hyTheta g.hyGamma g (Environment.bandit ν),
    ae_feedback_mem_Icc (alg := hyAlg w₀ β ωs g.hyTheta g.hyGamma g) hν]
    with ω hfew2 hoptW hlogC hN1 hfb
  intro j hj hy1 hy2 hy3 hy4 hUv huU hwU hScard hnbD hnbVs hnbVa
  obtain ⟨-, -, hYge, hYpos, hMbd, hwκ, hwu⟩ := mul_div_two_mul_sq_bounds hδ0 (by linarith)
    hη₀0 hε0 hε1 hκ0 hw₀ hM hηδ2 hy1 hy2 hy3 hy4
  set S := (Finset.Ico 2 j).filter fun i ↦ (∀ c,
    ((g.ratio (i - 1) ^ 2 * ((1 - δ) * g.logEnd j) : ℝ) : EReal) ≤
      HY.imedIndex w₀ (g.ratio (i - 1) ^ 2)
        (history IT.obs IT.action IT.feedback (g.t i) ω) (g.t (i - 1)) c) ∧
    u j ≤ pullCount IT.action
      (HY.leader w₀ (history IT.obs IT.action IT.feedback (g.t (i - 1)) ω) (g.t (i - 1)))
        (g.t (i - 1)) ω
  have hSJ : ∀ i ∈ S, 2 ≤ i ∧ i ≤ j - 1 := fun i hi ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1; omega
  have h1δ_inv : 1 ≤ (1 - δ)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hLj0 : 0 < g.logEnd j := g.logEnd_pos (by omega)
  have hcard_κ : u j ≤ ((1 - δ)⁻¹) ^ (S.card - 1) * ((1 - δ) * g.logEnd j - Real.log (u j)) /
      κ := hMbd.trans (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ h1δ_inv (by omega)) hYge hYpos.le
      (pow_nonneg (inv_nonneg.mpr (by linarith)) _)) hκ0.le)
  have hcard_κ2 : u j ≤ ((1 - δ)⁻¹) ^ (S.card - 2) * ((1 - δ) * g.logEnd j - Real.log (u j)) /
      Real.log (1 / (1 - (m₂ + ε))) := by
    have hnn : 0 ≤ ((1 - δ)⁻¹) ^ (S.card - 2) * ((1 - δ) * g.logEnd j - Real.log (u j)) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) (hYpos.le.trans hYge)
    refine hMbd.trans ((div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ h1δ_inv (by omega)) hYge hYpos.le
        (pow_nonneg (inv_nonneg.mpr (by linarith)) _)) hκ0.le).trans
      (div_le_div_of_nonneg_left hnn hκ20 hκ2_le))
  have h4δ_le : (1 - 4 * δ) * g.logEnd j ≤
      (1 - δ) * ((1 - δ) * g.logEnd j - Real.log (u j)) - w₀ * κ := by
    have h1 := mul_le_mul_of_nonneg_left hYge (show 0 ≤ 1 - δ by linarith)
    have h2 := mul_le_mul_of_nonneg_right hδprod hLj0.le
    linarith only [h1, h2, hwκ]
  have heq : 2 * u j = (1 + η₀) / ε ^ 2 * g.logEnd j := by dsimp only [u]; ring
  obtain ⟨hws_opt, -, hμlo, hμhi, -⟩ := hoptW a' S (j - 1) (g.netSize β (j - 1)) (u j)
    ((1 - δ) * g.logEnd j) δ ε m₂ ha' hm₂_le hε0.le hm₂ε hmsε hwu
    (by linarith only [(div_le_iff₀ hε0).mp hwU]) (g.one_le_netSize β (j - 1))
    (by linarith only [heq, huU]) hUv (by omega) hSJ (hYpos.trans_le hYge) (by linarith) hcard_κ2
    hnbD (fun k hk hlt hK ↦ hnbVs k hk hlt ((ENNReal.ofReal_le_ofReal
      (by linarith only [h4δ_le, mul_le_mul_of_nonneg_left hκ2_le hw₀])).trans hK))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2.2) (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
  have hma_hat : HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
      (g.t (j - 1)) a < ms - 3 * ε := by
    by_contra hge
    have hge := not_lt.mp hge
    obtain ⟨hlt, i, hiS, -, -, hK⟩ := hfew2 a S (j - 1) (u j) ((1 - δ) * g.logEnd j) δ ε
      hε0.le hmaε hmsε (Finset.card_pos.mp (by omega)) hSJ (hYpos.trans_le hYge) (by linarith)
      hcard_κ hnbD (fun i hi ↦ (Finset.mem_filter.mp hi).2.2)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.1 a) hge
    exact hnbVa ⟨hlt, ⟨i - 1, by have := (hSJ i hiS).2; omega,
      (ENNReal.ofReal_le_ofReal h4δ_le).trans hK⟩, hge⟩
  set h := history IT.obs IT.action IT.feedback (g.t (j - 1)) ω
  have hfbh : ∀ k, (h k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ hfb k
  have hNa : 1 ≤ HY.count h (g.t (j - 1)) a := by
    rw [HY.count_history le_rfl]; exact hN1 (j - 1) (by omega) a
  have hmean0 : 0 ≤ HY.pseudoMean 0 h (g.t (j - 1)) a := HY.pseudoMean_nonneg le_rfl hfbh a
  have hD8 : ENNReal.ofReal (ε ^ 2 / 8) ≤ HY.pseudoKinf 0 h (g.t (j - 1)) a (ms - 2 * ε) := by
    have h1 := HY.ofReal_sq_div_eight_le_pseudoKinf (h := h) (r := g.t (j - 1)) (c := a)
      (w₀ := 0) (μ := ms - 2 * ε) (q := HY.pseudoMean 0 h (g.t (j - 1)) a) le_rfl (by linarith)
      (by linarith) hfbh (by rw [add_zero]; exact_mod_cast hNa) le_rfl (by linarith)
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    have h0 : ε ≤ ms - 2 * ε - HY.pseudoMean 0 h (g.t (j - 1)) a := by linarith only [hma_hat]
    nlinarith only [h0, hε0]
  have hDpos : 0 < HY.pseudoKinf 0 h (g.t (j - 1)) a (ms - 2 * ε) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hD8
  obtain ⟨-, hneL, hK1, hK2⟩ := HY.pseudoMean_lt_and_ne_leader_and_pseudoKinf_le_testKinf
    (U := g.netSize β (j - 1)) hw₀ hfbh hNa (by linarith) hμlo (by linarith) hDpos
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hlog := hlogC a i₀ (j - 1) (u j) ((1 - δ) * g.logEnd j) ε (hSJ i₀ hi₀).1 (hSJ i₀ hi₀).2
    hmsε (fun c' hc' ↦ by
      linarith [(abs_le.mp (hnbD c' (i₀ - 1) (by have := (hSJ i₀ hi₀).2; omega) hc')).2])
    (Finset.mem_filter.mp hi₀).2.2 ((Finset.mem_filter.mp hi₀).2.1 a)
  exact ⟨hws_opt, hμlo, hma_hat, hneL, hD8, hK1, hK2, hlog⟩

open scoped Classical in
/-- [INC-P000, Lemma `lem:amb`, deterministic step] Along almost every run of HY, outside `Eamb ℓ`
(given the `bad ℓ` and `bad (ℓ + 1)` consequences and the mean / `𝒦_inf` concentration bounds at
`{t_(ℓ-1), t_ℓ}`), the rejection inequality holds at batch `ℓ`. -/
private lemma hy_xone_rej_step [Nonempty α] (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (ωs : ℕ → ℝ) (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) {a : α} {Δ ε δ : ℝ}
    (hΔ0 : 0 < Δ) (hε0 : 0 < ε)
    (hmsε : (⨆ b, ∫ y, id y ∂(ν b)) + ε < 1) (hma_lt : (∫ y, id y ∂(ν a)) < ⨆ b, ∫ y, id y ∂(ν b)) :
    let ms := ⨆ b, ∫ y, id y ∂(ν b)
    let κ := Real.log (1 / (1 - (ms + ε)))
    let cζ := Δ * (1 - ms) / 64
    let c₂ := (1 - δ) / (κ + 1)
    ∀ᵐ ω ∂(trajMeasure (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)
        (Environment.bandit ν)),
      ∀ ℓ, 2 ≤ ℓ → g.ratio (ℓ - 1) ^ 2 ≤ 2 →
      (Fintype.card α : ℝ) * g.netSize β (ℓ - 1) ≤ g.t (ℓ - 1) →
      32 / ε ^ 2 * g.logEnd ℓ ≤ g.netSize β ℓ →
      32 * Real.log (c₂ * g.logEnd ℓ) ≤ g.hyGamma ℓ * ε ^ 2 * (c₂ * g.logEnd ℓ) →
      Real.exp 1 ≤ c₂ * g.logEnd ℓ →
      2 * (cζ * g.hyGamma ℓ) ≤ min ε (min ms (1 - ms)) →
      2 * w₀ ≤ g.hyGamma ℓ * (cζ * g.netSize β ℓ) →
      w₀ * κ ≤ g.hyGamma ℓ * (Δ / 32 * c₂ * g.logEnd ℓ) →
      (∃ a'', (∫ y, id y ∂(ν a'')) = ms ∧
        g.netSize β ℓ ≤ 2 * pullCount IT.action a'' (g.t ℓ) ω) →
      ms - 2 * ε ≤ HY.pseudoMean w₀ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)
        (HY.reference w₀ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)) →
      HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ) a < ms - 3 * ε →
      a ≠ HY.leader w₀ (history IT.obs IT.action IT.feedback (g.t (ℓ - 1)) ω) (g.t (ℓ - 1)) →
      (1 - δ) * g.logEnd ℓ ≤ (κ + 1) * pullCount IT.action a (g.t (ℓ - 1)) ω →
      (∀ c, ∀ s ∈ ({g.t (ℓ - 1), g.t ℓ} : Set ℕ),
        (g.netSize β (ℓ - 1) : ℝ) / 2 ≤ pullCount IT.action c s ω →
        |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c - ∫ y, id y ∂(ν c)| ≤
          cζ * g.hyGamma ℓ) →
      (∀ s ∈ ({g.t (ℓ - 1), g.t ℓ} : Finset ℕ), c₂ * g.logEnd ℓ ≤ pullCount IT.action a s ω →
        ENNReal.ofReal (Δ - g.hyGamma ℓ * Δ / 32) ≤
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a ms ∧
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a ms ≤
          ENNReal.ofReal (Δ + g.hyGamma ℓ * Δ / 32)) →
      0 < HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) a ∧
        ENNReal.ofReal ((1 - g.hyGamma ℓ) * g.ratio (ℓ - 1) ^ 2 *
          HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
            (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1))
            (g.netSize β ℓ) (g.netSize β (ℓ - 1))) ≤
          (pullCount IT.action a (g.t ℓ) ω : ℝ≥0∞) *
            HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)
              (g.netSize β ℓ) a := by
  intro ms κ cζ c₂
  have hms0 : 0 < ms := lt_of_le_of_lt (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1 hma_lt
  have hms1 : ms < 1 := hν.2
  have hκ0 : 0 < κ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hcζ0 : 0 < cζ := by positivity
  filter_upwards [hyAlg_ae_ofReal_mul_threshold_le_count_mul_testKinf w₀ β hw₀
    ωs g.hyTheta g.hyGamma g hν] with ω hamb
  intro ℓ hℓ hrp hKU hcb hcc1 hcc2 hcd1 hcd2 hcd3 hws_opt hμlo hma_hat hneL' hlog_ℓ hAcc hKC
  have hnl_p : c₂ * g.logEnd ℓ ≤ pullCount IT.action a (g.t (ℓ - 1)) ω := by
    dsimp only [c₂]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  have hnl_c : c₂ * g.logEnd ℓ ≤ pullCount IT.action a (g.t ℓ) ω :=
    hnl_p.trans (Nat.cast_le.mpr (pullCount_mono _ (g.strictMono.monotone (Nat.sub_le ℓ 1)) _))
  have hγm := g.hyGamma_mem ℓ
  simp only [le_min_iff] at hcd1
  obtain ⟨hζ_le_ε, hζ_le_ms, hζ_le_1ms⟩ := hcd1
  have hκζ : Real.log (1 / (1 - (ms + cζ * g.hyGamma ℓ))) ≤ κ :=
    Real.log_le_log (one_div_pos.mpr (by linarith [mul_pos hcζ0 hγm.1]))
      (one_div_le_one_div_of_le (by linarith) (by linarith [mul_pos hcζ0 hγm.1]))
  have h1ms : (1 - ⨆ b, ∫ y, id y ∂(ν b)) ≠ 0 := by linarith
  have hcb' : 2 * g.logEnd ℓ ≤ (g.netSize β ℓ : ℝ) / 2 * (ε ^ 2 / 8) := by
    have h1 := mul_le_mul_of_nonneg_right hcb (show (0 : ℝ) ≤ ε ^ 2 / 16 by positivity)
    have h2 : 32 / ε ^ 2 * g.logEnd ℓ * (ε ^ 2 / 16) = 2 * g.logEnd ℓ := by field_simp; ring
    linarith
  have hres := hamb ℓ (by omega) a ε (cζ * g.hyGamma ℓ) (g.hyGamma ℓ * Δ / 32) Δ 2
    (c₂ * g.logEnd ℓ) hma_lt hε0 (mul_pos hcζ0 hγm.1) hγm.1 hγm.2 hΔ0.le
    (by dsimp only [cζ, ms]; field_simp [h1ms]; ring) rfl hζ_le_ε hζ_le_ms hζ_le_1ms (by linarith)
    ((mul_le_mul_of_nonneg_left hκζ hw₀).trans (hcd3.trans (le_of_eq (by ring))))
    hrp hcb' hcc2 (by linarith) (by exact_mod_cast hKU)
    (netSize_mono_one g (by linarith) (by omega) (Nat.sub_le ℓ 1)) hws_opt hμlo hma_hat
    hnl_c hnl_p hneL'
    (fun c k hk1 hk2 hws ↦ hAcc c (g.t k)
      (by rcases (show k = ℓ - 1 ∨ k = ℓ by omega) with hk | hk <;> simp [hk])
      (by have : (g.netSize β (ℓ - 1) : ℝ) ≤ 2 * pullCount IT.action c (g.t k) ω := by
            exact_mod_cast hws
          linarith))
    (fun k hk1 hk2 ↦ by
      rcases (show k = ℓ - 1 ∨ k = ℓ by omega) with hk | hk
      · rw [hk]; exact (hKC (g.t (ℓ - 1)) (by simp) hnl_p).symm
      · rw [hk]; exact (hKC (g.t ℓ) (by simp) hnl_c).symm)
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-! ### Step 5: the decomposition (`lem:decompC`) along almost every run, and its expectation -/

open scoped Classical in
/-- [INC-P000, Lemma `lem:decompC`] Along almost every run of HY (`w₀ ≥ 0`) on `ν ∈ 𝒫`, given the
per-batch consequences outside `bad` and `Eamb`, `N_a(t_L)` is bounded by the four terms of
`le_add_sum_of_classes`. -/
private lemma hy_xone_ae_decomp [Nonempty α] (g : Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) {ωs : ℕ → ℝ} (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} {ms Δ κ ε δ D' B_ε C₁ : ℝ} {ℓ₄ L : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hΔ0 : 0 < Δ) (hC₁0 : 0 ≤ C₁)
    (hD'_pos : 0 < D') (hD'_B : D' ≤ B_ε) (hC₁_bd : (1 + ε) / D' ≤ 1 / Δ + C₁ * ε)
    (hℓ₄2 : 2 ≤ ℓ₄) (hℓ₄L : ℓ₄ ≤ L)
    (bad Eamb : ℕ → Set (ℕ → Round Unit α ℝ))
    (hrp : ∀ j, ℓ₄ ≤ j → g.ratio (j - 1) ^ 2 ≤ 2)
    (hωr : ∀ j, ℓ₄ ≤ j → (1 + ωs (j - 1)) * g.ratio (j - 1) ^ 2 ≤ 1 + ε)
 :
    ∀ᵐ ω ∂(trajMeasure (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)
        (Environment.bandit ν)),
      (∀ j, ℓ₄ ≤ j → ω ∉ bad j →
        a ≠ HY.leader w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) ∧
        ENNReal.ofReal (ε ^ 2 / 8) ≤
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
            (ms - 2 * ε) ∧
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
          (ms - 2 * ε) ≤
          HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1))
            (g.netSize β (j - 1)) a ∧
        HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1))
          (g.netSize β (j - 1)) a ≤
          HY.imedKinf w₀ (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a ∧
        (1 - δ) * g.logEnd j ≤ (κ + 1) * pullCount IT.action a (g.t (j - 1)) ω) →
      (∀ ℓ, ℓ₄ ≤ ℓ → ω ∉ Eamb ℓ →
        0 < HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) a ∧
          ENNReal.ofReal ((1 - g.hyGamma ℓ) * g.ratio (ℓ - 1) ^ 2 *
            HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
              (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1))
              (g.netSize β ℓ) (g.netSize β (ℓ - 1))) ≤
            (pullCount IT.action a (g.t ℓ) ω : ℝ≥0∞) *
              HY.testKinf w₀ (history IT.obs IT.action IT.feedback (g.t ℓ) ω) (g.t ℓ)
                (g.netSize β ℓ) a) →
    (pullCount IT.action a (g.t L) ω : ℝ) ≤
      ((g.t ℓ₄ : ℝ) + ((Fintype.card α : ℝ) + g.logEnd L / Δ + C₁ * ε * g.logEnd L)) +
      ∑ j ∈ Finset.Ioc ℓ₄ L, (if ω ∈ bad j then (g.t j : ℝ) - g.t (j - 1) else 0) +
      ((Fintype.card α : ℝ) + 32 * (κ + 1) / ((1 - δ) * ε ^ 2)) *
        ∑ j ∈ Finset.Ico 2 (L + 1),
          (if HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
                (ms - 2 * ε) < ENNReal.ofReal B_ε ∧
              pullCount IT.action a (g.t (j - 1)) ω < pullCount IT.action a (g.t j) ω
            then (pullCount IT.action a (g.t (j - 1)) ω : ℝ) else 0) +
      ∑ j ∈ Finset.Ioc ℓ₄ L, (if g.imedEnd g.hyTheta (j - 1) < g.t j ∧ ω ∈ Eamb (j - 1) then
          g.logEnd (j - 1) ^ β + (1 + (Fintype.card α : ℝ)) + 32 / ε ^ 2 * g.logEnd (j - 1)
          else 0) := by
  filter_upwards [hyAlg_ae_pullCount_le_card_add_div w₀ β hw₀ ωs g.hyTheta g.hyGamma g hν,
    hyAlg_ae_pullCount_le_max_of_le_imedKinf w₀ β hw₀ ωs g.hyTheta g.hyGamma g hν,
    hyAlg_ae_one_le_pullCount w₀ β ωs g.hyTheta g.hyGamma g (Environment.bandit ν)]
    with ω hpulls2 hpulls3 hN1 hnb hrej
  set N : ℕ → ℕ := fun j ↦ pullCount IT.action a (g.t j) ω
  have hNmono : Monotone N := fun i j hij ↦ pullCount_mono _ (g.strictMono.monotone hij) _
  set c_amb : ℕ → ℝ := fun ℓ ↦ g.logEnd ℓ ^ β + (1 + (Fintype.card α : ℝ)) + 32 / ε ^ 2 * g.logEnd ℓ
  have hc_amb0 : ∀ ℓ, 0 ≤ c_amb ℓ := fun ℓ ↦ by
    have := g.logEnd_nonneg ℓ; have := Real.rpow_nonneg this β; dsimp only [c_amb]; positivity
  let Q (n : ℕ) : Prop := ∃ j', 2 ≤ j' ∧ N (j' - 1) = n ∧ N (j' - 1) < N j' ∧
    HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j' - 1)) ω) (g.t (j' - 1)) a
      (ms - 2 * ε) < ENNReal.ofReal B_ε
  have hQ_iff : ∀ j, 2 ≤ j → (Q (N (j - 1)) ∧ N (j - 1) < N j ↔
      HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
        (ms - 2 * ε) < ENNReal.ofReal B_ε ∧ N (j - 1) < N j) := fun j hj ↦
    ⟨fun ⟨⟨j', _, hNeq, hNlt', hK⟩, hNlt⟩ ↦ by
      have heq : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hNmono (show j' ≤ j - 1 by omega); omega
        · have := hNmono (show j ≤ j' - 1 by omega); omega
      subst heq; exact ⟨hK, hNlt⟩,
    fun ⟨hK, hNlt⟩ ↦ ⟨⟨j, hj, rfl, hNlt, hK⟩, hNlt⟩⟩
  have hC_ε0 : 0 ≤ (Fintype.card α : ℝ) + 32 * (κ + 1) / ((1 - δ) * ε ^ 2) := by
    have := sub_pos.mpr hδ1; positivity
  have hdec := le_add_sum_of_classes hNmono (by omega : 1 ≤ ℓ₄) hℓ₄L
    (bad := fun j ↦ ω ∈ bad j)
    (G := fun j ↦ ω ∉ bad j ∧ (g.t j ≤ g.imedEnd g.hyTheta (j - 1) ∨ ω ∉ Eamb (j - 1)) ∧
      ENNReal.ofReal B_ε ≤ HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
        (g.t (j - 1)) a (ms - 2 * ε))
    (O := fun j ↦ ω ∉ bad j ∧ (g.t j ≤ g.imedEnd g.hyTheta (j - 1) ∨ ω ∉ Eamb (j - 1)) ∧
      HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω)
        (g.t (j - 1)) a (ms - 2 * ε) < ENNReal.ofReal B_ε)
    (A := fun j ↦ ω ∉ bad j ∧ g.imedEnd g.hyTheta (j - 1) < g.t j ∧ ω ∈ Eamb (j - 1))
    (Q := Q) (B := fun j ↦ (g.t j : ℝ) - g.t (j - 1)) (c := fun j ↦ c_amb (j - 1))
    (M := (Fintype.card α : ℝ) + g.logEnd L / Δ + C₁ * ε * g.logEnd L)
    (C := (Fintype.card α : ℝ) + 32 * (κ + 1) / ((1 - δ) * ε ^ 2))
    (fun j ↦ sub_nonneg.mpr (g.t_le_t (Nat.sub_le j 1))) (fun j ↦ hc_amb0 (j - 1))
    (by have := g.logEnd_nonneg L; positivity) hC_ε0
    (fun j hj1 _ ↦ by
      by_cases hb : ω ∈ bad j
      · exact Or.inl hb
      by_cases hp : g.t j ≤ g.imedEnd g.hyTheta (j - 1) ∨ ω ∉ Eamb (j - 1)
      · rcases le_or_gt (ENNReal.ofReal B_ε)
            (HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
              (ms - 2 * ε)) with hG | hO
        · exact Or.inr (Or.inl ⟨hb, hp, hG⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hb, hp, hO⟩))
      · push Not at hp
        exact Or.inr (Or.inr (Or.inr ⟨hb, hp⟩)))
    (fun j _ _ _ ↦ by
      have h : (N j : ℝ) ≤ (N (j - 1) : ℝ) + ((g.t j - g.t (j - 1) : ℕ) : ℝ) := by
        exact_mod_cast pullCount_le_add_sub (A := IT.action) (ω := ω) a
          (g.strictMono.monotone (Nat.sub_le j 1))
      rw [Nat.cast_sub (g.strictMono.monotone (Nat.sub_le j 1))] at h; linarith)
    (fun j hj1 hj2 ⟨hnb', hp, hB⟩ hpull ↦ by
      obtain ⟨hneL, -, hK1, -, -⟩ := hnb j (by omega) hnb'
      have hp' := hpulls2 (j - 1) (by omega) (hωs _ (by omega)).1.le a hneL _ hD'_pos
        (((ENNReal.ofReal_le_ofReal hD'_B).trans hB).trans hK1)
        (by rw [show j - 1 + 1 = j by omega, ite_eq_right (by omega)]
            exact hp.imp_right (hrej (j - 1) (by omega)))
        (let ⟨k, hk1, hk2, hAk⟩ := exists_action_eq_of_pullCount_lt hpull
         ⟨k, hk1, by rwa [show j - 1 + 1 = j by omega], hAk⟩)
      rw [show j - 1 + 1 = j by omega] at hp'
      exact le_add_div_add_mul_of_le_add_div hp' hD'_pos le_rfl
        (mul_nonneg (by linarith [(hωs (j - 1) (by omega)).1]) (sq_nonneg _)) (hωr j (by omega))
        (g.logEnd_nonneg j) (g.logEnd_monotone hj2) hC₁_bd)
    (fun j hj1 _ ⟨hnb', hp, hlt⟩ hpull ↦ by
      obtain ⟨hneL, hD8, hK1, -, hlog⟩ := hnb j (by omega) hnb'
      have hp' := hpulls2 (j - 1) (by omega) (hωs _ (by omega)).1.le a hneL (ε ^ 2 / 8)
        (by positivity) (hD8.trans hK1)
        (by rw [show j - 1 + 1 = j by omega, ite_eq_right (by omega)]
            exact hp.imp_right (hrej (j - 1) (by omega)))
        (let ⟨k, hk1, hk2, hAk⟩ := exists_action_eq_of_pullCount_lt hpull
         ⟨k, hk1, by rwa [show j - 1 + 1 = j by omega], hAk⟩)
      rw [show j - 1 + 1 = j by omega] at hp'
      have h16 : (N j : ℝ) ≤ (Fintype.card α : ℝ) + 16 * 2 * g.logEnd j / ε ^ 2 := by
        refine hp'.trans ?_
        have hnum := mul_le_mul_of_nonneg_right (mul_le_mul
          (show 1 + ωs (j - 1) ≤ 2 by linarith [(hωs (j - 1) (by omega)).2])
          (hrp j (by omega)) (sq_nonneg _) (by norm_num)) (g.logEnd_nonneg j)
        linarith [div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ ε ^ 2 / 8 by positivity),
          show (2 * 2 * g.logEnd j) / (ε ^ 2 / 8) = 16 * 2 * g.logEnd j / ε ^ 2 by ring]
      have hmul := le_mul_of_le_add_div_sq h16 (Nat.cast_nonneg _) (by norm_num) hε0
        (by exact_mod_cast hN1 (j - 1) (by omega) a) hδ1 hκ0 hlog
      exact ⟨by convert hmul using 2; ring, ⟨j, by omega, rfl, hpull, hlt⟩⟩)
    (fun j hj1 _ ⟨hnb', _, _⟩ ↦ by
      obtain ⟨hneL, hD8, hK1, hK2, -⟩ := hnb j (by omega) hnb'
      have hp3 := hpulls3 (j - 1) (by omega) (g.hyTheta_mem _).1.le a hneL (ε ^ 2 / 8)
        (by positivity) ((hD8.trans hK1).trans hK2)
      rw [show j - 1 + 1 = j by omega] at hp3
      have hlog_s := log_imedEnd_hyTheta_le g (ℓ := j - 1) (by omega)
      have hnet_le := g.netSize_succ_le β (ℓ := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hnet_le
      have h1 : 1 + g.ratio (j - 1) ^ 2 * Real.log (g.imedEnd g.hyTheta (j - 1)) / (ε ^ 2 / 8) ≤
          c_amb (j - 1) := by
        have hnum := mul_le_mul (hrp j (by omega)) hlog_s (Real.log_natCast_nonneg _) (by norm_num)
        dsimp only [c_amb]
        linarith [div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ ε ^ 2 / 8 by positivity),
          Real.rpow_nonneg (g.logEnd_nonneg (j - 1)) β,
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card α),
          show 2 * (2 * g.logEnd (j - 1)) / (ε ^ 2 / 8) = 32 / ε ^ 2 * g.logEnd (j - 1) by ring]
      have h2 : ((Fintype.card α - 1 : ℕ) : ℝ) + g.netSize β j ≤ c_amb (j - 1) := by
        dsimp only [c_amb]
        linarith [(by exact_mod_cast Nat.sub_le (Fintype.card α) 1 :
          ((Fintype.card α - 1 : ℕ) : ℝ) ≤ Fintype.card α),
          mul_nonneg (by positivity : (0 : ℝ) ≤ 32 / ε ^ 2) (g.logEnd_nonneg (j - 1))]
      have hN0 : (0 : ℝ) ≤ N (j - 1) := Nat.cast_nonneg _
      have hc0 := hc_amb0 (j - 1)
      linarith [hp3.trans (max_le (by linarith) (max_le (by linarith) (by linarith)) :
        _ ≤ (N (j - 1) : ℝ) + c_amb (j - 1))])
  have hNℓ₄ : (N ℓ₄ : ℝ) ≤ g.t ℓ₄ := by exact_mod_cast pullCount_le a (g.t ℓ₄) ω
  have hOeq : ∑ j ∈ Finset.Ico 2 (L + 1),
      (if Q (N (j - 1)) ∧ N (j - 1) < N j then (N (j - 1) : ℝ) else 0) =
      ∑ j ∈ Finset.Ico 2 (L + 1),
        (if HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
              (ms - 2 * ε) < ENNReal.ofReal B_ε ∧ N (j - 1) < N j
          then (N (j - 1) : ℝ) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ if_congr (hQ_iff j (Finset.mem_Ico.mp hj).1) rfl rfl
  have hAle : ∑ j ∈ Finset.Ioc ℓ₄ L,
      (if ω ∉ bad j ∧ g.imedEnd g.hyTheta (j - 1) < g.t j ∧ ω ∈ Eamb (j - 1) then
        c_amb (j - 1) else 0) ≤
      ∑ j ∈ Finset.Ioc ℓ₄ L,
        (if g.imedEnd g.hyTheta (j - 1) < g.t j ∧ ω ∈ Eamb (j - 1) then c_amb (j - 1) else 0) :=
    Finset.sum_le_sum fun j _ ↦ by
      split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.2 h2 | exact hc_amb0 (j - 1)
  rw [hOeq] at hdec; linarith

open scoped Classical in
/-- Combines an a.e. nonnegative decomposition of an integrable random variable `X` into a constant,
two finite sums of indicators, and a nonnegative term `g_O` via `lintegral`. -/
private lemma integral_le_of_ae_decomp_xone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) (hX0 : ∀ ω, 0 ≤ X ω)
    {S : Finset ℕ} {M_const Cpi C₄ C_O : ℝ} (hM0 : 0 ≤ M_const) (hCpi0 : 0 ≤ Cpi)
    (hC₄0 : 0 ≤ C₄) (hO0 : 0 ≤ C_O) {B c : ℕ → ℝ} (hB0 : ∀ j, 0 ≤ B j) (hc0 : ∀ j, 0 ≤ c j)
    {act : ℕ → Prop} {bad Eamb : ℕ → Set Ω} {g_O_real : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g_O_real ω)
    {d_bad : ∀ j ω, Decidable (ω ∈ bad j)} {d_amb : ∀ j ω, Decidable (act j ∧ ω ∈ Eamb j)}
    {d_act : ∀ j, Decidable (act j)}
    (hae : ∀ᵐ ω ∂P, X ω ≤ M_const + ∑ j ∈ S, (@ite _ (ω ∈ bad j) (d_bad j ω) (B j) 0) +
      g_O_real ω + ∑ j ∈ S, (@ite _ (act j ∧ ω ∈ Eamb j) (d_amb j ω) (c j) 0))
    (hbad_sum : ∑ j ∈ S, ENNReal.ofReal (B j) * P (bad j) ≤ ENNReal.ofReal Cpi)
    (hamb_sum : ∑ j ∈ S, (@ite _ (act j) (d_act j) (ENNReal.ofReal (c j) * P (Eamb j)) 0) ≤
      ENNReal.ofReal C₄)
    (hO_int : ∫⁻ ω, ENNReal.ofReal (g_O_real ω) ∂P ≤ ENNReal.ofReal C_O) :
    ∫ ω, X ω ∂P ≤ M_const + Cpi + C₄ + C_O := by
  have hmeas : ∀ (E : Set Ω) (y : ℝ≥0∞), Measurable ((toMeasurable P E).indicator fun _ ↦ y) :=
    fun E y ↦ measurable_const.indicator (measurableSet_toMeasurable P E)
  set f_bad : Ω → ℝ≥0∞ := fun ω ↦ ∑ j ∈ S,
    (toMeasurable P (bad j)).indicator (fun _ ↦ ENNReal.ofReal (B j)) ω
  set f_amb : Ω → ℝ≥0∞ := fun ω ↦ ∑ j ∈ S, (toMeasurable P (Eamb j)).indicator
    (fun _ ↦ @ite _ (act j) (d_act j) (ENNReal.ofReal (c j)) 0) ω
  have hf_bad : Measurable f_bad := Finset.measurable_sum _ fun j _ ↦ hmeas _ _
  have hf_amb : Measurable f_amb := Finset.measurable_sum _ fun j _ ↦ hmeas _ _
  have hlint : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤ ENNReal.ofReal (M_const + Cpi + C₄ + C_O) := by
    calc ∫⁻ ω, ENNReal.ofReal (X ω) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal M_const + f_bad ω + f_amb ω) + ENNReal.ofReal (g_O_real ω) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          have hb : ∀ j ∈ S, 0 ≤ @ite _ (ω ∈ bad j) (d_bad j ω) (B j) 0 := fun j _ ↦ by
            split_ifs; exacts [hB0 j, le_rfl]
          have ha : ∀ j ∈ S, 0 ≤ @ite _ (act j ∧ ω ∈ Eamb j) (d_amb j ω) (c j) 0 := fun j _ ↦ by
            split_ifs; exacts [hc0 j, le_rfl]
          have h1 : ∑ j ∈ S, ENNReal.ofReal (@ite _ (ω ∈ bad j) (d_bad j ω) (B j) 0) ≤ f_bad ω :=
            Finset.sum_le_sum fun j _ ↦ by
              by_cases h : ω ∈ bad j <;> [simp [h, subset_toMeasurable P _ h]; simp [h]]
          have h2 : ∑ j ∈ S, ENNReal.ofReal (@ite _ (act j ∧ ω ∈ Eamb j) (d_amb j ω) (c j) 0) ≤
              f_amb ω := Finset.sum_le_sum fun j _ ↦ by
            by_cases h2 : ω ∈ Eamb j
            · by_cases h1 : act j <;> simp [h1, h2, subset_toMeasurable P _ h2]
            · simp [h2]
          refine (ENNReal.ofReal_le_ofReal hω).trans ?_
          have hsb := Finset.sum_nonneg hb
          rw [ENNReal.ofReal_add (by linarith [hg0 ω]) (Finset.sum_nonneg ha),
            ENNReal.ofReal_add (by linarith) (hg0 ω), ENNReal.ofReal_add hM0 hsb,
            ENNReal.ofReal_sum_of_nonneg hb, ENNReal.ofReal_sum_of_nonneg ha,
            add_right_comm _ (ENNReal.ofReal (g_O_real ω))]
          exact add_le_add (add_le_add (add_le_add le_rfl h1) h2) le_rfl
      _ = ENNReal.ofReal M_const + (∫⁻ ω, f_bad ω ∂P) + (∫⁻ ω, f_amb ω ∂P) +
            ∫⁻ ω, ENNReal.ofReal (g_O_real ω) ∂P := by
          rw [lintegral_add_left (f := fun ω ↦ ENNReal.ofReal M_const + f_bad ω + f_amb ω)
              ((measurable_const.add hf_bad).add hf_amb),
            lintegral_add_left (f := fun ω ↦ ENNReal.ofReal M_const + f_bad ω)
              (measurable_const.add hf_bad),
            lintegral_add_left (f := fun _ ↦ ENNReal.ofReal M_const) measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal M_const + ENNReal.ofReal Cpi + ENNReal.ofReal C₄ + ENNReal.ofReal C_O := by
          refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) hO_int <;>
            rw [lintegral_finsetSum _ fun j _ ↦ hmeas _ _] <;>
            simp_rw [lintegral_indicator_const (measurableSet_toMeasurable P _),
              measure_toMeasurable]
          · exact hbad_sum
          · exact (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp).trans_le hamb_sum
      _ = _ := by
          rw [ENNReal.ofReal_add (by linarith) hO0, ENNReal.ofReal_add (by linarith) hC₄0,
            ENNReal.ofReal_add hM0 hCpi0]
  rw [← ofReal_integral_eq_lintegral_ofReal hXint (Eventually.of_forall hX0)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hlint

/-! ### Step 6: Proposition `prop:fixedC` and the `limsup` bound for `x = 1` -/

open scoped Classical in
/-- [INC-P000, Proposition `prop:fixedC`] On a grid with `x_ℓ → 1`, for every `w₀ ≥ 0`, `β ≥ 2`,
margins `ω_ℓ ∈ (0, 1]` (`ℓ ≥ 1`) with `ω_ℓ → 0`, every instance `ν ∈ 𝒫` and every sub-optimal arm
`a`, HY with these margins and the default `ϑ`, `γ`, given the constants `a'` (an optimal arm),
`θ`, `m₂`, `η₀`, `δ` of `lem:constC` and an accuracy `ε` satisfying the inequalities of
`lem:constC`(c)–(d), has `R` with `E_ν[N_a(t_L)] ≤ (1/𝒦) L_L + C₁ ε L_L + R` for every `L`, where
`𝒦 = 𝒦_inf(ν_a, m⋆)`, `C₁ = 2/𝒦 + 4c⋆/𝒦²` and `c⋆ = (2 - m⋆)/(1 - m⋆)`. -/
lemma hyAlg_exists_integral_pullCount_le_of_eq_one [Nonempty α]
    (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1) (hωs_lim : Tendsto ωs atTop (𝓝 0))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a a' : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ cs θ m₂ η₀ δ ε : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : Δ = (dInf unitLaws (ν a) ms).toReal) (hcs : cs = (2 - ms) / (1 - ms))
    (ha' : (∫ y, id y ∂(ν a')) = ms) (hm₂0 : 0 ≤ m₂)
    (hm₂_le : ∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) ≤ m₂)
    (hη₀0 : 0 < η₀) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 12)
    (hδprod : 1 - 3 * δ ≤ (1 - δ) * (1 - 2 * δ))
    (hηδ4 : 1 + η₀ ≤ (1 + 2 * η₀) * (1 - 4 * δ)) (hηδ2 : 1 + η₀ ≤ (1 + 2 * η₀) * (1 - 2 * δ))
    (hθ0 : 0 ≤ θ) (hε0 : 0 < ε) (hε1 : ε < 1) (h2εms : 2 * ε < ms) (hmsε : ms + ε < 1)
    (hm₂ε : m₂ + ε < ms - 2 * ε) (hmaε : (∫ y, id y ∂(ν a)) + ε < ms - 3 * ε)
    (hεΔ : ε ≤ Δ / (4 * cs)) (hηr : 2 * η₀ * (m₂ + ε) ≤ ms - (m₂ + ε))
    (hΦ : Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
      ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1)
    (hΨ : Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
      ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 - (ms + ε)) :
    ∃ R : ℝ, ∀ L, ∫ ω, (pullCount IT.action a (g.t L) ω : ℝ)
        ∂(trajMeasure (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)
          (Environment.bandit ν)) ≤
      1 / Δ * g.logEnd L + (2 / Δ + 4 * cs / Δ ^ 2) * ε * g.logEnd L + R := by
  subst hms hΔ hcs
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  set Δ := (dInf unitLaws (ν a) ms).toReal
  set cs := (2 - ms) / (1 - ms)
  set C₁ := 2 / Δ + 4 * cs / Δ ^ 2
  set P := trajMeasure (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)
    (Environment.bandit ν)
  have hma_lt : (∫ y, id y ∂(ν a)) < ms := sub_pos.mp ha
  have hms0 : 0 < ms := lt_of_le_of_lt (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1 hma_lt
  have hms1 : ms < 1 := hν.2
  have hcs0 : 0 < cs := div_pos (by linarith) (by linarith)
  obtain ⟨hΔpos, hΔlow, -, hΔfin⟩ := Incognita.P006.kinf_bounds_of_gap_pos hν ha
  have hΔ0 : 0 < Δ := ENNReal.toReal_pos (hΔpos.trans_le hΔlow).ne' hΔfin
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨lW', hlW'⟩ := eventually_atTop.mp (g.eventually_mul_t_le_imedEnd_sub (Fintype.card α))
  have hm₂1 : m₂ + ε < 1 := by linarith
  set κ := Real.log (1 / (1 - (ms + ε)))
  have hκ0 : 0 < κ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hκle : Real.log (1 / (1 - (m₂ + ε))) ≤ κ :=
    Real.log_le_log (one_div_pos.mpr (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  obtain ⟨-, -, hD'2, hε8, hC₁_bd⟩ := dInf_sub_shift_bounds_of_gap_pos hν ha hε0 hε1.le hεΔ
  have hD'_pos : 0 < (dInf unitLaws (ν a) (ms - 2 * ε)).toReal - ε := by linarith
  obtain ⟨lam, hlam0, hlam1, hlam_gt⟩ := exists_dInf_sub_lt_dual (hν.1 a) (μ := ms - 2 * ε)
    (by linarith) (by linarith) (ε := ε / 4) (by linarith)
  set B_ε := ∫ y, Real.log (1 - lam * (y - (ms - 2 * ε))) ∂(ν a) - 3 * ε / 4
  have hD'_B : (dInf unitLaws (ν a) (ms - 2 * ε)).toReal - ε ≤ B_ε := by dsimp only [B_ε]; linarith
  set M := max 1 ⌈Real.log ((1 + 2 * η₀) * κ / (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉₊
  have hM := (le_inv_pow_max_ceil_log_div_log hδ0 (by linarith)
    (by positivity : 0 < (1 + 2 * η₀) * κ / (2 * ε ^ 2))).2
  obtain ⟨L₀, hL₀⟩ := hyAlg_ae_le_card_filter_le_imedIndex_and_le_pullCount_leader w₀ β hw₀
    ωs g.hyTheta g.hyGamma g hg hδ0 (by linarith) M (max 2 (lW' + 1)) (le_max_left _ _) hν
    (fun ℓ hℓ ↦ Or.inr (hlW' ℓ (by omega)))
  set cζ := Δ * (1 - ms) / 64
  set c₂ := (1 - δ) / (κ + 1)
  set a₀ := min (Δ / 128) 1
  set A₁ := 1 / 4 + (Real.log (1 / (1 - ms)) + Real.log (2 / a₀)) / Real.log 16
  set c₁ := Δ ^ 2 / (2048 * A₁ ^ 2)
  set C₂ := 3 + 512 / (Δ * a₀ * (1 - ms))
  set C₀' := 16 * ((4 + 2 * κ) * Real.exp (2 * (1 + 2 * η₀)))
  set Cpi := (2 * (Fintype.card α : ℝ) * (1 + 1 / (2 * ε ^ 2)) + 2 * C₀') * (1 + 2 / η₀) +
    2 * C₀' * ((1 + η₀) / (2 * ε ^ 2)) ^ 4 * ((8 / (Real.exp 1 * η₀)) ^ 4 * (1 + 2 / η₀))
  set C_ε := (Fintype.card α : ℝ) + 32 * (κ + 1) / ((1 - δ) * ε ^ 2)
  set ρ_ε := ε ^ 2 / (2 * (Real.log (1 / (1 - (ms - 2 * ε))) -
    Real.log (1 - Real.exp (-(ε / 4)))) ^ 2)
  set P₀ := 2 * (Fintype.card α : ℝ) / (1 - Real.exp (-(2 * ε ^ 2)))
  set P₁ := 2 * C₀'
  set P₂ := (1 + η₀) / (2 * ε ^ 2)
  have h1ms : 0 < 1 - ms := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hC₀'0 : 0 ≤ C₀' := by positivity
  have hC_ε0 : 0 ≤ C_ε := by positivity
  have hρ_ε0 : 0 < ρ_ε := deviation_rate_pos (by linarith) (by linarith) hε0
  have ha₀0 : 0 < a₀ := lt_min (by positivity) one_pos
  have hA₁0 : 0 < A₁ := by
    have h1 : 0 ≤ Real.log (1 / (1 - ms)) :=
      Real.log_nonneg (by rw [le_div_iff₀ h1ms]; linarith)
    have h2 : 0 ≤ Real.log (2 / a₀) :=
      Real.log_nonneg (by rw [le_div_iff₀ ha₀0]; linarith [min_le_right (Δ / 128) 1])
    have h3 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  have hc₁0 : 0 < c₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hP₀0 : 0 ≤ P₀ := div_nonneg (by positivity)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hP₁0 : 0 ≤ P₁ := mul_nonneg zero_le_two hC₀'0
  have hcζ0 : 0 < cζ := by positivity
  have hc₂0 : 0 < c₂ := div_pos h1δ (by linarith)
  obtain ⟨ℓ₄, hℓ₄⟩ := eventually_atTop.mp ((((eventually_ge_atTop (max 2 L₀)).and
    (eventually_hy_xone_rank g hg w₀ β hβ hωs_lim (η₀ := η₀) hms0 hms1 hmsε hΔ0 hε0 hδ0 hδ12 rfl rfl
      rfl)).and (g.eventually_measure_exists_mem_le_pullCount_abs_sub_gt_le hg (β := β)
      (by linarith) (alg := (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)) hν
      (fun ℓ ↦ ({g.t (ℓ - 1), g.t ℓ} : Set ℕ)) hcζ0)).and
    (g.eventually_measure_exists_mem_le_pullCount_pseudoKinf_lt_or_lt_le
      (alg := (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)) hν
      (fun ℓ ↦ ({g.t (ℓ - 1), g.t ℓ} : Finset ℕ)) a
      (μ := ms) (u := fun ℓ ↦ c₂ * g.logEnd ℓ) hΔ0 hms0.le hms1 hc₂0
      (Eventually.of_forall fun _ ↦ le_rfl) rfl rfl rfl rfl))
  have hℓ₄2 : 2 ≤ ℓ₄ := (le_max_left _ _).trans (hℓ₄ ℓ₄ le_rfl).1.1.1
  have hL₀ℓ₄ : L₀ ≤ ℓ₄ := (le_max_right _ _).trans (hℓ₄ ℓ₄ le_rfl).1.1.1
  have hrank := fun ℓ (hℓ : ℓ₄ ≤ ℓ) ↦ (hℓ₄ ℓ hℓ).1.1.2
  set f_amb : ℝ → ℝ := fun y ↦ if 16 ≤ y then
    (y ^ β + (1 + (Fintype.card α : ℝ)) + 32 / ε ^ 2 * y) *
      (2 * ((P₀ + P₁ * (1 + (P₂ * y) ^ 4)) * Real.exp (-((1 + η₀) * y))) +
        2 * (Fintype.card α : ℝ) * (1 + Real.sqrt y / (2 * cζ ^ 2)) *
          Real.exp (-(cζ ^ 2 * (4 : ℝ) ^ (-β) * y ^ (β - 1 / 2))) +
        2 * (C₂ * (1 + 1 / c₁)) * y * Real.log y ^ 2 *
          Real.exp (-(c₁ * c₂ * Real.sqrt y / Real.log y ^ 2)))
    else 0
  obtain ⟨C₄, hC₄⟩ := g.exists_sum_activated_rpow_add_mul_exp_neg_le (f := f_amb)
    (by linarith : 1 / 2 < β) (by positivity) (by positivity) hP₀0 (by positivity) (by linarith)
    (Nat.cast_nonneg _) hcζ0 (by positivity) (by positivity) (fun _ ↦ rfl)
  have hC₄0 : 0 ≤ C₄ := by simpa using hC₄ ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))
  have hCpi0 : 0 ≤ Cpi := by positivity
  have hO0 : 0 ≤ C_ε * (1 / ρ_ε ^ 2) := by positivity
  set u : ℕ → ℝ := fun j ↦ (1 + η₀) * g.logEnd j / (2 * ε ^ 2)
  set bad : ℕ → Set (ℕ → Round Unit α ℝ) := fun j ↦
    {ω | ∃ c, ∃ k ≤ j - 1, u j ≤ (pullCount IT.action c (g.t k) ω : ℝ) ∧
        ε < |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) c -
          ∫ y, id y ∂(ν c)|} ∪
    {ω | ∃ k ≤ j - 1, (pullCount IT.action a' (g.t k) ω : ℝ) < u j ∧
        ENNReal.ofReal ((1 - 4 * δ) * g.logEnd j) ≤ (pullCount IT.action a' (g.t k) ω : ℝ≥0∞) *
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) a' (m₂ + ε)} ∪
    {ω | (pullCount IT.action a (g.t (j - 1)) ω : ℝ) < u j ∧
        (∃ k ≤ j - 1, ENNReal.ofReal ((1 - 4 * δ) * g.logEnd j) ≤
          (pullCount IT.action a (g.t k) ω : ℝ≥0∞) *
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t k) ω) (g.t k) a (ms + ε)) ∧
        ms - 3 * ε ≤
          HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a}
  set Eamb : ℕ → Set (ℕ → Round Unit α ℝ) := fun ℓ ↦
    bad ℓ ∪ bad (ℓ + 1) ∪
    {ω | ∃ c, ∃ s ∈ ({g.t (ℓ - 1), g.t ℓ} : Set ℕ),
        (g.netSize β (ℓ - 1) : ℝ) / 2 ≤ pullCount IT.action c s ω ∧
        cζ * g.hyGamma ℓ <
          |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c - ∫ y, id y ∂(ν c)|} ∪
    {ω | ∃ s ∈ ({g.t (ℓ - 1), g.t ℓ} : Finset ℕ),
        c₂ * g.logEnd ℓ ≤ pullCount IT.action a s ω ∧
        (HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a ms <
            ENNReal.ofReal (Δ - g.hyGamma ℓ * Δ / 32) ∨
          ENNReal.ofReal (Δ + g.hyGamma ℓ * Δ / 32) <
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a ms)}
  set c_amb : ℕ → ℝ := fun ℓ ↦ g.logEnd ℓ ^ β + (1 + (Fintype.card α : ℝ)) + 32 / ε ^ 2 * g.logEnd ℓ
  have hbad_meas : ∀ j, ℓ₄ ≤ j → P (bad j) ≤ ENNReal.ofReal
      ((P₀ + P₁ * (1 + (P₂ * g.logEnd j) ^ 4)) * Real.exp (-((1 + η₀) * g.logEnd j))) := by
    intro j hj
    obtain ⟨-, -, -, hy1, hy2, hy3, hy4, -⟩ := hrank j hj
    have hu1 := (mul_div_two_mul_sq_bounds hδ0 (by linarith) hη₀0 hε0 hε1 hκ0 hw₀ hM hηδ2
      hy1 hy2 hy3 hy4).1
    refine (measure_bad_xone_le (alg := (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ))
      hν g ha' hm₂0 hm₂1
      hmsε hms0 hθ0 hε0 hη₀0 hδ12 hηδ4 hηr hΦ hΨ le_rfl hκle (by omega) hu1).trans_eq
      (congrArg ENNReal.ofReal (by dsimp only [P₀, P₁, P₂, C₀', u]; ring))
  refine ⟨(g.t ℓ₄ : ℝ) + (Fintype.card α : ℝ) + Cpi + C_ε * (1 / ρ_ε ^ 2) + C₄, fun L ↦ ?_⟩
  rcases lt_or_ge L ℓ₄ with hLlt | hLge
  · have h1 : ∫ ω, (pullCount IT.action a (g.t L) ω : ℝ) ∂P ≤ g.t L :=
      (integral_mono (integrable_pullCount IT.measurable_action a (g.t L))
        (integrable_const (g.t L : ℝ)) fun ω ↦ by exact_mod_cast pullCount_le a (g.t L) ω).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hmain0 : 0 ≤ (1 / Δ) * g.logEnd L + C₁ * ε * g.logEnd L := by
      have := g.logEnd_nonneg L; positivity
    linarith [g.t_le_t hLlt.le, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card α)]
  have hbad_sum : ∑ j ∈ Finset.Ioc ℓ₄ L,
      ENNReal.ofReal ((g.t j : ℝ) - g.t (j - 1)) * P (bad j) ≤ ENNReal.ofReal Cpi := by
    have hnn : ∀ j, 0 ≤ ((g.t j : ℝ) - g.t (j - 1)) * ((P₀ + P₁ * (1 + (P₂ * g.logEnd j) ^ 4)) *
        (g.t j : ℝ) ^ (-(1 + η₀))) := fun j ↦ by
      have := sub_nonneg.mpr (g.t_le_t (Nat.sub_le j 1))
      have := Real.rpow_nonneg (Nat.cast_nonneg (g.t j)) (-(1 + η₀))
      positivity
    calc _ ≤ ∑ j ∈ Finset.Ioc ℓ₄ L, ENNReal.ofReal (((g.t j : ℝ) - g.t (j - 1)) *
          ((P₀ + P₁ * (1 + (P₂ * g.logEnd j) ^ 4)) * (g.t j : ℝ) ^ (-(1 + η₀)))) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hexp : Real.exp (-((1 + η₀) * g.logEnd j)) = (g.t j : ℝ) ^ (-(1 + η₀)) := by
            rw [Real.rpow_def_of_pos (g.t_pos (by have := (Finset.mem_Ioc.mp hj).1; omega))]
            unfold Grid.logEnd; ring_nf
          refine (mul_le_mul_of_nonneg_left (hbad_meas j (Finset.mem_Ioc.mp hj).1.le)
            bot_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (g.t_le_t (Nat.sub_le j 1))), hexp]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j]
        refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
          fun j _ _ ↦ hnn j).trans ((le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [P₀, P₁, P₂]; ring)).trans
          (g.sum_sub_mul_rpow_neg_le (Nat.cast_nonneg _) hC₀'0 hε0 hη₀0 (L + 1))))
        have := Finset.mem_Ioc.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hamb_sum : ∑ j ∈ Finset.Ioc ℓ₄ L,
      (if g.imedEnd g.hyTheta (j - 1) < g.t j then
        ENNReal.ofReal (c_amb (j - 1)) * P (Eamb (j - 1)) else 0) ≤ ENNReal.ofReal C₄ := by
    set S_act := (Finset.Ico ℓ₄ L).filter fun ℓ ↦ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)
    set D_K := 2 * (C₂ * (1 + 1 / c₁))
    have hDK0 : 0 ≤ D_K := by positivity
    have hshift : ∑ j ∈ Finset.Ioc ℓ₄ L, (if g.imedEnd g.hyTheta (j - 1) < g.t j then
        ENNReal.ofReal (c_amb (j - 1)) * P (Eamb (j - 1)) else 0) =
        ∑ ℓ ∈ S_act, ENNReal.ofReal (c_amb ℓ) * P (Eamb ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_nbij (· - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun ℓ hℓ ↦ ⟨ℓ + 1, ?_, Nat.add_sub_cancel ℓ 1⟩) (fun j hj ↦ ?_)
      · have := Finset.mem_Ioc.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Ioc.mp hj₁; have := Finset.mem_Ioc.mp hj₂; dsimp at h; omega
      · have := Finset.mem_Ico.mp hℓ; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · have := (Finset.mem_Ioc.mp hj).1; rw [show j - 1 + 1 = j by omega]
    rw [hshift]
    calc ∑ ℓ ∈ S_act, ENNReal.ofReal (c_amb ℓ) * P (Eamb ℓ)
        ≤ ∑ ℓ ∈ S_act, ENNReal.ofReal (f_amb (g.logEnd ℓ)) := Finset.sum_le_sum fun ℓ hℓ ↦ by
          have hℓge : ℓ₄ ≤ ℓ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hℓ).1).1
          obtain ⟨⟨⟨-, -, h16, h4η, -⟩, hAcc⟩, hKC⟩ := hℓ₄ ℓ hℓge
          have h0 := g.logEnd_nonneg ℓ
          have hπ_mono := mul_exp_neg_le_mul_exp_neg_of_le (P₁ := P₁) (P₂ := P₂) hP₀0 hP₁0
            (by positivity) h4η (g.logEnd_monotone (Nat.le_succ ℓ))
          have hKC' : (({g.t (ℓ - 1), g.t ℓ} : Finset ℕ).card : ℝ) * (C₂ * (1 + 1 / c₁) *
              g.logEnd ℓ * Real.log (g.logEnd ℓ) ^ 2 *
                Real.exp (-(c₁ * c₂ * Real.sqrt (g.logEnd ℓ) / Real.log (g.logEnd ℓ) ^ 2))) ≤
              D_K * g.logEnd ℓ * Real.log (g.logEnd ℓ) ^ 2 *
                Real.exp (-(c₁ * c₂ * Real.sqrt (g.logEnd ℓ) / Real.log (g.logEnd ℓ) ^ 2)) :=
            (mul_le_mul_of_nonneg_right (show (({g.t (ℓ - 1), g.t ℓ} : Finset ℕ).card : ℝ) ≤ 2 by
              exact_mod_cast Finset.card_le_two) (by positivity)).trans_eq
              (by dsimp only [D_K]; ring)
          have hEamb_le : P (Eamb ℓ) ≤ ENNReal.ofReal (
              2 * ((P₀ + P₁ * (1 + (P₂ * g.logEnd ℓ) ^ 4)) * Real.exp (-((1 + η₀) * g.logEnd ℓ))) +
              2 * (Fintype.card α : ℝ) * (1 + Real.sqrt (g.logEnd ℓ) / (2 * cζ ^ 2)) *
                Real.exp (-(cζ ^ 2 * (4 : ℝ) ^ (-β) * g.logEnd ℓ ^ (β - 1 / 2))) +
              D_K * g.logEnd ℓ * Real.log (g.logEnd ℓ) ^ 2 *
                Real.exp (-(c₁ * c₂ * Real.sqrt (g.logEnd ℓ) / Real.log (g.logEnd ℓ) ^ 2))) := by
            refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans
              ((add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_))
            refine (add_le_add (add_le_add (add_le_add (hbad_meas ℓ hℓge)
              ((hbad_meas (ℓ + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal hπ_mono)))
              hAcc) (hKC.trans (ENNReal.ofReal_le_ofReal hKC'))).trans ?_
            have hnn1 : 0 ≤ (P₀ + P₁ * (1 + (P₂ * g.logEnd ℓ) ^ 4)) *
                Real.exp (-((1 + η₀) * g.logEnd ℓ)) := by positivity
            have hnn2 : 0 ≤ 2 * (Fintype.card α : ℝ) * (1 + Real.sqrt (g.logEnd ℓ) / (2 * cζ ^ 2)) *
                Real.exp (-(cζ ^ 2 * (4 : ℝ) ^ (-β) * g.logEnd ℓ ^ (β - 1 / 2))) := by positivity
            have hnn3 : 0 ≤ D_K * g.logEnd ℓ * Real.log (g.logEnd ℓ) ^ 2 *
                Real.exp (-(c₁ * c₂ * Real.sqrt (g.logEnd ℓ) / Real.log (g.logEnd ℓ) ^ 2)) := by
              positivity
            rw [← ENNReal.ofReal_add hnn1 hnn1, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn1) hnn2,
              ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn1) hnn2) hnn3]
            exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
          have := Real.rpow_nonneg h0 β
          refine (mul_le_mul_of_nonneg_left hEamb_le bot_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by dsimp only [c_amb]; positivity)]
          dsimp only [f_amb]; rw [ite_eq_left h16]
      _ ≤ ENNReal.ofReal C₄ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ by
            dsimp only [f_amb]; split_ifs with h
            · have h0 : 0 ≤ g.logEnd ℓ := (by norm_num : (0 : ℝ) ≤ 16).trans h
              positivity
            · exact le_rfl)]
          exact ENNReal.ofReal_le_ofReal (hC₄ S_act fun ℓ hℓ ↦
            ⟨(Finset.mem_filter.mp hℓ).2,
              (hrank ℓ (Finset.mem_Ico.mp (Finset.mem_filter.mp hℓ).1).1).1⟩)
  set g_O_real : (ℕ → Round Unit α ℝ) → ℝ := fun ω ↦ C_ε * ∑ j ∈ Finset.Ico 2 (L + 1),
    if HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (j - 1)) ω) (g.t (j - 1)) a
        (ms - 2 * ε) < ENNReal.ofReal B_ε ∧
      pullCount IT.action a (g.t (j - 1)) ω < pullCount IT.action a (g.t j) ω
    then (pullCount IT.action a (g.t (j - 1)) ω : ℝ) else 0
  have hO_int : ∫⁻ ω, ENNReal.ofReal (g_O_real ω) ∂P ≤ ENNReal.ofReal (C_ε * (1 / ρ_ε ^ 2)) := by
    simp only [g_O_real, ENNReal.ofReal_mul hC_ε0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left (lintegral_sum_ite_pseudoKinf_lt_le
      (alg := (hyAlg w₀ β ωs g.hyTheta g.hyGamma g : Algorithm Unit α ℝ)) hν g a
      (by linarith only [h2εms, hms1, hε0])
      (by linarith only [h2εms, hms1, hε0]) hε0 hlam0 hlam1
      ((hyAlg_ae_one_le_pullCount w₀ β ωs g.hyTheta g.hyGamma g
        (Environment.bandit ν)).mono fun ω h ↦ h 1 le_rfl a) L) bot_le
  refine (integral_le_of_ae_decomp_xone (P := P)
    (X := fun ω ↦ (pullCount IT.action a (g.t L) ω : ℝ))
    (M_const := (g.t ℓ₄ : ℝ) + ((Fintype.card α : ℝ) + g.logEnd L / Δ + C₁ * ε * g.logEnd L))
    (integrable_pullCount IT.measurable_action a (g.t L)) (fun _ ↦ Nat.cast_nonneg _)
    (by have := g.logEnd_nonneg L; positivity) hCpi0 hC₄0 hO0
    (fun j ↦ sub_nonneg.mpr (g.t_le_t (Nat.sub_le j 1)))
    (fun j ↦ by
      have h0 := g.logEnd_nonneg (j - 1); have := Real.rpow_nonneg h0 β; positivity)
    (act := fun j ↦ g.imedEnd g.hyTheta (j - 1) < g.t j) (bad := bad) (Eamb := fun j ↦ Eamb (j - 1))
    (g_O_real := g_O_real)
    (fun _ ↦ mul_nonneg hC_ε0 (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
    (d_bad := fun _ _ ↦ Classical.propDecidable _)
    (d_amb := fun _ _ ↦ @instDecidableAnd _ _ _ (Classical.propDecidable _))
    ?_ hbad_sum hamb_sum hO_int).trans
    (by linarith only [show g.logEnd L / Δ = 1 / Δ * g.logEnd L by ring])
  filter_upwards [hL₀,
    hy_xone_ae_not_bad_step g ωs hw₀ hν ha' hma_lt hm₂_le hε0 hε1 hη₀0 hδ0 hδ12 hδprod hηδ2
      hmsε hm₂ε hmaε hM hκle,
    hy_xone_rej_step g ωs hw₀ hβ hν hΔ0 hε0 hmsε hma_lt,
    hy_xone_ae_decomp g hw₀ hωs hν hε0 (by linarith : δ < 1) hκ0.le hΔ0 hC₁0 hD'_pos hD'_B hC₁_bd
      hℓ₄2 hLge bad Eamb (fun j hj ↦ (hrank j hj).2.2.2.2.2.2.2.1)
      (fun j hj ↦ (hrank j hj).2.2.2.2.2.2.2.2.1)]
    with ω hSgo hnb_step hrej_step hdec
  have hnb (j : ℕ) (hj : ℓ₄ ≤ j) (hnot : ω ∉ bad j) := by
    obtain ⟨-, -, -, hy1, hy2, hy3, hy4, -, -, hUv, huU, hwU, -⟩ := hrank j hj
    exact hnb_step j (by omega) hy1 hy2 hy3 hy4 hUv huU hwU
      (hSgo j (hL₀ℓ₄.trans hj) (u j) (mul_div_two_mul_sq_bounds hδ0 (by linarith) hη₀0 hε0 hε1
        hκ0 hw₀ hM hηδ2 hy1 hy2 hy3 hy4).2.1)
      (fun c k hk hu ↦ not_lt.mp fun hlt ↦ hnot (Or.inl (Or.inl ⟨c, k, hk, hu, hlt⟩)))
      (fun k hk hlt hK ↦ hnot (Or.inl (Or.inr ⟨k, hk, hlt, hK⟩)))
      (fun h ↦ hnot (Or.inr h))
  exact hdec
    (fun j hj hnot ↦ (hnb j hj hnot).2.2.2)
    (fun ℓ hℓ hna ↦ by
      obtain ⟨hws_opt, hμlo, hma_hat, -, -, -, -, -⟩ :=
        hnb (ℓ + 1) (by omega) (fun h ↦ hna (Or.inl (Or.inl (Or.inr h))))
      obtain ⟨-, -, -, hneL', -, -, -, hlog_ℓ⟩ :=
        hnb ℓ hℓ (fun h ↦ hna (Or.inl (Or.inl (Or.inl h))))
      simp only [Nat.add_sub_cancel] at hws_opt hμlo hma_hat
      obtain ⟨-, -, -, -, -, -, -, hrp, -, -, -, -, hKU, hcb, hcc1, hcc2, hcd1, hcd2, hcd3⟩ :=
        hrank ℓ hℓ
      exact hrej_step ℓ (by omega) hrp hKU hcb hcc1 hcc2 hcd1 hcd2 hcd3 hws_opt hμlo hma_hat
        hneL' hlog_ℓ
        (fun c s hs hws ↦ not_lt.mp fun hlt ↦ hna (Or.inl (Or.inr ⟨c, s, hs, hws, hlt⟩)))
        (fun s hs hnl ↦ ⟨not_lt.mp fun hlt ↦ hna (Or.inr ⟨s, hs, hnl, Or.inl hlt⟩),
          not_lt.mp fun hlt ↦ hna (Or.inr ⟨s, hs, hnl, Or.inr hlt⟩)⟩))

/-- [INC-P000, Proposition `prop:fixedC` and Theorem `thm:upper`, upper bound for `x = 1`] On a
grid with `x_ℓ → 1`, for every `w₀ ≥ 0`, `β ≥ 2`, every instance `ν ∈ 𝒫` and every sub-optimal arm
`a`, HY with the default parameters satisfies
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ 1 / 𝒦_inf(ν_a, m⋆)`. By `eventually_div_lt_of_forall_le_add`,
it suffices that for every `ε ∈ (0, ε₀]` there is `R` with
`E_ν[N_a(t_L)] ≤ (1/Δ) L_L + C₁ ε L_L + R` for every `L` (Proposition `prop:fixedC`,
`hyAlg_exists_integral_pullCount_le_of_eq_one`). -/
lemma hy_eventually_div_logEnd_lt_of_eq_one [Nonempty α]
    (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {c : ℝ} (hc : 1 / (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal < c) :
    ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (hy w₀ β g : Algorithm Unit α ℝ) (Environment.bandit ν))) /
        Real.log (g.t ℓ) < c := by
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  set Δ := (dInf unitLaws (ν a) ms).toReal
  set cs := (2 - ms) / (1 - ms)
  obtain ⟨a', θ, m₂, ε₀, η₀, δ, ha', hΔ0, hcs0, hm₂0, hε₀0, -, hη₀0, hδ0, hδ12, hm₂_le,
    hδprod, hηδ4, hηδ2, -, hθ0, hconst⟩ := exists_hy_xone_constants hν ha
  have hms1 : ms < 1 := hν.2
  refine eventually_div_lt_of_forall_le_add (A := 1 / Δ) (C := 2 / Δ + 4 * cs / Δ ^ 2)
    g.tendsto_logEnd_atTop (by positivity) hε₀0 (fun ε hε0 hεle ↦ ?_) c hc
  obtain ⟨h2ε1, h2εms, hm₂ε, hmaε, hεΔ, hηr, hΦ, hΨ⟩ := hconst ε hε0 hεle
  obtain ⟨R, hR⟩ := hyAlg_exists_integral_pullCount_le_of_eq_one g hg hw₀ hβ
    (fun ℓ _ ↦ g.hyOmega_mem ℓ) g.tendsto_hyOmega hν ha rfl rfl rfl ha' hm₂0 hm₂_le hη₀0 hδ0
    hδ12 hδprod hηδ4 hηδ2 hθ0 hε0 (by linarith) h2εms (by linarith) hm₂ε hmaε hεΔ hηr hΦ hΨ
  exact ⟨R, Eventually.of_forall hR⟩

end Incognita.BatchedBandits
