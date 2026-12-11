/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Amb.Series
public import Incognita.BatchedBandits.StackEventsXOne
public import Incognita.P000.BadEvents

/-! # P000, `lem:KCtail`: the divergence of `a` is accurate at large counts

Proof of the frozen statement `Incognita.Statements.P000.divergence_tail_xone`
([INC-P000, Lemma `lem:KCtail`]) with exactly the frozen type, following the paper's proof on
independent reward stacks:

* Step 1: Lemmas `lem:lowerdev` and `lem:upperdev` (`Incognita.P000.kinf_lower_deviation`,
  `Incognita.P000.kinf_upper_deviation`) at `μ = m⋆`, `ε' = ζ'_ℓ` for every count `n ≥ n_ℓ`, summed
  by the geometric tail `Incognita.BatchedBandits.measure_iUnion_le_geometric`;
* Steps 2–3: the bound of the sum by `p̄_dv(log t_ℓ)`, which is
  `Incognita.BatchedBandits.one_add_ceil_mul_exp_neg_div_le` at `y = log t_ℓ`, with
  `γ_ℓ = (log t_ℓ)^(-1/4)` (condition (e) of Definition `def:amb`, `log t_ℓ ≥ 16`) and
  `n_ℓ ≥ c_u log t_ℓ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P000

/-- With the default margins, `γ_ℓ = (log t_ℓ)^(-1/4)` as soon as `log t_ℓ ≥ 16` (the first part of
condition (e) of [INC-P000, Definition `def:amb`]; the pointwise form of
`Incognita.BatchedBandits.Grid.eventually_hyGamma_eq`). -/
lemma hyGamma_eq_of_sixteen_le {K : ℕ} (g : Grid K) {ℓ : ℕ} (h16 : 16 ≤ Real.log (g.t ℓ)) :
    g.hyGamma ℓ = Real.log (g.t ℓ) ^ (-(1 / 4 : ℝ)) := by
  have h1 : max (g.logEnd ℓ) 1 = Real.log (g.t ℓ) :=
    max_eq_left (by change 1 ≤ Real.log (g.t ℓ); linarith)
  unfold Grid.hyGamma
  rw [h1, min_eq_right]
  calc Real.log (g.t ℓ) ^ (-(1 / 4 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h16 (by norm_num)
    _ = 1 / 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- [INC-P000, Lemma `lem:KCtail`] In the setting of the appendix "Upper bound when `x = 1`", on
independent reward stacks with `X_(c,k) ∼ ν_c`, for `ε ∈ (0, ε₀]` and `ℓ ≥ ℓ₄(ε)`:
`P(KC_ℓᶜ) ≤ p̄_dv(log t_ℓ)`, where `KC_ℓᶜ` is the event that some count `n ≥ n_ℓ` has
`𝒦_inf(ν̂_(a,n), m⋆) < d_a - ζ'_ℓ` or `𝒦_inf(ν̂_(a,n), m⋆) > d_a + ζ'_ℓ`, `ζ'_ℓ = γ_ℓ d_a / 32`.

Proof (the paper's): Lemmas `lem:lowerdev` and `lem:upperdev` at `μ = m⋆`, `ε' = ζ'_ℓ` for each
count `n ≥ n_ℓ` and the geometric tail give `(1 + n_g) e^(-ρ' n_ℓ) / (1 - e^(-ρ'))`; with
`γ_ℓ = (log t_ℓ)^(-1/4)` (condition (e)) and `n_ℓ ≥ c_u log t_ℓ` this is at most
`p̄_dv(log t_ℓ)` (`one_add_ceil_mul_exp_neg_div_le`). `m⋆ ∈ (0, 1)`, `d_a > 0` and `δ < 1` come
from Lemma `lem:constC` (`constants_xone`). Of the conditions on `ℓ₄(ε)` only `log t_ℓ ≥ 16` is
used; the ranks `ℓ_W`, `ℓ_(1,0)(ε)`, `M_ε`, the margins, `w₀`, `β`, `C₀` and `ȳ` are not. -/
@[nolint unusedArguments]
theorem divergence_tail_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (_hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (_has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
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
    {cs ε₀ η₀ δ C0 yb : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    (_hC0 : C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)))
    (_hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (_hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (n : ℕ → ℕ) (hn : ∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (g.t ℓ) /
      (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊)
    {adv Adv cdv Cdv cu : ℝ} (hadv : adv = min (da / 128) 1)
    (hAdv : Adv = 1 / 4 + (Real.log (1 / (1 - ms)) + Real.log (2 / adv)) / Real.log 16)
    (hcdv : cdv = da ^ 2 / (2048 * Adv ^ 2))
    (hCdv : Cdv = 3 + 512 / (da * adv * (1 - ms)))
    (hcu : cu = (1 - δ) / (Real.log (1 / (1 - (ms + ε))) + 1))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    -- the rank `ℓ_W`
    {lW : ℕ} (_hlW : 2 ≤ lW)
    (_hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`, for the runs of HY on the space of trajectories
    {l10 : ℕ}
    (_hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → (ℕ → Unit × α × ℝ) → Unit) (A' : ℕ → (ℕ → Unit × α × ℝ) → α)
        (Y' : ℕ → (ℕ → Unit × α × ℝ) → ℝ) (ω' : ℕ → Unit × α × ℝ),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
    {l4 : ℕ}
    (_hl4₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t (l4 - 1)) ∧
      (∀ j' : ℕ, l4 - 1 ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
      lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1)
    -- and (a)–(f) at every `ℓ' ≥ l4`
    (hl4 : ∀ ℓ' : ℕ, l4 ≤ ℓ' →
      -- (a)
      (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
        (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ) ∧
        (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2 ∧
        2 * w₀ ≤ ε * g.netSize β (j - 1) ∧
        (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) ∧
      -- (b)
      yb * Real.log (g.t ℓ') ≤ (g.netSize β ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
      -- (c)
      Real.exp 1 ≤ (n ℓ' : ℝ) ∧
      16 * yb / (g.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
      -- (d)
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ g.hyGamma ℓ' * da / 32 * n ℓ' ∧
      2 * w₀ / g.netSize β ℓ' ≤ g.hyGamma ℓ' * da * (1 - ms) / 64 ∧
      2 * (g.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
      -- (e)
      16 ≤ Real.log (g.t ℓ') ∧ Real.log (g.t ℓ') / 4 ≤ Real.log (g.t (ℓ' - 2)) ∧
      -- (f)
      AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
        (Set.Ici (Real.log (g.t ℓ')))) :
    ∀ ℓ : ℕ, l4 ≤ ℓ →
      P {ω | (fun c k ↦ X c k ω) ∈
          Incognita.BatchedBandits.EvA.lowDiv a ms (da - g.hyGamma ℓ * da / 32) (n ℓ) ∪
            Incognita.BatchedBandits.EvA.highDiv a ms
              (ENNReal.ofReal (da + g.hyGamma ℓ * da / 32)) (n ℓ)} ≤
        ENNReal.ofReal (Cdv * (1 + 1 / cdv) * Real.log (g.t ℓ) *
          Real.log (Real.log (g.t ℓ)) ^ 2 *
          Real.exp (-(cdv * cu * Real.sqrt (Real.log (g.t ℓ)) /
            Real.log (Real.log (g.t ℓ)) ^ 2))) := by
  intro ℓ hℓ
  -- the constants (Lemma `lem:constC`): `m⋆ ∈ (0, 1)`, `d_a > 0`, `δ < 1`
  obtain ⟨-, -, ⟨-, h2ε, -, -, -, hmsε, -, -, -, -, -, -⟩, ⟨hda1, hda2, -, -, -, hδ12, -⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ rfl hε hεε₀
  obtain ⟨-, -, hne, -, -, -, -, h16, -, -⟩ := hl4 ℓ hℓ
  have hn1 : 1 ≤ n ℓ := by
    have : (1 : ℝ) ≤ n ℓ := le_trans (by linarith [Real.add_one_le_exp 1]) hne
    exact_mod_cast this
  have hms0 : 0 ≤ ms := by linarith
  have hms1 : ms < 1 := by linarith
  have hda0 : 0 < da := lt_of_lt_of_le hda2 hda1
  have hd_ne : dInf unitLaws (ν a) ms ≠ ⊤ := dInf_unitLaws_ne_top (hν.1 a) hms1
  set y := Real.log (g.t ℓ) with hy
  -- `ζ'_ℓ = (d_a / 32) y^(-1/4)` (condition (e))
  set ζ := g.hyGamma ℓ * da / 32 with hζdef
  have hζ : ζ = da / 32 * y ^ (-(1 / 4 : ℝ)) := by
    rw [hζdef, hyGamma_eq_of_sixteen_le g h16]
    ring
  have hζ0 : 0 < ζ := by
    rw [hζ]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  -- `n_ℓ ≥ c_u y`
  have hκ : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hcu0 : 0 < cu := by
    rw [hcu]
    exact div_pos (by linarith) (by linarith)
  have hu : cu * y ≤ (n ℓ : ℝ) := by
    rw [hn ℓ, hcu]
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    ring
  -- the rate `ρ'_ℓ`
  set R := Real.log (1 / (1 - ms)) - Real.log (1 - Real.exp (-(ζ / 4))) with hR
  set ρ := ζ ^ 2 / (2 * R ^ 2) with hρ
  have hρ0 : 0 < ρ := deviation_rate_pos hms0 hms1 hζ0
  have hceil : ⌈(n ℓ : ℝ)⌉₊ = n ℓ := Nat.ceil_natCast _
  -- Step 1: the event `𝒦_inf(ν̂_(a,n), m⋆) < d_a - ζ'_ℓ`, Lemma `lem:lowerdev`
  have hL : P {ω | (fun c k ↦ X c k ω) ∈ EvA.lowDiv a ms (da - ζ) (n ℓ)} ≤
      ENNReal.ofReal (1 * Real.exp (-(ρ * (n ℓ : ℝ))) / (1 - Real.exp (-ρ))) := by
    refine (measure_mono (t := ⋃ k : ℕ, {ω | dInf unitLaws
        (((⌈(n ℓ : ℝ)⌉₊ + k : ℕ) : ℝ≥0∞)⁻¹ •
          ∑ i ∈ Finset.range (⌈(n ℓ : ℝ)⌉₊ + k), Measure.dirac (X a i ω)) ms +
          ENNReal.ofReal ζ ≤ dInf unitLaws (ν a) ms}) ?_).trans
      (measure_iUnion_le_geometric zero_le_one hρ0 fun k ↦ ?_)
    · rintro ω ⟨N, huN, hlt⟩
      have hN : n ℓ ≤ N := by exact_mod_cast huN
      refine Set.mem_iUnion.mpr ⟨N - n ℓ, ?_⟩
      rw [Set.mem_ofPred_eq, hceil, show n ℓ + (N - n ℓ) = N by omega]
      rw [hda] at hlt
      exact add_ofReal_le_of_lt_ofReal_toReal_sub hζ0.le hd_ne hlt
    · refine (kinf_lower_deviation (hν.1 a) (iIndepFun_stack hindep a) (hlaw a) hms0 hms1 hζ0
        (N := ⌈(n ℓ : ℝ)⌉₊ + k) (by rw [hceil]; omega)).trans_eq ?_
      rw [one_mul]
  -- Step 1: the event `𝒦_inf(ν̂_(a,n), m⋆) > d_a + ζ'_ℓ`, Lemma `lem:upperdev`
  set ng := ⌈8 / (ζ * (1 - Real.exp (-(ζ / 4))) * (1 - ms))⌉₊ + 1 with hng
  have hU : P {ω | (fun c k ↦ X c k ω) ∈ EvA.highDiv a ms (ENNReal.ofReal (da + ζ)) (n ℓ)} ≤
      ENNReal.ofReal ((ng : ℝ) * Real.exp (-(ρ * (n ℓ : ℝ))) / (1 - Real.exp (-ρ))) := by
    refine (measure_mono (t := ⋃ k : ℕ, {ω | dInf unitLaws (ν a) ms + ENNReal.ofReal ζ ≤
        dInf unitLaws (((⌈(n ℓ : ℝ)⌉₊ + k : ℕ) : ℝ≥0∞)⁻¹ •
          ∑ i ∈ Finset.range (⌈(n ℓ : ℝ)⌉₊ + k), Measure.dirac (X a i ω)) ms}) ?_).trans
      (measure_iUnion_le_geometric (Nat.cast_nonneg ng) hρ0 fun k ↦ ?_)
    · rintro ω ⟨m, hum, hlt⟩
      have hm : n ℓ ≤ m := by exact_mod_cast hum
      refine Set.mem_iUnion.mpr ⟨m - n ℓ, ?_⟩
      rw [Set.mem_ofPred_eq, hceil, show n ℓ + (m - n ℓ) = m by omega]
      refine le_of_lt (lt_of_eq_of_lt ?_ hlt)
      rw [ENNReal.ofReal_add hda0.le hζ0.le, hda, ENNReal.ofReal_toReal hd_ne]
    · exact kinf_upper_deviation (hν.1 a) (iIndepFun_stack hindep a) (hlaw a) hms0 hms1 hζ0
        (n := ⌈(n ℓ : ℝ)⌉₊ + k) (by rw [hceil]; omega)
  -- Steps 2–3: the sum is at most `p̄_dv(y)`
  have hden : 0 ≤ 1 - Real.exp (-ρ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ0.le))
  refine (measure_union_le _ _).trans ((add_le_add hL hU).trans ?_)
  rw [← ENNReal.ofReal_add (div_nonneg (by positivity) hden) (div_nonneg (by positivity) hden),
    one_mul]
  exact ENNReal.ofReal_le_ofReal (one_add_ceil_mul_exp_neg_div_le hda0 hms0 hms1 h16 hcu0 hu hζ
    hR hρ hadv hAdv hcdv hCdv)

end Incognita.P000
