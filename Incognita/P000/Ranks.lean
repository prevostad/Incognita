/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Counting
public import Incognita.BatchedBandits.HY.Ranks
public import Incognita.BatchedBandits.KInf
public import Incognita.P000.Tools

/-! # P000: the ranks of the upper bound when `x > 1`

Proof of the frozen statement `ranks_xsup` of [INC-P000, Lemma `lem:ranksA`] with exactly the
frozen type: each condition (R1)–(R3), (T1)–(T4) holds for every large index, by the eventual
bounds of `Incognita.BatchedBandits.HY.Ranks` (`Grid.eventually_ratio_le`,
`Grid.eventually_two_le_imedEnd_and_le_t_sub_imedEnd_of_tendsto`, `Grid.eventually_threshold_ge`,
`Grid.eventually_le_mul_logEnd_rpow`, `Grid.eventually_le_netSize`, `Grid.eventually_le_mul_logEnd`,
`Grid.eventually_add_mul_logEnd_le_netSize`), with `η_g > 0` from the tilts of Lemma `lem:theta`
(`Incognita.P000.exists_good_tilt`); the last claim from `Grid.logEnd_add_le_pow_mul`, as
`x_j ≤ 2x` for `j ≥ l_A - 3` by (R1).
-/

@[expose] public section

open Filter Incognita.BatchedBandits

namespace Incognita.P000

/-- [INC-P000, Lemma `lem:ranksA`] The rank `ℓ_A` exists (every condition (R1)–(R3) holds at every
large index: `x_ℓ → x < 2x`, `L_ℓ → ∞`, Step 2 for activation exponents `ϑ_ℓ → 0`, and the
threshold beats two batches ahead as `η_g > 0`); for every rank `l_A` with the property of `ℓ_A`,
`ℓ₁(ε, ε')` exists ((T1)–(T4) at every large index, as `β > 1`, `κ(m⋆ + ε) > 0`, `D_ε > 0`), and
`L_(k+i) ≤ (2x)^i L_k` for `k ≥ l_A - 4` (`Grid.logEnd_add_le_pow_mul`, `x_j ≤ 2x` for
`j ≥ l_A - 3`). The hypothesis `K ≥ 2` is used through (R2); `w₀ ≥ 0` and `γ_ℓ ∈ (0, 1/2]` are not
used, nor is the instance `IsMarkovKernel ν`. -/
@[nolint unusedArguments]
theorem ranks_xsup {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (_hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (_hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))) :
    -- `ℓ_A` exists
    (∃ lA : ℕ, 5 ≤ lA ∧ ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb))))) ∧
    -- `ℓ₁(ε, ε')` exists, and the last claim, for every rank `lA` with the property of `ℓ_A`
    ∀ lA : ℕ, 5 ≤ lA → (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb))))) →
      (∀ ε ∈ Set.Ioc (0 : ℝ) εb, ∀ ε' ∈ Set.Ioc (0 : ℝ) εb,
        0 < (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (ms - 2 * ε)).toReal - ε →
        ∃ l1 : ℕ, lA + 3 ≤ l1 ∧ ∀ ℓ' : ℕ, l1 ≤ ℓ' →
          -- (T1)
          1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
          -- (T2)
          2 * (2 * x) ^ 3 ≤ ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (ms - 2 * ε)).toReal - ε) * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
          -- (T3)
          2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
          w₀ * Real.log (1 / (1 - (ms + εb))) ≤
            ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
          -- (T4)
          (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
            g.netSize β (ℓ' + 1)) ∧
      ∀ k i : ℕ, lA - 4 ≤ k → Real.log (g.t (k + i)) ≤ (2 * x) ^ i * Real.log (g.t k) := by
  -- the instance: `m⋆ ∈ (0, 1)`, `Δ > 0`, `m₂ = m⋆ - Δ ≥ 0`
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by
    rw [hms]; rfl
  obtain ⟨⟨c₂, hc₂, hc₂Δ⟩, hΔle⟩ := hΔ
  have hΔ0 : 0 < Δ := hc₂Δ ▸ hc₂
  have hm₂0 : 0 ≤ ms - Δ := by
    rw [← hc₂Δ, hgap c₂]
    linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 c₂)).1]
  have hms1 : ms < 1 := hms ▸ hν.2
  -- the tilts (Lemma `lem:theta`): `c_(θ,c) > 0` and `ε_(θ,c) > 0`
  have htilt : ∀ c, 0 < Bandits.gap ν c → 0 < cθ c ∧ 0 < εθ c := fun c hc ↦
    have h := (exists_good_tilt (hν.1 c) (show ∫ x, x ∂(ν c) < ms by
      have := hgap c; simp only [id] at this; linarith) hms1).2 (θc c) (cθ c) (εθ c)
      (hθc c hc).1 (hθc c hc).2.1 (hθc c hc).2.2 (hcθ c) (hεθ c)
    ⟨h.1, h.2.1⟩
  have : Nonempty {c : α // 0 < Bandits.gap ν c} := ⟨⟨a, ha⟩⟩
  -- `ε̄ > 0`, `η_g > 0`
  have hεb0 : 0 < εb := by
    obtain ⟨c, hc⟩ := exists_eq_ciInf_of_finite (f := fun c : {c : α // 0 < Bandits.gap ν c} ↦
      εθ c)
    rw [hεb, ← hc]
    exact lt_min (lt_min (by positivity) (by linarith)) (htilt c c.property).2
  have hεbΔ : εb ≤ Δ / 5 := hεb ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hκb : 0 < Real.log (1 / (1 - (ms + εb))) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hηg0 : 0 < ηg := by
    obtain ⟨c, hc⟩ := exists_eq_ciInf_of_finite (f := fun c : {c : α // 0 < Bandits.gap ν c} ↦
      cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))
    rw [hηg, ← hc]
    exact lt_min (lt_min one_pos (div_pos (by linarith) (by linarith)))
      (div_pos (htilt c c.property).1 (by positivity))
  have hK1 : 1 ≤ Fintype.card α := by omega
  refine ⟨?_, fun lA hlA hprop ↦ ⟨fun ε hε ε' hε' hD ↦ ?_, fun k i hk ↦ ?_⟩⟩
  · -- `ℓ_A` exists: (R1)–(R3) hold at every large index
    have hR2 := (tendsto_sub_atTop_nat 1).eventually
      (g.eventually_two_le_imedEnd_and_le_t_sub_imedEnd_of_tendsto hx hg
        ((eventually_ge_atTop 1).mono fun ℓ hℓ ↦ (hθ ℓ hℓ).1.le) hθ₀ β (Fintype.card α))
    have hL1 : ∀ᶠ ℓ' in atTop, (1 : ℝ) ≤ g.logEnd (ℓ' - 1) :=
      (g.tendsto_logEnd_atTop.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 1
    have ht : ∀ᶠ ℓ' in atTop, Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp
        (g.strictMono.tendsto_atTop.comp (tendsto_sub_atTop_nat 1))).eventually_ge_atTop _
    have hR3 := g.eventually_threshold_ge (by linarith) hg hγ₀ hηg0
      (w₀ * Real.log (1 / (1 - (ms + εb))))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hR2.and (hL1.and (ht.and ((g.eventually_ratio_le hg
      (by linarith : x < 2 * x)).and (hR3.and (eventually_ge_atTop 1))))))
    refine ⟨N + 5, by omega, fun ℓ' hℓ' ↦ ?_⟩
    obtain ⟨⟨hs2, hslog, hts⟩, hl1, hte, hr, hr3, hℓ'1⟩ := hN ℓ' (by omega)
    rw [Nat.sub_add_cancel hℓ'1] at hslog hts
    set s := g.imedEnd θ (ℓ' - 1) with hs
    set U := g.netSize β ℓ' with hU
    have h4 : 4 ≤ Fintype.card α * (U + Fintype.card α) :=
      (Nat.mul_le_mul hK hK).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have hst : s < g.t ℓ' := Nat.lt_of_sub_pos ((by norm_num : 0 < 4).trans_le (h4.trans hts))
    have hKU : Fintype.card α * U ≤ g.t ℓ' :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right U _)).trans (hts.trans (Nat.sub_le _ _))
    refine ⟨⟨hl1, hte, hr⟩, ⟨hst, ?_, ?_, by exact_mod_cast hKU⟩, hr3⟩
    · rw [← Nat.cast_sub hst.le]
      exact_mod_cast hts
    · rw [show (2 : ℝ) * ((Fintype.card α : ℝ) - 1) = ((2 * (Fintype.card α - 1 : ℕ) : ℕ) : ℝ) by
        push_cast [hK1]; ring]
      exact_mod_cast hslog
  · -- `ℓ₁(ε, ε')` exists: (T1)–(T4) hold at every large index
    have hκε : 0 < Real.log (1 / (1 - (ms + ε))) := by
      have hms0 : 0 < ms := by
        have := hΔle a ha
        rw [hgap a] at this
        linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1]
      exact Real.log_pos (by rw [one_lt_div (by linarith [hε'.2, hε.2])]; linarith [hε.1])
    have hβ1 : 1 < β := by linarith
    have hmin : 0 < min ε ε' := lt_min hε.1 hε'.1
    have hT1 := (tendsto_sub_atTop_nat 2).eventually (g.eventually_le_mul_logEnd_rpow hβ1 hκε 1)
    have hT2 := (tendsto_sub_atTop_nat 1).eventually
      (g.eventually_le_mul_logEnd_rpow hβ1 hD (2 * (2 * x) ^ 3))
    have hT3 := (tendsto_sub_atTop_nat 2).eventually
      (g.eventually_le_netSize (by linarith : 0 < β) (2 * w₀ / min ε ε'))
    have hT3' := (tendsto_sub_atTop_nat 2).eventually (g.eventually_le_mul_logEnd
      (div_pos hε.1 hκb) (w₀ * Real.log (1 / (1 - (ms + εb)))))
    have hT4 := g.eventually_add_mul_logEnd_le_netSize hg hβ1
      (by positivity : 0 ≤ 8 * (2 * x) ^ 2 / ε' ^ 2) (Fintype.card α)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hT1.and (hT2.and (hT3.and (hT3'.and hT4))))
    refine ⟨max (lA + 3) N, le_max_left _ _, fun ℓ' hℓ' ↦ ?_⟩
    obtain ⟨h1, h2, h3, h3', h4⟩ := hN ℓ' (le_of_max_le_right hℓ')
    refine ⟨h1, h2, (div_le_iff₀' hmin).mp h3, ?_, ?_⟩
    · rwa [div_mul_eq_mul_div] at h3'
    · rwa [mul_div_right_comm]
  · -- the last claim: `L_(k+i) ≤ (2x)^i L_k`, as `x_j ≤ 2x` for `j > k ≥ l_A - 4` by (R1)
    exact g.logEnd_add_le_pow_mul (by omega) (by linarith)
      (fun j hj ↦ (hprop j (by omega)).1.2.2) i

end Incognita.P000
