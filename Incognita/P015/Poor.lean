/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Service

/-! # P015, `lem:poor`: poorly sampled arms

Proof of the frozen statement `Incognita.Statements.P015.poorly_sampled` [INC-P015, Lemma
`lem:poor`]. An arm with fewer than `(log t_ℓ)^{3/2} / Δ_c²` pulls at `t_ℓ` did not fill its nets,
because of evidence against it or because the gap is small (`NAP.natCast_lt_net_iff`).

* `log_lt_of_poor`: the logarithm of the count of a poorly sampled arm.
* `tendsto_poor_error`: the error `(log 2 + 3/2 log log t_ℓ) / log t_ℓ` tends to `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

section Lemmas

/-- The logarithm of a positive count `N < L^{3/2} / Δ²`. -/
lemma log_lt_of_poor {N L Δ : ℝ} (hN : 0 < N) (hL : 0 < L) (hΔ : 0 < Δ)
    (h : N < L ^ (3 / 2 : ℝ) / Δ ^ 2) :
    Real.log N < 3 / 2 * Real.log L + Real.log (1 / Δ ^ 2) := by
  have h1 := Real.log_lt_log hN h
  rwa [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_rpow hL] at h1

/-- The error of Lemma `lem:poor`, `(log 2 + 3/2 log log t_ℓ) / log t_ℓ`, tends to `0`. -/
lemma tendsto_poor_error {K : ℕ} (g : Grid K) :
    Tendsto (fun ℓ ↦ (Real.log 2 + 3 / 2 * Real.log (Real.log (g.t ℓ))) / Real.log (g.t ℓ)) atTop
      (𝓝 0) := by
  have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    g.tendsto_logEnd_atTop).const_mul (3 / 2)
  have h2 := (g.tendsto_logEnd_atTop.const_div_atTop (Real.log 2)).add h1
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun ℓ ↦ ?_
  simp only [Function.comp_apply, id_eq, Grid.logEnd]
  ring

end Lemmas

/-- [INC-P015, Lemma `lem:poor`] Poorly sampled arms. -/
theorem poorly_sampled {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        ∀ i, (pullCount IT.action i (g.t ℓ) ω' : ℝ) <
            Real.log (g.t ℓ) ^ (3 / 2 : ℝ) / ((⨆ i, μ i) - μ c) ^ 2 →
          (i = NAP.leader e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') →
            Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤ Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2)) ∧
          (1 + w / 4) * x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
            NAP.evidence g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') i +
              b * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) ∧
          (1 / 2 - w' / 8) * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
            NAP.evidence g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') i +
              1 / 2 * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) := by
  obtain ⟨k₀, hk₀, hserved⟩ := exists_served (α := α) hx hg b' w'
  have hε := tendsto_poor_error g
  set ε : ℕ → ℝ := fun ℓ ↦
    (Real.log 2 + 3 / 2 * Real.log (Real.log (g.t ℓ))) / Real.log (g.t ℓ) with hεdef
  -- the ratio in the first net is the one of the previous rank
  have hδ : Tendsto (fun ℓ ↦ 2 * |g.ratio (ℓ - 1) * (1 - ε ℓ) - x| + (1 + |b|) * |ε ℓ|) atTop
      (𝓝 0) := by
    have h1 := (((hg.comp (tendsto_sub_atTop_nat 1)).mul (hε.const_sub 1)).sub_const x).abs
    simpa using (h1.const_mul 2).add (hε.abs.const_mul (1 + |b|))
  obtain ⟨ℓ₁, hℓ₁⟩ := eventually_atTop.1 (g.tendsto_logEnd_atTop.eventually_ge_atTop 1)
  refine ⟨_, hδ, max (k₀ + 1) ℓ₁, fun ℓ hℓ e β ω hs hb hw hb' hw' μ hμ c hc ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hb' hw' ⊢
  have hk : 1 ≤ k := by omega
  have hL1 : 1 ≤ Real.log (g.t (k + 1)) := hℓ₁ _ (le_of_max_le_right hℓ)
  have hw'0 : 0 < w' := hw' ▸ hs.margin_pos k hk
  have hw'1 : w' ≤ 1 := hw' ▸ hs.margin_le_one k hk
  have hw0 : 0 < w := hw ▸ hs.margin_pos (k + 1) (by omega)
  have hww : w ≤ w' := hw ▸ hw' ▸ hs.margin_anti k (k + 1) hk k.le_succ
  have hbb : b' ≤ b := hb ▸ hb' ▸ hs.degree_mono k (k + 1) hk k.le_succ
  have hbx : (1 + w) * x ≤ b := hb ▸ hw ▸ hs.mul_le (by linarith) (by omega)
  have hb'0 : 0 < b' := lt_of_lt_of_le (mul_pos (by linarith) (by linarith))
    (hb' ▸ hw' ▸ hs.mul_le (by linarith) hk)
  have hb0 : 0 < b := hb'0.trans_le hbb
  have hx1 := g.one_le_ratio k
  have hT : (0 : ℝ) < g.t (k + 1) := g.t_pos (by omega)
  have hΔ : 0 < (⨆ i, μ i) - μ c := sub_pos.2 hc
  have hΔ1 : (⨆ i, μ i) - μ c ≤ 1 := by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]
  have hD : 0 ≤ Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) :=
    Real.log_nonneg (one_le_one_div (by positivity) (pow_le_one₀ hΔ.le hΔ1))
  have hlogT : Real.log (g.t (k + 1) / 2) = Real.log (g.t (k + 1)) - Real.log 2 :=
    Real.log_div hT.ne' two_ne_zero
  have hεL : ε (k + 1) * Real.log (g.t (k + 1)) =
      Real.log 2 + 3 / 2 * Real.log (Real.log (g.t (k + 1))) := div_mul_cancel₀ _ (by linarith)
  have hLL := Real.log_nonneg hL1
  have h2 := Real.log_pos one_lt_two
  have hs2 : 0 ≤ Real.log (g.t (k + 1)) - Real.log 2 :=
    sub_nonneg.2 (g.log_two_le_logEnd (by omega))
  rw [abs_of_pos hb0]
  have hε0 : 0 ≤ ε (k + 1) := div_nonneg (by linarith) (by linarith)
  rw [abs_of_nonneg hε0]
  have habs := neg_abs_le (g.ratio k * (1 - ε (k + 1)) - x)
  have habs0 := abs_nonneg (g.ratio k * (1 - ε (k + 1)) - x)
  set D := Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2)
  set L := Real.log (g.t (k + 1))
  set y := |g.ratio k * (1 - ε (k + 1)) - x|
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
    (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic]
    with ω' hrun i hi
  change (i = NAP.leader e g k (IT.hist (g.t k) ω') → _) ∧
    _ ≤ NAP.evidence g k (IT.hist (g.t k) ω') i + _ ∧
    _ ≤ NAP.evidence g k (IT.hist (g.t k) ω') i + _
  obtain ⟨hserve, hlead⟩ := hserved k (by omega) e β ω hs hb' hw' ω' hrun
  have hI := evidence_nonneg g k (IT.hist (g.t k) ω') i
  have hyL := mul_nonneg habs0 (by linarith : 0 ≤ L)
  have hbε := mul_nonneg hb0.le (mul_nonneg hε0 (by linarith : 0 ≤ L))
  have hεL0 := mul_nonneg hε0 (by linarith : 0 ≤ L)
  -- item (i)
  have hfirst : i = NAP.leader e g k (IT.hist (g.t k) ω') → L - ε (k + 1) * L ≤ D := fun h ↦ by
    rw [← h] at hlead
    have h3 := (Real.log_le_log (by positivity) hlead).trans_lt
      (log_lt_of_poor (by linarith) (by linarith) hΔ hi)
    linarith
  refine ⟨fun h ↦ by linarith [hfirst h], ?_⟩
  rcases eq_or_ne i (NAP.leader e g k (IT.hist (g.t k) ω')) with h | h
  · have h3 := hfirst h
    constructor
    · have h4 := mul_le_mul_of_nonneg_left h3 hb0.le
      have h5 : (1 + w / 4) * x * L ≤ b * L := by gcongr; nlinarith
      linarith
    · nlinarith
  · -- both nets are at most the count
    have htgt := (hserve i h).1
    have hN : (0 : ℝ) < pullCount IT.action i (g.t (k + 1)) ω' :=
      (target_pos e g k _ i b' w' _).trans_le htgt
    have hlogN : _ < 3 / 2 * Real.log L + D := log_lt_of_poor hN (by linarith) hΔ hi
    have hN1 : 1 ≤ pullCount IT.action i (g.t (k + 1)) ω' := by exact_mod_cast hN
    have h3 := not_lt.1 (mt (NAP.natCast_lt_net_iff g k _ i _ _ hb'0 hN1).2
      (not_lt.2 (((le_max_left _ _).trans (le_max_left _ _)).trans htgt)))
    have h4 := not_lt.1 (mt (NAP.natCast_lt_net_iff g k _ i _ _ one_half_pos hN1).2
      (not_lt.2 (((le_max_left _ _).trans (le_max_right _ _)).trans htgt)))
    rw [hlogT] at h3 h4
    constructor
    · have h5 := mul_le_mul_of_nonneg_left hlogN.le hb'0.le
      have h6 := mul_le_mul_of_nonneg_right hbb (by linarith : 0 ≤ 3 / 2 * Real.log L + D)
      have h7 : (1 + w / 4) * (g.ratio k * (1 - ε (k + 1)) * L) ≤
          (1 + w' / 4) * g.ratio k * (L - Real.log 2) := by
        have h8 : (1 + w / 4) * (g.ratio k * (L - Real.log 2)) ≤
            (1 + w' / 4) * (g.ratio k * (L - Real.log 2)) := by gcongr
        have h9 : (1 + w / 4) * (g.ratio k * ((1 - ε (k + 1)) * L)) ≤
            (1 + w / 4) * (g.ratio k * (L - Real.log 2)) := by gcongr; linarith
        linarith
      have h8 : (1 + w / 4) * ((x - y) * L) ≤ (1 + w / 4) * (g.ratio k * (1 - ε (k + 1)) * L) := by
        gcongr
        linarith
      have h9 : b * (3 / 2 * Real.log L) ≤ b * (ε (k + 1) * L) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0.le
      nlinarith
    · nlinarith

end Incognita.P015
