/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BoundaryRegret
public import Incognita.P012.LastBatch
public import Incognita.P012.TwoFull

/-! # P012, Theorem `thm:fluct` and Corollary `cor:twofull`(i): the last batch is worth a
Bhattacharyya distance

Proofs of the frozen statements, each with exactly the type of `Incognita.Statements.P012.<name>`:

* `regret_limsup_bhattacharyya` [INC-P012, Theorem `thm:fluct`, the lower bound]:
  `last_batch_both_instances` with the tilt that replaces the law of the arm `b` by the midpoint of
  `θ_b` and `λ_b` (`exists_bhattacharyya_midpoint_tilt`), then a shift of one and two indices of
  the grid (`sq_le_mul_of_one_le_liminf`);
* `twoFull_regret_lower` [INC-P012, Corollary `cor:twofull`(i)]: two Bernoulli instances.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

/-- **The tilt of Theorem `thm:fluct`** [INC-P012, Theorem `thm:fluct`, Step 3]: `θ` with the law of
the arm `b` replaced by the midpoint `H` of `θ_b` and `λ_b`, for which `KL(H, θ_b)` and `KL(H, λ_b)`
are finite with sum `2 Ch_{1/2}(θ_b, λ_b)`. -/
lemma exists_bhattacharyya_midpoint_tilt {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ l : Kernel α ℝ} (hθ : ∀ c, θ c ∈ unitLaws) {b : α}
    (hl : l b ∈ unitLaws) (hkl : klDiv (θ b) (l b) ≠ ∞) :
    ∃ l0 : Kernel α ℝ, (∀ c, l0 c ∈ unitLaws) ∧ (∀ c ≠ b, l0 c = θ c) ∧
      klDiv (l0 b) (θ b) ≠ ∞ ∧ klDiv (l0 b) (l b) ≠ ∞ ∧
      klDiv (l0 b) (θ b) + klDiv (l0 b) (l b) = 2 * chernoffCoeff (1 / 2) (θ b) (l b) := by
  classical
  have := (hθ b).1
  have := hl.1
  have hP : θ b ≪ θ b + l b := Measure.AbsolutelyContinuous.rfl.add_right _
  have hQ : l b ≪ θ b + l b := Measure.AbsolutelyContinuous.rfl.add_right' _
  obtain ⟨⟨-, -, -, hH⟩, ⟨h1, h2, h3⟩, -⟩ := bhattacharyya_midpoint (hθ b) hl hkl
    (Measure.measurable_rnDeriv (θ b) (θ b + l b)) (Measure.measurable_rnDeriv (l b) (θ b + l b))
    (Measure.withDensity_rnDeriv_eq _ _ hP).symm (Measure.withDensity_rnDeriv_eq _ _ hQ).symm
    rfl rfl
  set H := (θ b + l b).withDensity fun y ↦ ((θ b).rnDeriv (θ b + l b) y *
    (l b).rnDeriv (θ b + l b) y) ^ (1 / 2 : ℝ) / ∫⁻ y, ((θ b).rnDeriv (θ b + l b) y *
      (l b).rnDeriv (θ b + l b) y) ^ (1 / 2 : ℝ) ∂(θ b + l b)
  refine ⟨Kernel.ofFunOfCountable (Function.update θ b H), fun c ↦ ?_, fun c hc ↦ ?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne c b with rfl | hc
    · have h : H ∈ unitLaws := ⟨hH, (klDiv_ne_top_iff.1 h1).1.ae_le (hθ c).2⟩
      simpa using h
    · simpa [Function.update_of_ne hc] using hθ c
  · simp [Function.update_of_ne hc]
  · simpa using h1
  · simpa using h2
  · simpa using h3

/-- **The shift of the indices** [INC-P012, Theorem `thm:fluct`, Step 4]. On a grid with ratio limit
`x > 0`, let `0 ≤ k ≤ v` and let `n` satisfy
`liminf_ℓ (n_{ℓ-1} v + (n_ℓ - n_{ℓ-1}) k) / log t_{ℓ+1} ≥ 1`. If `n_ℓ ≤ s log t_ℓ` for `ℓ` large,
then `x² ≤ s (v + (x - 1) k)`. -/
lemma sq_le_mul_of_one_le_liminf {K : ℕ} (g : Grid K) {x : ℝ} (hx : 0 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {n : ℕ → ℝ} {v k s : ℝ} (hk : 0 ≤ k) (hkv : k ≤ v)
    (h : 1 ≤ liminf (fun ℓ : ℕ ↦ ENNReal.ofReal (n (ℓ - 1) * v + (n ℓ - n (ℓ - 1)) * k) /
      ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) atTop)
    (hn : ∀ᶠ ℓ in atTop, n ℓ ≤ s * Real.log (g.t ℓ)) : x ^ 2 ≤ s * (v + (x - 1) * k) := by
  have h2 := (g.tendsto_log_t_add_two_div_log_t hg).inv₀ (by positivity)
  have h1 := ((Incognita.P011.tendsto_log_t_succ_div g hg).comp (tendsto_add_atTop_nat 1)).inv₀
    hx.ne'
  have hlim : Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal (s * ((v - k) *
      (Real.log (g.t (ℓ + 2)) / Real.log (g.t ℓ))⁻¹ +
        k * (Real.log (g.t (ℓ + 1 + 1)) / Real.log (g.t (ℓ + 1)))⁻¹))) atTop
      (𝓝 (ENNReal.ofReal (s * ((v - k) * (x ^ 2)⁻¹ + k * x⁻¹)))) :=
    ENNReal.tendsto_ofReal (((h2.const_mul (v - k)).add (h1.const_mul k)).const_mul s)
  have hle : 1 ≤ ENNReal.ofReal (s * ((v - k) * (x ^ 2)⁻¹ + k * x⁻¹)) := by
    rw [← hlim.liminf_eq]
    refine h.trans ((liminf_nat_add _ 1).ge.trans (liminf_le_liminf ?_))
    filter_upwards [hn, (tendsto_add_atTop_nat 1).eventually hn, eventually_ge_atTop 1]
      with ℓ hn0 hn1 hℓ
    have hL2 : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
    simp only [Nat.add_sub_cancel]
    rw [show ℓ + 1 + 1 = ℓ + 2 from rfl, ← ENNReal.ofReal_div_of_pos hL2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_div, inv_div, div_le_iff₀ hL2]
    calc n ℓ * v + (n (ℓ + 1) - n ℓ) * k = (v - k) * n ℓ + k * n (ℓ + 1) := by ring
      _ ≤ (v - k) * (s * Real.log (g.t ℓ)) + k * (s * Real.log (g.t (ℓ + 1))) := by
          have := sub_nonneg.2 hkv
          gcongr
      _ = _ := by field_simp
  rw [ENNReal.one_le_ofReal] at hle
  calc x ^ 2 = x ^ 2 * 1 := (mul_one _).symm
    _ ≤ x ^ 2 * (s * ((v - k) * (x ^ 2)⁻¹ + k * x⁻¹)) := by gcongr
    _ = _ := by
        field_simp
        ring

/-- [INC-P012, Theorem `thm:fluct`, the lower bound] Let `Θ` satisfy Assumption `ass:class`, let a
learner be batched on a grid with ratio limit `x > 1` and consistent at its batch ends on `Θ`, and
let `θ ∈ Θ`. If `λ ∈ Λ(θ)` differs from `θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`, then
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² Δ_b(θ) / (KL(θ_b, λ_b) + 2 (x - 1) Ch_{1/2}(θ_b, λ_b))`. -/
theorem regret_limsup_bhattacharyya {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
        (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
          Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b)) ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ c, Bandits.gap θ c *
            ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  set n : α → ℕ → ℝ := fun c ℓ ↦ ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit θ)) with hn_def
  have hn0 : ∀ c ℓ, 0 ≤ n c ℓ := fun c ℓ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  obtain ⟨a, ha⟩ := hΘ.2 θ hθ
  have hab := bestArm_eq_of_forall_gap_pos ha
  obtain ⟨hba, hkv, -⟩ := two_mul_chernoffCoeff_half_le_klDiv hΘ hx hθ hl hlb hlc hkl
  have hgap : 0 < gap θ b := ha b (hab ▸ hba)
  by_cases hlog : ∀ c, c ≠ bestArm θ → n c =O[atTop] fun ℓ : ℕ ↦ Real.log (g.t ℓ)
  swap
  · -- counts that are not logarithmic: the `limsup` is infinite
    push Not at hlog
    obtain ⟨c, hca, hlog⟩ := hlog
    refine le_top.trans_eq (ENNReal.eq_top_of_forall_nnreal_le fun r ↦
      le_limsup_of_frequently_le ?_ (by isBoundedDefault)).symm
    refine (frequently_lt_regret_div_log_t_of_not_isBigO g (ha c (hab ▸ hca)) hlog r).mono
      fun ℓ hℓ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hℓ.le
  -- a constant `c'` for every `ℓ ≥ 1`
  have hlog' : ∃ c' : ℝ, ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ c, c ≠ bestArm θ → n c ℓ ≤ c' * Real.log (g.t ℓ) := by
    have h : ∀ c, ∃ C : ℝ, c ≠ bestArm θ → ∀ ℓ, ‖n c (ℓ + 1)‖ ≤ C * ‖Real.log (g.t (ℓ + 1))‖ := by
      intro c
      by_cases hca : c = bestArm θ
      · exact ⟨0, fun h ↦ absurd hca h⟩
      · obtain ⟨C, hC⟩ := (Asymptotics.isBigO_nat_atTop_iff fun ℓ h0 ↦
          absurd h0 (g.logEnd_pos (ℓ := ℓ + 1) (by omega)).ne').1
            ((hlog c hca).comp_tendsto (tendsto_add_atTop_nat 1))
        exact ⟨C, fun _ ↦ hC⟩
    choose C hC using h
    refine ⟨∑ c, |C c|, fun ℓ hℓ c hca ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
    have h := hC c hca j
    rw [Real.norm_of_nonneg (hn0 _ _), Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun c ↦ |C c|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)))
        (Real.log_natCast_nonneg _))
  obtain ⟨c', hc'⟩ := hlog'
  -- the tilt, and the constants `v = KL(θ_b, λ_b)`, `k = 2 Ch_{1/2}(θ_b, λ_b)`
  obtain ⟨l0, hl0, hl0c, hl0θ, hl0l, hl0k⟩ :=
    exists_bhattacharyya_midpoint_tilt (hΘ.1 hθ).1 ((hΘ.1 hl.1.1).1 b) hkl
  have hfluct := last_batch_both_instances hΘ g hx hg alg hb hc θ hθ hc' hl
    (fun c ↦ by
      rcases eq_or_ne c b with rfl | h
      · exact hkl
      · simp [hlc c h])
    hl0 (hl0c _ hba.symm)
    (fun c ↦ by
      rcases eq_or_ne c b with rfl | h
      · exact hl0θ
      · simp [hl0c c h])
    (fun c ↦ by
      rcases eq_or_ne c b with rfl | h
      · exact hl0l
      · simp [hl0c c h, hlc c h])
  set v := (klDiv (θ b) (l b)).toReal with hv_def
  set k := chernoffCoeff (1 / 2) (θ b) (l b) with hk_def
  have hktop : k ≠ ∞ := fun h ↦ hkl (top_le_iff.1 (by simpa [h] using hkv))
  have hv : klDiv (θ b) (l b) = ENNReal.ofReal v := (ENNReal.ofReal_toReal hkl).symm
  have hk : 2 * k = ENNReal.ofReal (2 * k.toReal) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hktop, ENNReal.ofReal_ofNat]
  have hkvr : 2 * k.toReal ≤ v := by
    have h := ENNReal.toReal_mono hkl hkv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have hk0 : 0 ≤ k.toReal := ENNReal.toReal_nonneg
  have hv0 : 0 < v := by
    have := ((hΘ.1 hθ).1 b).1
    have := ((hΘ.1 hl.1.1).1 b).1
    exact ENNReal.toReal_pos (fun h ↦ hlb (klDiv_eq_zero_iff.1 h).symm) hkl
  have hmono : ∀ ℓ, n b (ℓ - 1) ≤ n b ℓ := fun ℓ ↦
    integral_mono (integrable_pullCount IT.measurable_action b _)
      (integrable_pullCount IT.measurable_action b _) fun ω ↦
        Nat.cast_le.2 (pullCount_mono _ (g.strictMono.monotone (Nat.sub_le ℓ 1)) ω)
  -- only the arm `b` contributes
  have hliminf : 1 ≤ liminf (fun ℓ : ℕ ↦ ENNReal.ofReal (n b (ℓ - 1) * v +
      (n b ℓ - n b (ℓ - 1)) * (2 * k.toReal)) / ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) atTop := by
    refine hfluct.trans_eq (liminf_congr (Eventually.of_forall fun ℓ ↦ ?_))
    rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hl0c c hcb, hlc c hcb])
      (by simp), hl0k, hv, hk, integral_sub (integrable_pullCount IT.measurable_action b _)
        (integrable_pullCount IT.measurable_action b _), ← ENNReal.ofReal_mul (hn0 _ _),
      ← ENNReal.ofReal_mul (sub_nonneg.2 (hmono ℓ)), ← ENNReal.ofReal_add
        (mul_nonneg (hn0 _ _) hv0.le) (mul_nonneg (sub_nonneg.2 (hmono ℓ)) (by positivity))]
  have hden : 0 < v + 2 * (x - 1) * k.toReal := by
    have : 0 ≤ 2 * (x - 1) * k.toReal := mul_nonneg (by linarith) hk0
    linarith
  rw [hv, ← ENNReal.ofReal_toReal hktop, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add hv0.le (mul_nonneg (by linarith) hk0), ← ENNReal.ofReal_div_of_pos hden]
  -- every `r` above the `limsup` is above the bound
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨r', hr', hrr'⟩ := exists_between hr
  refine lt_of_le_of_lt ?_ hrr'
  have hr'top : r' ≠ ∞ := (hrr'.trans_le le_top).ne
  have hev := eventually_lt_of_limsup_lt hr' (by isBoundedDefault)
  have hbound := sq_le_mul_of_one_le_liminf g (by linarith) hg (n := n b)
    (s := r'.toReal / gap θ b) (by positivity) hkvr hliminf ?_
  · rw [← ENNReal.ofReal_toReal hr'top]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hden).2 ?_)
    calc x ^ 2 * gap θ b
        ≤ r'.toReal / gap θ b * (v + (x - 1) * (2 * k.toReal)) * gap θ b := by gcongr
      _ = _ := by
          field_simp
  · filter_upwards [hev, eventually_ge_atTop 1] with ℓ hℓ hℓ1
    have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ1
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hr'top).1 hℓ.le
    rw [div_le_iff₀ hL] at h1
    have h2 : gap θ b * n b ℓ ≤ ∑ c, gap θ c * n c ℓ :=
      Finset.single_le_sum (f := fun c ↦ gap θ c * n c ℓ)
        (fun c _ ↦ mul_nonneg gap_nonneg (hn0 c ℓ)) (Finset.mem_univ b)
    rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
    linarith

/-- [INC-P012, Corollary `cor:twofull`(i)] Let `0 < q < 1/2 < r < 1`. On every grid with ratio limit
`x > 1`, every learner batched on the grid and consistent at its batch ends on `Θ_{q,r}` has
`limsup_ℓ R_{θ^q}(t_ℓ) / log t_ℓ ≥ x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh_{q,r}) > x C(θ^q)`. -/
theorem twoFull_regret_lower {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Bh : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit Bool ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ) :
    ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance q) b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg
                (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q)))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) <
      ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) := by
  obtain ⟨hS, hC, -⟩ := twoFull_constants hq hq2 hr2 hr hΘ hBh rfl
  obtain ⟨-, hconf, hne, hqr, hrq⟩ := twoFull_setting hq hq2 hr2 hr
  rw [← hΘ] at hconf
  have hmem : twoArmInstance q ∈ Θ := hΘ ▸ Or.inl rfl
  have hkl : klDiv (twoArmInstance q false) (twoArmInstance r false) = LMLExplore.klBer q r := by
    simp [klDiv_twoArmInstance]
  have hklt : klDiv (twoArmInstance q false) (twoArmInstance r false) ≠ ∞ :=
    klDiv_twoArmInstance_ne_top q (by linarith) hr false
  have hoth (a : Bool) (ha : a ≠ false) : twoArmInstance r a = twoArmInstance q a := by
    obtain rfl : a = true := by simpa using ha
    exact twoArmInstance_true _ _
  have hgap : gap (twoArmInstance q) false = 1 / 2 - q := by
    rw [gap_twoArmInstance, max_eq_left hq2.le]
    simp
  have h1 := regret_limsup_bhattacharyya hS g hx hg alg hb hc _ hmem hconf hne hoth hklt
  have h2 := ((two_mul_chernoffCoeff_half_le_klDiv hS hx hmem hconf hne hoth hklt).2.2.2
    hqr hrq).2
  rw [hgap, hkl, ← hBh] at h1 h2
  refine ⟨h1, ?_⟩
  rwa [hC, ← mul_div_assoc, ← ENNReal.ofReal_mul (by linarith)]

end Incognita.P012
