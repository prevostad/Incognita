/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StackEventsXOne
public import Incognita.P000.BadEvents

/-! # P000, `lem:controlC`: the control lemmas when `x = 1`

Proof of the frozen statement `Incognita.Statements.P000.control_xone`
([INC-P000, Lemma `lem:controlC`]) with exactly the frozen type, following the paper's proof on
independent reward stacks (the stack of one arm is i.i.d., `iIndepFun_stack`):

* (a) Lemma `lem:hoeffding`(b) for each arm at `u = u_j`, a union bound over the arms, and
  `2ε² u_j = (1 + η₀) log t_j`;
* (b) Lemma `lem:single` (`Incognita.P000.single_gain`) for each count `n ∈ [1, u_j]` of `a⋆`, with
  the conditions of Lemma `lem:constC`(c) (`Incognita.P000.constants_xone`), and
  `(1 + 2η₀)(1 - 4δ) ≥ 1 + η₀`;
* (c) Lemma `lem:pair` (`Incognita.P000.pair_gain`) for each pair `1 ≤ n ≤ n' ≤ u_j`;
* (d) Lemma `lem:lowerdev` (`Incognita.P000.kinf_lower_deviation`) at `m⋆ - 2ε` for each `n`, and
  `∑_n n e^(-ρ n) ≤ 1/ρ²` (`Incognita.BatchedBandits.sum_Icc_mul_exp_neg_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.BatchedBandits Finset

open scoped ENNReal

namespace Incognita.P000

/-- [INC-P000, Lemma `lem:controlC`] In the setting of the appendix "Upper bound when `x = 1`",
on independent reward stacks with `X_(c,k) ∼ ν_c`, for `ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)`:
(a) `P(𝒟_j) ≤ 2K/(1 - e^(-2ε²)) t_j^(-(1+η₀))`; (b) `P(𝒱⋆_j) ≤ C₀ u_j³ t_j^(-(1+η₀))`;
(c) `P(𝒱^a_j) ≤ C₀ u_j⁴ t_j^(-(1+η₀))`; (d) for every `L`,
`C_ε ∑_(n=1)^(t_L) n P(𝒦_inf(ν̂_(a,n), m⋆ - 2ε) ≤ D'_ε) ≤ C_ε / r_ε²`.

Proof (the paper's): `u_j ≥ 1` by Lemma `lem:constC`(a) at `j` (from `j ≥ ℓ₀'(ε)`); (a) Lemma
`lem:hoeffding`(b) for each arm and a union bound; (b) Lemma `lem:single` for each count
`n ∈ [1, u_j]` and a union bound, with `κ(m₂ + ε) ≤ κ(m⋆ + ε₀)` and
`(1 + 2η₀)(1 - 4δ) ≥ 1 + η₀` (Lemma `lem:constC`(c)); (c) Lemma `lem:pair` for each pair
`1 ≤ n ≤ n' ≤ u_j`; (d) Lemma `lem:lowerdev` at `m⋆ - 2ε` (`D'_ε > 0` by Lemma `lem:constC`(b))
and `∑_n n e^(-r_ε n) ≤ 1/r_ε²`. The conditions `j ≥ ℓ_y(ε)`, `j ≥ ℓ_W`, `j ≥ ℓ_(1,0)(ε)`, `M_ε`,
the margins and `β` are not used. -/
@[nolint unusedArguments]
theorem control_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (_hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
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
    (hC0 : C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)))
    (hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Dp Ce R r : ℝ} (hDp : Dp = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    (hCe : Ce = Fintype.card α + 16 * yb * (Real.log (1 / (1 - (ms + ε))) + 1) /
      ((1 - δ) * ε ^ 2))
    (hR : R = Real.log (1 / (1 - (ms - 2 * ε))) - Real.log (1 - Real.exp (-(ε / 4))))
    (hr : r = ε ^ 2 / (2 * R ^ 2))
    {Me : ℕ} (_hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (_hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (_hlW : 2 ≤ lW)
    (_hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (_hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`, for the runs of HY on the space of trajectories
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
    (_hjl10 : l10 ≤ j) :
    -- (a)
    P {ω | (fun c k ↦ X c k ω) ∉ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))} ≤
      ENNReal.ofReal (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) *
        (g.t j : ℝ) ^ (-(1 + η₀))) ∧
    -- (b)
    P {ω | (fun c k ↦ X c k ω) ∈ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))} ≤
      ENNReal.ofReal (C0 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) ^ 3 *
        (g.t j : ℝ) ^ (-(1 + η₀))) ∧
    -- (c)
    P {ω | (fun c k ↦ X c k ω) ∈ Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))} ≤
      ENNReal.ofReal (C0 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) ^ 4 *
        (g.t j : ℝ) ^ (-(1 + η₀))) ∧
    -- (d)
    ∀ L : ℕ, ENNReal.ofReal Ce * ∑ n ∈ Finset.Icc 1 (g.t L), (n : ENNReal) *
        P {ω | LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (X a i ω))
          (ms - 2 * ε) ≤ ENNReal.ofReal Dp} ≤
      ENNReal.ofReal (Ce / r ^ 2) := by
  -- the constants (Lemma `lem:constC`)
  obtain ⟨hca, hcb, ⟨hε1, h2ε, -, hm₂ε0, hm₂ε, hmsε, hκ₂, hκ₁, hηr, hΦ, hΨ, hexp⟩,
      ⟨-, -, -, hη₀0, hδ0, hδ12, -⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ rfl hε hεε₀
  obtain ⟨⟨hu1, -⟩, -⟩ := hca j hj₀
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  have hmas : ∫ x, x ∂(ν as) = ms := by
    have h := hgap as
    rw [has] at h
    exact (sub_eq_zero.mp h.symm).symm
  set u := (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) with hu
  set t : ℝ := (g.t j : ℝ) with ht
  have hlogt0 : 0 < Real.log t := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 / δ ^ 2)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hj₀))
  have hlogt : 0 ≤ Real.log t := hlogt0.le
  have ht0 : 0 < t := lt_of_le_of_ne (Nat.cast_nonneg _) fun h ↦ by
    rw [← h, Real.log_zero] at hlogt0; exact lt_irrefl _ hlogt0
  have hκ₀ : 0 ≤ Real.log (1 / (1 - (ms + ε₀))) := hκ₁.trans' (hκ₂.trans' (Real.log_nonneg
    (by rw [le_div_iff₀ (by linarith)]; linarith)))
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  -- the gain of Lemmas `lem:single` and `lem:pair`: `e^(-(1+2η₀)(1-4δ) log t_j) ≤ t_j^(-(1+η₀))`
  set z := (1 - 4 * δ) * Real.log t with hz
  have hgain : Real.exp (-(1 + 2 * η₀) * z) ≤ t ^ (-(1 + η₀)) :=
    exp_neg_mul_le_rpow_neg ht0 (by
      rw [hz, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp hlogt)
  set E := Real.exp (-(1 + 2 * η₀) * z) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hnu : ∀ n : ℕ, (n : ℝ) ≤ u ↔ n ≤ ⌊u⌋₊ := fun n ↦ (Nat.le_floor_iff (by linarith)).symm
  have hfloor : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  -- the bound of one count `n ≤ u_j`: `(4 + 2κ(r)) e^(2(1+2η₀)) n² E ≤ C₀ u_j² E`
  have hterm : ∀ {μ : ℝ} {n : ℕ}, Real.log (1 / (1 - μ)) ≤ Real.log (1 / (1 - (ms + ε₀))) →
      (n : ℝ) ≤ u → (4 + 2 * Real.log (1 / (1 - μ))) * Real.exp (2 * (1 + 2 * η₀)) * n ^ 2 * E ≤
        C0 * u ^ 2 * E := fun hμ hn ↦ by
    rw [hC0]
    gcongr
  refine ⟨?_, ?_, ?_, fun L ↦ ?_⟩
  · -- (a): Lemma `lem:hoeffding`(b) for each arm at `u_j`, and a union bound
    have hq2 : 0 < 1 - Real.exp (-(2 * ε ^ 2)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -(2 * ε ^ 2) < 0 by nlinarith)]
    set F : α → Set Ω := fun c ↦ {ω | ∃ n : ℕ, u ≤ n ∧
      ε < |(∑ i ∈ Finset.range n, X c i ω) / n - ∫ x, x ∂(ν c)|} with hF
    refine (measure_mono (t := ⋃ c, F c) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    · intro ω hω
      simp only [Set.mem_ofPred_eq, EvA.accurate] at hω
      push Not at hω
      obtain ⟨c, n, -, hUn, hlt⟩ := hω
      exact Set.mem_iUnion.mpr ⟨c, n, by linarith, hlt⟩
    refine (sum_le_ofReal_mul_of_le (s := Finset.univ) (N := Fintype.card α) (by positivity)
      (by rw [Finset.card_univ]) fun c _ ↦
        (hoeffding (hν.1 c) (iIndepFun_stack hindep c) (hlaw c)).2 ε u hε
          (by linarith)).trans_eq ?_
    have hexp' : Real.exp (-(2 * ε ^ 2 * u)) = t ^ (-(1 + η₀)) := by
      rw [Real.rpow_def_of_pos ht0, hu]
      congr 1
      field_simp
    rw [hexp']
    congr 1
    ring
  · -- (b): Lemma `lem:single` for each count `n ∈ [1, u_j]` of `a⋆`
    set S : ℕ → Set Ω := fun n ↦ {ω | ENNReal.ofReal z ≤ n * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X as i ω)) (ms - Δ + ε)} with hS
    refine (measure_mono (t := ⋃ n ∈ Finset.Icc 1 ⌊u⌋₊, S n) ?_).trans
      ((measure_biUnion_finset_le _ _).trans ?_)
    · rintro ω ⟨n, hn1, hnu', hev⟩
      exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, (hnu n).1 hnu'⟩, hev⟩
    refine (sum_le_ofReal_mul_of_le (b := C0 * u ^ 2 * E) (N := u) (by positivity)
      (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hfloor) fun n hn ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have hn := Finset.mem_Icc.mp hn
      have hsg := single_gain (hν.1 as) (iIndepFun_stack hindep as) (hlaw as) (r := ms - Δ + ε)
        (η := η₀) hm₂ε0.le (by rw [hmas]; exact hm₂ε) hη₀0.le
        (by rw [hmas]; linarith) hn.1 z
      exact hsg.1.trans (ENNReal.ofReal_le_ofReal (hsg.2.trans
        (hterm (hκ₂.trans hκ₁) ((Nat.cast_le.mpr hn.2).trans hfloor))))
    · calc u * (C0 * u ^ 2 * E) = C0 * u ^ 3 * E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by positivity)
  · -- (c): Lemma `lem:pair` for each pair `1 ≤ n ≤ n' ≤ u_j`
    set S := (Finset.Icc 1 ⌊u⌋₊ ×ˢ Finset.Icc 1 ⌊u⌋₊).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2 with hS
    set T : ℕ × ℕ → Set Ω := fun p ↦ {ω | ENNReal.ofReal z ≤ p.1 * dInf unitLaws
        ((p.1 : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range p.1, Measure.dirac (X a i ω)) (ms + ε) ∧
      p.2 * (ms - 3 * ε) ≤ ∑ i ∈ Finset.range p.2, X a i ω} with hT
    refine (measure_mono (t := ⋃ p ∈ S, T p) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
    · rintro ω ⟨n, n', hn1, hnn', hn'u, hev, hmean⟩
      have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hn1.trans hnn'
      refine Set.mem_iUnion₂.mpr ⟨(n, n'), ?_, hev, ?_⟩
      · have := (hnu n').1 hn'u
        simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · rw [le_div_iff₀ hn'0] at hmean
        linarith
    have hcardS : (S.card : ℝ) ≤ u ^ 2 := by
      have : S.card ≤ ⌊u⌋₊ * ⌊u⌋₊ := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
      have : (S.card : ℝ) ≤ (⌊u⌋₊ * ⌊u⌋₊ : ℕ) := by exact_mod_cast this
      push_cast at this
      exact this.trans (by
        rw [sq]; exact mul_le_mul hfloor hfloor (Nat.cast_nonneg _) (by linarith))
    refine (sum_le_ofReal_mul_of_le (b := C0 * u ^ 2 * E) (N := u ^ 2) (by positivity) hcardS
      fun p hp ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hpg := pair_gain (hν.1 a) (iIndepFun_stack hindep a) (hlaw a) (q := ms - 3 * ε)
        (θ := θ) (η := η₀) (by linarith) hmsε hθ.1.le hη₀0.le hΦ
        (hΨ.trans_eq (by ring)) hp.1.1.1 hp.2 z
      exact hpg.1.trans (ENNReal.ofReal_le_ofReal (hpg.2.trans
        (hterm hκ₁ ((Nat.cast_le.mpr hp.1.1.2).trans hfloor))))
    · calc u ^ 2 * (C0 * u ^ 2 * E) = C0 * u ^ 4 * E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by positivity)
  · -- (d): Lemma `lem:lowerdev` at `m⋆ - 2ε` for each `n`, and `∑ n e^(-r n) ≤ 1/r²`
    have hDp0 : 0 < Dp := by rw [hDp]; linarith [hcb.1, hcb.2.1, hcb.2.2.1, sq_pos_of_pos hε]
    have hr0 : 0 < r := by rw [hr, hR]; exact deviation_rate_pos (by linarith) (by linarith) hε
    have hyb0 : 0 ≤ yb := by rw [hyb]; exact Real.iSup_nonneg fun ℓ ↦ sq_nonneg _
    have hCe0 : 0 ≤ Ce := by
      rw [hCe]
      have : 0 < 1 - δ := by linarith
      have : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      positivity
    have hP : ∀ n ∈ Finset.Icc 1 (g.t L), (n : ℝ≥0∞) *
        P {ω | dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X a i ω))
          (ms - 2 * ε) ≤ ENNReal.ofReal Dp} ≤
        ENNReal.ofReal (n * Real.exp (-(r * n))) := fun n hn ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine mul_le_mul_of_nonneg_left ((measure_mono fun ω hω ↦ ?_).trans
        ((kinf_lower_deviation (hν.1 a) (iIndepFun_stack hindep a) (hlaw a) (μ := ms - 2 * ε)
          (by linarith) (by linarith) hε (Finset.mem_Icc.mp hn).1).trans_eq ?_)) (by positivity)
      · simp only [Set.mem_ofPred_eq] at hω ⊢
        calc _ ≤ ENNReal.ofReal Dp + ENNReal.ofReal ε := add_le_add hω le_rfl
          _ = _ := by
            rw [← ENNReal.ofReal_add hDp0.le hε.le, hDp, sub_add_cancel,
              ENNReal.ofReal_toReal (dInf_unitLaws_ne_top (hν.1 a) (by linarith))]
      · rw [← hR, ← hr]
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hP).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm) (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul hCe0]
    rw [div_eq_mul_one_div]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCe0)
    exact sum_Icc_mul_exp_neg_le hr0 (g.t L)

end Incognita.P000
