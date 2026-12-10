/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Ranks
public import Incognita.P000.BadEvents

/-! # P000, `lem:sumsA`: the two summable costs when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.summable_costs_xsup`
([INC-P000, Lemma `lem:sumsA`]) with exactly the frozen type, following the paper: the bounds of
Lemma `lem:probasA` on the reward stacks (`Incognita.P000.bad_events_xsup`), term by term, then
the sums of Lemma `lem:sums` already written for the run (`Grid.sum_netSize_mul_le` for (a),
`Grid.sum_batch_mul_le` for (b)), with the growth `L_(i+1) ≤ (2x)³ L_(i-2)` of
Lemma `lem:ranksA` from (R1) (`Grid.logEnd_add_le_pow_mul`) and
`S_ε ≥ 2 (2x)³ y - ε² y^β` (the supremum is finite since `β ≥ 2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.BatchedBandits Finset

open scoped ENNReal

namespace Incognita.P000

/-- [INC-P000, Lemma `lem:sumsA`] In the setting of the appendix "Upper bound when `x > 1`", on
independent reward stacks, for `ε ∈ (0, ε̄]`: `S_ε < ∞`;
(a) `∑_(k ≥ ℓ_A) U_(k+2) (P(𝒱_k) + P(Π_k)) ≤ (1 + K) C_η σ_(5β)(η_g)` (events at accuracies
`ε_k ∈ (0, ε̄]`); (b) `∑_(i ≥ ℓ_A) B_(i+1) P(ℱ_i(ε)) ≤ c_A(ε) e^(S_ε) + (1 + K) C_η σ_(4β)(η_g)`.

Proof (the paper's). `S_ε ≤ A + A²/(4ε²)` with `A = 2(2x)³`, as `y^β ≥ y²` for `y ≥ 1`.
`η_g > 0`, as the `c_(θ,c)` of Lemma `lem:theta` are positive. (a) Lemma `lem:probasA`(b) at
`ε_k` gives `P(𝒱_k) + P(Π_k) ≤ (1 + K) C_η U_k⁴ t_(k+1)^(-(1+η_g))`, summed by
`Grid.sum_netSize_mul_le`. (b) `P(ℱ_i) ≤ P(𝒜_(i-1)ᶜ) + P(𝒜_iᶜ) + P(𝒱_i) + P(Π_i)`, Lemma
`lem:probasA`(a) with `U_(i-1), U_i ≥ L_(i-2)^β`, (b), and `Grid.sum_batch_mul_le` with
`L_(i+1) ≤ (2x)³ L_(i-2)` from (R1). -/
theorem summable_costs_xsup {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg Cη : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    (hCη : Cη = (4 + 2 * Real.log (1 / (1 - (ms + εb)))) * Real.exp (2 * (1 + 2 * ηg)))
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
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
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb)
    {SE : ℝ} (hSE : SE = ⨆ y : Set.Ici (0 : ℝ), (2 * (2 * x) ^ 3 * (y : ℝ) - ε ^ 2 * (y : ℝ) ^ β)) :
    -- `S_ε < ∞`
    BddAbove (Set.range fun y : Set.Ici (0 : ℝ) ↦ 2 * (2 * x) ^ 3 * (y : ℝ) - ε ^ 2 * (y : ℝ) ^ β) ∧
    -- (a)
    (∀ εs : ℕ → ℝ, (∀ k, 0 < εs k ∧ εs k ≤ εb) → ∀ L : ℕ,
      ∑ k ∈ Finset.Ico lA L, (g.netSize β (k + 2) : ENNReal) *
          (P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.rejectedOpt as
              (ms - Δ + εs k) (z k) (g.netSize β k)} +
            P {ω | (fun c j ↦ X c j ω) ∈
              Incognita.BatchedBandits.EvA.climbs ν ms (εs k) (z k) (g.netSize β k)}) ≤
        ENNReal.ofReal ((1 + Fintype.card α) * Cη *
          (2 / ηg * Real.exp (ηg / 2) * (2 * (5 * β) / (Real.exp 1 * ηg)) ^ (5 * β)))) ∧
    -- (b)
    ∀ L : ℕ,
      ∑ i ∈ Finset.Ico lA L, ((g.t (i + 1) - g.t i : ℕ) : ENNReal) *
          P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.fail ν as ms (ms - Δ) ε
            (fun k ↦ (g.netSize β k : ℝ)) z i} ≤
        ENNReal.ofReal (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) * Real.exp SE +
          (1 + Fintype.card α) * Cη *
            (2 / ηg * Real.exp (ηg / 2) * (2 * (4 * β) / (Real.exp 1 * ηg)) ^ (4 * β))) := by
  -- the constants
  have hms1 : ms < 1 := hms ▸ hν.2
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  obtain ⟨c₂, hc₂, hΔc₂⟩ := hΔ.1
  have hΔ0 : 0 < Δ := hΔc₂ ▸ hc₂
  have hm₂0 : 0 ≤ ms - Δ := by
    rw [← hΔc₂, hgap c₂]
    linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 c₂)).1]
  have hεbΔ : εb ≤ Δ / 5 := hεb ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεb0 : 0 < εb := hε.trans_le hεb_le
  have hκb : 0 < Real.log (1 / (1 - (ms + εb))) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hCη0 : 0 ≤ Cη := by rw [hCη]; positivity
  -- `η_g > 0`: the tilts of Lemma `lem:theta` have `c_(θ,c) > 0`
  have hηg0 : 0 < ηg := by
    have : Nonempty {c : α // 0 < Bandits.gap ν c} := ⟨⟨a, ha⟩⟩
    obtain ⟨c₀, hc₀⟩ := exists_eq_ciInf_of_finite
      (f := fun c : {c : α // 0 < Bandits.gap ν c} ↦ cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))
    have hcθ0 : 0 < cθ c₀ := by
      have hm : ∫ x, x ∂(ν c₀) < ms := by
        have := hgap c₀; simp only [id] at this; linarith [c₀.property]
      exact ((exists_good_tilt (hν.1 c₀) hm hms1).2 (θc c₀) (cθ c₀) (εθ c₀)
        (hθc c₀ c₀.property).1 (hθc c₀ c₀.property).2.1 (hθc c₀ c₀.property).2.2 (hcθ c₀)
        (hεθ c₀)).1
    rw [hηg, ← hc₀]
    exact lt_min (lt_min one_pos (div_pos (by linarith) (by linarith))) (by positivity)
  set C := (1 + (Fintype.card α : ℝ)) * Cη with hC
  have hC0 : 0 ≤ C := by positivity
  -- Lemma `lem:probasA`(b) at a rank `k ≥ ℓ_A`, for every accuracy
  have hVP : ∀ ε' : ℝ, 0 < ε' → ε' ≤ εb → ∀ k, lA ≤ k →
      P {ω | (fun c j ↦ X c j ω) ∈ EvA.rejectedOpt as (ms - Δ + ε') (z k) (g.netSize β k)} ≤
        ENNReal.ofReal (Cη * (g.netSize β k : ℝ) ^ 3 * (g.t (k + 1) : ℝ) ^ (-(1 + ηg))) ∧
      P {ω | (fun c j ↦ X c j ω) ∈ EvA.climbs ν ms ε' (z k) (g.netSize β k)} ≤
        ENNReal.ofReal (Fintype.card α * Cη * (g.netSize β k : ℝ) ^ 4 *
          (g.t (k + 1) : ℝ) ^ (-(1 + ηg))) := fun ε' hε' hε'b k hk ↦
    (bad_events_xsup hK g hx hg hw₀ hβ hθ hγ hθ₀ hγ₀ ν hν has ha hms hΔ
      hθc hcθ hεθ hεb hηg hCη z hz P X hindep hlaw hε' hε'b rfl rfl rfl).2.1 lA hlA5 hlA k hk
  -- the real bound `v_k` of `P(𝒱_k) + P(Π_k)`
  set v : ℕ → ℝ := fun k ↦ Cη * (g.netSize β k : ℝ) ^ 3 * (g.t (k + 1) : ℝ) ^ (-(1 + ηg)) +
    Fintype.card α * Cη * (g.netSize β k : ℝ) ^ 4 * (g.t (k + 1) : ℝ) ^ (-(1 + ηg)) with hv
  have hv0 : ∀ k, 0 ≤ v k := fun k ↦ by
    have := Real.rpow_nonneg (Nat.cast_nonneg (g.t (k + 1))) (-(1 + ηg))
    positivity
  have hvC : ∀ k, v k ≤ C * (g.netSize β k : ℝ) ^ 4 * (g.t (k + 1) : ℝ) ^ (-(1 + ηg)) := by
    intro k
    have hU1 : (1 : ℝ) ≤ g.netSize β k := by exact_mod_cast g.one_le_netSize β k
    have hU34 : (g.netSize β k : ℝ) ^ 3 ≤ (g.netSize β k : ℝ) ^ 4 :=
      pow_le_pow_right₀ hU1 (by norm_num)
    have hT := Real.rpow_nonneg (Nat.cast_nonneg (g.t (k + 1))) (-(1 + ηg))
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU34 hCη0) hT
    rw [hv, hC]
    nlinarith
  -- `S_ε < ∞`
  have hbdd : BddAbove (Set.range fun y : Set.Ici (0 : ℝ) ↦
      2 * (2 * x) ^ 3 * (y : ℝ) - ε ^ 2 * (y : ℝ) ^ β) := by
    set A := 2 * (2 * x) ^ 3 with hA
    have hA0 : 0 ≤ A := by
      have : 0 ≤ x := by linarith
      rw [hA]
      positivity
    refine ⟨A + A ^ 2 / (4 * ε ^ 2), ?_⟩
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    simp only
    have hy0 : 0 ≤ y := hy
    have hq : 0 ≤ A ^ 2 / (4 * ε ^ 2) := by positivity
    rcases le_or_gt y 1 with hy1 | hy1
    · have : 0 ≤ ε ^ 2 * y ^ β := by positivity
      nlinarith
    · have hyβ : y ^ (2 : ℝ) ≤ y ^ β := Real.rpow_le_rpow_of_exponent_le hy1.le hβ
      rw [Real.rpow_two] at hyβ
      have h2 : A * y - ε ^ 2 * y ^ 2 ≤ A ^ 2 / (4 * ε ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * ε ^ 2 * y - A)]
      nlinarith
  have hS : ∀ y : ℝ, 0 ≤ y → 2 * (2 * x) ^ 3 * y - ε ^ 2 * y ^ β ≤ SE := fun y hy ↦
    hSE ▸ le_ciSup hbdd (⟨y, hy⟩ : Set.Ici (0 : ℝ))
  refine ⟨hbdd, fun εs hεs L ↦ ?_, fun L ↦ ?_⟩
  · -- (a): Lemma `lem:probasA`(b) and the sum `Grid.sum_netSize_mul_le`
    have key := g.sum_netSize_mul_le (by linarith) hηg0 hC0 hv0 (k₀ := lA) (L := L)
      (by omega) fun k _ ↦ hvC k
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal key)
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hv0 k)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := hVP (εs k) (hεs k).1 (hεs k).2 k (Finset.mem_Ico.mp hk).1
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hv,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
  · -- (b): Lemma `lem:probasA`(a), (b) and the sum `Grid.sum_batch_mul_le`
    have hD : 0 < 1 - Real.exp (-(2 * ε ^ 2)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -(2 * ε ^ 2) < 0 by nlinarith)]
    set cA := 2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) with hcA
    have hcA0 : 0 ≤ cA := by positivity
    set aa : ℕ → ℝ := fun i ↦ cA * Real.exp (-(ε ^ 2 * g.netSize β (i - 1))) +
      cA * Real.exp (-(ε ^ 2 * g.netSize β i)) with haa
    have haa0 : ∀ i, 0 ≤ aa i := fun i ↦ by positivity
    -- `U_j ≥ L_(i-2)^β` for `j ≥ i - 1`
    have hUj : ∀ i j, 3 ≤ i → i - 1 ≤ j →
        Real.exp (-(ε ^ 2 * g.netSize β j)) ≤ Real.exp (-(ε ^ 2 * g.logEnd (i - 2) ^ β)) := by
      intro i j hi hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Real.exp_le_exp, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [g.netSize_succ β (by omega)]
      refine le_trans ?_ (Nat.le_ceil _)
      exact Real.rpow_le_rpow (g.logEnd_nonneg _) (g.logEnd_monotone (by omega)) (by linarith)
    have hxp : ∀ i ∈ Finset.Ico lA L, g.logEnd (i + 1) ≤ (2 * x) ^ 3 * g.logEnd (i - 2) := by
      intro i hi
      have hi := (Finset.mem_Ico.mp hi).1
      have h := g.logEnd_add_le_pow_mul (k := i - 2) (by omega) (by linarith)
        (fun j hj ↦ (hlA j (by omega)).1.2.2) 3
      rwa [show i - 2 + 3 = i + 1 by omega] at h
    have key := g.sum_batch_mul_le (c := 2 * cA) (by linarith) hηg0 hC0 (by positivity)
      (a := aa) (v := v) (k₀ := lA) (L := L) (by omega)
      (fun i hi ↦ by
        have hi := (Finset.mem_Ico.mp hi).1
        have h1 := hUj i (i - 1) (by omega) le_rfl
        have h2 := hUj i i (by omega) (by omega)
        rw [haa]
        nlinarith)
      (fun i _ ↦ hvC i) hxp hS
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (key.trans_eq (by rw [hcA, hC]; ring)))
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr (by
      exact_mod_cast (g.strictMono (Nat.lt_succ_self i)).le)) (add_nonneg (haa0 i) (hv0 i))]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi := (Finset.mem_Ico.mp hi).1
    have hti : g.t i ≤ g.t (i + 1) := (g.strictMono (Nat.lt_succ_self i)).le
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr (by exact_mod_cast hti)), ← Nat.cast_sub hti,
      ENNReal.ofReal_natCast]
    gcongr
    -- `P(ℱ_i) ≤ P(𝒜_(i-1)ᶜ) + P(𝒜_iᶜ) + P(𝒱_i) + P(Π_i)`
    obtain ⟨hV, hPi⟩ := hVP ε hε hεb_le i hi
    have hA := (bad_events_xsup hK g hx hg hw₀ hβ hθ hγ hθ₀ hγ₀ ν hν has ha hms
      hΔ hθc hcθ hεθ hεb hηg hCη z hz P X hindep hlaw hε hεb_le rfl rfl
      rfl).1
    set A1 := {ω | (fun c j ↦ X c j ω) ∉ EvA.accurate ν ε (g.netSize β (i - 1))} with hA1
    set A2 := {ω | (fun c j ↦ X c j ω) ∉ EvA.accurate ν ε (g.netSize β i)} with hA2
    set V := {ω | (fun c j ↦ X c j ω) ∈
      EvA.rejectedOpt as (ms - Δ + ε) (z i) (g.netSize β i)} with hVdef
    set Pi := {ω | (fun c j ↦ X c j ω) ∈ EvA.climbs ν ms ε (z i) (g.netSize β i)} with hPidef
    calc P {ω | (fun c j ↦ X c j ω) ∈ EvA.fail ν as ms (ms - Δ) ε
          (fun k ↦ (g.netSize β k : ℝ)) z i}
        = P (A1 ∪ A2 ∪ V ∪ Pi) := rfl
      _ ≤ P A1 + P A2 + P V + P Pi := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (cA * Real.exp (-(ε ^ 2 * g.netSize β (i - 1)))) +
          ENNReal.ofReal (cA * Real.exp (-(ε ^ 2 * g.netSize β i))) +
          ENNReal.ofReal (Cη * (g.netSize β i : ℝ) ^ 3 * (g.t (i + 1) : ℝ) ^ (-(1 + ηg))) +
          ENNReal.ofReal (Fintype.card α * Cη * (g.netSize β i : ℝ) ^ 4 *
            (g.t (i + 1) : ℝ) ^ (-(1 + ηg))) := by
          gcongr
          · exact hA (i - 1) (by omega)
          · exact hA i (by omega)
      _ = ENNReal.ofReal (aa i + v i) := by
          have hT := Real.rpow_nonneg (Nat.cast_nonneg (g.t (i + 1))) (-(1 + ηg))
          rw [haa, hv, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end Incognita.P000
