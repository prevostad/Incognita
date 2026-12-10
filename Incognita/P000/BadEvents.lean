/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Events
public import Incognita.BatchedBandits.StackEvents
public import Incognita.P000.Constants

/-! # P000, `lem:probasA`: the bad events on the reward stacks when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.bad_events_xsup`
([INC-P000, Lemma `lem:probasA`]) with exactly the frozen type. The events of
[INC-P000, Definition `def:evA`] are sets of outcomes of the reward stacks
(`Incognita.BatchedBandits.EvA`), and the stacks are independent variables `X c k` of law `ν_c`;
the stack of one arm is then an i.i.d. sequence (`iIndepFun_stack`), and the proof follows the
paper's:

* (a) Lemma `lem:hoeffding`(b) (`Incognita.P000.hoeffding`) for each arm, at `u = U_ℓ / 2`, and a
  union bound over the arms;
* (b) Lemma `lem:constA`(b), (c) (`Incognita.P000.constants_xsup`) for each count `n < U_ℓ / 2`
  (resp. each pair `n ≤ n' < U_ℓ / 2` and each sub-optimal arm), a union bound, and (R3) at `ℓ - 1`,
  `(1 + 2η_g) z_ℓ ≥ (1 + η_g) log t_(ℓ+1)` (`exp_neg_mul_le_rpow_neg`);
* (c) Lemmas `lem:lowerdev` and `lem:upperdev` (`Incognita.P000.kinf_lower_deviation`,
  `Incognita.P000.kinf_upper_deviation`) for each count `N ≥ u_ℓ(ε)`, summed by the geometric tail
  `measure_iUnion_le_geometric`; the rate of Lemma `lem:lowerdev` at `m⋆ - 2ε` is at least `ρ_ε`
  (`κ` is non-decreasing).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.BatchedBandits Finset

open scoped ENNReal

namespace Incognita.P000

/-- The stack of one arm of independent reward stacks is a sequence of independent variables. -/
lemma iIndepFun_stack {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : α → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P) (c : α) : iIndepFun (X c) P :=
  hindep.precomp (g := fun i : ℕ ↦ (c, i)) (Prod.mk_right_injective c)

/-- A sum over a finite set of terms at most `ofReal b` (`b ≥ 0`), with at most `N` terms, is at
most `ofReal (N b)`. -/
lemma sum_le_ofReal_mul_of_le {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} {b N : ℝ} (hb : 0 ≤ b)
    (hN : (s.card : ℝ) ≤ N) (hf : ∀ i ∈ s, f i ≤ ENNReal.ofReal b) :
    ∑ i ∈ s, f i ≤ ENNReal.ofReal (N * b) := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN hb)

/-- If `x < d - ε` (in `ℝ≥0∞`, `d` finite, `ε ≥ 0`), then `x + ε ≤ d`: the event `ℒ` of
`def:evA` is in the event of Lemma `lem:lowerdev`. -/
lemma add_ofReal_le_of_lt_ofReal_toReal_sub {x d : ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε) (hd : d ≠ ⊤)
    (h : x < ENNReal.ofReal (d.toReal - ε)) : x + ENNReal.ofReal ε ≤ d := by
  have hpos : 0 < d.toReal - ε := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  calc x + ENNReal.ofReal ε ≤ ENNReal.ofReal (d.toReal - ε) + ENNReal.ofReal ε := by
        gcongr
    _ = d := by rw [← ENNReal.ofReal_add hpos.le hε, sub_add_cancel, ENNReal.ofReal_toReal hd]

/-- The gain of Lemma `lem:probasA`(b): if `(1 + η) log t ≤ (1 + 2η) z` ((R3) at `ℓ - 1`, with
`t = t_(ℓ+1)` and `z = z_ℓ`), then `e^(-(1+2η) z) ≤ t^(-(1+η))`. -/
lemma exp_neg_mul_le_rpow_neg {η z t : ℝ} (ht : 0 < t)
    (h : (1 + η) * Real.log t ≤ (1 + 2 * η) * z) :
    Real.exp (-(1 + 2 * η) * z) ≤ t ^ (-(1 + η)) := by
  rw [Real.rpow_def_of_pos ht, Real.exp_le_exp]
  linarith

/-- [INC-P000, Lemma `lem:probasA`] In the setting of the appendix "Upper bound when `x > 1`", on
independent reward stacks with `X_(c,k) ∼ ν_c`, for `ε ∈ (0, ε̄]`:
(a) `P(𝒜_ℓᶜ) ≤ c_A(ε) e^(-ε² U_ℓ)`; (b) `P(𝒱_ℓ) ≤ C_η U_ℓ³ t_(ℓ+1)^(-(1+η_g))` and
`P(Π_ℓ) ≤ K C_η U_ℓ⁴ t_(ℓ+1)^(-(1+η_g))` for `ℓ ≥ ℓ_A`;
(c) `P(ℒ_ℓ) + P(𝒰_ℓ) ≤ C_LU(ε) e^(-ρ_ε u_ℓ(ε))`.

Proof (the paper's). (a) Lemma `lem:hoeffding`(b) at `u = U_ℓ / 2` for each arm and a union
bound. (b) Lemma `lem:constA`(b) for each count `1 ≤ n < U_ℓ / 2` of `a⋆` (at most `U_ℓ` terms,
each at most `C_η U_ℓ² e^(-(1+2η_g) z_ℓ)`), Lemma `lem:constA`(c) for each sub-optimal arm and
each pair `1 ≤ n ≤ n' < U_ℓ / 2` (at most `U_ℓ²` pairs), and
`e^(-(1+2η_g) z_ℓ) ≤ t_(ℓ+1)^(-(1+η_g))` by (R3) at `ℓ - 1`. (c) `u_ℓ(ε) > 0`
(`t_(ℓ-2) ≥ t_1 ≥ 2`); Lemma `lem:lowerdev` at `μ = m⋆ - 2ε`, `ε' = ε` for each `N ≥ u_ℓ(ε)` (its
rate is at least `ρ_ε`), Lemma `lem:upperdev` at `μ = m⋆ + ε`, `ε' = ε` (its constants are `R_ε`,
`ρ_ε`, `n_ε`), and the geometric tails. The hypotheses on the limits of the grid, of `θ` and
`γ`, on `w₀`, `β`, and (R1), (R2) of `lA` are not used. -/
@[nolint unusedArguments]
theorem bad_events_xsup {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (_hx : 1 < x) (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (_hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (_hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (_hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (_hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (_hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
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
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb)
    {R ρ : ℝ} {nε : ℕ}
    (hR : R = Real.log (1 / (1 - (ms + ε))) - Real.log (1 - Real.exp (-(ε / 4))))
    (hρ : ρ = ε ^ 2 / (2 * R ^ 2))
    (hnε : nε = ⌈8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - ms - ε))⌉₊ + 1) :
    -- (a)
    (∀ ℓ : ℕ, 3 ≤ ℓ →
      P {ω | (fun c j ↦ X c j ω) ∉
          Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β ℓ)} ≤
        ENNReal.ofReal (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) *
          Real.exp (-(ε ^ 2 * g.netSize β ℓ)))) ∧
    -- (b)
    (∀ lA : ℕ, 5 ≤ lA →
      (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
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
            w₀ * Real.log (1 / (1 - (ms + εb))))) →
      ∀ ℓ : ℕ, lA ≤ ℓ →
        P {ω | (fun c j ↦ X c j ω) ∈
            Incognita.BatchedBandits.EvA.rejectedOpt as (ms - Δ + ε) (z ℓ) (g.netSize β ℓ)} ≤
          ENNReal.ofReal (Cη * (g.netSize β ℓ : ℝ) ^ 3 * (g.t (ℓ + 1) : ℝ) ^ (-(1 + ηg))) ∧
        P {ω | (fun c j ↦ X c j ω) ∈
            Incognita.BatchedBandits.EvA.climbs ν ms ε (z ℓ) (g.netSize β ℓ)} ≤
          ENNReal.ofReal (Fintype.card α * Cη * (g.netSize β ℓ : ℝ) ^ 4 *
            (g.t (ℓ + 1) : ℝ) ^ (-(1 + ηg)))) ∧
    -- (c)
    ∀ ℓ : ℕ, 3 ≤ ℓ →
      P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.lowDiv a (ms - 2 * ε)
          ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (ms - 2 * ε)).toReal - ε)
          (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))} +
        P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.highDiv a (ms + ε)
          (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε) +
            ENNReal.ofReal ε)
          (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))} ≤
        ENNReal.ofReal ((1 + nε) / (1 - Real.exp (-ρ)) *
          Real.exp (-(ρ * (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))))))) := by
  -- the constants (Lemma `lem:constA`)
  have hms1 : ms < 1 := hms ▸ hν.2
  obtain ⟨⟨hmsε, -, hm₂⟩, hB, hC, -⟩ := constants_xsup hK ν hν ha has hms hΔ rfl hθc hcθ hεθ hεb
    hηg hCη rfl P hε hεb_le
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  have hm₂0 : 0 ≤ ms - Δ := by
    obtain ⟨c₂, -, hc₂⟩ := hΔ.1
    rw [← hc₂, hgap c₂]
    linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 c₂)).1]
  have hεb1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hCη0 : 0 ≤ Cη := by
    rw [hCη]
    have : 0 ≤ Real.log (1 / (1 - (ms + εb))) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    positivity
  refine ⟨fun ℓ _ ↦ ?_, fun lA hlA5 hlA ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · -- (a): Lemma `lem:hoeffding`(b) for each arm at `u = U_ℓ / 2`, and a union bound
    set U : ℝ := (g.netSize β ℓ : ℝ) with hU
    have hU2 : 0 < U / 2 := by
      have : (1 : ℝ) ≤ U := by rw [hU]; exact_mod_cast g.one_le_netSize β ℓ
      linarith
    have hq2 : 0 < 1 - Real.exp (-(2 * ε ^ 2)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -(2 * ε ^ 2) < 0 by nlinarith)]
    set F : α → Set Ω := fun c ↦ {ω | ∃ n : ℕ, U / 2 ≤ n ∧
      ε < |(∑ i ∈ Finset.range n, X c i ω) / n - ∫ x, x ∂(ν c)|} with hF
    refine (measure_mono (t := ⋃ c, F c) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    · intro ω hω
      simp only [Set.mem_ofPred_eq, EvA.accurate] at hω
      push Not at hω
      obtain ⟨c, n, -, hUn, hlt⟩ := hω
      exact Set.mem_iUnion.mpr ⟨c, n, by linarith, hlt⟩
    refine (sum_le_ofReal_mul_of_le (s := Finset.univ) (N := Fintype.card α) (by positivity)
      (by rw [Finset.card_univ]) fun c _ ↦
        (hoeffding (hν.1 c) (iIndepFun_stack hindep c) (hlaw c)).2 ε (U / 2) hε hU2).trans_eq ?_
    rw [show 2 * ε ^ 2 * (U / 2) = ε ^ 2 * U by ring]
    congr 1
    ring
  · -- (b): Lemma `lem:constA`(b), (c) for each count, a union bound, and (R3) at `ℓ - 1`
    set U := g.netSize β ℓ with hU
    have hR3 := (hlA (ℓ - 1) (by omega)).2.2
    rw [show ℓ - 1 + 2 = ℓ + 1 by omega, show ℓ - 1 - 1 = ℓ - 2 by omega, ← hz ℓ] at hR3
    have hgain := exp_neg_mul_le_rpow_neg (g.t_pos (show 1 ≤ ℓ + 1 by omega)) hR3
    set e := Real.exp (-(1 + 2 * ηg) * z ℓ) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hnU : ∀ n : ℕ, 2 * (n : ℝ) < U → n < U := fun n h ↦ by
      have : (n : ℝ) < U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · -- `𝒱_ℓ`: the counts `1 ≤ n < U_ℓ / 2` of `a⋆`
      set S : ℕ → Set Ω := fun n ↦ {ω | ENNReal.ofReal (z ℓ) ≤ n * dInf unitLaws
        ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X as i ω)) (ms - Δ + ε)} with hS
      refine (measure_mono (t := ⋃ n ∈ Finset.Ico 1 U, S n) ?_).trans
        ((measure_biUnion_finset_le _ _).trans ?_)
      · rintro ω ⟨n, hn1, hnU', hev⟩
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Ico.mpr ⟨hn1, hnU n hnU'⟩, hev⟩
      refine (sum_le_ofReal_mul_of_le (b := Cη * (U : ℝ) ^ 2 * e) (N := U) (by positivity)
        (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le U 1) fun n hn ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · have hn := Finset.mem_Ico.mp hn
        refine (hB (X as) (iIndepFun_stack hindep as) (hlaw as) n hn.1 (z ℓ)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have : (n : ℝ) ≤ U := by exact_mod_cast hn.2.le
        gcongr
      · calc (U : ℝ) * (Cη * (U : ℝ) ^ 2 * e) = Cη * (U : ℝ) ^ 3 * e := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by positivity)
    · -- `Π_ℓ`: the sub-optimal arms and the pairs of counts `1 ≤ n ≤ n' < U_ℓ / 2`
      set sub := Finset.univ.filter fun c : α ↦ 0 < Bandits.gap ν c with hsub
      set S := (Finset.Ico 1 U ×ˢ Finset.Ico 1 U).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2 with hS
      set T : α → ℕ × ℕ → Set Ω := fun c p ↦ {ω | ENNReal.ofReal (z ℓ) ≤ p.1 * dInf unitLaws
          ((p.1 : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range p.1, Measure.dirac (X c i ω)) (ms + ε) ∧
        ms - 3 * ε ≤ (∑ i ∈ Finset.range p.2, X c i ω) / p.2} with hT
      refine (measure_mono (t := ⋃ c ∈ sub, ⋃ p ∈ S, T c p) ?_).trans
        ((measure_biUnion_finset_le _ _).trans ?_)
      · rintro ω ⟨c, hc, n, n', hn1, hnn', hn'U, hev, hmean⟩
        refine Set.mem_iUnion₂.mpr ⟨c, ?_, Set.mem_iUnion₂.mpr ⟨(n, n'), ?_, hev, hmean⟩⟩
        · rw [hsub, Finset.mem_filter, hgap c]
          exact ⟨Finset.mem_univ c, by linarith⟩
        · have := hnU n' hn'U
          simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
          omega
      have hcardS : (S.card : ℝ) ≤ (U : ℝ) ^ 2 := by
        have : S.card ≤ U * U := by
          refine (Finset.card_filter_le _ _).trans ?_
          rw [Finset.card_product, Nat.card_Ico]
          exact Nat.mul_le_mul (Nat.sub_le U 1) (Nat.sub_le U 1)
        have : (S.card : ℝ) ≤ (U * U : ℕ) := by exact_mod_cast this
        push_cast at this
        nlinarith
      refine (sum_le_ofReal_mul_of_le (b := (U : ℝ) ^ 2 * (Cη * (U : ℝ) ^ 2 * e))
        (N := Fintype.card α) (by positivity) (by exact_mod_cast Finset.card_le_univ sub)
        fun c hc ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · have hc' := (Finset.mem_filter.mp hc).2
        refine (measure_biUnion_finset_le _ _).trans
          (sum_le_ofReal_mul_of_le (by positivity) hcardS fun p hp ↦ ?_)
        simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
        refine (hC c hc' (X c) (iIndepFun_stack hindep c) (hlaw c) p.1 p.2 hp.1.1.1 hp.2
          (z ℓ)).trans (ENNReal.ofReal_le_ofReal ?_)
        have : (p.1 : ℝ) ≤ U := by exact_mod_cast hp.1.1.2.le
        gcongr
      · calc (Fintype.card α : ℝ) * ((U : ℝ) ^ 2 * (Cη * (U : ℝ) ^ 2 * e)) =
              Fintype.card α * Cη * (U : ℝ) ^ 4 * e := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by positivity)
  · -- (c): Lemmas `lem:lowerdev` and `lem:upperdev` for each count `N ≥ u_ℓ(ε)`, summed
    set u := Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε))) with hu
    have hκ : 0 < Real.log (1 / (1 - (ms + ε))) :=
      Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have ht2 : (2 : ℝ) ≤ g.t (ℓ - 2) := by
      have h1 := g.le_t_one
      have h2 := g.strictMono.monotone (show 1 ≤ ℓ - 2 by omega)
      exact_mod_cast (le_max_left 2 _).trans (h1.trans h2)
    have hu0 : 0 < u := div_pos (Real.log_pos (by linarith)) hκ
    have hN₀ : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu0).ne'
    have hμ0 : 0 ≤ ms - 2 * ε := by linarith
    have hρ0 : 0 < ρ := by
      rw [hρ, hR]
      exact deviation_rate_pos (by linarith) hmsε hε
    -- the rate of Lemma `lem:lowerdev` at `m⋆ - 2ε` is at least `ρ_ε`
    have hρle : ρ ≤ ε ^ 2 / (2 * (Real.log (1 / (1 - (ms - 2 * ε))) -
        Real.log (1 - Real.exp (-(ε / 4)))) ^ 2) := by
      have hlog : Real.log (1 - Real.exp (-(ε / 4))) < 0 :=
        Real.log_neg (by linarith [Real.exp_lt_one_iff.mpr (show -(ε / 4) < 0 by linarith)])
          (by linarith [Real.exp_pos (-(ε / 4))])
      have hκ' : 0 ≤ Real.log (1 / (1 - (ms - 2 * ε))) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      have hmono := log_one_div_one_sub_le (show ms - 2 * ε ≤ ms + ε by linarith) hmsε
      rw [hρ, hR]
      have h0 : 0 < Real.log (1 / (1 - (ms - 2 * ε))) - Real.log (1 - Real.exp (-(ε / 4))) := by
        linarith
      refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
      gcongr
    have hq : 0 < 1 - Real.exp (-ρ) := by
      linarith [Real.exp_lt_one_iff.mpr (show -ρ < 0 by linarith)]
    -- `ℒ_ℓ`
    have hL : P {ω | (fun c j ↦ X c j ω) ∈ EvA.lowDiv a (ms - 2 * ε)
        ((dInf unitLaws (ν a) (ms - 2 * ε)).toReal - ε) u} ≤
        ENNReal.ofReal (1 * Real.exp (-(ρ * u)) / (1 - Real.exp (-ρ))) := by
      refine (measure_mono (t := ⋃ k : ℕ, {ω | dInf unitLaws
          (((⌈u⌉₊ + k : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (⌈u⌉₊ + k), Measure.dirac (X a i ω))
          (ms - 2 * ε) + ENNReal.ofReal ε ≤ dInf unitLaws (ν a) (ms - 2 * ε)}) ?_).trans
        (measure_iUnion_le_geometric zero_le_one hρ0 fun k ↦ ?_)
      · rintro ω ⟨N, huN, hlt⟩
        have hN : ⌈u⌉₊ ≤ N := Nat.ceil_le.mpr huN
        refine Set.mem_iUnion.mpr ⟨N - ⌈u⌉₊, ?_⟩
        rw [Set.mem_ofPred_eq, show ⌈u⌉₊ + (N - ⌈u⌉₊) = N by omega]
        exact add_ofReal_le_of_lt_ofReal_toReal_sub hε.le
          (dInf_unitLaws_ne_top (hν.1 a) (by linarith)) hlt
      · refine (kinf_lower_deviation (hν.1 a) (iIndepFun_stack hindep a) (hlaw a) hμ0
          (by linarith) hε (N := ⌈u⌉₊ + k) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [one_mul, Real.exp_le_exp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right hρle (Nat.cast_nonneg _)
    -- `𝒰_ℓ`
    have hUp : P {ω | (fun c j ↦ X c j ω) ∈ EvA.highDiv a (ms + ε)
        (dInf unitLaws (ν a) (ms + ε) + ENNReal.ofReal ε) u} ≤
        ENNReal.ofReal ((nε : ℝ) * Real.exp (-(ρ * u)) / (1 - Real.exp (-ρ))) := by
      refine (measure_mono (t := ⋃ k : ℕ, {ω | dInf unitLaws (ν a) (ms + ε) + ENNReal.ofReal ε ≤
          dInf unitLaws (((⌈u⌉₊ + k : ℕ) : ℝ≥0∞)⁻¹ •
            ∑ i ∈ Finset.range (⌈u⌉₊ + k), Measure.dirac (X a i ω)) (ms + ε)}) ?_).trans
        (measure_iUnion_le_geometric (Nat.cast_nonneg nε) hρ0 fun k ↦ ?_)
      · rintro ω ⟨n, hun, hlt⟩
        have hn : ⌈u⌉₊ ≤ n := Nat.ceil_le.mpr hun
        refine Set.mem_iUnion.mpr ⟨n - ⌈u⌉₊, ?_⟩
        rw [Set.mem_ofPred_eq, show ⌈u⌉₊ + (n - ⌈u⌉₊) = n by omega]
        exact hlt.le
      · have h := kinf_upper_deviation (hν.1 a) (iIndepFun_stack hindep a) (hlaw a)
          (μ := ms + ε) (by linarith) hmsε hε (n := ⌈u⌉₊ + k) (by omega)
        rw [← sub_add_eq_sub_sub 1 ms ε] at hnε
        rw [hnε, hρ, hR]
        exact h
    calc _ ≤ ENNReal.ofReal (1 * Real.exp (-(ρ * u)) / (1 - Real.exp (-ρ))) +
          ENNReal.ofReal ((nε : ℝ) * Real.exp (-(ρ * u)) / (1 - Real.exp (-ρ))) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end Incognita.P000
