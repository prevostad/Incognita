/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML
public import Incognita.BatchedBandits.HY
public import Incognita.P012.Bernoulli
public import Incognita.P012.LastBatchRegret
public import Incognita.P012.TwoFull
public import Incognita.P012.Unimodal

/-! # Relations involving P012 (and P000, P006)

Implications between the frozen statements of [INC-P012]
(`papers/P012-finite-classes-linear-factor`), [INC-P000] and [INC-P006], and the comparison of the
lower and upper bounds of [INC-P012] on the class `Θ_{q,r}`. The results are taken as hypotheses in
the form of their frozen statements, for the class, the grid, the learner and the instance at hand.
Placed in a separate module so that `Incognita.BatchedBandits.Relations`, which
`Incognita.P012.*` may import, stays free of import cycles.

## Main statements

* `Relations.klBer_continuousOn_monotone_of_klBer_monotone_pinsker`: [INC-P006, Lemma `lem:kl`]
  implies [INC-P012, Lemma `lem:kinf-ber`(i)].
* `Relations.kinf_bernoulli_eq_klBer_of_kinf_bernoulli`: [INC-P006, Proposition `prop:kinf`(iv)]
  implies [INC-P012, Lemma `lem:kinf-ber`(ii)].
* `Relations.regret_limsup_boundary_of_twoLevel`, `Relations.regret_liminf_boundary_of_twoLevel`:
  [INC-P012, Theorem `thm:twolevel` and Lemma `lem:twolevel`(i)] imply Theorem `thm:boundary`.
* `Relations.regret_lower_finite_of_finite_confusing`: [INC-P012, Proposition `prop:lower`(ii)]
  implies Theorem `thm:main`(i).
* `Relations.feml_limsup_lt_sq_of_feml_limsup_regret`: [INC-P012, Theorem `thm:main`(ii) and Lemma
  `lem:chernoff`(iv)] imply Theorem `thm:main`(iii).
* `Relations.order_hy_of_hy_tendsto_regret`: [INC-P000, Theorem `thm:main`] and [INC-P006,
  Proposition `prop:kinf`(v)] imply the claims of [INC-P012, Corollary `cor:order`] on HY.
* `Relations.bernoulli_hy_of_order_hy`, `Relations.unimodal_hy_of_bernoulli_hy`,
  `Relations.lipschitz_hy_of_bernoulli_hy`: the claims on HY of [INC-P012, Corollaries `cor:order`,
  `cor:bernoulli`, `cor:unimodal` and `cor:lipschitz`], each from the previous one.
* `Relations.contrast_count_lower_of_lower_limsup`: [INC-P000, Theorem `thm:lower`] and [INC-P006,
  Proposition `prop:kinf`(iv)] imply the first claim of [INC-P012, Corollary `cor:contrast`].
* `Relations.exists_grid_ratio_eq`: for every integer `n ≥ 2` some grid has all its ratios equal to
  `n`.
* `Relations.chernoff_le_two_mul_half_of_twoFull_bounds`: the lower bound (i) and the upper bound
  (ii) of [INC-P012, Corollary `cor:twofull`], applied to `FEML` on grids with a ratio limit
  `n → ∞`, are compatible only if `Ch⋆_{q,r} ≤ 2 Bh_{q,r}`, which is item (iii) of the corollary:
  no contradiction.
* `Relations.batchEndConstant_twoFull_bounds`: items (i) and (ii) of the same corollary bracket the
  optimal batch-end constant `κ(θ^q)` of `Θ_{q,r}`, which is strictly above `x C(θ^q)` (the text
  after the corollary). This one uses the proved statements, not hypotheses.
* `Relations.structuredConstant_lt_top_of_finite_confusing`: `C(θ) < ∞` when `Λ(θ)` is finite (the
  text after [INC-P012, Proposition `prop:lower`]), from Lemma `lem:chernoff` on the finite class
  `{θ} ∪ Λ(θ)`.
* `Relations.isRegularIn_bernoulliClass`: every instance of `Θ_B` is regular (the text after
  [INC-P012, Definition `def:regular`]): Corollary `cor:unimodal` on the complete graph.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.BatchedBandits.Relations

/-! ### The divergence of Bernoulli laws -/

/-- **Implication** ([INC-P006, Lemma `lem:kl`] ⇒ [INC-P012, Lemma `lem:kinf-ber`(i)]): the claims
of P006 on `q ↦ kl(p, q)`, `q ≥ p`, applied at `p'` and at `1 - p'` through
`kl(1 - p, 1 - q) = kl(p, q)`, give continuity on `(0, 1)` and monotonicity on both sides of
`p'`. -/
lemma klBer_continuousOn_monotone_of_klBer_monotone_pinsker
    (h : ∀ {p : ℝ}, 0 ≤ p → p < 1 →
      MonotoneOn (LMLExplore.klBer p) (Set.Icc p 1) ∧
        ContinuousOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
        LMLExplore.klBer p p = 0 ∧
        ∀ q ∈ Set.Icc p 1, ENNReal.ofReal (2 * (q - p) ^ 2) ≤ LMLExplore.klBer p q)
    {p' : ℝ} (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (LMLExplore.klBer p') (Set.Ioo 0 1) ∧
      AntitoneOn (LMLExplore.klBer p') (Set.Ioc 0 p') ∧
      MonotoneOn (LMLExplore.klBer p') (Set.Ico p' 1) := by
  obtain ⟨hm, hc, -, -⟩ := h hp'.1.le hp'.2
  obtain ⟨hm', hc', -, -⟩ := h (p := 1 - p') (by linarith [hp'.2]) (by linarith [hp'.1])
  have hsymm : LMLExplore.klBer p' = LMLExplore.klBer (1 - p') ∘ fun q ↦ 1 - q :=
    funext fun q ↦ (LMLExplore.klBer_one_sub_one_sub p' q).symm
  have hleft : ContinuousOn (LMLExplore.klBer p') (Set.Ioc 0 p') := by
    rw [hsymm]
    exact hc'.comp (by fun_prop) fun q hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩
  refine ⟨?_, fun q hq q' hq' hqq' ↦ ?_, hm.mono Set.Ico_subset_Icc_self⟩
  · rw [← Set.Ioc_union_Ico_eq_Ioo hp'.1 hp'.2]
    intro q hq
    refine ContinuousWithinAt.union ?_ ?_
    · rcases le_or_gt q p' with hqp | hqp
      · exact hleft q ⟨hq.elim (·.1) fun h ↦ hp'.1.trans_le h.1, hqp⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl ↦
          hqp.not_ge (closure_minimal Set.Ioc_subset_Iic_self isClosed_Iic hcl)
    · rcases le_or_gt p' q with hqp | hqp
      · exact hc q ⟨hqp, hq.elim (fun h ↦ h.2.trans_lt hp'.2) (·.2)⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl ↦
          hqp.not_ge (closure_minimal Set.Ico_subset_Ici_self isClosed_Ici hcl)
  · rw [hsymm]
    exact hm' ⟨by linarith [hq'.2], by linarith [hq'.1]⟩ ⟨by linarith [hq.2], by linarith [hq.1]⟩
      (by linarith)

/-- **Implication** ([INC-P006, Proposition `prop:kinf`(iv)] ⇒ [INC-P012, Lemma
`lem:kinf-ber`(ii)]): P006 allows `p = 0` and `p = m`, P012 takes `0 < p < m < 1`. -/
lemma kinf_bernoulli_eq_klBer_of_kinf_bernoulli
    (h : ∀ {p : I} {μ : ℝ}, (p : ℝ) ≤ μ → μ < 1 →
      LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ)
    {p : I} {m : ℝ} (_hp : 0 < (p : ℝ)) (hpm : (p : ℝ) < m) (hm : m < 1) :
    LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p) m = LMLExplore.klBer p m :=
  h hpm.le hm

/-! ### The bounds on a structured class -/

section Structured

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)}

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P012, Theorem `thm:twolevel`(ii) and Lemma `lem:twolevel`(i)] ⇒ Theorem
`thm:boundary`(ii)): `C_x(θ) ≥ x² C_∂(θ)`, and the two-level bound also holds at `x = 1`. -/
lemma regret_limsup_boundary_of_twoLevel {g : Grid (Fintype.card α)} {alg : Algorithm Unit α ℝ}
    {θ : Kernel α ℝ} [IsMarkovKernel θ]
    (htwo : ∀ {x : ℝ}, 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
      twoLevelConstant Θ x θ ≤ limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
          Real.log (g.t ℓ))) atTop)
    (hbounds : ∀ {x : ℝ}, 1 ≤ x →
      max (ENNReal.ofReal x * structuredConstant Θ θ)
          (ENNReal.ofReal (x ^ 2) * boundaryConstant Θ θ) ≤ twoLevelConstant Θ x θ ∧
        twoLevelConstant Θ x θ ≤ ENNReal.ofReal (x ^ 2) * structuredConstant Θ θ)
    {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ENNReal.ofReal (x ^ 2) * boundaryConstant Θ θ ≤
      limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
          Real.log (g.t ℓ))) atTop :=
  ((le_max_right _ _).trans (hbounds hx.le).1).trans (htwo hx.le hg)

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P012, Theorem `thm:twolevel`(i) and Lemma `lem:twolevel`(i)] ⇒ the second
claim of Theorem `thm:boundary`(i)): as `regret_limsup_boundary_of_twoLevel`, for logarithmic
counts. -/
lemma regret_liminf_boundary_of_twoLevel {g : Grid (Fintype.card α)} {alg : Algorithm Unit α ℝ}
    {θ : Kernel α ℝ} [IsMarkovKernel θ]
    (htwo : ∀ {x : ℝ}, 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
      (∀ b, b ≠ bestArm θ → (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit θ))) =O[atTop] fun ℓ : ℕ ↦ Real.log (g.t ℓ)) →
      twoLevelConstant Θ x θ ≤ liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
          Real.log (g.t ℓ))) atTop)
    (hbounds : ∀ {x : ℝ}, 1 ≤ x →
      max (ENNReal.ofReal x * structuredConstant Θ θ)
          (ENNReal.ofReal (x ^ 2) * boundaryConstant Θ θ) ≤ twoLevelConstant Θ x θ ∧
        twoLevelConstant Θ x θ ≤ ENNReal.ofReal (x ^ 2) * structuredConstant Θ θ)
    {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hlog : ∀ b, b ≠ bestArm θ → (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ))) =O[atTop] fun ℓ : ℕ ↦ Real.log (g.t ℓ)) :
    ENNReal.ofReal (x ^ 2) * boundaryConstant Θ θ ≤
      liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit θ))) /
          Real.log (g.t ℓ))) atTop :=
  ((le_max_right _ _).trans (hbounds hx.le).1).trans (htwo hx.le hg hlog)

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P012, Proposition `prop:lower`(ii)] ⇒ Theorem `thm:main`(i)): in a finite
class the set `Λ(θ)` of confusing instances is finite. -/
lemma regret_lower_finite_of_finite_confusing {g : Grid (Fintype.card α)}
    {alg : Algorithm Unit α ℝ} {θ : Kernel α ℝ} [IsMarkovKernel θ] {x : ℝ}
    (hlower : (confusing Θ θ).Finite →
      ENNReal.ofReal x * structuredConstant Θ θ ≤ liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b,
        gap θ b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop)
    (hfin : Θ.Finite) :
    ENNReal.ofReal x * structuredConstant Θ θ ≤ liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b,
      gap θ b * ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop :=
  hlower (hfin.subset fun _ hl ↦ hl.1.1)

/-- **Implication** ([INC-P012, Theorem `thm:main`(ii) and Lemma `lem:chernoff`(iv)] ⇒ Theorem
`thm:main`(iii)): `(1 + ε) x c_w(θ) < x² C(θ)` when `x > (1 + ε) c_w(θ) / C(θ)`, as
`C(θ) ≤ c_w(θ) < ∞`. -/
lemma feml_limsup_lt_sq_of_feml_limsup_regret [Nonempty Θ] {M : ℕ} {eΘ : Fin M ≃ Θ}
    {e : Fin (Fintype.card α) ≃ α} {w : α → ℝ≥0} {ε : ℝ} {g : Grid (Fintype.card α)} {x : ℝ}
    {θ : Kernel α ℝ} [IsMarkovKernel θ]
    (hcons : IsConsistentAtBatchEnds (feml eΘ e w ε g) g Θ)
    (hupper : limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (feml eΘ e w ε g) (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop ≤
      ENNReal.ofReal ((1 + ε) * x * allocationCost w θ))
    (hcost : structuredConstant Θ θ ≤ ENNReal.ofReal (allocationCost w θ))
    (hx : 1 ≤ x) (hC : 0 < structuredConstant Θ θ)
    (hxC : ENNReal.ofReal ((1 + ε) * allocationCost w θ) / structuredConstant Θ θ <
      ENNReal.ofReal x) :
    IsConsistentAtBatchEnds (feml eΘ e w ε g) g Θ ∧
      limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (feml eΘ e w ε g) (Environment.bandit θ))) / Real.log (g.t ℓ))) atTop <
        ENNReal.ofReal (x ^ 2) * structuredConstant Θ θ := by
  have hx0 : 0 < x := by linarith
  refine ⟨hcons, hupper.trans_lt ?_⟩
  rw [ENNReal.div_lt_iff (Or.inl hC.ne')
    (Or.inl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost))] at hxC
  rw [mul_comm (1 + ε) x, mul_assoc x, ENNReal.ofReal_mul hx0.le, sq, ENNReal.ofReal_mul hx0.le,
    mul_assoc]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hx0).ne' ENNReal.ofReal_ne_top hxC

/-! ### HY on the structured classes -/

/-- **Implication** ([INC-P000, Theorem `thm:main`(b) and Theorem `thm:upper`] and [INC-P006,
Proposition `prop:kinf`(v)] ⇒ the claims of [INC-P012, Corollary `cor:order`] on `C_𝒫` and HY): a
structured class is included in `𝒫`, and `C_𝒫(θ)` is the constant of P000, written in `ℝ≥0∞`. P000
gives more: every `w₀ ≥ 0` and `β ≥ 2`, and instances with several optimal arms. -/
lemma order_hy_of_hy_tendsto_regret
    (hinfo : ∀ {w₀ β : ℝ}, 0 ≤ w₀ → 2 ≤ β →
      InfoModel (0 : ℕ∞) fun g : Grid (Fintype.card α) ↦ (hy w₀ β g : Algorithm Unit α ℝ))
    (hcons : ∀ (g : Grid (Fintype.card α)) {x : ℝ}, 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
      ∀ {w₀ β : ℝ}, 0 ≤ w₀ → 2 ≤ β →
        IsConsistentAtBatchEnds (hy w₀ β g : Algorithm Unit α ℝ) g (unitBandits α))
    (hregret : ∀ (g : Grid (Fintype.card α)) {x : ℝ}, 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
      ∀ {w₀ β : ℝ}, 0 ≤ w₀ → 2 ≤ β → ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α →
        Tendsto (fun ℓ ↦ (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (hy w₀ β g : Algorithm Unit α ℝ) (Environment.bandit ν))) /
              Real.log (g.t ℓ)) atTop
          (𝓝 (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c /
            (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)))
    (hkinf : ∀ {ν : Kernel α ℝ}, ν ∈ unitBandits α → ∀ {a : α}, 0 < gap ν a →
      0 < ENNReal.ofReal (2 * gap ν a ^ 2) ∧
        ENNReal.ofReal (2 * gap ν a ^ 2) ≤
          LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ∧
        LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ≤
          ENNReal.ofReal
            (Real.log ((1 - ∫ x, id x ∂(ν a)) / (1 - ⨆ b, ∫ x, id x ∂(ν b)))) ∧
        LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ≠ ⊤)
    (hΘ : IsStructuredClass Θ) :
    (∀ θ ∈ Θ, 0 < allLawsConstant θ ∧ allLawsConstant θ < ⊤) ∧
      InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ Θ →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) * allLawsConstant θ)) := by
  have hpos {θ : Kernel α ℝ} (hθ : θ ∈ Θ) {b : α} (hb : 0 < gap θ b) :
      LMLExplore.Bandits.dInf unitLaws (θ b) (⨆ c, (θ c)[id]) ≠ 0 ∧
        LMLExplore.Bandits.dInf unitLaws (θ b) (⨆ c, (θ c)[id]) ≠ ⊤ := by
    obtain ⟨h1, h2, -, h3⟩ := hkinf (hΘ.1 hθ) hb
    exact ⟨(h1.trans_le h2).ne', h3⟩
  refine ⟨fun θ hθ ↦ ⟨?_, ?_⟩, hinfo zero_le_one le_rfl, fun g x hx hg ↦
    ⟨(hcons g hx hg zero_le_one le_rfl).mono hΘ.1, fun θ _ hθ ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := hΘ.2 θ hθ
    obtain ⟨b, hb⟩ := exists_ne a
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.2 (ha b hb)).ne' (hpos hθ (ha b hb)).2).trans_le
      (Finset.single_le_sum (f := fun b ↦ ENNReal.ofReal (gap θ b) /
        LMLExplore.Bandits.dInf unitLaws (θ b) (⨆ c, (θ c)[id])) (fun _ _ ↦ zero_le)
        (Finset.mem_filter.2 ⟨Finset.mem_univ b, ha b hb⟩))
  · exact ENNReal.sum_lt_top.2 fun b hb ↦ ENNReal.div_lt_top ENNReal.ofReal_ne_top
      (hpos hθ (Finset.mem_filter.1 hb).2).1
  · convert ENNReal.tendsto_ofReal (hregret g hx hg zero_le_one le_rfl θ (hΘ.1 hθ)) using 2
    rw [ENNReal.ofReal_mul (sq_nonneg x), allLawsConstant,
      ENNReal.ofReal_sum_of_nonneg fun b _ ↦ div_nonneg gap_nonneg ENNReal.toReal_nonneg]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := hpos hθ (Finset.mem_filter.1 hb).2
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hb'.1 hb'.2), ENNReal.ofReal_toReal hb'.2]

omit [Nontrivial α] in
/-- `C_𝒫(θ) = ∑_{b ≠ a⋆(θ)} Δ_b / kl(m_b, m⋆)` on the Bernoulli class `Θ_B`, from [INC-P006,
Proposition `prop:kinf`(iv)]: the sum of [INC-P012, Corollary `cor:bernoulli`]. -/
private lemma allLawsConstant_eq_sum_klBer [Nonempty α]
    (hkinf : ∀ {p : I} {μ : ℝ}, (p : ℝ) ≤ μ → μ < 1 →
      LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ)
    {θ : Kernel α ℝ} (hθ : θ ∈ bernoulliClass α) :
    allLawsConstant θ = ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
      LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c) := by
  have hgap (b : α) : 0 < gap θ b ↔ b ≠ bestArm θ := by
    refine ⟨fun h hb ↦ ?_, fun h ↦ ?_⟩
    · rw [hb, gap_bestArm] at h
      exact h.false
    · rw [gap_eq_bestArm_sub]
      exact sub_pos.2 (meanVec_lt_bestArm_of_mem_bernoulliClass hθ h)
  have hset : Finset.univ.filter (fun b ↦ 0 < gap θ b) = Finset.univ.erase (bestArm θ) := by
    ext b
    simp [hgap b]
  rw [allLawsConstant, hset]
  obtain ⟨p, hp, ⟨a, ha⟩, rfl⟩ := hθ
  have hsup : ⨆ c, meanVec (LMLExplore.Bandits.bernoulliBandit p) c = p a :=
    Incognita.P012.iSup_meanVec_bernoulliBandit ha
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hle : (p b : ℝ) ≤ p a := by
    rcases eq_or_ne b a with rfl | hba
    · exact le_rfl
    · exact (ha b hba).le
  rw [show ⨆ c, (LMLExplore.Bandits.bernoulliBandit p c)[id] = (p a : ℝ) from hsup, hsup,
    LMLExplore.Bandits.bernoulliBandit_apply, hkinf hle (hp a).2, meanVec,
    LMLExplore.Bandits.integral_id_bernoulliBandit]

/-- **Implication** (the claims of [INC-P012, Corollary `cor:order`] on HY, for `Θ = Θ_B`, with
[INC-P006, Proposition `prop:kinf`(iv)] and the constants of Corollary `cor:bernoulli` ⇒ Corollary
`cor:bernoulli`(iii)): `C_𝒫(θ) = C(θ)` on `Θ_B`. -/
lemma bernoulli_hy_of_order_hy
    (horder : IsStructuredClass (bernoulliClass α) →
      (∀ θ ∈ bernoulliClass α, 0 < allLawsConstant θ ∧ allLawsConstant θ < ⊤) ∧
      InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g (bernoulliClass α) ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ bernoulliClass α →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) * allLawsConstant θ)))
    (hkinf : ∀ {p : I} {μ : ℝ}, (p : ℝ) ≤ μ → μ < 1 →
      LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ)
    (hconst : IsStructuredClass (bernoulliClass α) ∧
      ∀ θ ∈ bernoulliClass α,
        boundaryConstant (bernoulliClass α) θ = structuredConstant (bernoulliClass α) θ ∧
          structuredConstant (bernoulliClass α) θ =
            ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
              LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c)) :
    InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g (bernoulliClass α) ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ bernoulliClass α →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) * structuredConstant (bernoulliClass α) θ)) := by
  obtain ⟨-, hinfo, h⟩ := horder hconst.1
  refine ⟨hinfo, fun g x hx hg ↦ ⟨(h g x hx hg).1, fun θ _ hθ ↦ ?_⟩⟩
  rw [(hconst.2 θ hθ).2, ← allLawsConstant_eq_sum_klBer hkinf hθ]
  exact (h g x hx hg).2 θ hθ

/-- The claims of [INC-P012, Corollary `cor:bernoulli`(iii)] on HY pass to every class
`Θ ⊆ Θ_B`, with the constant `∑_{b ≠ a⋆(θ)} Δ_b / kl(m_b, m⋆)` of `Θ_B`: a learner consistent on
`Θ_B` is consistent on `Θ`. -/
private lemma hy_of_subset_bernoulliClass
    (hhy : InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g (bernoulliClass α) ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ bernoulliClass α →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) * structuredConstant (bernoulliClass α) θ)))
    (hconst : ∀ θ ∈ bernoulliClass α, structuredConstant (bernoulliClass α) θ =
      ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
        LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c))
    (hΘ : Θ ⊆ bernoulliClass α) :
    InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 < x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ Θ →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) *
                ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
                  LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c))) := by
  refine ⟨hhy.1, fun g x hx hg ↦ ⟨(hhy.2 g x hx.le hg).1.mono hΘ, fun θ _ hθ ↦ ?_⟩⟩
  rw [← hconst θ (hΘ hθ)]
  exact (hhy.2 g x hx.le hg).2 θ (hΘ hθ)

/-- **Implication** ([INC-P012, Corollary `cor:bernoulli`(iii) and its constants] ⇒ Corollary
`cor:unimodal`(ii)): `Θ_U ⊆ Θ_B`, and the limit of HY does not depend on the class. -/
lemma unimodal_hy_of_bernoulli_hy
    (hhy : InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g (bernoulliClass α) ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ bernoulliClass α →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) * structuredConstant (bernoulliClass α) θ)))
    (hconst : ∀ θ ∈ bernoulliClass α, structuredConstant (bernoulliClass α) θ =
      ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
        LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c))
    (G : SimpleGraph α) (hΘ : Θ = unimodalClass G) :
    InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 < x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ Θ →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) *
                ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
                  LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c))) :=
  hy_of_subset_bernoulliClass hhy hconst fun _ hθ ↦ (hΘ ▸ hθ : _ ∈ unimodalClass G).1

/-- **Implication** ([INC-P012, Corollary `cor:bernoulli`(iii) and its constants] ⇒ Corollary
`cor:lipschitz`(ii)): `Θ_Lip ⊆ Θ_B`, and the limit of HY does not depend on the class. The
hypotheses of the corollary on `d` and `L` are not needed. -/
lemma lipschitz_hy_of_bernoulli_hy
    (hhy : InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g (bernoulliClass α) ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ bernoulliClass α →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) * structuredConstant (bernoulliClass α) θ)))
    (hconst : ∀ θ ∈ bernoulliClass α, structuredConstant (bernoulliClass α) θ =
      ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
        LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c))
    (d : α → α → ℝ) (L : ℝ) (hΘ : Θ = lipschitzClass d L) :
    InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ (hy 1 2 g : Algorithm Unit α ℝ)) ∧
      ∀ (g : Grid (Fintype.card α)) (x : ℝ), 1 < x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (hy 1 2 g : Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : Kernel α ℝ) [IsMarkovKernel θ], θ ∈ Θ →
            Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap θ b *
                ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
                  ∂(trajMeasure (hy 1 2 g) (Environment.bandit θ))) / Real.log (g.t ℓ)))
              atTop (𝓝 (ENNReal.ofReal (x ^ 2) *
                ∑ b ∈ Finset.univ.erase (bestArm θ), ENNReal.ofReal (gap θ b) /
                  LMLExplore.klBer (meanVec θ b) (⨆ c, meanVec θ c))) :=
  hy_of_subset_bernoulliClass hhy hconst fun _ hθ ↦ (hΘ ▸ hθ : _ ∈ lipschitzClass d L).1

end Structured

/-! ### The class of all laws at `θ° = (Ber(1/2), Ber(0))` -/

/-- **Implication** ([INC-P000, Theorem `thm:lower`] and [INC-P006, Proposition `prop:kinf`(iv)] ⇒
the first claim of [INC-P012, Corollary `cor:contrast`]): at `θ°` the constant of P000 is
`𝒦_inf(Ber(0), 1/2) = kl(0, 1/2) = log 2`. P000 gives the bound for every instance of `𝒫`, every
sub-optimal arm and `x ≥ 1`. -/
lemma contrast_count_lower_of_lower_limsup {g : Grid (Fintype.card Bool)}
    {alg : Algorithm Unit Bool ℝ} {x : ℝ}
    (hlower : ∀ (ν : Kernel Bool ℝ) [IsMarkovKernel ν], ν ∈ unitBandits Bool →
      ∀ {a : Bool}, 0 < gap ν a →
        ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ))
    (hkinf : ∀ {p : I} {μ : ℝ}, (p : ℝ) ≤ μ → μ < 1 →
      LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ) :
    ENNReal.ofReal (x ^ 2 / Real.log 2) ≤
      limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action false (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (twoArmInstance 0)))) / Real.log (g.t ℓ)))
        atTop := by
  have hconst : (LMLExplore.Bandits.dInf unitLaws (twoArmInstance 0 false)
      (⨆ b, ∫ y, id y ∂(twoArmInstance 0 b))).toReal = Real.log 2 := by
    have hsup : (⨆ b, ∫ y, id y ∂(twoArmInstance 0 b)) = 1 / 2 := by
      rw [Incognita.P012.iSup_meanVec_twoArmInstance]
      norm_num
    have hlaw : twoArmInstance 0 false = bernoulliMeasure (1 : ℝ) 0 (0 : I) := by
      simp [twoArmInstance]
    rw [hsup, hlaw, hkinf (by norm_num) (by norm_num), Set.Icc.coe_zero,
      LMLExplore.klBer_zero_left (by norm_num), ← Real.log_inv]
    norm_num
    exact Real.log_nonneg (by norm_num)
  have h := hlower (twoArmInstance 0) (Incognita.P012.twoArmInstance_mem_unitBandits (by simp))
    (Incognita.P012.gap_pos_of_lt_half (by simp) false (by simp))
  rw [hconst] at h
  refine le_of_forall_lt fun c hcx ↦ ?_
  obtain ⟨c', hcc', hc'⟩ := exists_between hcx
  have hc'top : c' ≠ ∞ := (hc'.trans ENNReal.ofReal_lt_top).ne
  refine hcc'.trans_le (le_limsup_of_frequently_le ((h c'.toReal ?_).mono fun ℓ hℓ ↦ ?_)
    (by isBoundedDefault))
  · exact (ENNReal.lt_ofReal_iff_toReal_lt hc'top).1 hc'
  · rw [← ENNReal.ofReal_toReal hc'top]
    exact ENNReal.ofReal_le_ofReal hℓ.le

/-! ### The lower bound against the upper bound on `Θ_{q,r}` -/

/-- For every integer `n ≥ 2` some grid has `x_ℓ = n` for every `ℓ ≥ 2`: the grid
`t_ℓ = s ^ (n ^ (ℓ - 1))`, `ℓ ≥ 1`, with `s = max(2, K)`. The doubly exponential grid `𝖣_s` of
[INC-P006, Definition `def:exgrids`] is the case `n = 2`. -/
lemma exists_grid_ratio_eq (K : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : Grid K, ∀ ℓ, 2 ≤ ℓ → g.ratio ℓ = n := by
  have hs : 2 ≤ max 2 K := le_max_left 2 K
  have hmono : StrictMono fun ℓ : ℕ ↦ if ℓ = 0 then 0 else max 2 K ^ n ^ (ℓ - 1) := by
    refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · simp only [show ℓ ≠ 0 by omega, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨⟨_, by simp, hmono, by simp⟩, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hlog : 0 < Real.log (max 2 K : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max 2 K by omega))
  have hn0 : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [Grid.ratio_of_two_le _ hℓ, Grid.logEnd, Grid.logEnd, show m + 2 - 1 = m + 1 by omega]
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.cast_pow, Real.log_pow]
  rw [pow_succ, div_eq_iff (mul_pos hn0 hlog).ne']
  ring

/-- If `x² D / (k + 2 (x - 1) B) ≤ (1 + ε) x D / C` in `[0, ∞]` for every `ε > 0` and every integer
`x ≥ 2`, with `0 < D < ∞` and `0 < k < ∞`, then `C ≤ 2 B`. -/
private lemma le_two_mul_of_forall_div_le {D : ℝ} (hD : 0 < D) {k B C : ℝ≥0∞} (hk0 : k ≠ 0)
    (hk : k ≠ ∞) (h : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal ((n : ℝ) ^ 2 * D) / (k + ENNReal.ofReal (2 * ((n : ℝ) - 1)) * B) ≤
        ENNReal.ofReal ((1 + ε) * (n * D)) / C) :
    C ≤ 2 * B := by
  rcases eq_or_ne B ∞ with rfl | hB
  · simp
  rcases eq_or_ne C 0 with rfl | hC0
  · exact zero_le
  have hC : C ≠ ∞ := by
    rintro rfl
    have h2 := h 1 one_pos 2 le_rfl
    rw [ENNReal.div_top, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne' h2
    · exact ENNReal.add_ne_top.2 ⟨hk, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩ h2
  have hc : 0 < C.toReal := ENNReal.toReal_pos hC0 hC
  have hkr : 0 < k.toReal := ENNReal.toReal_pos hk0 hk
  have hb : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  -- the inequality in `ℝ`, divided by `x D`
  have hreal (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 2 ≤ n) :
      C.toReal ≤ (1 + ε) * (k.toReal / n + 2 * B.toReal) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnb : 0 ≤ 2 * ((n : ℝ) - 1) * B.toReal := mul_nonneg (by linarith) hb
    have h1 := h ε hε n hn
    rw [← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_toReal hC,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hkr.le hnb,
      ← ENNReal.ofReal_div_of_pos (by linarith), ← ENNReal.ofReal_div_of_pos hc,
      ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_div_iff₀ (by linarith) hc] at h1
    have h2 : C.toReal * n ≤ (1 + ε) * (k.toReal + 2 * (n - 1) * B.toReal) :=
      le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < n * D by positivity)
    have h3 : (1 + ε) * (k.toReal + 2 * (n - 1) * B.toReal) ≤
        (1 + ε) * (k.toReal / n + 2 * B.toReal) * n := by
      have h4 : k.toReal / n * n = k.toReal := div_mul_cancel₀ _ (by positivity)
      rw [mul_assoc (1 + ε) (k.toReal / n + 2 * B.toReal)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact le_of_mul_le_mul_right (h2.trans h3) (by linarith)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) * (k.toReal / n + 2 * B.toReal)) atTop
      (𝓝 ((1 + 0) * (0 + 2 * B.toReal))) :=
    (hinv.const_add 1).mul ((tendsto_const_div_atTop_nhds_zero_nat _).add_const _)
  have hle : C.toReal ≤ (1 + 0) * (0 + 2 * B.toReal) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hreal _ (by positivity) n hn
  rw [← ENNReal.toReal_le_toReal hC (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith

/-- **Lower bound against upper bound** ([INC-P012, Corollary `cor:twofull`], (i) and (ii) ⇒ the
second inequality of (iii)). `FEML(w, ε)`, `w = (0, 1 / Ch⋆)`, is batched and consistent on
`Θ_{q,r}`, so that the lower bound (i) applies to it: on a grid with ratio limit `x > 1`,
`x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh) ≤ (1 + ε) x (1/2 - q) / Ch⋆`. With `ε → 0` and, on the
grids of `exists_grid_ratio_eq`, `x = n → ∞`, this forces `Ch⋆_{q,r} ≤ 2 Bh_{q,r}`. The inequality
is true (item (iii), proved with Rényi divergences): the two bounds do not contradict each other,
and the ratio of the upper to the lower one tends to `2 Bh / Ch⋆ ≤ 2` as `ε → 0`, `x → ∞`. -/
lemma chernoff_le_two_mul_half_of_twoFull_bounds {q r : I} (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1) {Θ : Set (Kernel Bool ℝ)} [Nonempty Θ]
    {Bh Chs : ℝ≥0∞} {w : Bool → ℝ≥0} {M : ℕ} {eΘ : Fin M ≃ Θ} {e : Fin (Fintype.card Bool) ≃ Bool}
    (hlower : ∀ (g : Grid (Fintype.card Bool)) {x : ℝ}, 1 < x → Tendsto g.ratio atTop (𝓝 x) →
      ∀ alg : Algorithm Unit Bool ℝ, IsBatched alg g → IsConsistentAtBatchEnds alg g Θ →
        ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
            (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
          limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap (twoArmInstance q) b *
            ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit (twoArmInstance q)))) /
                Real.log (g.t ℓ))) atTop ∧
        ENNReal.ofReal x * structuredConstant Θ (twoArmInstance q) <
          ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
            (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh))
    (hupper : ∀ {ε : ℝ}, 0 < ε → IsCovering Θ w ∧
      InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card Bool) ↦ feml eΘ e w ε g) ∧
      ∀ (g : Grid (Fintype.card Bool)) (x : ℝ), 1 < x → Tendsto g.ratio atTop (𝓝 x) →
        IsConsistentAtBatchEnds (feml eΘ e w ε g) g Θ ∧
        limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, gap (twoArmInstance q) b *
            ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (feml eΘ e w ε g) (Environment.bandit (twoArmInstance q)))) /
                Real.log (g.t ℓ))) atTop ≤
          ENNReal.ofReal ((1 + ε) * (x * (1 / 2 - q))) / Chs) :
    Chs ≤ 2 * Bh := by
  have hr' : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hr⟩
  refine le_two_mul_of_forall_div_le (D := 1 / 2 - q) (k := LMLExplore.klBer q r)
    (by linarith) (fun h ↦ ?_) (LMLExplore.klBer_ne_top hr') fun ε hε n hn ↦ ?_
  · have := (LMLExplore.klBer_eq_zero_iff q.property r.property).1 h
    linarith
  obtain ⟨g, hg⟩ := exists_grid_ratio_eq (Fintype.card Bool) hn
  have hgn : Tendsto g.ratio atTop (𝓝 (n : ℝ)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun ℓ hℓ ↦ (hg ℓ hℓ).symm)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨-, hinfo, hfeml⟩ := hupper hε
  obtain ⟨hcons, hle⟩ := hfeml g n hn1 hgn
  exact (hlower g hn1 hgn _ (hinfo.isBatched g) hcons).1.trans hle

/-- **Consequence** of [INC-P012, Corollary `cor:twofull`(i) and (ii)], stated in the text that
follows it: on the class `Θ_{q,r}` and on every grid with ratio limit `x > 1`, the optimal batch-end
constant `κ(θ^q)` [INC-P012, Definition `def:kappa`] satisfies
`x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh) ≤ κ(θ^q) ≤ x (1/2 - q) / Ch⋆` and `κ(θ^q) > x C(θ^q)`. The
lower bound holds for every learner of the infimum, the upper one is that of `FEML(w, ε)`, `ε → 0`.
-/
lemma batchEndConstant_twoFull_bounds {q r : I} (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1) {Θ : Set (Kernel Bool ℝ)}
    (hΘ : Θ = {twoArmInstance q, twoArmInstance r}) {Bh Chs : ℝ≥0∞}
    (hBh : Bh = chernoffCoeff (1 / 2) (twoArmInstance q false) (twoArmInstance r false))
    (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      chernoffCoeff s (twoArmInstance q false) (twoArmInstance r false))
    (g : Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
      batchEndConstant Θ g (twoArmInstance q) ∧
    batchEndConstant Θ g (twoArmInstance q) ≤ ENNReal.ofReal (x * (1 / 2 - q)) / Chs ∧
    ENNReal.ofReal x * structuredConstant Θ (twoArmInstance q) <
      batchEndConstant Θ g (twoArmInstance q) := by
  obtain ⟨-, -, hB0, -, -, hBC, -⟩ := P012.twoFull_constants hq hq2 hr2 hr hΘ hBh hChs
  have hC0 : Chs ≠ 0 := by
    rintro rfl
    simp [nonpos_iff_eq_zero.1 hBC] at hB0
  have hne : Nonempty Θ := ⟨⟨twoArmInstance q, by simp [hΘ]⟩⟩
  have hfin : Finite Θ := by
    rw [hΘ]
    exact Set.toFinite _
  -- `FEML(w, ε)` is one of the learners of the infimum
  have hfeml (ε : ℝ) (hε : 0 < ε) := P012.twoFull_feml hq hq2 hr2 hr hΘ hChs rfl
    (Finite.equivFin Θ).symm (Fintype.equivFin Bool).symm hε
  have hlow : ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
      (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) ≤
        batchEndConstant Θ g (twoArmInstance q) :=
    le_iInf₂ fun alg h ↦
      (P012.twoFull_regret_lower hq hq2 hr2 hr hΘ hBh g hx hg alg h.1 h.2).1
  refine ⟨hlow, ?_, lt_of_lt_of_le ?_ hlow⟩
  · have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * (x * (1 / 2 - q))) / Chs) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((1 + 0) * (x * (1 / 2 - q))) / Chs)) := by
      refine ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal ?_) (Or.inr hC0)
      exact ((tendsto_id.mono_left nhdsWithin_le_nhds).const_add 1).mul_const _
    rw [add_zero, one_mul] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨-, hinfo, h⟩ := hfeml ε hε
    exact (iInf₂_le _ ⟨hinfo.isBatched g, (h g x hx hg).1⟩).trans (h g x hx hg).2
  · obtain ⟨-, hinfo, h⟩ := hfeml 1 one_pos
    exact (P012.twoFull_regret_lower hq hq2 hr2 hr hΘ hBh g hx hg _ (hinfo.isBatched g)
      (h g x hx hg).1).2

/-! ### Finiteness and regularity -/

section Constants

variable {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α] {Θ : Set (Kernel α ℝ)}
  {θ : Kernel α ℝ}

/-- **Consequence** of [INC-P012, Lemma `lem:chernoff`(ii) and (iv)], stated in the text after
Proposition `prop:lower`: if `Λ(θ)` is finite, then `C(θ) < ∞`, for a class `Θ` that may be
infinite. The class `{θ} ∪ Λ(θ)` is finite and has a covering allocation, which satisfies the
constraints of `C(θ)`. -/
lemma structuredConstant_lt_top_of_finite_confusing (hΘ : IsStructuredClass Θ) (hθ : θ ∈ Θ)
    (hfin : (confusing Θ θ).Finite) : structuredConstant Θ θ < ∞ := by
  have hsub : insert θ (confusing Θ θ) ⊆ Θ := Set.insert_subset hθ fun _ hl ↦ hl.1.1
  obtain ⟨w, hw⟩ := P012.exists_isCovering (Θ := insert θ (confusing Θ θ))
    ⟨hsub.trans hΘ.1, fun l hl ↦ hΘ.2 l (hsub hl)⟩ (hfin.insert θ)
  refine lt_of_le_of_lt (iInf₂_le (fun b ↦ (w b : ℝ≥0∞)) fun l hl ↦ ?_)
    (ENNReal.sum_lt_top.2 fun b _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  obtain ⟨s, hs, h1⟩ := hw θ (Set.mem_insert _ _) l (Set.mem_insert_of_mem _ hl)
    (P012.bestArm_ne_of_mem_confusing hl).symm
  exact h1.trans (Finset.sum_le_sum fun b _ ↦ mul_le_mul_right
    (P012.chernoffCoeff_le_klDiv ((hΘ.1 hθ).1 b) ((hΘ.1 hl.1.1).1 b) hs) _)

/-- **Known case** of [INC-P012, Corollary `cor:unimodal`], stated in the text after Definition
`def:regular`: every instance of the Bernoulli class `Θ_B` is regular in `Θ_B`, the unimodal class
of the complete graph. -/
lemma isRegularIn_bernoulliClass [MeasurableSingletonClass α] (hθ : θ ∈ bernoulliClass α) :
    IsRegularIn (bernoulliClass α) θ := by
  classical
  exact ((P012.unimodal_constants (⊤ : SimpleGraph α) P012.unimodalClass_top.symm).2.2 θ hθ).1

end Constants

end Incognita.BatchedBandits.Relations
