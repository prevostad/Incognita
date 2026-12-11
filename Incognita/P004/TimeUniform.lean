/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInfEmpirical
public import Incognita.P004.Moments
public import LMLExplore.EValues.TestSupermartingale.IID
public import LMLExplore.OnlineLearning.UniversalPortfolio
public import LMLExplore.MeasureTheory.Function.LocallyIntegrable

/-! # P004, Lemma `lem:pa-assumptions`(a): upper deviations at the mean, uniformly in time

`Incognita.P004.kinf_time_uniform` ([INC-P004, Lemma `lem:pa-assumptions`(a)]): for `P ∈ ℳ_1` and
`X_1, X_2, …` i.i.d. of law `P`, `ℙ(∃ n ≥ 1 : n 𝒦_inf(P̂_n, m(P)) - log (n + 1) ≥ x) ≤ e^{-x}`.

The proof is the paper's. With `m = m(P) < 1` and `R_l = (1 - X_l)/(1 - m) ≥ 0`, the products
`W_n(θ) = ∏_{l ≤ n} ((1 - θ) + θ R_l)`, `θ ∈ [0, 1]`, are products of i.i.d. e-variables
(`isEVar_bet`), hence test supermartingales, and so is their uniform mixture
`M_n = ∫_0^1 W_n(θ) dθ` (LMLExplore's `ProbabilityTheory.isTestSupermartingale_lintegral`), written
as the mixture over the uniform law of `(1 - θ, θ)` on the simplex of two assets (LMLExplore's
Dirichlet law `LMLExplore.dirichletMeasurePi` of parameters `1`). By the empirical dual formula
(`kinf_empirical_dual`), `exp(n 𝒦_inf(P̂_n, m)) = W_n(θ⋆)` at some `θ⋆ ∈ [0, 1]`, and
`M_n ≥ W_n(θ⋆)/(n + 1)` (Step 3 of the paper, `ofReal_div_le_lintegral_prod`): `W_n(θ)` is the
wealth of a constantly rebalanced portfolio on two assets of price relatives `1` and `R_l`, `M_n`
that of Cover's universal portfolio with the uniform prior, and the factor `n + 1` is LMLExplore's
bound for it. Ville's inequality for `M`
(`ProbabilityTheory.IsTestSupermartingale.measure_exists_le_le`) gives the bound. The
supermartingale argument runs on the canonical space `ℕ → ℝ` with the law `P^ℕ` of the sequence
(Mathlib's `ProbabilityTheory.iIndepFun.hasLaw_infinitePi`), where the filtration is LMLExplore's
`Filtration.piLT`.
-/

@[expose] public section

open MeasureTheory LMLExplore.Bandits Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

open LMLExplore LMLExplore.OnlineLearning in
/-- [INC-P004, proof of Lemma `lem:pa-assumptions`(a), Step 3] **Maximum against mixture.** For
`r_l ≥ 0` and `θ₀ ∈ [0, 1]`, the mixture of the products `∏_{l < n} ((1 - θ) + θ r_l)` over the
uniform law of `(1 - θ, θ)` on the simplex of two assets (the Dirichlet law of parameters `1`) is at
least `∏_{l < n} ((1 - θ₀) + θ₀ r_l)/(n + 1)`: the products are the wealths of the constantly
rebalanced portfolios on the market vectors `(1, r_l)`, and this is the bound of Cover's universal
portfolio with the uniform prior for two assets ([BK99, Theorem 1]; LMLExplore's
`portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one`, in
`LMLExplore.OnlineLearning`). The weight `θ` is read as `max 0 (min (v 1) 1)`, which is `v 1` on
the simplex (the clamp makes every bet of the family an e-variable). -/
lemma ofReal_div_le_lintegral_prod {n : ℕ} {r : ℕ → ℝ} (hr : ∀ l, 0 ≤ r l) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal ((∏ l ∈ range n, (1 - θ₀ + θ₀ * r l)) / (n + 1)) ≤
      ∫⁻ v, ∏ i : Fin n, ENNReal.ofReal (1 - max 0 (min (v 1) 1) + max 0 (min (v 1) 1) * r i)
        ∂(LMLExplore.dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ)) := by
  set F := dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ) with hFdef
  have : IsProbabilityMeasure F := isProbabilityMeasure_dirichletMeasurePi fun _ ↦ one_pos
  have hF := ae_mem_simplex_dirichletMeasurePi (fun _ : Fin 2 ↦ (1 : ℝ))
  -- the market vectors `(1, r_l)`
  set w : ℕ → Fin 2 → ℝ := fun l ↦ ![1, r l] with hw_def
  have hw : ∀ t < n, 0 ≤ w t := fun t _ i ↦ by
    fin_cases i
    · simp [hw_def]
    · simpa [hw_def] using hr t
  have hdot (v : Fin 2 → ℝ) (l : ℕ) : v ⬝ᵥ w l = v 0 + v 1 * r l := by
    simp [hw_def, dotProduct, Fin.sum_univ_two]
  -- on the simplex, the integrand is the wealth of the constantly rebalanced portfolio `v`
  have hpt : ∀ v ∈ simplex (Fin 2), ENNReal.ofReal (portfolioWealth w (fun _ ↦ v) n) =
      ∏ i : Fin n, ENNReal.ofReal (1 - max 0 (min (v 1) 1) + max 0 (min (v 1) 1) * r i) := by
    intro v hv
    obtain ⟨hv01, hvs⟩ := mem_simplex_iff.1 hv
    have h01 : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hvs
    have hv0 := hv01 0
    have hv1 := hv01 1
    rw [min_eq_left (by linarith), max_eq_right hv1,
      Fin.prod_univ_eq_prod_range (fun i ↦ ENNReal.ofReal (1 - v 1 + v 1 * r i)) n,
      ← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ by nlinarith [hr l], portfolioWealth_def]
    congr 1
    refine prod_congr rfl fun l _ ↦ ?_
    rw [hdot]
    linarith
  have hint : Integrable (fun v ↦ portfolioWealth w (fun _ ↦ v) n) F :=
    (continuous_portfolioWealth_const w n).continuousOn.integrable_of_ae_mem
      (isCompact_simplex (Fin 2)) hF
  have hnn : 0 ≤ᵐ[F] fun v ↦ portfolioWealth w (fun _ ↦ v) n := by
    filter_upwards [hF] with v hv
    exact portfolioWealth_nonneg hw fun _ _ ↦ (mem_simplex_iff.1 hv).1
  rw [← lintegral_congr_ae (hF.mono hpt), ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Cover's bound for the portfolio `(1 - θ₀, θ₀)`, with `binom(n + 1, 1) = n + 1`
  have hu : ![1 - θ₀, θ₀] ∈ simplex (Fin 2) :=
    mem_simplex_iff.2 ⟨fun i ↦ by fin_cases i <;> simp [hθ₀.1, hθ₀.2], by simp [Fin.sum_univ_two]⟩
  have hC := portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one hw
    (fun _ _ ↦ rfl) hu
  rw [portfolioWealth_eq_integral hF hw fun _ _ ↦ rfl] at hC
  have hW : portfolioWealth w (fun _ ↦ ![1 - θ₀, θ₀]) n = ∏ l ∈ range n, (1 - θ₀ + θ₀ * r l) := by
    rw [portfolioWealth_def]
    refine prod_congr rfl fun l _ ↦ ?_
    rw [hdot]
    simp
  have hch : (n + 2 - 1).choose (2 - 1) = n + 1 := by
    rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right]
    omega
  rw [hW, Fintype.card_fin, hch] at hC
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast hC

/-- [INC-P004, proof of Lemma `lem:pa-assumptions`(a), Steps 1 and 3] For `m < 1`, `n ≥ 1` points
`y_l ≤ 1` and a real `x` with `x ≤ n 𝒦_inf(P̂[y_{1:n}], m) - log (n + 1)` (in `EReal`), the mixture
`M_n = ∫_0^1 ∏_{l < n} ((1 - θ) + θ (1 - y_l)/(1 - m)) dθ` (over the uniform law on the simplex of
two assets) is at least `e^x`: by the empirical dual formula (`kinf_empirical_dual`)
`exp(n 𝒦_inf(P̂, m))` is the product at some `θ⋆ = λ⋆ (1 - m)`, and `M_n` is at least that value
over `n + 1` (`ofReal_div_le_lintegral_prod`). -/
lemma ofReal_exp_le_lintegral_prod {m : ℝ} (hm : m < 1) {y : ℕ → ℝ} (hy : ∀ l, y l ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (x : EReal) ≤ ((n : ℝ) : EReal) * ((dInf semiBoundedLaws
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (y l)) m : ℝ≥0∞) : EReal) -
      ((Real.log (n + 1) : ℝ) : EReal)) :
    ENNReal.ofReal (Real.exp x) ≤ ∫⁻ v, ∏ i : Fin n, ENNReal.ofReal
      (1 - max 0 (min (v 1) 1) + max 0 (min (v 1) 1) * ((1 - y i) / (1 - m)))
        ∂(LMLExplore.dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ)) := by
  have hc : 0 < 1 - m := by linarith
  obtain ⟨hK, hG⟩ := kinf_empirical_dual hm hn (x := y) fun l _ ↦ hy l
  obtain ⟨lam, hlam, hlameq⟩ := hG.1
  set K := (dInf semiBoundedLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (y l)) m).toReal
  -- the dual variable `θ⋆ = λ⋆ (1 - m) ∈ [0, 1]`
  have hθ : lam * (1 - m) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hlam.1 hc.le, ?_⟩
    have := mul_le_mul_of_nonneg_right hlam.2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  have hprod : ∏ l ∈ range n, (1 - lam * (1 - m) + lam * (1 - m) * ((1 - y l) / (1 - m))) =
      ∏ l ∈ range n, (1 - lam * (y l - m)) := by
    refine prod_congr rfl fun l _ ↦ ?_
    field_simp
    ring
  -- the event in real numbers
  rw [← EReal.coe_ennreal_toReal hK, ← EReal.coe_mul, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hx
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hexp : Real.exp x ≤ Real.exp (n * K) / (n + 1) := by
    calc Real.exp x ≤ Real.exp (n * K - Real.log (n + 1)) := Real.exp_le_exp.2 hx
      _ = Real.exp (n * K) / (n + 1) := by rw [Real.exp_sub, Real.exp_log hn1]
  refine le_trans ?_ (ofReal_div_le_lintegral_prod (r := fun l ↦ (1 - y l) / (1 - m))
    (fun l ↦ div_nonneg (by linarith [hy l]) hc.le) hθ)
  refine ENNReal.ofReal_le_ofReal (hexp.trans_eq ?_)
  beta_reduce at hlameq
  rw [hprod, hlameq]

section Bet

open ProbabilityTheory

/-- [INC-P004, proof of Lemma `lem:pa-assumptions`(a), Step 2] For a law `P` on `(-∞, 1]` with mean
`m < 1` and `t ∈ [0, 1]`, the `ENNReal.ofReal` of the bet `x ↦ (1 - t) + t (1 - x)/(1 - m)` is an
e-variable under `{P}`: it is measurable and its expectation under `P` is at most `1`. (The proof
shows that the real bet is nonnegative `P`-almost surely, so that the expectation is exactly `1`.)
-/
lemma isEVar_bet {P : Measure ℝ} (hP : P ∈ semiBoundedLaws) (hm : ∫ y, id y ∂P < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsEVar (fun x ↦ ENNReal.ofReal (1 - t + t * ((1 - x) / (1 - ∫ y, id y ∂P)))) {P} := by
  obtain ⟨hprob, hle, hint⟩ := hP
  have hc : 0 < 1 - ∫ y, id y ∂P := by linarith
  refine ⟨by fun_prop, fun Q hQ ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hQ]
  have hnn : 0 ≤ᵐ[P] fun x ↦ 1 - t + t * ((1 - x) / (1 - ∫ y, id y ∂P)) := by
    filter_upwards [hle] with x hx
    have : 0 ≤ (1 - x) / (1 - ∫ y, id y ∂P) := div_nonneg (by linarith) hc.le
    change 0 ≤ _
    nlinarith [mul_nonneg ht.1 this, ht.2]
  have hx : Integrable (fun x : ℝ ↦ x) P := hint
  have h1 : Integrable (fun x : ℝ ↦ 1 - x) P := (integrable_const 1).sub hx
  have h2 : Integrable (fun x ↦ t * ((1 - x) / (1 - ∫ y, id y ∂P))) P :=
    (h1.div_const _).const_mul _
  have hI : Integrable (fun x ↦ 1 - t + t * ((1 - x) / (1 - ∫ y, id y ∂P))) P :=
    (integrable_const _).add h2
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn,
    integral_add (integrable_const _) h2, integral_const_mul, integral_div,
    integral_sub (integrable_const _) hx]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [show ∫ x, x ∂P = ∫ y, id y ∂P from rfl, div_self hc.ne']
  simp

end Bet

/-- [INC-P004, Lemma `lem:pa-assumptions`(a)] Let `P ∈ ℳ_1`, let `X_1, X_2, …` be i.i.d. of law
`P`, and `P̂_n = P̂[X_{1:n}]`. For every `x ∈ ℝ`,
`ℙ(∃ n ≥ 1 : n 𝒦_inf(P̂_n, m(P)) - log (n + 1) ≥ x) ≤ e^{-x}`.

Proof (the paper's): on the canonical space `ℕ → ℝ` with the law `P^ℕ` of the sequence, the
products of the bets `(1 - θ) + θ (1 - X_l)/(1 - m)` (`isEVar_bet`) are test supermartingales
(LMLExplore's `ProbabilityTheory.IsEVar.isTestSupermartingale_prod_piLT`), and so is their uniform
mixture over `θ ∈ [0, 1]` (`ProbabilityTheory.isTestSupermartingale_lintegral`, over the uniform
law of `(1 - θ, θ)` on the simplex), which starts at `1`. On the event, outside the null set where
some `X_l > 1`, the mixture reaches `e^x`
(`ofReal_exp_le_lintegral_prod`), so Ville's inequality
(`ProbabilityTheory.IsTestSupermartingale.measure_exists_le_le`) bounds its probability by
`e^{-x}`. The hypothesis `[IsProbabilityMeasure ℙ]` is not used, since the law of the sequence
is a probability measure (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem kinf_time_uniform {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 1 \
      {MeasureTheory.Measure.dirac 1})
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) (x : ℝ) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ (x : EReal) ≤
        ((n : ℝ) : EReal) * ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
          (∫ y, id y ∂P) : ENNReal) : EReal) - ((Real.log (n + 1) : ℝ) : EReal)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  have hPS : P ∈ semiBoundedLaws := semiBoundedMomentLaws_subset 1 hP.1
  have hm : ∫ y, id y ∂P < 1 := integral_id_lt_one_of_ne_dirac hPS hP.2
  have : IsProbabilityMeasure P := hPS.1
  set m := ∫ y, id y ∂P with hm_def
  -- the law `P^ℕ` of the sequence
  set Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  have hY : ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) Q ℙ :=
    hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
  -- the bets, with the clamped dual variable `max 0 (min (v 1) 1) ∈ [0, 1]`
  have ht01 (v : Fin 2 → ℝ) : max 0 (min (v 1) 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hW (v : Fin 2 → ℝ) : ProbabilityTheory.IsTestSupermartingale (fun n y ↦ ∏ i : Fin n,
      ENNReal.ofReal (1 - max 0 (min (v 1) 1) + max 0 (min (v 1) 1) * ((1 - y i) / (1 - m))))
      Filtration.piLT {Q} :=
    ((isEVar_bet hPS hm (ht01 v)).isTestSupermartingale_prod_piLT
      (fun _ h ↦ h ▸ inferInstance)).anti_set
      (Set.singleton_subset_iff.2 (ProbabilityTheory.infinitePi_mem_iidNull rfl))
  -- their mixture under the uniform law on the simplex of two assets
  have : IsProbabilityMeasure (LMLExplore.dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ)) :=
    LMLExplore.isProbabilityMeasure_dirichletMeasurePi fun _ ↦ one_pos
  have hM := ProbabilityTheory.isTestSupermartingale_lintegral
    (π := LMLExplore.dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ h ↦ h ▸ inferInstance) ?_
    hW
  swap
  · intro n
    have h1 : Measurable[(inferInstance : MeasurableSpace (Fin 2 → ℝ)).prod (Filtration.piLT n)]
        fun p : (Fin 2 → ℝ) × (ℕ → ℝ) ↦ max 0 (min (p.1 1) 1) :=
      (by fun_prop : Continuous fun v : Fin 2 → ℝ ↦ max 0 (min (v 1) 1)).measurable.comp
        measurable_fst
    refine Finset.measurable_prod _ fun i _ ↦ Measurable.ennreal_ofReal ?_
    have h2 : Measurable[(inferInstance : MeasurableSpace (Fin 2 → ℝ)).prod (Filtration.piLT n)]
        fun p : (Fin 2 → ℝ) × (ℕ → ℝ) ↦ p.2 i :=
      (Filtration.measurable_piLT_apply i.isLt).comp measurable_snd
    exact (measurable_const.sub h1).add (h1.mul ((measurable_const.sub h2).div_const _))
  -- Ville's inequality at the level `e^x`
  set C := ENNReal.ofReal (Real.exp x) with hC
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos x)).ne'
  have hville := hM.measure_exists_le_le (Set.mem_singleton Q) hC0
  have hM0 : (∫⁻ y, (∫⁻ v, ∏ i : Fin 0, ENNReal.ofReal
      (1 - max 0 (min (v 1) 1) + max 0 (min (v 1) 1) * ((1 - y i) / (1 - m)))
        ∂(LMLExplore.dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ))) ∂Q) / C =
      ENNReal.ofReal (Real.exp (-x)) := by
    simp only [Finset.univ_eq_empty, prod_empty, one_mul, lintegral_const, measure_univ, one_div,
      hC]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos x), ← Real.exp_neg]
  rw [hM0] at hville
  -- the null set where some `X_l > 1`
  have hB : Q {y | ∃ l, 1 < y l} = 0 := by
    rw [Set.ofPred_exists]
    refine measure_iUnion_null fun l ↦ ?_
    have : Q {y | 1 < y l} = P (Set.Ioi 1) := by
      rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) l,
        Measure.map_apply (measurable_pi_apply l) measurableSet_Ioi]
      rfl
    rw [this]
    exact measure_eq_zero_iff_ae_notMem.2 (hPS.2.1.mono fun x hx h ↦ not_lt.2 hx h)
  -- the event lies in the preimage of the two sets
  set A := {y : ℕ → ℝ | ∃ n, C ≤ ∫⁻ v, ∏ i : Fin n, ENNReal.ofReal
      (1 - max 0 (min (v 1) 1) + max 0 (min (v 1) 1) * ((1 - y i) / (1 - m)))
        ∂(LMLExplore.dirichletMeasurePi fun _ : Fin 2 ↦ (1 : ℝ))} with hA
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const (hM.measurable n)
  have hBm : MeasurableSet {y : ℕ → ℝ | ∃ l, 1 < y l} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun l ↦ measurableSet_lt measurable_const (measurable_pi_apply l)
  calc _ ≤ ℙ ((fun ω i ↦ X i ω) ⁻¹' (A ∪ {y | ∃ l, 1 < y l})) := by
        refine measure_mono fun ω ⟨n, hn, hxn⟩ ↦ ?_
        by_cases hb : ∃ l, 1 < X l ω
        · exact Or.inr hb
        push Not at hb
        exact Or.inl ⟨n, ofReal_exp_le_lintegral_prod hm hb hn hxn⟩
    _ = Q (A ∪ {y | ∃ l, 1 < y l}) := by
        rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable (hAm.union hBm)]
    _ ≤ Q A + Q {y | ∃ l, 1 < y l} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-x)) := by rw [hB, add_zero]; exact hville

end Incognita.P004
