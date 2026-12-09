/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P001.RiskSemicontinuous
public import Mathlib.Topology.Sion

/-! # P001, `prop:four`(a): the minimax theorem

The proof of the frozen statement `Incognita.Statements.P001.four_minimax`: `V_K` is the supremum
of the Bayes values `B_K(Π)` over the finitely supported priors `Π`.

As in the paper, by Sion's minimax theorem (Mathlib's `Sion.minimax'`, with values in `[0, ∞]`).
The paper takes for `E` the finite signed measures on `Ω` with the weak topology and for `F` the
finitely supported signed measures on `ℝ^K` with the coarsest topology making `Π ↦ ∫ r(Q, h) Π(dh)`
continuous. Here, without new types:

* `E = (Ω →ᵇ ℝ) → ℝ` (product topology), and `𝒲` is sent into `E` by `Q ↦ (φ ↦ E_Q[φ])`, which
  is continuous and injective on the probability measures, and affine; its image is convex and
  compact (`lem:g-compact`(iii)). The lower semicontinuity of `Q ↦ ∫ r(Q, h) Π(dh)` on `𝒲`
  (`lem:g-min`(ii)) passes to the image, whose sublevel sets are images of compact sets;
* `F = 𝒫(Ω) → ℝ` (product topology), and a finitely supported prior `Π` is sent to the vector
  `Q ↦ ∫ r(Q, h) Π(dh)` (`0` outside `𝒲`), which is affine on the priors; the payoff
  `f(x, y) = y(Q_x)` is the evaluation at the limit policy `Q_x` of `x`, continuous and linear in
  `y`.

When `𝒲` is empty both sides are `∞` (the paper does not need this case).

## Main statements

* `Incognita.P001.four_minimax` [INC-P001, Proposition `prop:four`(a)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal BoundedContinuousFunction

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Minimax

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

omit [Nontrivial α] [DecidableEq α] in
/-- The supremum over the finitely supported priors `Π` of `∫ r(Q, h) Π(dh)` is
`sup_h r(Q, h)`: Dirac masses give `≥`, and an average is at most the supremum. -/
lemma iSup_lintegral_risk_eq (Q : Measure (Omega α)) :
    ⨆ (p : Measure (α → ℝ)) (_ : IsProbabilityMeasure p ∧ ∃ s : Finset (α → ℝ), p (↑s)ᶜ = 0),
      ∫⁻ h, risk α Q h ∂p = ⨆ h, risk α Q h := by
  refine le_antisymm (iSup₂_le fun p ⟨hp, _⟩ ↦ ?_) (iSup_le fun h ↦ ?_)
  · calc ∫⁻ h, risk α Q h ∂p ≤ ∫⁻ _, ⨆ h, risk α Q h ∂p :=
          lintegral_mono fun h ↦ le_iSup (risk α Q ·) h
      _ = ⨆ h, risk α Q h := by simp
  · refine le_iSup₂_of_le (Measure.dirac h) ⟨inferInstance, {h}, ?_⟩ (by simp [lintegral_dirac])
    simp [Measure.dirac_apply' _ (measurableSet_singleton h).compl]

/-- For a limit policy `Q` and a prior `Π` carried by a finite set, `∫ r(Q, h) Π(dh) < ∞`
(`r(Q, h) ≤ max h - min h`, `lem:g-cont`). -/
lemma lintegral_risk_ne_top {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    {p : Measure (α → ℝ)} [IsProbabilityMeasure p] {s : Finset (α → ℝ)} (hs : p (↑s)ᶜ = 0) :
    ∫⁻ h, risk α Q h ∂p ≠ ⊤ := by
  have hae : ∀ᵐ h ∂p, risk α Q h ≤ ∑ h' ∈ s, risk α Q h' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs] with h hh
    exact Finset.single_le_sum (f := fun h' ↦ risk α Q h') (fun _ _ ↦ bot_le)
      (by simpa using hh)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae)
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.sum_ne_top.2 fun h' _ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (risk_le_spread hQ h')

omit [Nontrivial α] in
/-- An infimum over the limit policies, as measures or as probability measures. -/
lemma iInf_isLimitPolicy_eq (g : Measure (Omega α) → ℝ≥0∞) :
    ⨅ (Q : Measure (Omega α)) (_ : IsLimitPolicy α Q), g Q =
      ⨅ Q ∈ {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure _)},
        g (Q : Measure _) := by
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ iInf₂_le (f := fun (Q : Measure (Omega α))
    (_ : IsLimitPolicy α Q) ↦ g Q) (Q : Measure _) hQ) (le_iInf₂ fun Q hQ ↦ ?_)
  have := hQ.isProbabilityMeasure
  exact iInf₂_le (f := fun (Q : ProbabilityMeasure (Omega α)) (_ : Q ∈ {Q :
    ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure _)}) ↦ g (Q : Measure _))
    (⟨Q, this⟩ : ProbabilityMeasure _) hQ

end Minimax

-- The frozen statement's `⨆` in `ℝ≥0∞` is elaborated without Mathlib's
-- `CompleteLattice.toCompletePartialOrder` (not imported there): erased here too, so that the
-- `SupSet` instance, hence the type, is the same term.
attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- [INC-P001, Proposition `prop:four`(a)] For every `K ≥ 2`, `V_K` is the supremum of the Bayes
values `B_K(Π)` over the finitely supported priors `Π` on `ℝ^K`, in `[0, ∞]`. By Sion's minimax
theorem, as in the paper, with the spaces of the module docstring. -/
theorem four_minimax
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α =
      ⨆ (prior : MeasureTheory.Measure (α → ℝ))
        (_ : MeasureTheory.IsProbabilityMeasure prior)
        (_ : ∃ s : Finset (α → ℝ), prior (↑s)ᶜ = 0),
        Incognita.StochasticBandits.LimitGame.bayesValue α prior := by
  classical
  set P : Set (Measure (α → ℝ)) :=
    {p | IsProbabilityMeasure p ∧ ∃ s : Finset (α → ℝ), p (↑s)ᶜ = 0}
  have hRHS : (⨆ (prior : Measure (α → ℝ)) (_ : IsProbabilityMeasure prior)
      (_ : ∃ s : Finset (α → ℝ), prior (↑s)ᶜ = 0), bayesValue α prior) =
      ⨆ p ∈ P, bayesValue α p :=
    iSup_congr fun p ↦ (iSup_and (p := IsProbabilityMeasure p)
      (q := ∃ s : Finset (α → ℝ), p (↑s)ᶜ = 0) (s := fun _ ↦ bayesValue α p)).symm
  rw [hRHS]
  by_cases hW : ∃ Q : Measure (Omega α), IsLimitPolicy α Q
  swap
  · -- `𝒲` is empty: both sides are `∞`.
    simp only [not_exists] at hW
    have hv : value α = ⊤ := by simp [value, hW]
    rw [hv, eq_comm, ← top_le_iff]
    refine le_iSup₂_of_le (Measure.dirac 0) ⟨inferInstance, {0}, ?_⟩ (by simp [bayesValue, hW])
    simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : α → ℝ)).compl]
  obtain ⟨Q₀, hQ₀⟩ := hW
  set W : Set (ProbabilityMeasure (Omega α)) := {Q | IsLimitPolicy α (Q : Measure _)}
  -- The embedding of the probability measures in `E = (Ω →ᵇ ℝ) → ℝ`.
  set emb : ProbabilityMeasure (Omega α) → ((Omega α →ᵇ ℝ) → ℝ) :=
    fun Q φ ↦ ∫ ω, φ ω ∂(Q : Measure _) with hemb
  have emb_inj : Function.Injective emb := fun Q Q' h ↦
    ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ congrFun h φ)
  have emb_cont : Continuous emb :=
    continuous_pi fun φ ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
  set inv := Function.invFunOn emb W
  have inv_emb : ∀ Q ∈ W, inv (emb Q) = Q := fun Q hQ ↦
    emb_inj (Function.invFunOn_eq ⟨Q, hQ, rfl⟩)
  -- The vectors of the priors in `F = 𝒫(Ω) → ℝ`, and the payoff.
  set L : Measure (α → ℝ) → (ProbabilityMeasure (Omega α) → ℝ) := fun p Q ↦
    if IsLimitPolicy α (Q : Measure _) then (∫⁻ h, risk α (Q : Measure _) h ∂p).toReal else 0
    with hL
  set f : ((Omega α →ᵇ ℝ) → ℝ) → (ProbabilityMeasure (Omega α) → ℝ) → ℝ≥0∞ :=
    fun x y ↦ ENNReal.ofReal (y (inv x)) with hfdef
  have hf : ∀ Q ∈ W, ∀ p ∈ P, f (emb Q) (L p) = ∫⁻ h, risk α (Q : Measure _) h ∂p := by
    rintro Q hQ p ⟨hp, s, hs⟩
    simp only [hfdef, hL, inv_emb Q hQ, show IsLimitPolicy α (Q : Measure _) from hQ, ↓reduceIte]
    exact ENNReal.ofReal_toReal (lintegral_risk_ne_top hQ hs)
  -- Mixtures of limit policies.
  have hmix : ∀ Q ∈ W, ∀ Q' ∈ W, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ Q'' ∈ W,
      (Q'' : Measure (Omega α)) = ENNReal.ofReal a • (Q : Measure (Omega α)) +
        ENNReal.ofReal (1 - a) • (Q' : Measure (Omega α)) ∧
        emb Q'' = a • emb Q + (1 - a) • emb Q' := by
    intro Q hQ Q' hQ' a ha ha1
    have hl := limitPolicies_convex_compact.1 _ _ hQ hQ' a ⟨ha, ha1⟩
    refine ⟨⟨_, hl.isProbabilityMeasure⟩, hl, rfl, funext fun φ ↦ ?_⟩
    simp only [hemb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ProbabilityMeasure.coe_mk]
    rw [integral_add_measure ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, smul_eq_mul]
  -- Sion's hypotheses.
  have ne_X : (emb '' W).Nonempty := ⟨_, ⟨⟨Q₀, hQ₀.isProbabilityMeasure⟩, hQ₀, rfl⟩⟩
  have cX : Convex ℝ (emb '' W) := by
    rintro _ ⟨Q, hQ, rfl⟩ _ ⟨Q', hQ', rfl⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    obtain ⟨Q'', hQ'', -, he⟩ := hmix Q hQ Q' hQ' a ha (by linarith)
    exact ⟨Q'', hQ'', he⟩
  have kX : IsCompact (emb '' W) := limitPolicies_convex_compact.2.image emb_cont
  have hfy : ∀ y ∈ L '' P, LowerSemicontinuousOn (fun x ↦ f x y) (emb '' W) := by
    rintro _ ⟨p, hp, rfl⟩
    have := hp.1
    have hlsc := (bayesRisk_semicontinuous p).2.1
    rw [lowerSemicontinuousOn_iff_preimage_Iic]
    intro b
    refine ⟨emb '' (W ∩ (fun Q : ProbabilityMeasure (Omega α) ↦
      ∫⁻ h, risk α (Q : Measure _) h ∂p) ⁻¹' Iic b),
      ((hlsc.isCompact_inter_preimage_Iic limitPolicies_convex_compact.2 b).image
        emb_cont).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, hb⟩
      refine ⟨⟨Q, hQ, rfl⟩, Q, ⟨hQ, ?_⟩, rfl⟩
      simpa only [mem_preimage, hf Q hQ p hp] using hb
    · rintro ⟨⟨Q, hQ, rfl⟩, Q', ⟨hQ', hb⟩, he⟩
      obtain rfl := emb_inj he
      refine ⟨⟨Q', hQ', rfl⟩, ?_⟩
      simpa only [mem_preimage, hf Q' hQ' p hp] using hb
  have hfy' : ∀ y ∈ L '' P, QuasiconvexOn ℝ (emb '' W) fun x ↦ f x y := by
    rintro _ ⟨p, hp, rfl⟩ r
    have := hp.1
    rintro _ ⟨⟨Q, hQ, rfl⟩, hx⟩ _ ⟨⟨Q', hQ', rfl⟩, hy⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    obtain ⟨Q'', hQ'', hQ''eq, he⟩ := hmix Q hQ Q' hQ' a ha (by linarith)
    refine ⟨⟨Q'', hQ'', he⟩, ?_⟩
    simp only [hf Q hQ p hp, hf Q' hQ' p hp] at hx hy ⊢
    rw [← he, hf Q'' hQ'' p hp, hQ''eq,
      (bayesRisk_semicontinuous p).1 _ _ hQ hQ' a ⟨ha, by linarith⟩]
    calc ENNReal.ofReal a * ∫⁻ h, risk α (Q : Measure _) h ∂p +
          ENNReal.ofReal (1 - a) * ∫⁻ h, risk α (Q' : Measure _) h ∂p
        ≤ ENNReal.ofReal a * r + ENNReal.ofReal (1 - a) * r := by gcongr
      _ = r := by
        rw [← add_mul, ← ENNReal.ofReal_add ha (by linarith), add_sub_cancel, ENNReal.ofReal_one,
          one_mul]
  have cY : Convex ℝ (L '' P) := by
    rintro _ ⟨p, ⟨hp, s, hs⟩, rfl⟩ _ ⟨p', ⟨hp', s', hs'⟩, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • p + ENNReal.ofReal b • p', ⟨⟨?_⟩, s ∪ s', ?_⟩, ?_⟩
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [measure_mono_null (compl_subset_compl.2 (by simp)) hs,
        measure_mono_null (compl_subset_compl.2 (by simp)) hs', mul_zero, mul_zero, add_zero]
    · funext Q
      simp only [hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hQ
      · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
          smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (lintegral_risk_ne_top hQ hs)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (lintegral_risk_ne_top hQ hs')), ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
      · simp
  have hfx : ∀ x ∈ emb '' W, UpperSemicontinuousOn (fun y ↦ f x y) (L '' P) := fun x _ ↦
    (Continuous.upperSemicontinuous (f := fun y : ProbabilityMeasure (Omega α) → ℝ ↦ f x y)
      (ENNReal.continuous_ofReal.comp (continuous_apply (inv x)))).upperSemicontinuousOn _
  have hfx' : ∀ x ∈ emb '' W, QuasiconcaveOn ℝ (L '' P) fun y ↦ f x y := by
    intro x _ r y ⟨hy, hry⟩ y' ⟨hy', hry'⟩ a b ha hb hab
    refine ⟨cY hy hy' ha hb hab, ?_⟩
    simp only [hfdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hry hry' ⊢
    have hmin : min (y (inv x)) (y' (inv x)) ≤ a * y (inv x) + b * y' (inv x) := by
      have hm : min (y (inv x)) (y' (inv x)) =
          a * min (y (inv x)) (y' (inv x)) + b * min (y (inv x)) (y' (inv x)) := by
        rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 (min_le_left (y (inv x)) (y' (inv x)))),
        mul_nonneg hb (sub_nonneg.2 (min_le_right (y (inv x)) (y' (inv x))))]
    calc r ≤ min (ENNReal.ofReal (y (inv x))) (ENNReal.ofReal (y' (inv x))) := le_min hry hry'
      _ = ENNReal.ofReal (min (y (inv x)) (y' (inv x))) := (ENNReal.ofReal_mono.map_min).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmin
  have key := Sion.minimax' (f := f) ne_X cX kX hfy hfy' cY hfx hfx'
  simp only [iInf_image, iSup_image] at key
  have hleft : ⨅ Q ∈ W, ⨆ p ∈ P, f (emb Q) (L p) = value α := by
    rw [value, iInf_isLimitPolicy_eq]
    refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
    rw [← iSup_lintegral_risk_eq]
    exact iSup_congr fun p ↦ iSup_congr fun hp ↦ hf Q hQ p hp
  have hright : ⨆ p ∈ P, ⨅ Q ∈ W, f (emb Q) (L p) = ⨆ p ∈ P, bayesValue α p := by
    refine iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
    rw [bayesValue, iInf_isLimitPolicy_eq]
    exact iInf_congr fun Q ↦ iInf_congr fun hQ ↦ hf Q hQ p hp
  rw [← hleft, key, hright]

end Incognita.P001
