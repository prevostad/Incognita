/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.Semi
public import Incognita.P019.OptimalBox
public import Incognita.P019.RegularPairs

/-! # P019, `cor:families`: the optimal constants in the four models

In the four classes of [INC-P019, Corollary `cor:families`], the pair `(P, m(Q))` is regular for all
`P, Q ∈ F` with `m(P) < m(Q)`.

* `isLawClass_mean_lt_and_isRegularPair`: the classes (a) and (d) are a convex class without the
  Dirac mass at its largest mean. They are convex, and the mixtures with this Dirac mass show that
  `𝒦(P, u) < ∞`; `isLawClass_unitLaws`, `convex_unitLaws`, `isLawClass_momentLaws`,
  `convex_momentLaws` and `dirac_mem_momentLaws` are their hypotheses.
* `isLawClass_expFamily`, `isRegularPair_expFamily`: the exponential families, and their
  restrictions to an open interval of parameters.
* `families_transfer`: the frozen statement "So Theorem `thm:main`(iii) holds for every instance and
  every sub-optimal arm". -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-! ### Convex classes without the Dirac mass at the largest mean -/

section MeanLt

variable {C : Set (Measure ℝ)} {M : ℝ}

/-- The mean of a mixture of two laws of a class. -/
lemma integral_id_smul_add_smul (hC : IsLawClass C) {P Q : Measure ℝ} (hP : P ∈ C) (hQ : Q ∈ C)
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    (a • P + b • Q)[id] = a.toReal * P[id] + b.toReal * Q[id] := by
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  rw [integral_add_measure ((hC.integrable P hP).smul_measure ha)
    ((hC.integrable Q hQ).smul_measure hb), integral_smul_measure, integral_smul_measure]
  rfl

/-- A bound on the information constant [INC-P019, proof of Proposition `prop:guards`(a)]: in a
convex class `C` that contains `δ_M`, for the laws of mean smaller than `M` and `m(P) < u < M`, the
constant `𝒦(P, u)` is smaller than every `c > log ((M - m(P)) / (M - u))`, by the mixtures
`(1 - s) P + s δ_M` with a mean in `(u, M)`. -/
lemma dInf_mean_lt_lt (hC : IsLawClass C) (hconv : Convex ℝ≥0∞ C) (hM : Measure.dirac M ∈ C)
    {P : Measure ℝ} (hP : P ∈ C) {u : ℝ} (hu : P[id] < u) (huM : u < M) {c : ℝ}
    (hc : Real.log ((M - P[id]) / (M - u)) < c) :
    LMLExplore.Bandits.dInf {P ∈ C | P[id] < M} P u < ENNReal.ofReal c := by
  have hd : 0 < M - P[id] := sub_pos.2 (hu.trans huM)
  have hd' : 0 < M - u := sub_pos.2 huM
  have hc0 : 0 < c := (Real.log_pos ((one_lt_div hd').2 (by linarith))).trans hc
  have hexp : Real.exp (-c) < (M - u) / (M - P[id]) := by
    rw [Real.exp_neg, ← inv_div (M - P[id])]
    exact inv_strictAnti₀ (div_pos hd hd') ((Real.log_lt_iff_lt_exp (div_pos hd hd')).1 hc)
  -- the weight `v = 1 - s` of `P`
  obtain ⟨v, hv1, hv2⟩ := exists_between hexp
  have hv0 : 0 < v := (Real.exp_pos _).trans hv1
  have hv3 : v < 1 := hv2.trans ((div_lt_one hd).2 (by linarith))
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = 1 - v := ⟨⟨1 - v, by linarith⟩, rfl⟩
  have hs1 : s < 1 := by
    rw [← NNReal.coe_lt_coe, hs, NNReal.coe_one]
    linarith
  have := hC.isProbabilityMeasure P hP
  have hsum : ((1 - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le hs1.le, ENNReal.coe_one]
  have hmem := hconv hP hM zero_le zero_le hsum
  have hmean := integral_id_smul_add_smul hC hP hM hsum
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hs1.le, NNReal.coe_one,
    integral_dirac, id, hs, sub_sub_cancel] at hmean
  have h1 := (lt_div_iff₀ hd).1 hv2
  have hle : LMLExplore.Bandits.dInf {P ∈ C | P[id] < M} P u ≤
      klDiv P ((1 - s) • P + s • Measure.dirac M) := by
    refine LMLExplore.Bandits.dInf_le ⟨hmem, hmean.trans_lt ?_⟩ (lt_of_lt_of_eq ?_ hmean.symm)
    · nlinarith
    · nlinarith
  refine hle.trans_lt ((klDiv_le_ofReal_neg_log_smul_add_smul (Measure.dirac M) hs1).trans_lt ?_)
  rw [NNReal.coe_sub hs1.le, NNReal.coe_one, hs, sub_sub_cancel]
  refine (ENNReal.ofReal_lt_ofReal_iff hc0).2 ?_
  linarith [(Real.lt_log_iff_exp_lt hv0).2 hv1]

/-- [INC-P019, proof of Corollary `cor:families`, (a) and (d)] Let `C` be a convex class that
contains `δ_M`, and let `F` be the set of its laws of mean smaller than `M`. If `F` has an element
`P`, it is a class, and `(P, u)` is regular in `F` for `m(P) < u < M`. -/
lemma isLawClass_mean_lt_and_isRegularPair (hC : IsLawClass C) (hconv : Convex ℝ≥0∞ C)
    (hM : Measure.dirac M ∈ C) {P : Measure ℝ} (hP : P ∈ {P ∈ C | P[id] < M}) :
    IsLawClass {P ∈ C | P[id] < M} ∧
      ∀ u, P[id] < u → u < M → IsRegularPair {P ∈ C | P[id] < M} P u := by
  have hF : IsLawClass {P ∈ C | P[id] < M} :=
    ⟨⟨P, hP⟩, fun Q hQ ↦ hC.isProbabilityMeasure Q hQ.1, fun Q hQ ↦ hC.integrable Q hQ.1⟩
  refine ⟨hF, fun u hu huM ↦ regular_convex hF hP hu ?_ ?_⟩
  · intro Q hQ R hR a b _ _ hab
    refine ⟨hconv hQ.1 hR.1 zero_le zero_le hab, ?_⟩
    have hab' : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)), hab, ENNReal.toReal_one]
    rw [integral_id_smul_add_smul hC hQ.1 hR.1 hab]
    have h1 : max Q[id] R[id] < M := max_lt hQ.2 hR.2
    calc _ ≤ a.toReal * max Q[id] R[id] + b.toReal * max Q[id] R[id] := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max Q[id] R[id] := by rw [← add_mul, hab', one_mul]
      _ < M := h1
  · exact (dInf_mean_lt_lt hC hconv hM hP.1 hu huM (lt_add_one _)).ne_top

end MeanLt

/-- The laws on `[0, 1]` form a class. -/
lemma isLawClass_unitLaws : IsLawClass unitLaws :=
  ⟨⟨_, dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩⟩, fun _ h ↦ h.1,
    fun _ h ↦ integrable_id_of_mem_unitLaws h⟩

/-- The class of the laws on `[0, 1]` is convex. -/
lemma convex_unitLaws : Convex ℝ≥0∞ unitLaws :=
  fun _ hP _ hQ _ _ _ _ hab ↦ smul_add_smul_mem_unitLaws hP hQ hab

section Moment

variable {γ D : ℝ}

/-- The laws with `∫ |y|^{1+γ} dP ≤ D` form a class. -/
lemma isLawClass_momentLaws (hγ : 0 < γ) (hD : 0 < D) : IsLawClass (momentLaws γ D) :=
  have h := P007.momentLaws_basic hγ hD
  ⟨⟨_, h.2.1⟩, fun _ hP ↦ hP.1, fun P hP ↦ (h.1 P hP).2.1⟩

/-- The class of the laws with `∫ |y|^{1+γ} dP ≤ D` is convex. -/
lemma convex_momentLaws : Convex ℝ≥0∞ (momentLaws γ D) := by
  intro P hP Q hQ a b _ _ hab
  have := hP.1
  have := hQ.1
  refine ⟨TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab P Q, ?_⟩
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  calc _ ≤ a • ENNReal.ofReal D + b • ENNReal.ofReal D := by
        gcongr
        · exact hP.2
        · exact hQ.2
    _ = ENNReal.ofReal D := by rw [← add_smul, hab, one_smul]

/-- The Dirac mass at the largest mean `D^{1/(1+γ)}` satisfies the moment condition. -/
lemma dirac_mem_momentLaws (hγ : 0 < γ) (hD : 0 < D) :
    Measure.dirac (D ^ (1 / (1 + γ))) ∈ momentLaws γ D := by
  refine ⟨inferInstance, ?_⟩
  rw [lintegral_dirac, abs_of_nonneg (by positivity), ← Real.rpow_mul hD.le,
    one_div_mul_cancel (by positivity), Real.rpow_one]

end Moment

/-! ### Exponential families -/

section ExpFamily

variable {ρ : Measure ℝ} {Θ : Set ℝ}

/-- The laws of an exponential family, for the parameters of a non-empty open set, form a class. -/
lemma isLawClass_expFamily [NeZero ρ] (hΘ : IsOpen Θ) (hΘ₀ : Θ.Nonempty)
    (hsub : Θ ⊆ integrableExpSet id ρ) : IsLawClass (ρ.expFamily id '' Θ) where
  nonempty := hΘ₀.image _
  isProbabilityMeasure := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact Measure.isProbabilityMeasure_expFamily (hsub hθ)
  integrable := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact Measure.integrable_expFamily (interior_maximal hsub hΘ hθ)

/-- [INC-P019, proof of Corollary `cor:families`(b)] In an exponential family, for the parameters of
an open interval, `(P, m(Q))` is regular and `𝒦(P, m(Q)) = KL(P, Q)` if `m(P) < m(Q)`: this is
`regular_family`, since `KL(P_θ, P_θ') = ψ(θ') - ψ(θ) - (θ' - θ) ψ'(θ)`. -/
lemma isRegularPair_expFamily [NeZero ρ] (hΘ : IsOpen Θ) (hΘ' : Θ.OrdConnected)
    (hsub : Θ ⊆ integrableExpSet id ρ) {P Q : Measure ℝ} (hP : P ∈ ρ.expFamily id '' Θ)
    (hQ : Q ∈ ρ.expFamily id '' Θ) (hPQ : P[id] < Q[id]) :
    IsRegularPair (ρ.expFamily id '' Θ) P Q[id] ∧
      LMLExplore.Bandits.dInf (ρ.expFamily id '' Θ) P Q[id] = klDiv P Q := by
  have hint : Θ ⊆ interior (integrableExpSet id ρ) := interior_maximal hsub hΘ
  obtain ⟨θ, hθ, rfl⟩ := hP
  obtain ⟨ϑ, hϑ, rfl⟩ := hQ
  -- a point mass has one law in its family
  have hρ : ∀ c : ℝ, ¬ id =ᵐ[ρ] fun _ ↦ c := by
    intro c hc
    have h (η : ℝ) (hη : η ∈ Θ) : (ρ.expFamily id η)[id] = c := by
      have := Measure.isProbabilityMeasure_expFamily (hsub hη)
      rw [integral_congr_ae ((Measure.expFamily_absolutelyContinuous ρ id η).ae_le hc)]
      simp
    rw [h θ hθ, h ϑ hϑ] at hPQ
    exact lt_irrefl _ hPQ
  have hmean : Set.EqOn (fun η ↦ (ρ.expFamily id η)[id]) (deriv (cgf id ρ)) Θ :=
    fun η hη ↦ Measure.integral_expFamily (hint hη)
  have hψ : ContinuousOn (cgf id ρ) Θ := analyticOnNhd_cgf.continuousOn.mono hint
  have hψ' : ContinuousOn (deriv (cgf id ρ)) Θ := analyticOnNhd_cgf.deriv.continuousOn.mono hint
  have hkl (η : ℝ) (hη : η ∈ Θ) (η' : ℝ) (hη' : η' ∈ Θ) :=
    Measure.klDiv_expFamily (hint hη) (hsub hη')
  refine regular_family hΘ hΘ' (isLawClass_expFamily hΘ ⟨θ, hθ⟩ hsub) (hψ'.congr hmean)
    (((strictMonoOn_deriv_cgf hρ).mono hint).congr hmean.symm)
    (fun η hη η' hη' ↦ by rw [hkl η hη η' hη']; exact ENNReal.ofReal_ne_top) ?_ ?_ hθ hϑ hPQ
  · have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ ENNReal.ofReal (cgf id ρ q.2 - cgf id ρ q.1 -
        deriv (cgf id ρ) q.1 * (q.2 - q.1))) (Θ ×ˢ Θ) := by
      have h2 := hψ.comp continuousOn_fst fun (q : ℝ × ℝ) (hq : q ∈ Θ ×ˢ Θ) ↦ hq.1
      have h3 := hψ.comp continuousOn_snd fun (q : ℝ × ℝ) (hq : q ∈ Θ ×ˢ Θ) ↦ hq.2
      have h4 := hψ'.comp continuousOn_fst fun (q : ℝ × ℝ) (hq : q ∈ Θ ×ˢ Θ) ↦ hq.1
      exact ENNReal.continuous_ofReal.comp_continuousOn
        ((h3.sub h2).sub (h4.mul (continuousOn_snd.sub continuousOn_fst)))
    exact h1.congr fun q hq ↦ hkl q.1 hq.1 q.2 hq.2
  · intro η hη a ha b hb hab
    simp only [hkl η hη a ha.1, hkl η hη b hb.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Measure.cgf_add_deriv_cgf_mul_sub_le_cgf (hint ha.1) (hsub hb.1)
    have h2 := monotoneOn_deriv_cgf (hint hη) (hint ha.1) ha.2
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab)]

end ExpFamily

/-- [INC-P019, Corollary `cor:families`, its sentence "So … holds for every instance and every
sub-optimal arm"] The part (iii) of Theorem `thm:main` holds without its hypothesis of regularity
for the laws on `[0, 1]` with mean smaller than `1`, for a canonical regular one-parameter
exponential family, for the Gaussian laws of positive variance, and, for `γ, D > 0`, for the laws
with `∫ |y|^{1+γ} P(dy) ≤ D` and mean smaller than `D^{1/(1+γ)}`. -/
theorem families_transfer {F : Set (Measure ℝ)}
    (hF : F = {P ∈ unitLaws | P[id] < 1} ∨
      (∃ ρ : Measure ℝ, NeZero ρ ∧ IsOpen (integrableExpSet id ρ) ∧
        (integrableExpSet id ρ).Nonempty ∧ F = ρ.expFamily id '' integrableExpSet id ρ) ∨
      F = gaussianLaws ∨
      ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ F = {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))})
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) :
    (∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) → g.HasLongBatches →
      Tendsto (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (liftThree e box β₀ g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))))
          atTop (nhds (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α),
      Tendsto g.ratio atTop (nhds x) →
        ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
          liminf (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (liftZero e box β₀ ε g) (Environment.bandit ν))) /
              Real.log (g.t ℓ))) atTop ∧
        limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (liftZero e box β₀ ε g) (Environment.bandit ν))) /
            Real.log (g.t ℓ))) atTop ≤ ENNReal.ofReal ((1 + ε) * x ^ 2) *
              (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹) ∧
    (∀ g : Grid (Fintype.card α),
      ((∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ g.HasLongBatches ∨
        ∃ x : ℝ, 1 ≤ x ∧ Tendsto g.ratio atTop (nhds x)) →
      ∀ π : Algorithm Unit α ℝ, IsBatched π g →
        IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F)) →
          (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop) := by
  obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ (ν b)[id])
  have hlt : (ν a)[id] < (ν o)[id] := by rw [ho]; exact sub_pos.1 ha
  have hνa := hν a
  have hνo := hν o
  suffices h : IsLawClass F ∧ IsRegularPair F (ν a) (ν o)[id] from
    main_optimal_box h.1 hK e hbox hβ₀ ν hν ha (ho ▸ h.2)
  rcases hF with rfl | ⟨ρ, _, hopen, hne, rfl⟩ | rfl | ⟨γ, D, hγ, hD, rfl⟩
  · have h := isLawClass_mean_lt_and_isRegularPair isLawClass_unitLaws convex_unitLaws
      (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hνa
    exact ⟨h.1, h.2 _ hlt hνo.2⟩
  · exact ⟨isLawClass_expFamily hopen hne subset_rfl, (isRegularPair_expFamily hopen
      convex_integrableExpSet.ordConnected subset_rfl hνa hνo hlt).1⟩
  · refine ⟨isLawClass_gaussianLaws, ?_⟩
    obtain ⟨m, v, hv, hm⟩ := hνa
    rw [hm] at hlt ⊢
    exact (regular_gaussian hv (by simpa using hlt)).1
  · have h := isLawClass_mean_lt_and_isRegularPair (isLawClass_momentLaws hγ hD)
      convex_momentLaws (dirac_mem_momentLaws hγ hD) hνa
    exact ⟨h.1, h.2 _ hlt hνo.2⟩

end Incognita.P019
