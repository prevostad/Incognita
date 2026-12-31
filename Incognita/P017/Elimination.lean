/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.MergeArms
public import Incognita.P017.SwitchPolicy

/-! # The policy that eliminates one arm

The policy of the proof of [INC-P017, Lemma `lem:escape`]: it explores the arms uniformly until the
range of the rewards reaches `δ`, then eliminates the arm with the smallest reward and plays an
almost optimal policy on the `K - 1` other arms. The paper eliminates at a stopping time. Here, for
convenience, the range is observed only at the times `t_j = j/N`, so that the policy is built by
finitely many switches at deterministic times (`Incognita.P017.exists_switch`); the limit `N → ∞` is
taken in `Incognita.P017.Escape`.

## Main statements

* `exists_isLimitPolicy_uniform`: the uniform exploration, `τ_k(t) = t / K`, is a limit policy.
* `setLIntegral_likelihood_le`: under it, the likelihood ratio of two instances that differ on two
  arms `i` and `j` is explicit in `X_i(t) - X_j(t)`; this replaces the maximal inequalities of the
  paper.
* `exists_isHalfLinePolicy_without`: from a policy on `K - 1` arms, a policy that never pulls `e`.
* `exists_switch_finset`, `exists_elimination_events`: finitely many switches, and the events "the
  arm `e` is eliminated at the time `t_j`".
* `exists_elimination_policy`: the policy, and its risk in terms of the probabilities that the range
  is less than `δ` at the times `t_l` and that the best arm is eliminated.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame Incognita.P001

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {U : Measure (Omega α)}

/-- **Uniform exploration** is a limit policy: `τ_k(t) = t / K` almost surely. -/
lemma exists_isLimitPolicy_uniform (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ U : Measure (Omega α), IsLimitPolicy α U ∧
      ∀ᵐ ω ∂U, ∀ (t : I) (k : α), ω.2 t k = (t : ℝ) / Fintype.card α := by
  obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
  let π : DiscretePolicy α :=
    { grid := TimeGrid.uniform 1 one_pos
      rule := fun _ _ _ ↦ 1 / Fintype.card α
      measurable_rule := fun _ ↦ measurable_const
      rule_mem := fun _ _ ↦ LMLExplore.mem_simplex_iff.2 ⟨fun _ ↦ by positivity, by simp⟩ }
  have hrun : Measurable fun ω ↦ π.run (U ω) (Y ω) :=
    π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  refine ⟨_, discrete_isLimitPolicy P U Y hM π, ?_⟩
  let c : C(I, α → ℝ) := ⟨fun t _ ↦ (t : ℝ) / Fintype.card α, by fun_prop⟩
  have hc : ∀ᵐ ω ∂(π.law P U Y), ω.2 = c := by
    refine (ae_map_iff hrun.aemeasurable (measurable_snd (measurableSet_singleton c))).2
      (ae_of_all _ fun ω ↦ ?_)
    ext t k
    have h0 : π.grid.time 0 = 0 := time_zero _
    have h1 : π.grid.time (0 + 1) = 1 := time_m π.grid
    have h := congrFun (allocFrom_eq_of_mem_cell π (π.props (U ω) (Y ω)) (n := π.grid.m)
      (j := 0) one_pos (h0.trans_le t.property.1) (t.property.2.trans_eq h1.symm)) k
    refine h.trans ?_
    rw [props_of_lt π (U ω) (Y ω) one_pos, h0]
    simp [DiscretePolicy.allocFrom, π, c, div_eq_mul_inv]
  exact hc.mono fun ω hω t k ↦ by rw [hω]; rfl

/-- On an event of the past of `t`, the likelihood at the time `1` has the same integral as the
likelihood at the time `t`. -/
lemma setLIntegral_likelihoodAt {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ) {t : I}
    {B : Set (Omega α)} (hB : MeasurableSet[filtration α t] B) :
    ∫⁻ ω in B, ENNReal.ofReal (likelihoodAt h t ω) ∂Q =
      ∫⁻ ω in B, ENNReal.ofReal (likelihood α h ω) ∂Q := by
  have hB' := (filtration α).le t B hB
  have hG : Measurable[filtration α t] fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    Measurable.indicator (f := fun _ : Omega α ↦ (1 : ℝ≥0∞)) measurable_const hB
  have h1 := lintegral_likelihood_mul hQ h t hG
  rw [← lintegral_indicator hB', ← lintegral_indicator hB']
  refine (Eq.trans ?_ h1.symm).trans ?_ <;>
    exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω]

/-- **Change of instance under the uniform exploration.** On an event `B ∈ 𝓕_t` on which
`l (X_i(t) - X_j(t)) ≤ y`, the mass of `B` in the instance `h` is at most
`exp(y + (t/K) l (l - (h_i - h_j)))` times its mass in the instance `h - l e_i + l e_j`. -/
lemma setLIntegral_likelihood_le (hU : IsLimitPolicy α U)
    (huni : ∀ᵐ ω ∂U, ∀ (t : I) (k : α), ω.2 t k = (t : ℝ) / Fintype.card α) (h : α → ℝ) {i j : α}
    (hij : i ≠ j) (l y : ℝ) {t : I} {B : Set (Omega α)} (hB : MeasurableSet[filtration α t] B)
    (hy : ∀ ω ∈ B, l * (ω.1 t i - ω.1 t j) ≤ y) :
    ∫⁻ ω in B, ENNReal.ofReal (likelihood α h ω) ∂U ≤
      ENNReal.ofReal (Real.exp (y + t / Fintype.card α * (l * (l - (h i - h j))))) *
        ∫⁻ ω in B, ENNReal.ofReal
          (likelihood α (h + l • (Pi.single j 1 - Pi.single i 1 : α → ℝ)) ω) ∂U := by
  rw [← setLIntegral_likelihoodAt hU h hB, ← setLIntegral_likelihoodAt hU _ hB,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' ((filtration α).le t B hB) (huni.mono fun ω hω hωB ↦ ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), likelihoodAt, likelihoodAt, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  set h' := h + l • (Pi.single j 1 - Pi.single i 1 : α → ℝ)
  -- only the terms of `i` and `j` of the two likelihoods differ
  have h1 := Fintype.sum_eq_add (f := fun k ↦ (h k - h' k) * ω.1 t k -
    (h k ^ 2 - h' k ^ 2) * (t / Fintype.card α) / 2) i j hij fun k hk ↦ by simp [h', hk.1, hk.2]
  simp only [sub_mul, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div] at h1
  simp only [hω]
  have h2 : h' i = h i - l := by simp [h', hij, sub_eq_add_neg]
  have h3 : h' j = h j + l := by simp [h', hij.symm]
  rw [h2, h3] at h1
  linear_combination hy ω hωB + h1

/-- **A policy that never pulls the arm `e`.** From a limit policy on `K - 1` arms of risk at most
`V`, a policy of `𝒲_∞` whose risk at any time `1 - t ≤ 1` is at most `V` plus the gap of any arm
other than `e`. -/
lemma exists_isHalfLinePolicy_without {V : ℝ≥0∞}
    (hV : value (Fin (Fintype.card α - 1)) < V) (e : α) :
    ∃ R : Measure (OmegaHalfLine α), IsHalfLinePolicy α R ∧ ∀ (t : I) (h : α → ℝ) (k : α), k ≠ e →
      riskAt R h (Real.toNNReal (1 - t)) ≤ V + ENNReal.ofReal ((⨆ i, h i) - h k) := by
  obtain ⟨Q₀, hQ₀, hQ₀V⟩ : ∃ Q₀, IsLimitPolicy (Fin (Fintype.card α - 1)) Q₀ ∧
      ⨆ h, risk _ Q₀ h < V := by simpa only [value, iInf_lt_iff, exists_prop] using hV
  have hcard : Fintype.card {k // k ≠ e} = Fintype.card α - 1 := by
    simp [Fintype.card_subtype_compl]
  let f : Fin (Fintype.card α - 1) → α := fun l ↦ ((Fintype.equivFinOfCardEq hcard).symm l : α)
  have hf : ∀ k ≠ e, ∃ l, f l = k := fun k hk ↦
    ⟨Fintype.equivFinOfCardEq hcard ⟨k, hk⟩, by simp [f]⟩
  obtain ⟨Φ, hΦ, hQ, hΦ₁, hΦ₂⟩ := exists_isLimitPolicy_merge hQ₀ f (ε := fun _ ↦ 1) (by simp)
  obtain ⟨R, hR, hRQ⟩ := scaling_extend _ hQ one_pos
  refine ⟨R, hR, fun t h k hk ↦ ?_⟩
  -- the risk at the time `1 - t` is at most the risk of the merged policy
  have ht : unitToHalfLine 1 (unitInterval.symm t) = Real.toNNReal (1 - t) :=
    NNReal.eq ((one_mul _).trans (Real.coe_toNNReal _ (unitInterval.symm t).property.1).symm)
  have hR1 : _ = _ * riskAt R _ (unitToHalfLine 1 (unitInterval.symm t)) :=
    riskAt_rescaleHalfLine one_pos R h (unitInterval.symm t)
  simp only [ht, hRQ, NNReal.coe_one, Real.sqrt_one, inv_one, ENNReal.ofReal_one, one_mul,
    one_smul] at hR1
  refine (hR1.symm.trans_le (riskAt_le_risk hQ h _)).trans ?_
  have hfib : ∀ F : α → Fin (Fintype.card α - 1) → ℝ,
      ∑ a, ∑ l with f l = a, F a l = ∑ l, F (f l) l := fun F ↦ by
    rw [← Finset.sum_fiberwise Finset.univ f fun l ↦ F (f l) l]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [(Finset.mem_filter.1 hl).2]
  have hl : ∀ ω, likelihood α h (Φ ω) = likelihood _ (h ∘ f) ω := fun ω ↦ by
    simp only [likelihood, hΦ₁, hΦ₂, one_mul, Finset.mul_sum, hfib, Function.comp_apply]
  obtain ⟨l₀, hl₀⟩ := hf k hk
  have hgap : (⨆ i, h i) - (⨆ l, (h ∘ f) l) ≤ (⨆ i, h i) - h k :=
    sub_le_sub_left (hl₀ ▸ le_ciSup (f := h ∘ f) (Set.finite_range _).bddAbove l₀) _
  have hone : ∫⁻ ω, ENNReal.ofReal (likelihood _ (h ∘ f) ω) ∂Q₀ = 1 := by
    have h1 := lintegral_likelihoodAt_unit hQ h 1
    rw [lintegral_map (measurable_ofReal_likelihoodAt' h 1) hΦ] at h1
    exact (lintegral_congr fun ω ↦ congrArg ENNReal.ofReal (hl ω).symm).trans h1
  rw [risk, lintegral_map (measurable_likelihood_mul_loss h) hΦ]
  calc ∫⁻ ω, ENNReal.ofReal (likelihood α h (Φ ω) * loss α h (Φ ω)) ∂Q₀
      ≤ ∫⁻ ω, (ENNReal.ofReal (likelihood _ (h ∘ f) ω * loss _ (h ∘ f) ω) +
          ENNReal.ofReal (likelihood _ (h ∘ f) ω) *
            ENNReal.ofReal ((⨆ i, h i) - h k)) ∂Q₀ := by
        refine lintegral_mono_ae (hQ₀.ae_mem.mono fun ω hω ↦ ?_)
        have hloss : loss α h (Φ ω) =
            loss _ (h ∘ f) ω + ((⨆ i, h i) - (⨆ l, (h ∘ f) l)) := by
          have h1 : ∑ l, ω.2 1 l = 1 := hω.2.2.2 1
          have h2 := congrArg (((⨆ i, h i) - (⨆ l, (h ∘ f) l)) * ·) h1
          simp only [mul_one] at h2
          simp only [loss, hΦ₂, Finset.mul_sum, hfib]
          rw [← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by simp only [Function.comp_apply]; ring
        have hp : 0 ≤ likelihood _ (h ∘ f) ω := Real.exp_nonneg _
        rw [← ENNReal.ofReal_mul hp, hl, hloss, mul_add]
        refine ENNReal.ofReal_add_le.trans ?_
        gcongr
    _ ≤ V + ENNReal.ofReal ((⨆ i, h i) - h k) := by
        rw [lintegral_add_left (measurable_likelihood_mul_loss _),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hone, one_mul]
        gcongr
        exact (le_iSup (risk _ Q₀) (h ∘ f)).trans hQ₀V.le

/-- **Switching on finitely many events.** Let `U ∈ 𝒲`, and let the events `A_i ∈ 𝓕_{t_i}` be
disjoint. There is a limit policy with the law `U` outside the events `A_i`, whose risk on `A_i` is
that of `U` before the time `t_i` and that of `R_i ∈ 𝒲_∞` after it. -/
lemma exists_switch_finset (hU : IsLimitPolicy α U) {ι : Type*} (s : Finset ι)
    {t : ι → I} {A : ι → Set (Omega α)} (hA : ∀ i, MeasurableSet[filtration α (t i)] (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) {R : ι → Measure (OmegaHalfLine α)}
    (hR : ∀ i ∈ s, IsHalfLinePolicy α (R i)) :
    ∃ P : Measure (Omega α), IsLimitPolicy α P ∧
      P.restrict (⋃ i ∈ s, A i)ᶜ = U.restrict (⋃ i ∈ s, A i)ᶜ ∧
      ∀ h : α → ℝ, ∫⁻ ω in ⋃ i ∈ s, A i, ENNReal.ofReal (likelihood α h ω * loss α h ω) ∂P ≤
        ∑ i ∈ s, ∫⁻ ω in A i, ENNReal.ofReal (likelihoodAt h (t i) ω) *
          (ENNReal.ofReal (lossAt h (t i) ω) +
            riskAt (R i) h (Real.toNNReal (1 - t i))) ∂U := by
  classical
  have hA' : ∀ i, MeasurableSet (A i) := fun i ↦ (filtration α).le _ _ (hA i)
  have hsub : ∀ {μ ν : Measure (Omega α)} {S T : Set (Omega α)}, S ⊆ T →
      μ.restrict T = ν.restrict T → μ.restrict S = ν.restrict S := fun {μ ν S T} hST h ↦ by
    rw [← Measure.restrict_restrict_of_subset hST, h, Measure.restrict_restrict_of_subset hST]
  induction s using Finset.induction_on with
  | empty => exact ⟨U, hU, rfl, fun h ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, hP, hPU, hPr⟩ := ih fun j hj ↦ hR j (Finset.mem_insert_of_mem hj)
    obtain ⟨P', hP', hPP', hPr'⟩ := exists_switch hP (hR i (Finset.mem_insert_self i s)) (hA i)
    have hdis : Disjoint (A i) (⋃ j ∈ s, A j) := Set.disjoint_iUnion₂_right.2 fun j hj ↦
      hd i j fun h ↦ hi (h ▸ hj)
    refine ⟨P', hP', ?_, fun h ↦ ?_⟩
    · simp only [Finset.set_biUnion_insert, Set.compl_union]
      exact (hsub Set.inter_subset_left hPP').trans (hsub Set.inter_subset_right hPU)
    · rw [Finset.set_biUnion_insert, Finset.sum_insert hi,
        lintegral_union (Finset.measurableSet_biUnion s fun j _ ↦ hA' j) hdis]
      refine add_le_add ((hPr' h).trans_eq ?_) (le_of_eq_of_le ?_ (hPr h))
      · rw [hsub hdis.subset_compl_right hPU]
      · rw [hsub hdis.subset_compl_left hPP']

/-- **The elimination events.** Let `W_l` be the event that the range of the rewards is less than
`δ` at the time `t_l`. The events `E_{j,e}`, "the range is at least `δ` at the time `t_j` for the
first time, and then the arm `e` has the smallest reward", are in `𝓕_{t_j}`, are disjoint, and cover
the complement of `⋂_l W_l`. -/
lemma exists_elimination_events (α : Type*) [Fintype α] [Nontrivial α] {t : ℕ → I}
    (ht : Monotone t) (δ : ℝ) :
    (∀ l, MeasurableSet {ω : Omega α | ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ}) ∧
      ∃ E : ℕ × α → Set (Omega α), (∀ p, MeasurableSet[filtration α (t p.1)] (E p)) ∧
      (∀ p q, p ≠ q → Disjoint (E p) (E q)) ∧
      (∀ p, ∀ ω ∈ E p, (∀ l < p.1, ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ) ∧
        ∃ i, δ ≤ ω.1 (t p.1) i - ω.1 (t p.1) p.2) ∧
      ∀ (N : ℕ) (ω : Omega α), (∀ l < N, ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ) ∨
        ∃ j < N, ∃ e, ω ∈ E (j, e) := by
  let _ : MeasurableSpace α := ⊤
  let W : ℕ → Set (Omega α) := fun l ↦ {ω | ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ}
  have hX : ∀ l i, Measurable[filtration α (t l)] fun ω : Omega α ↦ ω.1 (t l) i := fun l i ↦
    (stronglyMeasurable_comp_coord (g := fun p ↦ p.1 i) (by fun_prop) (t l)).measurable
  have hW : ∀ l, MeasurableSet[filtration α (t l)] (W l) := fun l ↦ by
    have : W l = ⋂ i, ⋂ j, {ω | ω.1 (t l) i - ω.1 (t l) j < δ} := by ext; simp [W]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      ((hX l i).sub (hX l j)) measurableSet_Iio
  refine ⟨fun l ↦ (filtration α).le _ _ (hW l),
    fun p ↦ ((⋂ l ∈ Finset.range p.1, W l) ∩ (W p.1)ᶜ) ∩ {ω | argmin (ω.1 (t p.1)) = p.2},
    fun p ↦ ?_, fun p q hpq ↦ Set.disjoint_left.2 fun ω hp hq ↦ hpq ?_, fun p ω hω ↦ ?_,
    fun N ω ↦ ?_⟩
  · refine ((Finset.measurableSet_biInter _ fun l hl ↦ (filtration α).mono
      (ht (Finset.mem_range.1 hl).le) _ (hW l)).inter (hW p.1).compl).inter ?_
    have h1 : Measurable[filtration α (t p.1)] fun ω : Omega α ↦ ω.1 (t p.1) :=
      @Measurable.of_eval _ _ _ (filtration α (t p.1)) _ _ (hX p.1)
    exact (measurable_argmin.comp h1) (measurableSet_singleton p.2)
  · simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff,
      Set.mem_ofPred_eq] at hp hq
    have h1 : p.1 = q.1 := le_antisymm (not_lt.1 fun h ↦ hq.1.2 (hp.1.1 _ h))
      (not_lt.1 fun h ↦ hp.1.2 (hq.1.1 _ h))
    exact Prod.ext h1 (hp.2.symm.trans (h1 ▸ hq.2))
  · simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff,
      Set.mem_ofPred_eq] at hω
    refine ⟨hω.1.1, ?_⟩
    by_contra! hlt
    refine hω.1.2 fun i j ↦ ?_
    have h1 := isMinOn_univ_iff.1 (isMinOn_argmin (ω.1 (t p.1))) j
    rw [hω.2] at h1
    linarith [hlt i]
  · by_cases hN : ∃ j, j < N ∧ ω ∉ W j
    · classical
      refine Or.inr ⟨Nat.find hN, (Nat.find_spec hN).1, argmin (ω.1 (t (Nat.find hN))), ?_⟩
      refine ⟨⟨Set.mem_iInter₂.2 fun l hl ↦ ?_, (Nat.find_spec hN).2⟩, rfl⟩
      have hl' := Finset.mem_range.1 hl
      have h1 := Nat.find_min hN hl'
      by_contra h2
      exact h1 ⟨hl'.trans (Nat.find_spec hN).1, h2⟩
    · push Not at hN
      exact Or.inl hN

/-- **The elimination policy.** Let `V > V_{K-1}` and `t_j = j/N`. There are a limit policy `P` and
elimination events `E_{j,e}`, as in `exists_elimination_events`, such that for every instance `h`
with a best arm `b`, and every arm `k ≠ b`, the risk of `P` is at most the sum of `V`, of the spread
of `h` times the mean time of exploration, and of the gap of `k` times the probability that `b` is
eliminated. The probabilities are those of the instance `h`, under the uniform exploration `U`. -/
lemma exists_elimination_policy (hU : IsLimitPolicy α U) {V : ℝ≥0∞}
    (hV : value (Fin (Fintype.card α - 1)) < V) {N : ℕ} (hN : 0 < N) {t : ℕ → I}
    (ht : ∀ j, (t j : ℝ) = min (1 : ℝ) ((j : ℝ) / N)) (δ : ℝ) :
    ∃ (P : Measure (Omega α)) (E : ℕ × α → Set (Omega α)), IsLimitPolicy α P ∧
      (∀ p, MeasurableSet[filtration α (t p.1)] (E p)) ∧
      (∀ p q, p ≠ q → Disjoint (E p) (E q)) ∧
      (∀ p, ∀ ω ∈ E p, (∀ l < p.1, ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ) ∧
        ∃ i, δ ≤ ω.1 (t p.1) i - ω.1 (t p.1) p.2) ∧
      ∀ (h : α → ℝ) (b k : α), h b = ⨆ i, h i → k ≠ b → risk α P h ≤ V +
        ENNReal.ofReal (((⨆ i, h i) - ⨅ i, h i) / N) * ∑ l ∈ Finset.range N,
          ∫⁻ ω in {ω | ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ},
            ENNReal.ofReal (likelihood α h ω) ∂U +
        ENNReal.ofReal ((⨆ i, h i) - h k) * ∑ j ∈ Finset.range N,
          ∫⁻ ω in E (j, b), ENNReal.ofReal (likelihood α h ω) ∂U := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmono : Monotone t := fun i j hij ↦ Subtype.coe_le_coe.1 (by rw [ht, ht]; gcongr)
  have htj : ∀ j < N, (t j : ℝ) = j / N := fun j hj ↦ by
    rw [ht, min_eq_right ((div_le_one hN').2 (by exact_mod_cast hj.le))]
  obtain ⟨hW, E, hE, hEd, hEω, hEc⟩ := exists_elimination_events α hmono δ
  have hE' : ∀ p, MeasurableSet (E p) := fun p ↦ (filtration α).le _ _ (hE p)
  set s : Finset (ℕ × α) := Finset.range N ×ˢ Finset.univ
  have hs : ∀ p : ℕ × α, p ∈ s ↔ p.1 < N := fun p ↦ by simp [s]
  -- after the elimination of `e`, an almost optimal policy on the other arms
  choose R hR hRr using fun e : α ↦ exists_isHalfLinePolicy_without hV e
  obtain ⟨P, hP, hPU, hPr⟩ := exists_switch_finset hU s (t := fun p ↦ t p.1) hE hEd
    (R := fun p ↦ R p.2) fun p _ ↦ hR p.2
  refine ⟨P, E, hP, hE, hEd, hEω, fun h b k hb hk ↦ ?_⟩
  set S := (⨆ i, h i) - ⨅ i, h i
  set G := ⋃ p ∈ s, E p
  set W : ℕ → Set (Omega α) := fun l ↦ {ω | ∀ i j, ω.1 (t l) i - ω.1 (t l) j < δ}
  have hG : MeasurableSet G := Finset.measurableSet_biUnion s fun p _ ↦ hE' p
  have hS : 0 ≤ S := sub_nonneg.2 (ciInf_le_ciSup (Set.finite_range h).bddBelow
    (Set.finite_range h).bddAbove)
  have hℓ : Measurable fun ω : Omega α ↦ ENNReal.ofReal (likelihood α h ω) :=
    measurable_ofReal_likelihood h
  -- the cost of an elimination
  let C : ℕ × α → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (S * (p.1 / N)) +
    (V + if p.2 = b then ENNReal.ofReal ((⨆ i, h i) - h k) else 0)
  have hcost : ∀ p ∈ s, ∫⁻ ω in E p, ENNReal.ofReal (likelihoodAt h (t p.1) ω) *
      (ENNReal.ofReal (lossAt h (t p.1) ω) + riskAt (R p.2) h (Real.toNNReal (1 - t p.1))) ∂U ≤
      ∫⁻ ω in E p, ENNReal.ofReal (likelihood α h ω) * C p ∂U := fun p hp ↦ by
    rw [lintegral_mul_const _ hℓ, ← setLIntegral_likelihoodAt hU h (hE p),
      ← lintegral_mul_const _ (measurable_ofReal_likelihoodAt' h _)]
    refine setLIntegral_mono_ae' (hE' p) (hU.ae_mem.mono fun ω hω _ ↦ ?_)
    simp only [C]
    gcongr
    · rw [← htj _ ((hs p).1 hp), ← hω.2.2.2 (t p.1), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (sub_le_sub_left (ciInf_le (Set.finite_range h).bddBelow i) _)
        (mem_Icc_of_mem_allocations α hω.2 _ i).1
    · by_cases hpb : p.2 = b
      · rw [ite_eq_left hpb]
        exact hRr p.2 _ h k (hpb ▸ hk)
      · rw [ite_eq_right hpb]
        exact (hRr p.2 _ h b (Ne.symm hpb)).trans_eq (by simp [hb])
  -- the total cost, at each path
  let D : Omega α → ℝ≥0∞ := fun ω ↦ V +
    ENNReal.ofReal (S / N) * ∑ l ∈ Finset.range N, (W l).indicator 1 ω +
    ENNReal.ofReal ((⨆ i, h i) - h k) * ∑ j ∈ Finset.range N, (E (j, b)).indicator 1 ω
  have hSN : ∀ j ≤ N, ∀ ω : Omega α, (∀ l < j, ω ∈ W l) → ENNReal.ofReal (S * (j / N)) ≤
      ENNReal.ofReal (S / N) * ∑ l ∈ Finset.range N, (W l).indicator 1 ω := fun j hj ω hω ↦ by
    have h1 : (j : ℝ≥0∞) ≤ ∑ l ∈ Finset.range N, (W l).indicator 1 ω := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hj))
      rw [Finset.sum_congr rfl fun l hl ↦ Set.indicator_of_mem (hω l (Finset.mem_range.1 hl)) _]
      simp
    calc ENNReal.ofReal (S * (j / N)) = ENNReal.ofReal (S / N) * j := by
          rw [← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := by gcongr
  have hD₁ : ∀ p ∈ s, ∀ ω ∈ E p, C p ≤ D ω := fun p hp ω hω ↦ by
    have h1 := hSN p.1 ((hs p).1 hp).le ω (hEω p ω hω).1
    have h2 : (if p.2 = b then ENNReal.ofReal ((⨆ i, h i) - h k) else 0) ≤
        ENNReal.ofReal ((⨆ i, h i) - h k) *
          ∑ j ∈ Finset.range N, (E (j, b)).indicator 1 ω := by
      split_ifs with hpb
      · refine le_mul_of_one_le_right' ?_
        have h3 : (E (p.1, b)).indicator (1 : Omega α → ℝ≥0∞) ω = 1 :=
          Set.indicator_of_mem (by rw [← hpb]; exact hω) _
        exact h3.symm.trans_le (Finset.single_le_sum
          (f := fun j ↦ (E (j, b)).indicator (1 : Omega α → ℝ≥0∞) ω) (fun _ _ ↦ bot_le)
          (Finset.mem_range.2 ((hs p).1 hp)))
      · exact bot_le
    calc C p ≤ _ + (V + _) := add_le_add h1 (add_le_add le_rfl h2)
      _ = D ω := by simp only [D]; ring
  have hD₂ : ∀ ω ∉ G, ENNReal.ofReal S ≤ D ω := fun ω hω ↦ by
    have h1 : ∀ l < N, ω ∈ W l := (hEc N ω).resolve_right fun ⟨j, hj, e, hje⟩ ↦
      hω (Set.mem_iUnion₂.2 ⟨(j, e), (hs _).2 hj, hje⟩)
    have h2 := hSN N le_rfl ω h1
    rw [div_self hN'.ne', mul_one] at h2
    exact h2.trans (le_add_self.trans le_self_add)
  calc risk α P h = ∫⁻ ω in G, ENNReal.ofReal (likelihood α h ω * loss α h ω) ∂P +
        ∫⁻ ω in Gᶜ, ENNReal.ofReal (likelihood α h ω * loss α h ω) ∂U := by
        rw [← hPU, risk, lintegral_add_compl _ hG]
    _ ≤ ∑ p ∈ s, ∫⁻ ω in E p, ENNReal.ofReal (likelihood α h ω) * D ω ∂U +
        ∫⁻ ω in Gᶜ, ENNReal.ofReal (likelihood α h ω) * D ω ∂U := by
        refine add_le_add ((hPr h).trans (Finset.sum_le_sum fun p hp ↦ (hcost p hp).trans ?_)) ?_
        · exact setLIntegral_mono' (hE' p) fun ω hω ↦ by gcongr; exact hD₁ p hp ω hω
        · refine setLIntegral_mono_ae' hG.compl (hU.ae_mem.mono fun ω hω hωG ↦ ?_)
          rw [ENNReal.ofReal_mul (p := likelihood α h ω) (Real.exp_nonneg _)]
          gcongr
          exact (ENNReal.ofReal_le_ofReal (loss_le hω.2 h)).trans (hD₂ ω hωG)
    _ = ∫⁻ ω, ENNReal.ofReal (likelihood α h ω) * D ω ∂U := by
        refine Eq.trans (congrArg (· + _) ?_) (lintegral_add_compl _ hG)
        exact (lintegral_biUnion_finset (fun p _ q _ hpq ↦ hEd p q hpq) (fun p _ ↦ hE' p) _).symm
    _ = _ := by
        -- the law of the instance `h` is a probability `ν`
        have := isProbabilityMeasure_withDensity_likelihood hU h
        have hm : ∀ B : ℕ → Set (Omega α), (∀ l, MeasurableSet (B l)) → Measurable fun ω ↦
            ∑ l ∈ Finset.range N, (B l).indicator (1 : Omega α → ℝ≥0∞) ω := fun B hB ↦
          Finset.measurable_sum _ fun l _ ↦ measurable_one.indicator (hB l)
        have hmW := hm W hW
        have hmE := hm (fun j ↦ E (j, b)) fun j ↦ hE' _
        have hm₁ : Measurable fun ω ↦ V + ENNReal.ofReal (S / N) *
            ∑ l ∈ Finset.range N, (W l).indicator (1 : Omega α → ℝ≥0∞) ω :=
          measurable_const.add (hmW.const_mul _)
        have hD : Measurable D := hm₁.add (hmE.const_mul _)
        refine (lintegral_withDensity_eq_lintegral_mul U hℓ hD).symm.trans ?_
        simp only [D, ← withDensity_apply _ (hW _), ← withDensity_apply _ (hE' _)]
        rw [lintegral_add_left hm₁, lintegral_add_left measurable_const,
          lintegral_const_mul _ hmW, lintegral_const_mul _ hmE,
          lintegral_finsetSum _ fun l _ ↦ measurable_one.indicator (hW l),
          lintegral_finsetSum _ fun j _ ↦ measurable_one.indicator (hE' (j, b))]
        simp only [lintegral_indicator_one (hW _), lintegral_indicator_one (hE' _), lintegral_const,
          measure_univ, mul_one]

end Incognita.P017
