/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Events.XOne
public import Incognita.BatchedBandits.HY.XSup.Nets

/-! # Expected net cost across blocks of constant dyadic margin when `x > 1`

[INC-P000, proof of Proposition `prop:dyA`, Steps 4–6]: a bound independent of the horizon `j` on
the block layer-cake expectation of the nets charged to the failure of the good event `𝒢_i(ε_i)`
of `hyAlg_ae_pullCount_le_max_add`.

* `exists_hy_net_block_sum_le`: Steps 4–6 of the proof of Proposition `prop:dyA`: for every
  learner on an instance `ν ∈ 𝒫`, every grid with `β ≥ 2`, constants satisfying Lemma
  `lem:constA`(a)–(c) and a rank `i₀ ≥ 1` where `L_ℓ ≥ 1`, `L_(ℓ+3) ≤ xp³ L_ℓ`,
  `L_(ℓ+3) ≤ xp² L_(ℓ+1)`, `z_ℓ > 0` and `(1 + η) L_(ℓ+4) ≤ (1 + 2η) z_ℓ`, there is `R ≥ 0`
  independent of `j` bounding the block layer-cake sum of probabilities over `[i₀, j)`.
-/

@[expose] public section

open Learning Finset MeasureTheory ProbabilityTheory LMLExplore.Bandits Filter Real

open scoped ENNReal Topology

namespace Incognita.BatchedBandits

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P000, proof of Proposition `prop:dyA`, Steps 4–5] Given monotone `k : ℕ → ℕ` and
`v : ℕ → ℝ` (`v ≥ 0`), a family of bad events `E : ℕ → Set Ω`, and bounds
`(P (⋃_(i' ∈ [l, α']) E i')).toReal ≤ ψ l + ∑_(i' ∈ [l, α']) p i'` on every sub-interval of a
constant-`k` block, the block layer-cake sum splits into block starts, interiors over `Ioc i₀ j`,
and the telescoped sum `∑_(i' ∈ Ico i₀ j) v i' * p i'`. -/
private lemma block_sum_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ → ℕ} (hk : Monotone k) {v ψ p : ℕ → ℝ} (hv : Monotone v) (hv0 : ∀ i, 0 ≤ v i)
    (hψ0 : ∀ i, 0 ≤ ψ i) (hp0 : ∀ i, 0 ≤ p i) (E : ℕ → Set Ω) {i₀ j : ℕ}
    (hprob : ∀ {l α' : ℕ}, i₀ ≤ l → l ≤ α' → α' < j → (∀ i' ∈ Finset.Icc l α', k i' = k l) →
      (P {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).toReal ≤ ψ l + ∑ i' ∈ Finset.Icc l α', p i') :
    let M := (Finset.Icc (k i₀) (k j)).filter fun m ↦
      ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty
    let αfn : ℕ → ℕ := fun m ↦
      if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
        ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
      else 0
    ∑ m ∈ Finset.Icc (k i₀) (k j),
      (if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
        let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
        let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
        v α * (P {ω | ∃ i' ∈ Finset.Icc α α', ω ∈ E i'}).toReal +
          ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
            (P {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).toReal
      else 0) ≤
      (∑ m ∈ M, v (αfn m) * ψ (αfn m)) +
      (∑ l ∈ Finset.Ioc i₀ j, (v l - v (l - 1)) * ψ l) +
      (∑ i' ∈ Finset.Ico i₀ j, v i' * p i') := by
  intro M αfn
  set α'fn : ℕ → ℕ := fun m ↦
    if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
      ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS else 0
  have hmem : ∀ m ∈ M, i₀ ≤ αfn m ∧ αfn m ≤ α'fn m ∧ α'fn m < j ∧
      ∀ l ∈ Finset.Icc (αfn m) (α'fn m), k l = m := by
    intro m hm
    have hS := (Finset.mem_filter.mp hm).2
    set S := (Finset.Ico i₀ j).filter fun l ↦ k l = m
    have ha := Finset.mem_filter.mp (S.min'_mem hS)
    have hb := Finset.mem_filter.mp (S.max'_mem hS)
    rw [show αfn m = S.min' hS from dite_eq_left hS, show α'fn m = S.max' hS from dite_eq_left hS]
    refine ⟨(Finset.mem_Ico.mp ha.1).1, S.min'_le _ (S.max'_mem hS), (Finset.mem_Ico.mp hb.1).2,
      fun l hl ↦ le_antisymm ((hk (Finset.mem_Icc.mp hl).2).trans hb.2.le)
        (ha.2.ge.trans (hk (Finset.mem_Icc.mp hl).1))⟩
  have h1 : ∑ m ∈ Finset.Icc (k i₀) (k j),
      (if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
        let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
        let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
        v α * (P {ω | ∃ i' ∈ Finset.Icc α α', ω ∈ E i'}).toReal +
          ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
            (P {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).toReal
      else 0) ≤
      (∑ m ∈ M, v (αfn m) * ψ (αfn m)) +
      (∑ m ∈ M, ∑ l ∈ Finset.Ioc (αfn m) (α'fn m), (v l - v (l - 1)) * ψ l) +
      (∑ m ∈ M, ∑ i' ∈ Finset.Icc (αfn m) (α'fn m), v i' * p i') := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    split_ifs with hS
    · obtain ⟨ha0, hab, hb1, hkm⟩ := hmem m (Finset.mem_filter.mpr ⟨hm, hS⟩)
      simp only [αfn, α'fn, dite_eq_left hS] at ha0 hab hb1 hkm ⊢
      set α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
      set α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
      have hstart := hprob ha0 hab hb1 fun i' hi' ↦
        (hkm i' hi').trans (hkm α (Finset.left_mem_Icc.mpr hab)).symm
      have hint : ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
            (P {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).toReal ≤
          (∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) * ψ l) +
            ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) * ∑ i' ∈ Finset.Icc l α', p i' := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl' := Finset.mem_Ioc.mp hl
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left (hprob (by omega) hl'.2 hb1 fun i' hi' ↦ ?_)
          (sub_nonneg.mpr (hv (Nat.sub_le l 1)))
        have hi'' := Finset.mem_Icc.mp hi'
        exact (hkm i' (Finset.mem_Icc.mpr ⟨by omega, hi''.2⟩)).trans
          (hkm l (Finset.mem_Icc.mpr ⟨hl'.1.le, hl'.2⟩)).symm
      linarith [sum_block_telescoping (v := v) (p := p) α α',
        mul_le_mul_of_nonneg_left hstart (hv0 α)]
    · exact le_rfl
  have hdisj : Set.PairwiseDisjoint (M : Set ℕ) fun m ↦ Finset.Icc (αfn m) (α'fn m) := by
    intro m₁ hm₁ m₂ hm₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun l hl₁ hl₂ ↦ hne (((hmem m₁ hm₁).2.2.2 l hl₁).symm.trans ((hmem m₂ hm₂).2.2.2 l hl₂))
  have hIoc_disj : Set.PairwiseDisjoint (M : Set ℕ) fun m ↦ Finset.Ioc (αfn m) (α'fn m) :=
    fun _ hm₁ _ hm₂ hne ↦
      (hdisj hm₁ hm₂ hne).mono Finset.Ioc_subset_Icc_self Finset.Ioc_subset_Icc_self
  have hInter : ∑ m ∈ M, ∑ l ∈ Finset.Ioc (αfn m) (α'fn m), (v l - v (l - 1)) * ψ l ≤
      ∑ l ∈ Finset.Ioc i₀ j, (v l - v (l - 1)) * ψ l := by
    rw [← Finset.sum_biUnion hIoc_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦
      mul_nonneg (sub_nonneg.mpr (hv (Nat.sub_le l 1))) (hψ0 l)
    obtain ⟨m, hm, hlm⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨ha0, _, hb1, _⟩ := hmem m hm
    have := Finset.mem_Ioc.mp hlm
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hVP : ∑ m ∈ M, ∑ i' ∈ Finset.Icc (αfn m) (α'fn m), v i' * p i' ≤
      ∑ i' ∈ Finset.Ico i₀ j, v i' * p i' := by
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i' hi' ↦ ?_) fun i' _ _ ↦
      mul_nonneg (hv0 i') (hp0 i')
    obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp hi'
    obtain ⟨ha0, _, hb1, _⟩ := hmem m hm
    have := Finset.mem_Icc.mp hm'
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  linarith

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 5, `𝒱 ∪ Π` bound at one batch] On a single
batch `i'`, `P(𝒱_(i') ∪ Π_(i')) ≤ (1 + K) C_η U_(i'+3)^4 t_(i'+4)^(-(1+η))`, independently of the
accuracy `ε ∈ (0, εb]`. -/
private lemma measure_wrongReject_or_climb_le {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (g : Grid (Fintype.card α)) {β εb ε m₂ η : ℝ}
    (hε0 : 0 < ε) (hεb : ε ≤ εb) (hη : 0 < η) (z : ℝ) (hz : 0 < z) (a' : α) (θc : α → ℝ)
    (ha' : (∫ y, id y ∂(ν a')) = ⨆ b, ∫ y, id y ∂(ν b))
    (hmεb : (⨆ b, ∫ y, id y ∂(ν b)) + εb < 1) (hm₂0 : 0 ≤ m₂)
    (h2εb : 2 * εb ≤ ⨆ b, ∫ y, id y ∂(ν b))
    (hηr : 2 * η * (m₂ + εb) ≤ (⨆ b, ∫ y, id y ∂(ν b)) - (m₂ + εb))
    (hθ : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) → 0 ≤ θc c)
    (hΦ : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) →
      Real.exp (2 * η * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε)))) *
        ∫ y, Real.exp (θc c * (y - ((⨆ b, ∫ y, id y ∂(ν b)) - 3 * ε))) ∂(ν c) ≤ 1)
    (hΨ : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) →
      Real.exp (2 * η * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε)))) *
        ∫ y, (1 - y) * Real.exp (θc c * (y - ((⨆ b, ∫ y, id y ∂(ν b)) - 3 * ε))) ∂(ν c) ≤
          1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε))
    {i' : ℕ} (hR3 : (1 + η) * g.logEnd (i' + 4) ≤ (1 + 2 * η) * z) :
    trajMeasure alg (Environment.bandit ν)
      ({ω | 2 * pullCount IT.action a' (g.t (i' + 3)) ω < g.netSize β (i' + 3) ∧
          ENNReal.ofReal z ≤ (pullCount IT.action a' (g.t (i' + 2)) ω : ℝ≥0∞) *
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i' + 2)) ω) (g.t (i' + 2))
              a' (m₂ + ε)} ∪
        ⋃ c ∈ Finset.univ.filter fun c ↦ (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b),
          {ω | 2 * pullCount IT.action c (g.t (i' + 3)) ω < g.netSize β (i' + 3) ∧
            ENNReal.ofReal z ≤ (pullCount IT.action c (g.t (i' + 2)) ω : ℝ≥0∞) *
              HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i' + 2)) ω) (g.t (i' + 2))
                c ((⨆ b, ∫ y, id y ∂(ν b)) + ε) ∧
            (⨆ b, ∫ y, id y ∂(ν b)) - 3 * ε ≤
              HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (i' + 3)) ω)
                (g.t (i' + 3)) c}) ≤
      ENNReal.ofReal ((1 + Fintype.card α) *
        ((4 + 2 * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb)))) *
          Real.exp (2 * (1 + 2 * η))) *
        (g.netSize β (i' + 3) : ℝ) ^ 4 * (g.t (i' + 4) : ℝ) ^ (-(1 + η))) := by
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  set κ₀ := Real.log (1 / (1 - (ms + εb)))
  set Cη := (4 + 2 * κ₀) * Real.exp (2 * (1 + 2 * η))
  have hm₂ms : m₂ + εb ≤ ms := by nlinarith
  have hst : g.t (i' + 2) ≤ g.t (i' + 3) := g.strictMono.monotone (by omega)
  have hU1 : (1 : ℝ) ≤ g.netSize β (i' + 3) := by exact_mod_cast g.one_le_netSize β (i' + 3)
  have hexpT : Real.exp (-(1 + 2 * η) * z) ≤ (g.t (i' + 4) : ℝ) ^ (-(1 + η)) := by
    rw [Real.rpow_def_of_pos (g.t_pos (by omega)), Real.exp_le_exp]; unfold Grid.logEnd at hR3
    linarith
  have hV := measure_lt_mul_pseudoKinf_le (alg := alg) hν hst a' (r := m₂ + ε) (by linarith)
    (by linarith) hη.le (by rw [ha']; nlinarith) hz (g.netSize β (i' + 3))
  set Xp : ℝ := (4 + 2 * Real.log (1 / (1 - (ms + ε)))) * Real.exp (2 * (1 + 2 * η)) *
    (g.netSize β (i' + 3) : ℝ) ^ 4 * Real.exp (-(1 + 2 * η) * z)
  have hP' : trajMeasure alg (Environment.bandit ν)
      (⋃ c ∈ Finset.univ.filter fun c ↦ (∫ y, id y ∂(ν c)) < ms,
        {ω | 2 * pullCount IT.action c (g.t (i' + 3)) ω < g.netSize β (i' + 3) ∧
          ENNReal.ofReal z ≤ (pullCount IT.action c (g.t (i' + 2)) ω : ℝ≥0∞) *
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i' + 2)) ω) (g.t (i' + 2))
              c (ms + ε) ∧
          ms - 3 * ε ≤ HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (i' + 3)) ω)
            (g.t (i' + 3)) c}) ≤ Fintype.card α * ENNReal.ofReal Xp := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal Xp) fun c hc ↦ ?_).trans ?_
    · have hc' := (Finset.mem_filter.mp hc).2
      exact measure_lt_mul_pseudoKinf_and_le_le hν hst c (by linarith) (by linarith) (hθ c hc')
        hη.le (hΦ c hc') (hΨ c hc') hz _
    · rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_le_univ _
  refine (measure_union_le _ _).trans ((add_le_add hV hP').trans ?_)
  have hκ0 : ∀ r, 0 ≤ r → r ≤ ms + εb → 0 ≤ Real.log (1 / (1 - r)) ∧ Real.log (1 / (1 - r)) ≤ κ₀ :=
    fun r hr0 hr1 ↦ ⟨Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith),
      Real.log_le_log (one_div_pos.mpr (by linarith))
        (one_div_le_one_div_of_le (by linarith) (by linarith))⟩
  obtain ⟨hκ₂0, hκ₂⟩ := hκ0 (m₂ + ε) (by linarith) (by linarith)
  obtain ⟨hκ₁0, hκ₁⟩ := hκ0 (ms + ε) (by linarith) (by linarith)
  have hCη0 : 0 ≤ Cη := mul_nonneg (by linarith) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (4 + 2 * Real.log (1 / (1 - (m₂ + ε)))) * Real.exp (2 * (1 + 2 * η)) *
      (g.netSize β (i' + 3) : ℝ) ^ 3 * Real.exp (-(1 + 2 * η) * z) ≤
      Cη * (g.netSize β (i' + 3) : ℝ) ^ 4 * (g.t (i' + 4) : ℝ) ^ (-(1 + η)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      (pow_le_pow_right₀ hU1 (by norm_num)) (by positivity) hCη0) hexpT (by positivity)
      (mul_nonneg hCη0 (by positivity))
  have h2 : Xp ≤ Cη * (g.netSize β (i' + 3) : ℝ) ^ 4 * (g.t (i' + 4) : ℝ) ^ (-(1 + η)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.exp_pos _).le) (by positivity)) hexpT (by positivity) (mul_nonneg hCη0 (by positivity))
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Fintype.card α))]

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, `𝒜^c ∪ ℒ ∪ 𝒰` on a block] On a constant-`k`
block `[l, α']` with accuracy `ε ∈ [c₂ L_(l+3)^(-1/4), εb]`, the probability of the union of the
`𝒜^c`, `ℒ`, and `𝒰` traces is bounded by `C e^(-c L_(l+3)^(1/4))`. -/
private lemma measure_acc_or_dev_le {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (g : Grid (Fintype.card α))
    {β εb c₂ xp ε u C c : ℝ} (hβ : 2 ≤ β) (hεb4 : εb ≤ 4) (hc₂ : 0 < c₂) (hxp : 0 < xp)
    (a : α) (hmεb : (⨆ b, ∫ y, id y ∂(ν b)) + εb < 1)
    (hκ₀pos : 0 < Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb))))
    (hEnv : ∀ y : ℝ, 1 ≤ y →
      (Fintype.card α : ℝ) * (2 * (1 + 1 / (2 * c₂ ^ 2))) * y ^ (1 / 2 : ℝ) *
        Real.exp (-(c₂ ^ 2 / xp ^ 6 * y ^ (3 / 2 : ℝ))) +
      (3 + 64 / (c₂ ^ 2 * (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb)))) *
        (1 + 2 * (Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb))) +
          |Real.log (8 / c₂)| + 2) ^ 2 / c₂ ^ 2) * y ^ (5 / 4 : ℝ) *
        Real.exp (-(c₂ ^ 2 / (2 * (Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb))) +
          |Real.log (8 / c₂)| + 2) ^ 2 *
          Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb))) * xp ^ 2) * y ^ (1 / 4 : ℝ))) ≤
        C * Real.exp (-(c * y ^ (1 / 4 : ℝ))))
    {l : ℕ} (hl : 1 ≤ l) (hL1 : 1 ≤ g.logEnd l)
    (hxp3 : g.logEnd (l + 3) ≤ xp ^ 3 * g.logEnd l)
    (hεlo : c₂ * g.logEnd (l + 3) ^ (-(1 / 4 : ℝ)) ≤ ε) (hεb : ε ≤ εb)
    (hms20 : 0 ≤ (⨆ b, ∫ y, id y ∂(ν b)) - 2 * ε)
    (hu : g.logEnd (l + 3) / (xp ^ 2 * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + εb)))) ≤ u) :
    trajMeasure alg (Environment.bandit ν)
      ({ω | ∃ c', ∃ s ∈ {t | ∃ r, l + 1 ≤ r ∧ t = g.t r},
          (g.netSize β (l + 1) : ℝ) / 2 ≤ pullCount IT.action c' s ω ∧
          ε < |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c' -
            ∫ y, id y ∂(ν c')|} ∪
        {ω | ∃ s ∈ (Set.univ : Set ℕ), u ≤ pullCount IT.action a s ω ∧
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a
            ((⨆ b, ∫ y, id y ∂(ν b)) - 2 * ε) <
            ENNReal.ofReal ((dInf unitLaws (ν a)
              ((⨆ b, ∫ y, id y ∂(ν b)) - 2 * ε)).toReal - ε)} ∪
        {ω | ∃ s ∈ (Set.univ : Set ℕ), u ≤ pullCount IT.action a s ω ∧
          ENNReal.ofReal ((dInf unitLaws (ν a) ((⨆ b, ∫ y, id y ∂(ν b)) + ε)).toReal + ε) <
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a
              ((⨆ b, ∫ y, id y ∂(ν b)) + ε)}) ≤
      ENNReal.ofReal (C * Real.exp (-(c * g.logEnd (l + 3) ^ (1 / 4 : ℝ)))) := by
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  set κ₀ := Real.log (1 / (1 - (ms + εb)))
  set w := 1 - (ms + εb)
  set y := g.logEnd (l + 3)
  set C₆ := κ₀ + |Real.log (8 / c₂)| + 2
  set C₁₀ := 1 + 2 * C₆ ^ 2 / c₂ ^ 2
  set A₁ := (Fintype.card α : ℝ) * (2 * (1 + 1 / (2 * c₂ ^ 2)))
  set a₁ := c₂ ^ 2 / xp ^ 6
  set b₁ := c₂ ^ 2 / (2 * C₆ ^ 2 * κ₀ * xp ^ 2)
  have hy1 : 1 ≤ y := hL1.trans (g.logEnd_monotone (by omega))
  have hy0 : 0 < y := by linarith
  have hw0 : 0 < w := by linarith
  have hC₆pos : 0 < C₆ := by linarith [abs_nonneg (Real.log (8 / c₂))]
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hc₂ (Real.rpow_pos_of_pos hy0 _)) hεlo
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hκ_le : ∀ μ, μ ≤ ms + εb → Real.log (1 / (1 - μ)) ≤ κ₀ := fun μ hμ ↦
    Real.log_le_log (one_div_pos.mpr (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hPA : trajMeasure alg (Environment.bandit ν)
      {ω | ∃ c', ∃ s ∈ {t | ∃ r, l + 1 ≤ r ∧ t = g.t r},
        (g.netSize β (l + 1) : ℝ) / 2 ≤ pullCount IT.action c' s ω ∧
        ε < |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c' -
          ∫ y, id y ∂(ν c')|} ≤
      ENNReal.ofReal (A₁ * y ^ (1 / 2 : ℝ) * Real.exp (-(a₁ * y ^ (3 / 2 : ℝ)))) := by
    have hUpos : (0 : ℝ) < (g.netSize β (l + 1) : ℝ) / 2 := by
      have : (1 : ℝ) ≤ g.netSize β (l + 1) := by exact_mod_cast g.one_le_netSize β (l + 1)
      linarith
    refine (measure_exists_mem_le_pullCount_abs_sub_gt_le hν _ hUpos hε0).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hUlo : (y / xp ^ 3) ^ 2 ≤ g.netSize β (l + 1) := by
      have hLl : y / xp ^ 3 ≤ g.logEnd l := by rw [div_le_iff₀ (by positivity)]; linarith
      calc (y / xp ^ 3) ^ 2 ≤ g.logEnd l ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hLl 2
        _ = g.logEnd l ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ g.logEnd l ^ β := Real.rpow_le_rpow_of_exponent_le hL1 hβ
        _ ≤ g.netSize β (l + 1) := by rw [g.netSize_succ β hl]; exact Nat.le_ceil _
    rw [show 2 * ε ^ 2 * ((g.netSize β (l + 1) : ℝ) / 2) = ε ^ 2 * g.netSize β (l + 1) by ring]
    exact (mul_le_mul_of_nonneg_left (exp_neg_div_one_sub_le_rpow_mul_exp hy1 hc₂ hxp
      hεlo hUlo) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hPL : trajMeasure alg (Environment.bandit ν)
      {ω | ∃ s ∈ (Set.univ : Set ℕ), u ≤ pullCount IT.action a s ω ∧
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a (ms - 2 * ε) <
          ENNReal.ofReal ((dInf unitLaws (ν a) (ms - 2 * ε)).toReal - ε)} ≤
      ENNReal.ofReal (C₁₀ * y ^ (5 / 4 : ℝ) * Real.exp (-(b₁ * y ^ (1 / 4 : ℝ)))) := by
    refine (measure_exists_mem_le_pullCount_pseudoKinf_lt_dInf_sub_le hν Set.univ a hms20
      (by linarith) hε0 hu0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := exp_neg_div_one_sub_le_rpow_quarter_exp hy1 hc₂ hκ₀pos hxp (μ := ms - 2 * ε)
      hms20 (by linarith) (hκ_le _ (by linarith)) hεlo (hεb.trans hεb4) hu
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)) (by positivity)) (Real.exp_pos _).le)
  have hPU : trajMeasure alg (Environment.bandit ν)
      {ω | ∃ s ∈ (Set.univ : Set ℕ), u ≤ pullCount IT.action a s ω ∧
        ENNReal.ofReal ((dInf unitLaws (ν a) (ms + ε)).toReal + ε) <
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a (ms + ε)} ≤
      ENNReal.ofReal ((2 + 64 / (c₂ ^ 2 * w)) * C₁₀ * y ^ (5 / 4 : ℝ) *
        Real.exp (-(b₁ * y ^ (1 / 4 : ℝ)))) := by
    refine (measure_exists_mem_le_pullCount_dInf_add_lt_pseudoKinf_le hν Set.univ a (by linarith)
      (by linarith) hε0 hu0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hng := ceil_add_one_le_mul_rpow_half hy1 hc₂ hw0 (μ := ms + ε) (by linarith) hεlo
      (hεb.trans hεb4)
    have hb := exp_neg_div_one_sub_le_rpow_quarter_exp hy1 hc₂ hκ₀pos hxp (μ := ms + ε)
      (by linarith) (by linarith) (hκ_le _ (by linarith)) hεlo (hεb.trans hεb4) hu
    rw [mul_div_assoc]
    have hrho0 : 0 < 1 - Real.exp (-(ε ^ 2 / (2 * (Real.log (1 / (1 - (ms + ε))) -
        Real.log (1 - Real.exp (-(ε / 4)))) ^ 2))) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
        (deviation_rate_pos (by linarith) (by linarith) hε0)))
    refine (mul_le_mul hng hb (div_nonneg (Real.exp_pos _).le hrho0.le) (by positivity)).trans_eq ?_
    have hpow : y ^ (1 / 2 : ℝ) * y ^ (3 / 4 : ℝ) = y ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hy0]; norm_num
    rw [← hpow]; ring
  refine ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add hPA hPL) hPU).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hEnv y hy1])

/-- [INC-P000, proof of Proposition `prop:dyA`, Steps 4–6] Uniform bound on the expected net block
sum: for every learner on an instance `ν ∈ 𝒫`, every grid with `β ≥ 2`, constants satisfying Lemma
`lem:constA`(a)–(c) and a rank `i₀ ≥ 1` where `L_ℓ ≥ 1`, `L_(ℓ+3) ≤ xp³ L_ℓ`,
`L_(ℓ+3) ≤ xp² L_(ℓ+1)`, `z_ℓ > 0` and `(1 + η) L_(ℓ+4) ≤ (1 + 2η) z_ℓ`, there is `R ≥ 0`
independent of `j` bounding the block layer-cake sum of probabilities over `[i₀, j)`. -/
lemma exists_hy_net_block_sum_le {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) (g : Grid (Fintype.card α)) {β εb c₁ m₂ η xp : ℝ}
    (hβ : 2 ≤ β) (hεb : 0 < εb) (hc₁ : 0 < c₁) (hη : 0 < η) (hxp : 0 < xp)
    (z : ℕ → ℝ) (a' a : α) (θc : α → ℝ)
    (ha' : (∫ y, id y ∂(ν a')) = ⨆ b, ∫ y, id y ∂(ν b))
    (hmεb : (⨆ b, ∫ y, id y ∂(ν b)) + εb < 1) (hm₂0 : 0 ≤ m₂)
    (h2εb : 2 * εb ≤ ⨆ b, ∫ y, id y ∂(ν b))
    (hηr : 2 * η * (m₂ + εb) ≤ (⨆ b, ∫ y, id y ∂(ν b)) - (m₂ + εb))
    (hθ : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) → 0 ≤ θc c)
    (hΦ : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) → ∀ ε, 0 < ε → ε ≤ εb →
      Real.exp (2 * η * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε)))) *
        ∫ y, Real.exp (θc c * (y - ((⨆ b, ∫ y, id y ∂(ν b)) - 3 * ε))) ∂(ν c) ≤ 1)
    (hΨ : ∀ c, (∫ y, id y ∂(ν c)) < ⨆ b, ∫ y, id y ∂(ν b) → ∀ ε, 0 < ε → ε ≤ εb →
      Real.exp (2 * η * Real.log (1 / (1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε)))) *
        ∫ y, (1 - y) * Real.exp (θc c * (y - ((⨆ b, ∫ y, id y ∂(ν b)) - 3 * ε))) ∂(ν c) ≤
          1 - ((⨆ b, ∫ y, id y ∂(ν b)) + ε))
    {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hL1 : ∀ ℓ, i₀ ≤ ℓ → 1 ≤ g.logEnd ℓ)
    (hxp3 : ∀ ℓ, i₀ ≤ ℓ → g.logEnd (ℓ + 3) ≤ xp ^ 3 * g.logEnd ℓ)
    (hxp2 : ∀ ℓ, i₀ ≤ ℓ → g.logEnd (ℓ + 3) ≤ xp ^ 2 * g.logEnd (ℓ + 1))
    (hz : ∀ ℓ, i₀ ≤ ℓ → 0 < z ℓ)
    (hR3 : ∀ ℓ, i₀ ≤ ℓ → (1 + η) * g.logEnd (ℓ + 4) ≤ (1 + 2 * η) * z ℓ) :
    let ms := ⨆ b, ∫ y, id y ∂(ν b)
    let k : ℕ → ℕ := fun i ↦ ⌊(1 / 4 : ℝ) * Real.logb 2 (max (g.logEnd (i + 3)) 1)⌋₊
    let εs : ℕ → ℝ := fun i ↦ min εb (c₁ * g.hyOmega (i + 3))
    let u : ℕ → ℝ := fun i ↦ g.logEnd (i + 1) / Real.log (1 / (1 - (ms + εs i)))
    let E : ℕ → Set (ℕ → Round Unit α ℝ) := fun i ↦ {ω | ¬ (
      (∀ r, i + 1 ≤ r → r ≤ i + 3 → ∀ c, g.netSize β r ≤ 2 * pullCount IT.action c (g.t r) ω →
        |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t r) ω) (g.t r) c -
          ∫ y, id y ∂(ν c)| ≤ εs i) ∧
      ¬ (2 * pullCount IT.action a' (g.t (i + 3)) ω < g.netSize β (i + 3) ∧
        ENNReal.ofReal (z i) ≤ (pullCount IT.action a' (g.t (i + 2)) ω : ℝ≥0∞) *
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) a'
            (m₂ + εs i)) ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms →
        ¬ (2 * pullCount IT.action c (g.t (i + 3)) ω < g.netSize β (i + 3) ∧
          ENNReal.ofReal (z i) ≤ (pullCount IT.action c (g.t (i + 2)) ω : ℝ≥0∞) *
            HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) c
              (ms + εs i) ∧
          ms - 3 * εs i ≤ HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (i + 3)) ω)
            (g.t (i + 3)) c)) ∧
      ¬ (u i ≤ pullCount IT.action a (g.t (i + 3)) ω ∧
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 3)) ω) (g.t (i + 3)) a
          (ms - 2 * εs i) < ENNReal.ofReal ((dInf unitLaws (ν a) (ms - 2 * εs i)).toReal - εs i)) ∧
      ¬ (u i ≤ pullCount IT.action a (g.t (i + 2)) ω ∧
        ENNReal.ofReal ((dInf unitLaws (ν a) (ms + εs i)).toReal + εs i) < HY.pseudoKinf 0
          (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) a (ms + εs i)))}
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j, i₀ ≤ j →
      ∑ m ∈ Finset.Icc (k i₀) (k j),
        (if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
          let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
          let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
          (g.netSize β (α + 4) : ℝ) *
              (trajMeasure alg (Environment.bandit ν)
                {ω | ∃ i' ∈ Finset.Icc α α', ω ∈ E i'}).toReal +
            ∑ l ∈ Finset.Ioc α α', ((g.netSize β (l + 4) : ℝ) - g.netSize β (l - 1 + 4)) *
              (trajMeasure alg (Environment.bandit ν)
                {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).toReal
        else 0) ≤ R := by
  intro ms k εs u E
  set P := trajMeasure alg (Environment.bandit ν)
  set c₂ := min εb c₁
  have hc₂0 : 0 < c₂ := lt_min hεb hc₁
  have hεb4 : εb ≤ 4 := by linarith
  set κ₀ := Real.log (1 / (1 - (ms + εb)))
  have hκ₀pos : 0 < κ₀ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  set C₆ := κ₀ + |Real.log (8 / c₂)| + 2
  set C₁₀ := 1 + 2 * C₆ ^ 2 / c₂ ^ 2
  have hC₆pos : 0 < C₆ := by linarith [abs_nonneg (Real.log (8 / c₂))]
  obtain ⟨Cenv, cenv, hCenv0, hcenv0, hEnv⟩ := exists_const_mul_exp_neg_rpow_quarter
    (A₁ := (Fintype.card α : ℝ) * (2 * (1 + 1 / (2 * c₂ ^ 2))))
    (A₂ := (3 + 64 / (c₂ ^ 2 * (1 - (ms + εb)))) * C₁₀)
    (a₁ := c₂ ^ 2 / xp ^ 6) (b₁ := c₂ ^ 2 / (2 * C₆ ^ 2 * κ₀ * xp ^ 2))
    (by positivity) (by positivity) (by positivity) (by positivity)
  set Cvp := (1 + (Fintype.card α : ℝ)) * ((4 + 2 * κ₀) * Real.exp (2 * (1 + 2 * η)))
  have hCvp0 : 0 ≤ Cvp := by positivity
  set R₁ := Cenv * (1 + Real.Gamma (4 * β + 1) * cenv ^ (-(4 * β)))
  set R₂ := Cenv * (1 + (4 * β / (cenv / 2 * Real.exp 1)) ^ (4 * β)) / (1 - Real.exp (-(cenv / 2)))
  set R₃ := Cvp * (2 / η * Real.exp (η / 2) * (2 * (5 * β) / (Real.exp 1 * η)) ^ (5 * β))
  have hR₁0 : 0 ≤ R₁ := mul_nonneg hCenv0 (add_nonneg zero_le_one
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg hcenv0.le _)))
  have hR₂0 : 0 ≤ R₂ := div_nonneg (by positivity)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
  refine ⟨R₁ + R₂ + R₃, by positivity, fun j _ ↦ ?_⟩
  set ψ : ℕ → ℝ := fun l ↦ Cenv * Real.exp (-(cenv * g.logEnd (l + 3) ^ (1 / 4 : ℝ)))
  set p : ℕ → ℝ := fun i' ↦ Cvp * (g.netSize β (i' + 3) : ℝ) ^ 4 * (g.t (i' + 4) : ℝ) ^ (-(1 + η))
  have hp0 : ∀ i', 0 ≤ p i' := fun i' ↦ by
    have : (0 : ℝ) ≤ g.t (i' + 4) := Nat.cast_nonneg _; positivity
  have hk_mono : Monotone k := fun r s hrs ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le one_pos (le_max_right _ _))
      (max_le_max_right 1 (g.logEnd_monotone (by omega)))) (by norm_num))
  have hU_mono : Monotone (fun l ↦ (g.netSize β (l + 4) : ℝ)) := fun r s hrs ↦ by
    rw [Nat.cast_le, show r + 4 = r + 3 + 1 by omega, show s + 4 = s + 3 + 1 by omega,
      g.netSize_succ β (by omega), g.netSize_succ β (by omega)]
    exact Nat.ceil_le_ceil (Real.rpow_le_rpow (g.logEnd_nonneg _)
      (g.logEnd_monotone (by omega)) (by linarith))
  have hblk := block_sum_le_of_measure_le (P := P) hk_mono hU_mono (fun _ ↦ Nat.cast_nonneg _)
    (fun _ ↦ mul_nonneg hCenv0 (Real.exp_pos _).le) hp0 E (i₀ := i₀) (j := j)
    fun {l α'} hl hle _ hk_eq ↦ by
      set ε := εs l
      have hε0 : 0 < ε := lt_min hεb (mul_pos hc₁ (g.hyOmega_mem _).1)
      have hεle : ε ≤ εb := min_le_left _ _
      have hL31 : 1 ≤ g.logEnd (l + 3) := (hL1 l hl).trans (g.logEnd_monotone (by omega))
      have hεlo : c₂ * g.logEnd (l + 3) ^ (-(1 / 4 : ℝ)) ≤ ε := by
        have h1 : c₂ * g.hyOmega (l + 3) ≤ ε := le_min
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) (g.hyOmega_mem _).1.le).trans
            (mul_le_of_le_one_right hεb.le (g.hyOmega_mem _).2))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (g.hyOmega_mem _).1.le)
        have h2 := g.rpow_neg_quarter_le_hyOmega (l + 3)
        rw [max_eq_left hL31] at h2
        exact (mul_le_mul_of_nonneg_left h2 hc₂0.le).trans h1
      have hε_eq : ∀ i' ∈ Finset.Icc l α', εs i' = ε := fun i' hi' ↦ by
        simp only [εs, Grid.hyOmega, ε]; congr 2; exact congrArg ((1 / 2 : ℝ) ^ ·) (hk_eq i' hi')
      have hκl0 : 0 < Real.log (1 / (1 - (ms + ε))) :=
        Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
      have hκl_le : Real.log (1 / (1 - (ms + ε))) ≤ κ₀ :=
        Real.log_le_log (one_div_pos.mpr (by linarith))
          (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hu_lo : g.logEnd (l + 3) / (xp ^ 2 * κ₀) ≤ u l := by
        rw [← div_div]
        exact div_le_div₀ (g.logEnd_nonneg _)
          (by rw [div_le_iff₀ (by positivity)]; linarith [hxp2 l hl]) hκl0 hκl_le
      have hcov : {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'} ⊆
          ({ω | ∃ c', ∃ s ∈ {t | ∃ r, l + 1 ≤ r ∧ t = g.t r},
              (g.netSize β (l + 1) : ℝ) / 2 ≤ pullCount IT.action c' s ω ∧
              ε < |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback s ω) s c' -
                ∫ y, id y ∂(ν c')|} ∪
            {ω | ∃ s ∈ (Set.univ : Set ℕ), u l ≤ pullCount IT.action a s ω ∧
              HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a (ms - 2 * ε) <
                ENNReal.ofReal ((dInf unitLaws (ν a) (ms - 2 * ε)).toReal - ε)} ∪
            {ω | ∃ s ∈ (Set.univ : Set ℕ), u l ≤ pullCount IT.action a s ω ∧
              ENNReal.ofReal ((dInf unitLaws (ν a) (ms + ε)).toReal + ε) <
                HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback s ω) s a (ms + ε)}) ∪
          ⋃ i' ∈ Finset.Icc l α',
            ({ω | 2 * pullCount IT.action a' (g.t (i' + 3)) ω < g.netSize β (i' + 3) ∧
                ENNReal.ofReal (z i') ≤ (pullCount IT.action a' (g.t (i' + 2)) ω : ℝ≥0∞) *
                  HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i' + 2)) ω)
                    (g.t (i' + 2)) a' (m₂ + ε)} ∪
              ⋃ c ∈ Finset.univ.filter fun c ↦ (∫ y, id y ∂(ν c)) < ms,
                {ω | 2 * pullCount IT.action c (g.t (i' + 3)) ω < g.netSize β (i' + 3) ∧
                  ENNReal.ofReal (z i') ≤ (pullCount IT.action c (g.t (i' + 2)) ω : ℝ≥0∞) *
                    HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i' + 2)) ω)
                      (g.t (i' + 2)) c (ms + ε) ∧
                  ms - 3 * ε ≤ HY.pseudoMean 0
                    (history IT.obs IT.action IT.feedback (g.t (i' + 3)) ω) (g.t (i' + 3)) c}) := by
        rintro ω ⟨i', hi', hnotG⟩
        by_contra hmem
        simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq] at hmem
        obtain ⟨⟨⟨hA, hL⟩, hU⟩, hVP⟩ := hmem
        apply hnotG
        have hεi := hε_eq i' hi'
        have hli' : l ≤ i' := (Finset.mem_Icc.mp hi').1
        have hu_le : u l ≤ u i' := by
          simp only [u, hεi]
          exact div_le_div_of_nonneg_right (g.logEnd_monotone (by omega)) hκl0.le
        refine ⟨fun r hr1 _ c hc ↦ ?_, fun hV ↦ ?_, fun c hc hPc ↦ ?_, fun hLo ↦ ?_, fun hUp ↦ ?_⟩
        · by_contra hgt; push Not at hgt
          have hUle : g.netSize β (l + 1) ≤ g.netSize β r := by
            obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
            rw [g.netSize_succ β (by omega), g.netSize_succ β (by omega)]
            exact Nat.ceil_le_ceil (Real.rpow_le_rpow (g.logEnd_nonneg _)
              (g.logEnd_monotone (by omega)) (by linarith))
          have hcast : (g.netSize β (l + 1) : ℝ) ≤ 2 * pullCount IT.action c (g.t r) ω := by
            exact_mod_cast hUle.trans hc
          exact hA c (g.t r) ⟨⟨r, by omega, rfl⟩, by linarith, by rw [← hεi]; exact hgt⟩
        · exact (hVP i' hi').1 (by rw [← hεi]; exact hV)
        · exact (hVP i' hi').2 c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
            (by rw [← hεi]; exact hPc)
        · exact hL (g.t (i' + 3)) ⟨trivial, hu_le.trans hLo.1, by rw [← hεi]; exact hLo.2⟩
        · exact hU (g.t (i' + 2)) ⟨trivial, hu_le.trans hUp.1, by rw [← hεi]; exact hUp.2⟩
      have h1 := measure_acc_or_dev_le (alg := alg) hν g hβ hεb4 hc₂0 hxp a hmεb hκ₀pos hEnv
        (by omega) (hL1 l hl) (hxp3 l hl) hεlo hεle (by linarith) hu_lo
      have h2 : P (⋃ i' ∈ Finset.Icc l α', _) ≤ ∑ i' ∈ Finset.Icc l α', ENNReal.ofReal (p i') :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦
          measure_wrongReject_or_climb_le hν g hε0 hεle hη (z i')
            (hz i' (hl.trans (Finset.mem_Icc.mp hi').1)) a' θc ha' hmεb hm₂0 h2εb hηr hθ
            (fun c hc ↦ hΦ c hc ε hε0 hεle) (fun c hc ↦ hΨ c hc ε hε0 hεle)
            (hR3 i' (hl.trans (Finset.mem_Icc.mp hi').1)))
      have htot := (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
      rw [← ENNReal.ofReal_sum_of_nonneg fun i' _ ↦ hp0 i',
        ← ENNReal.ofReal_add (mul_nonneg hCenv0 (Real.exp_pos _).le)
          (Finset.sum_nonneg fun i' _ ↦ hp0 i')] at htot
      exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg hCenv0 (Real.exp_pos _).le)
        (Finset.sum_nonneg fun i' _ ↦ hp0 i')) htot
  refine hblk.trans ?_
  set M := (Finset.Icc (k i₀) (k j)).filter fun m ↦
    ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty
  set αfn : ℕ → ℕ := fun m ↦
    if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
      ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS else 0
  have hB1 : ∑ m ∈ M, (g.netSize β (αfn m + 4) : ℝ) * ψ (αfn m) ≤ R₂ :=
    g.sum_block_starts_le (by linarith) hCenv0 hcenv0 M αfn fun m hm hm1 ↦ by
      have hS := (Finset.mem_filter.mp hm).2
      have hkm : k (αfn m) = m := by
        rw [show αfn m = ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS from dite_eq_left hS]
        exact (Finset.mem_filter.mp (((Finset.Ico i₀ j).filter fun l ↦ k l = m).min'_mem hS)).2
      exact g.pow_sixteen_le_logEnd_of_le_floor_logb hm1 hkm.ge
  have hB2 : ∑ l ∈ Finset.Ioc i₀ j,
      ((g.netSize β (l + 4) : ℝ) - g.netSize β (l - 1 + 4)) * ψ l ≤ R₁ := by
    rw [Finset.sum_congr rfl fun l hl ↦ by
      have := (Finset.mem_Ioc.mp hl).1; rw [show l - 1 + 4 = l + 3 by omega]]
    exact g.sum_netSize_sub_mul_exp_neg_le (by linarith) hCenv0 hcenv0 i₀ j
  have hB3 : ∑ i' ∈ Finset.Ico i₀ j, (g.netSize β (i' + 4) : ℝ) * p i' ≤ R₃ := by
    have h1 : ∑ i' ∈ Finset.Ico i₀ j, (g.netSize β (i' + 4) : ℝ) * p i' ≤
        ∑ i' ∈ Finset.Ico i₀ j, (g.netSize β (i' + 5) : ℝ) * p i' :=
      Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_right (hU_mono (Nat.le_succ i')) (hp0 i')
    refine h1.trans ?_
    have hre := Finset.sum_Ico_add' (fun r ↦ (g.netSize β (r + 2) : ℝ) *
      (Cvp * (g.netSize β r : ℝ) ^ 4 * (g.t (r + 1) : ℝ) ^ (-(1 + η)))) i₀ j 3
    rw [show (∑ i' ∈ Finset.Ico i₀ j, (g.netSize β (i' + 5) : ℝ) * p i') =
        ∑ r ∈ Finset.Ico (i₀ + 3) (j + 3), (g.netSize β (r + 2) : ℝ) *
          (Cvp * (g.netSize β r : ℝ) ^ 4 * (g.t (r + 1) : ℝ) ^ (-(1 + η))) by rw [← hre]]
    exact g.sum_netSize_mul_le (by linarith) hη hCvp0 (fun r ↦ by
      have : (0 : ℝ) ≤ g.t (r + 1) := Nat.cast_nonneg _; positivity) (by omega) fun _ _ ↦ le_rfl
  linarith

end Incognita.BatchedBandits
