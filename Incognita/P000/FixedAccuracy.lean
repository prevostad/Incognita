/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.InfoModel
public import Incognita.BatchedBandits.HY.Run
public import Incognita.P000.ConsistencyTestSum
public import Incognita.P000.DecompositionXOne
public import Incognita.P000.Grid
public import Incognita.P000.StackEventsLaw
public import Incognita.P000.StacksRealization

/-! # P000, `prop:fixedC`: the bound for a fixed accuracy with its explicit remainder

Proof of the frozen statement `Incognita.Statements.P000.fixed_accuracy_explicit`
([INC-P000, Proposition `prop:fixedC`]) with exactly the frozen type, following the paper's proof:
take expectations in the decomposition of Lemma `lem:decompC` (`decomposition_xone`) and bound each
term by Lemmas `lem:controlC` (`control_xone`), `lem:sumC` (`sum_batch_pi_le`) and `lem:amb`
(`consistency_test_sum_xone`).

* `exists_stacks_hyAlg`: the run of HY on `ν` is the image of independent reward stacks, as a point
  of LML's space of trajectories that reads them;
* `integral_le_add_toReal_of_ae_le_sum`: the expectation of a bound by a constant plus finite sums
  of weighted indicators, without measurability of the events; `integral_le_of_ae_le_decomposition`:
  its form for the terms of Lemma `lem:decompC`;
* `sum_whole_batches_le`: the whole batches cost at most `C_π(ε)`;
* `fixed_accuracy_explicit`: the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning LMLExplore.Bandits Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P000

/-- [INC-P000, Lemma `lem:stacks`(i)] The run of HY on `ν ∈ 𝒫` is realized on independent reward
stacks `X_(c,k) ∼ ν_c`: a map `T` from the space of the stacks to the space of trajectories has the
law of the run, and for almost every `ω` the stacks have their values in `[0, 1]` and `T ω` reads
its rewards on them and follows HY's rule. As in `stacks_realization`, whose statement does not
give the measurability of the run, the space is LML's array space and HY is the batched strategy of
`exists_batched_priorStrategy`. -/
lemma exists_stacks_hyAlg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Grid (Fintype.card α)) (w₀ β : ℝ) (ωs θ γ : ℕ → ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : α → ℕ → Ω → ℝ) (T : Ω → ℕ → Unit × α × ℝ),
      iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P ∧ (∀ c k, HasLaw (X c k) (ν c) P) ∧
      HasLaw T (trajMeasure (hyAlg w₀ β ωs θ γ g : Algorithm Unit α ℝ) (Environment.bandit ν)) P ∧
      ∀ᵐ ω ∂P, (∀ c k, X c k ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ n, IT.feedback n (T ω) =
          X (IT.action n (T ω)) (pullCount IT.action (IT.action n (T ω)) n (T ω)) ω) ∧
        ∀ n, IT.action n (T ω) = HY.next w₀ β ωs θ γ g n
          (history IT.obs IT.action IT.feedback n (T ω)) := by
  obtain ⟨st, hst, -⟩ := exists_batched_priorStrategy g
    (hyAlg w₀ β ωs θ γ g : Algorithm Unit α ℝ) (isBatched_hyAlg w₀ β ωs θ γ g)
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let ν' : Kernel (Fin (Fintype.card α)) ℝ := ν.comap e.symm (measurable_of_countable _)
  have hνν' : ∀ a, ν' (e a) = ν a := fun a ↦ by simp [ν']
  let P := Bandits.ArrayModel.arrayMeasure ν'
  let A : ℕ → Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α)) ℝ → α := fun n ω ↦
    st.act n (ω.1, (st.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2)
  let R : ℕ → Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α)) ℝ → ℝ := fun n ω ↦
    ω.2 ((st.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω))
  have hseq : IsAlgEnvSeq (noObs _) A R (hyAlg w₀ β ωs θ γ g) (Environment.bandit ν) P :=
    isAlgEnvSeq_stackRun _ ν ν' hνν' hst (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hT : HasLaw (trajectory (noObs _) A R)
      (trajMeasure (hyAlg w₀ β ωs θ γ g : Algorithm Unit α ℝ) (Environment.bandit ν)) P :=
    ⟨(measurable_trajectory (by fun_prop) hseq.measurable_action
      hseq.measurable_feedback).aemeasurable, hseq.map_trajectory⟩
  have hlaw : ∀ c k, HasLaw (fun ω : Bandits.ArrayModel.ProbSpace _ ℝ ↦ ω.2 k (e c)) (ν c) P :=
    fun c k ↦ ⟨by fun_prop, by rw [Bandits.ArrayModel.map_snd_apply_arrayMeasure, hνν']⟩
  refine ⟨_, inferInstance, P, inferInstance, fun c k ω ↦ ω.2 k (e c), trajectory (noObs _) A R,
    ?_, hlaw, hT, ?_⟩
  · refine (Bandits.iIndepFun_snd_apply_prod_streamMeasure _ ν').precomp
      (g := fun p : α × ℕ ↦ (p.2, e p.1)) fun p q h ↦ ?_
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 h.1
  · have hae := hyAlg_ae_action_eq w₀ β ωs θ γ g (Environment.bandit ν)
    rw [← hT.map_eq] at hae
    have hIcc : ∀ᵐ ω ∂P, ∀ c k, ω.2 k (e c) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_all_iff.2 fun c ↦ ae_all_iff.2 fun k ↦ ae_of_ae_map (hlaw c k).aemeasurable ?_
      rw [(hlaw c k).map_eq]
      exact (hν.1 c).2
    filter_upwards [ae_of_ae_map hT.aemeasurable hae, hIcc] with ω hω hω'
    refine ⟨hω', fun n ↦ ?_, hω⟩
    change R n ω = ω.2 (pullCount A (A n ω) n ω) (e (A n ω))
    rw [pullCount_stackRun (e := e) (g := st) (R := R) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]

/-- If `N ≤ M + ∑_i ∑_(j ∈ s i) b_(i,j) 𝟙(S_(i,j))` almost surely, with `N, M, b ≥ 0`, and
`∑_i ∑_(j ∈ s i) b_(i,j) P(S_(i,j)) ≤ B < ∞`, then `E[N] ≤ M + B`. The events need not be
measurable. (`Incognita.P012.integral_le_of_ae_le_sum_indicator` is the case of two families over
one index set.) -/
lemma integral_le_add_toReal_of_ae_le_sum {Ω ι κ : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℝ} (hN : ∀ ω, 0 ≤ N ω) {M : ℝ} (hM : 0 ≤ M)
    (s : ι → Finset κ) (S : ι → κ → Set Ω) {b : ι → κ → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    (hae : ∀ᵐ ω ∂P, N ω ≤ M + ∑ i, ∑ j ∈ s i, (S i j).indicator (fun _ ↦ b i j) ω)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hsum : ∑ i, ∑ j ∈ s i, ENNReal.ofReal (b i j) * P (S i j) ≤ B) :
    ∫ ω, N ω ∂P ≤ M + B.toReal := by
  by_cases hint : Integrable N P
  swap
  · rw [integral_undef hint]
    positivity
  have hmeas : ∀ i j, Measurable
      ((toMeasurable P (S i j)).indicator fun _ ↦ ENNReal.ofReal (b i j)) :=
    fun i j ↦ measurable_const.indicator (measurableSet_toMeasurable P _)
  have hlint : ∫⁻ ω, ENNReal.ofReal (N ω) ∂P ≤ ENNReal.ofReal (M + B.toReal) := by
    calc ∫⁻ ω, ENNReal.ofReal (N ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal M + ∑ i, ∑ j ∈ s i,
            (toMeasurable P (S i j)).indicator (fun _ ↦ ENNReal.ofReal (b i j)) ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          have h0 : ∀ i j, 0 ≤ (S i j).indicator (fun _ ↦ b i j) ω :=
            fun i j ↦ Set.indicator_nonneg (fun _ _ ↦ hb i j) ω
          refine (ENNReal.ofReal_le_ofReal hω).trans ?_
          rw [ENNReal.ofReal_add hM
              (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h0 i j),
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h0 i j]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ h0 i j]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases h : ω ∈ S i j
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (subset_toMeasurable P _ h)]
          · rw [Set.indicator_of_notMem h, ENNReal.ofReal_zero]
            exact zero_le
      _ = ENNReal.ofReal M + ∑ i, ∑ j ∈ s i, ENNReal.ofReal (b i j) * P (S i j) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hmeas i j]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_finsetSum _ fun j _ ↦ hmeas i j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [lintegral_indicator_const (measurableSet_toMeasurable P _), measure_toMeasurable]
      _ ≤ ENNReal.ofReal M + B := by gcongr
      _ = _ := by rw [ENNReal.ofReal_add hM ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hN)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint

/-- [INC-P000, proof of Proposition `prop:fixedC`, Step 2] The expectation of the decomposition of
Lemma `lem:decompC`, for abstract events: three families `E₁, E₂, E₃` on which the batches `BL j`
are paid, the class `𝒪` and the nets `cc ℓ` paid on `A`. -/
lemma integral_le_of_ae_le_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℝ} (hN : ∀ ω, 0 ≤ N ω) {M Ce c₁ c₂ : ℝ} (hM : 0 ≤ M)
    (hCe : 0 ≤ Ce) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {BL cc : ℕ → ℝ} (hBL : ∀ j, 0 ≤ BL j)
    (hcc : ∀ j, 0 ≤ cc j) (I J K : Finset ℕ) (E₁ E₂ E₃ O A : ℕ → Set Ω)
    (hae : ∀ᵐ ω ∂P, N ω ≤ M +
      ∑ j ∈ I, ((E₁ j).indicator (fun _ ↦ BL j) ω + (E₂ j).indicator (fun _ ↦ BL j) ω +
        (E₃ j).indicator (fun _ ↦ BL j) ω) +
      Ce * ∑ m ∈ J, (O m).indicator (fun _ ↦ (m : ℝ)) ω +
      ∑ ℓ ∈ K, (A ℓ).indicator (fun _ ↦ cc ℓ) ω)
    (h₁ : ∑ j ∈ I, ENNReal.ofReal (BL j) * P (E₁ j) + ∑ j ∈ I, ENNReal.ofReal (BL j) * P (E₂ j) +
      ∑ j ∈ I, ENNReal.ofReal (BL j) * P (E₃ j) ≤ ENNReal.ofReal c₁)
    (h₂ : ENNReal.ofReal Ce * ∑ m ∈ J, (m : ℝ≥0∞) * P (O m) ≤ ENNReal.ofReal c₂)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (h₃ : ∑ ℓ ∈ K, ENNReal.ofReal (cc ℓ) * P (A ℓ) ≤ C) :
    ∫ ω, N ω ∂P ≤ M + (c₁ + c₂ + C.toReal) := by
  have hb : ∀ (i : Fin 5) j,
      0 ≤ (![BL, BL, BL, fun m ↦ Ce * (m : ℝ), cc] : Fin 5 → ℕ → ℝ) i j := by
    intro i j
    fin_cases i
    exacts [hBL j, hBL j, hBL j, mul_nonneg hCe (Nat.cast_nonneg j), hcc j]
  have htop : ENNReal.ofReal c₁ + ENNReal.ofReal c₂ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  refine (integral_le_add_toReal_of_ae_le_sum hN hM ![I, I, I, J, K] ![E₁, E₂, E₃, O, A] hb ?_
    (ENNReal.add_ne_top.2 ⟨htop, hC⟩) ?_).trans (le_of_eq ?_)
  · filter_upwards [hae] with ω hω
    refine hω.trans (le_of_eq ?_)
    have hO : ∀ m : ℕ, Ce * (O m).indicator (fun _ ↦ (m : ℝ)) ω =
        (O m).indicator (fun _ ↦ Ce * (m : ℝ)) ω := fun m ↦ by
      by_cases h : ω ∈ O m <;> simp [h]
    rw [Fin.sum_univ_five, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [hO, Matrix.cons_val]
    ring
  · rw [Fin.sum_univ_five]
    simp only [Matrix.cons_val]
    refine add_le_add (add_le_add h₁ (le_trans (le_of_eq ?_) h₂)) h₃
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ENNReal.ofReal_mul hCe, ENNReal.ofReal_natCast, mul_assoc]
  · rw [ENNReal.toReal_add htop hC, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂]

/-- [INC-P000, proof of Proposition `prop:fixedC`, Step 2, the whole batches] If at every batch
`j ∈ [l, L]` (`l ≥ 2`) three events have the probabilities of Lemma `lem:controlC`(a)–(c), the
whole batches paid on them cost at most `C_π(ε)`: `u³ + u⁴ ≤ 2(1 + u⁴)` and Lemma `lem:sumC`. -/
lemma sum_whole_batches_le {K : ℕ} (g : Grid K) {ε η C0 : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hC0 : 0 ≤ C0) {l L : ℕ} (hl : 2 ≤ l) (p q r : ℕ → ℝ≥0∞)
    (hp : ∀ j, l ≤ j → p j ≤ ENNReal.ofReal
      (2 * K / (1 - Real.exp (-(2 * ε ^ 2))) * (g.t j : ℝ) ^ (-(1 + η))))
    (hq : ∀ j, l ≤ j → q j ≤ ENNReal.ofReal
      (C0 * ((1 + η) * Real.log (g.t j) / (2 * ε ^ 2)) ^ 3 * (g.t j : ℝ) ^ (-(1 + η))))
    (hr : ∀ j, l ≤ j → r j ≤ ENNReal.ofReal
      (C0 * ((1 + η) * Real.log (g.t j) / (2 * ε ^ 2)) ^ 4 * (g.t j : ℝ) ^ (-(1 + η)))) :
    ∑ j ∈ Finset.Icc l L, ENNReal.ofReal ((g.t j : ℝ) - g.t (j - 1)) * p j +
      ∑ j ∈ Finset.Icc l L, ENNReal.ofReal ((g.t j : ℝ) - g.t (j - 1)) * q j +
      ∑ j ∈ Finset.Icc l L, ENNReal.ofReal ((g.t j : ℝ) - g.t (j - 1)) * r j ≤
    ENNReal.ofReal ((2 * K * (1 + 1 / (2 * ε ^ 2)) + 2 * C0) * (1 + 2 / η) +
      2 * C0 * ((1 + η) / (2 * ε ^ 2)) ^ 4 * (8 / (Real.exp 1 * η)) ^ 4 * (1 + 2 / η)) := by
  have hB0 : ∀ j, 0 ≤ (g.t j : ℝ) - g.t (j - 1) := fun j ↦
    sub_nonneg.mpr (by exact_mod_cast g.strictMono.monotone (Nat.sub_le j 1))
  have hq2 : 0 < 1 - Real.exp (-(2 * ε ^ 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (show -(2 * ε ^ 2) < 0 by nlinarith)]
  have hu : ∀ j, 0 ≤ (1 + η) * Real.log (g.t j) / (2 * ε ^ 2) := fun j ↦
    div_nonneg (mul_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by positivity)
  have hE : ∀ j, 0 ≤ (g.t j : ℝ) ^ (-(1 + η)) := fun j ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  set π : ℕ → ℝ := fun j ↦ (2 * K / (1 - Real.exp (-(2 * ε ^ 2))) +
    2 * C0 * (1 + ((1 + η) * g.logEnd j / (2 * ε ^ 2)) ^ 4)) * (g.t j : ℝ) ^ (-(1 + η)) with hπ
  have hπ0 : ∀ j, 0 ≤ π j := fun j ↦ mul_nonneg (by positivity) (hE j)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ j ∈ Finset.Icc l L, ENNReal.ofReal (((g.t j : ℝ) - g.t (j - 1)) * π j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj := (Finset.mem_Icc.mp hj).1
        rw [← mul_add, ← mul_add, ENNReal.ofReal_mul (hB0 j)]
        refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add (hp j hj) (hq j hj))
          (hr j hj)).trans ?_) zero_le
        have h1 := pow_nonneg (hu j) 3
        have h2 := hE j
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (add_pow_three_pow_four_le hC0 (hu j) (hE j))
    _ = ENNReal.ofReal (∑ j ∈ Finset.Icc l L, ((g.t j : ℝ) - g.t (j - 1)) * π j) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hB0 j) (hπ0 j)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left hl) fun j _ _ ↦ mul_nonneg (hB0 j) (hπ0 j)).trans
          (sum_batch_pi_le g hε hη hC0 L))

/-- [INC-P000, Proposition `prop:fixedC`, with its explicit remainder `R¹(ε)`] In the setting of the
appendix "Upper bound when `x = 1`", for every `ε ∈ (0, ε₀]` and every `L ≥ 1`,
`E[N_a(t_L)] ≤ log t_L / d_a + C₁ ε log t_L + R¹(ε)`, with
`R¹(ε) = t_(ℓ₅(ε)-1) + K + C_π(ε) + C_ε / r_ε² + C₄(ε) < ∞`.

Proof (the paper's): `C₄(ε) < ∞` is Lemma `lem:amb` (`consistency_test_sum_xone`). For
`L ≤ ℓ₅ - 1 = ℓ₄`, `N_a(t_L) ≤ t_L ≤ t_(ℓ₄)`. For `L ≥ ℓ₅`, on the stacks of `exists_stacks_hyAlg`
take expectations in Lemma `lem:decompC` (`decomposition_xone`): the whole batches cost at most
`C_π(ε)` (`control_xone`(a)–(c), `sum_whole_batches_le`), the class `𝒪` at most `C_ε / r_ε²`
(`control_xone`(d)), and the nets of an ambiguous `a` at most `C₄(ε)`, whose probabilities are the
same on every space of stacks (`measure_stack_mem_eq`). -/
theorem fixed_accuracy_explicit {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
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
    -- the constants of the bound: `C₁`, `C_ε`, `R_ε`, `r_ε`, `C_π(ε)`
    {C1 Ce R r Cpi : ℝ} (hC1 : C1 = 2 / da + 4 * cs / da ^ 2)
    (hCe : Ce = Fintype.card α + 16 * yb * (Real.log (1 / (1 - (ms + ε))) + 1) /
      ((1 - δ) * ε ^ 2))
    (hR : R = Real.log (1 / (1 - (ms - 2 * ε))) - Real.log (1 - Real.exp (-(ε / 4))))
    (hr : r = ε ^ 2 / (2 * R ^ 2))
    (hCpi : Cpi = (2 * Fintype.card α * (1 + 1 / (2 * ε ^ 2)) + 2 * C0) * (1 + 2 / η₀) +
      2 * C0 * ((1 + η₀) / (2 * ε ^ 2)) ^ 4 * (8 / (Real.exp 1 * η₀)) ^ 4 * (1 + 2 / η₀))
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (n : ℕ → ℕ) (hn : ∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (g.t ℓ) /
      (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊)
    -- the failure event `E^amb_ℓ(ε)`
    (Eamb : ℕ → Set (α → ℕ → ℝ))
    (hEamb : ∀ ℓ, Eamb ℓ =
      (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν (g.hyGamma ℓ * da * (1 - ms) / 64)
          (g.netSize β (ℓ - 1)))ᶜ ∪
        (Incognita.BatchedBandits.EvA.lowDiv a ms (da - g.hyGamma ℓ * da / 32) (n ℓ) ∪
          Incognita.BatchedBandits.EvA.highDiv a ms
            (ENNReal.ofReal (da + g.hyGamma ℓ * da / 32)) (n ℓ)))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    -- the rank `ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`, for the runs of HY on the space of trajectories
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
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
    -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
    {l4 : ℕ}
    (hl4₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t (l4 - 1)) ∧
      (∀ j' : ℕ, l4 - 1 ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
      lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1)
    -- and (a)–(f) at every `ℓ' ≥ l4`
    (hl4 : ∀ ℓ' : ℕ, l4 ≤ ℓ' →
      -- (a)
      (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
        (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ) ∧
        (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2 ∧
        2 * w₀ ≤ ε * g.netSize β (j - 1) ∧
        (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) ∧
      -- (b)
      yb * Real.log (g.t ℓ') ≤ (g.netSize β ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
      -- (c)
      Real.exp 1 ≤ (n ℓ' : ℝ) ∧
      16 * yb / (g.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
      -- (d)
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ g.hyGamma ℓ' * da / 32 * n ℓ' ∧
      2 * w₀ / g.netSize β ℓ' ≤ g.hyGamma ℓ' * da * (1 - ms) / 64 ∧
      2 * (g.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
      -- (e)
      16 ≤ Real.log (g.t ℓ') ∧ Real.log (g.t ℓ') / 4 ≤ Real.log (g.t (ℓ' - 2)) ∧
      -- (f)
      AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
        (Set.Ici (Real.log (g.t ℓ'))))
    -- the series `C₄(ε)`
    {C4 : ENNReal}
    (hC4 : C4 = ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧ l4 ≤ ℓ},
        ENNReal.ofReal ((g.netSize β ((ℓ : ℕ) + 1) : ℝ) + Fintype.card α +
            16 * yb * Real.log (g.t ℓ) / ε ^ 2) *
          P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ}) :
    C4 < ⊤ ∧ ∀ L : ℕ, 1 ≤ L →
      ∫ ω, (Learning.pullCount Learning.IT.action a (g.t L) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hyAlg w₀ β ωs g.hyTheta g.hyGamma g :
              Learning.Algorithm Unit α ℝ) (Learning.Environment.bandit ν)) ≤
        Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) +
          -- the remainder `R¹(ε)`
          ((g.t l4 : ℝ) + Fintype.card α + Cpi + Ce / r ^ 2 + C4.toReal) := by
  classical
  -- the constants (Lemma `lem:constC`)
  obtain ⟨-, -, ⟨-, h2ε, -, hm₂ε0, hm₂ε, hmsε, -, hκ₁, -, -, -, -⟩,
      ⟨hda1, hda2, -, hη₀0, hδ0, hδ12, -⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hC1 hε hεε₀
  have hms1 : ms < 1 := by linarith
  have hms0 : 0 < ms := by linarith
  have hda0 : 0 < da := lt_of_lt_of_le hda2 hda1
  have hcs0 : 0 < cs := by rw [hcs]; exact div_pos (by linarith) (by linarith)
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hκ0 : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hC00 : 0 ≤ C0 := by
    have := hκ0.trans hκ₁
    rw [hC0]
    positivity
  have hyb0 : 0 ≤ yb := by rw [hyb]; exact Real.iSup_nonneg fun ℓ ↦ sq_nonneg _
  have hCe0 : 0 ≤ Ce := by
    have : 0 < 1 - δ := by linarith
    rw [hCe]
    positivity
  have hCpi0 : 0 ≤ Cpi := by rw [hCpi]; positivity
  have hCr0 : 0 ≤ Ce / r ^ 2 := by positivity
  have hlog0 : ∀ j, 0 ≤ Real.log (g.t j) := fun j ↦ Real.log_natCast_nonneg _
  have hC4top : C4 < ⊤ := by
    rw [hC4]
    exact consistency_test_sum_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha hms hΔ hda
      hθ hcθ hεθ hcs hε₀ hη₀ hδ hC0 hyb hε hεε₀ hMe n hn Eamb hEamb P X hindep hlaw hlW hW hl10
      hl4₀ hl4
  refine ⟨hC4top, fun L _ ↦ ?_⟩
  -- the run on the stacks
  obtain ⟨Ω₀, _, P₀, _, X₀, T, hindep₀, hlaw₀, hT, hrun⟩ :=
    exists_stacks_hyAlg g w₀ β ωs g.hyTheta g.hyGamma ν hν
  have hNm : Measurable fun ω : ℕ → Unit × α × ℝ ↦ (pullCount IT.action a (g.t L) ω : ℝ) := by
    fun_prop
  rw [← hT.map_eq, integral_map hT.aemeasurable hNm.aestronglyMeasurable]
  have hmain0 : 0 ≤ Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) :=
    add_nonneg (div_nonneg (hlog0 L) hda0.le) (mul_nonneg (mul_nonneg hC10 hε.le) (hlog0 L))
  rcases le_or_gt L l4 with hL | hL
  · -- Step 1: small `L`
    have h : ∫ ω, (pullCount IT.action a (g.t L) (T ω) : ℝ) ∂P₀ ≤ g.t l4 := by
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
        (integrable_const (g.t l4 : ℝ)) (.of_forall fun ω ↦ ?_)).trans (by simp)
      exact Nat.cast_le.mpr ((pullCount_le a _ _).trans (g.strictMono.monotone hL))
    have : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    linarith [ENNReal.toReal_nonneg (a := C4)]
  -- Step 2: large `L`
  obtain ⟨hl4a, hl4y, hlWl4, hl10l4⟩ := hl4₀
  have hctl := fun j (hj : l4 + 1 ≤ j) ↦ control_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has
    ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hC0 hyb hε hεε₀ rfl hCe hR hr hMe P₀ X₀ hindep₀ hlaw₀
    (hl4a.trans (g.logEnd_monotone (by omega : l4 - 1 ≤ j))) (fun j' hj' ↦ hl4y j' (by omega)) hlW
    hW (by omega) hl10 (by omega)
  -- the probabilities of `E^amb_ℓ(ε)` are the same on the two spaces
  have hamb : ∀ ℓ, P₀ {ω | (fun c k ↦ X₀ c k ω) ∈ Eamb ℓ} =
      P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ} := fun ℓ ↦ by
    refine measure_stack_mem_eq hν.1 ?_ hindep₀ hlaw₀ hindep hlaw
    rw [hEamb ℓ]
    have hA := fun e U ↦ measurableSet_clamp_compl (measurableSet_clamp_accurate ν e U)
    have hV := measurableSet_clamp_optExplored as hm₂ε0.le (by linarith : ms - Δ + ε < 1)
    have hVa := measurableSet_clamp_exploredClimbs a (by linarith : 0 ≤ ms + ε) hmsε
    have hU := @measurableSet_clamp_union α
    exact hU (hU (hU (hU (hU (hU (hU (hA _ _) (hV _ _)) (hVa _ _)) (hA _ _)) (hV _ _)) (hVa _ _))
      (hA _ _)) (hU (measurableSet_clamp_lowDiv a hms0.le hms1 _ _)
        (measurableSet_clamp_highDiv a hms0.le hms1 _ _))
  have hM0 : 0 ≤ Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) + g.t l4 + Fintype.card α := by
    positivity
  have hBL0 : ∀ j, 0 ≤ (g.t j : ℝ) - g.t (j - 1) := fun j ↦
    sub_nonneg.mpr (by exact_mod_cast g.strictMono.monotone (Nat.sub_le j 1))
  have hcc0 : ∀ ℓ, 0 ≤ (g.netSize β (ℓ + 1) : ℝ) + Fintype.card α +
      16 * yb * Real.log (g.t ℓ) / ε ^ 2 := fun ℓ ↦ by
    have := hlog0 ℓ
    positivity
  -- the nets of an ambiguous `a` cost at most `C₄(ε)`
  have h₃ : ∑ ℓ ∈ (Finset.Ico l4 L).filter
      (fun ℓ ↦ 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)),
      ENNReal.ofReal ((g.netSize β (ℓ + 1) : ℝ) + Fintype.card α +
        16 * yb * Real.log (g.t ℓ) / ε ^ 2) * P₀ {ω | (fun c k ↦ X₀ c k ω) ∈ Eamb ℓ} ≤ C4 := by
    have hmem : ∀ ℓ ∈ (Finset.Ico l4 L).filter
        (fun ℓ ↦ 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)),
        1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧ l4 ≤ ℓ := fun ℓ hℓ ↦ by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hℓ
      exact ⟨h2, h3, (Finset.mem_Ico.mp h1).1⟩
    rw [hC4, ← Finset.sum_subtype_of_mem _ hmem]
    refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans (sum_le_tsum _)
    rw [hamb]
  refine (integral_le_of_ae_le_decomposition (fun _ ↦ Nat.cast_nonneg _) hM0 hCe0 hCpi0 hCr0 hBL0
    hcc0 (Finset.Icc (l4 + 1) L) (Finset.Icc 1 (g.t L)) _ _ _ _ _ _ ?_
    ((sum_whole_batches_le g hε hη₀0 hC00 (by omega) _ _ _ (fun j hj ↦ (hctl j hj).1)
      (fun j hj ↦ (hctl j hj).2.1) (fun j hj ↦ (hctl j hj).2.2.1)).trans_eq (by rw [hCpi]))
    ((hctl (l4 + 1) le_rfl).2.2.2 L) hC4top.ne h₃).trans (le_of_eq (by ring))
  filter_upwards [hrun] with ω hω
  have hdec := decomposition_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha hms hΔ hda hθ
    hcθ hεθ hcs hε₀ hη₀ hδ hC0 hyb hε hεε₀ rfl hCe hC1 hMe n hn Eamb hEamb
    (fun c k ↦ X₀ c k ω) hω.1 IT.obs IT.action IT.feedback (T ω) hω.2.1 hω.2.2
    hlW hW hl10 ⟨hl4a, hl4y, hlWl4, hl10l4⟩ hl4 L hL
  refine hdec.trans (le_of_eq ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rfl

end Incognita.P000
