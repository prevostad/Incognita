/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.CapTerm
public import Incognita.P010.Decomposition
public import Incognita.P010.SubTerm
public import Incognita.P008.ChangeOfMeasure
public import Incognita.TransferBandits.SourceClasses

/-! # P010, `thm:main`(b): `BC-UCB` with deterministic source sizes

Proof of [INC-P010, Theorem `thm:main`(b)], following the paper: the mixture over the source
(`lintegral_onlineCount_gameMeasure`, the paper's `eq:mixture`), the decomposition
`N_a(T) ≤ ℓ + E_on + E_cap + E_sub` (Lemma `lem:decomposition`) and the bounds of Lemmas
`lem:termA`, `lem:termB` and `lem:termC`.

The paper applies the decomposition in the stack model, whose history has the law of the game
(Lemma `lem:stack`). The Lean proof does not use `lem:stack`: almost every history of the game of
`BC-UCB` at a source data `s` follows its choices (`ae_onlineKernel_follows`), and every history
that follows the choices of a deterministic algorithm is its history in the stack model for some
realisation of the stacks (`exists_stackHist_eq`: put the reward of the `u + 1`-th pull of `k` at
the place `u` of the stack of `k`), so the decomposition holds almost surely.

## Main statements

* `exists_stackHist_eq`: a history that follows `f` is `stackHist f X` for some stacks `X`.
* `ae_onlineKernel_follows`: almost every online history of a learner deterministic at `s`
  follows its choices.
* `integral_onlineCount_bcucb_le`: `E_{π(s),ν}[N_a(T)] ≤ ℓ + 1/4 + E_cap(s) + T^{-3}`.
* `Incognita.P010.bcucb_fixed_sizes`: the frozen statement
  `Incognita.Statements.P010.bcucb_fixed_sizes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P010

section Steps

variable {α : Type*}

/-! ### Histories that follow a deterministic algorithm -/

/-- Two rounds `i, j` of a history that pull the same arm `k` after the same number of earlier
pulls of `k` are equal. -/
lemma eq_of_onlineCount_take_eq {T : ℕ} {h : Fin T → α × ℝ} {k : α} {i j : Fin T}
    (hi : (h i).1 = k) (hj : (h j).1 = k)
    (hij : onlineCount k (Fin.take i i.isLt.le h) = onlineCount k (Fin.take j j.isLt.le h)) :
    i = j := by
  classical
  have key : ∀ i j : Fin T, i < j → (h i).1 = k →
      #{l : Fin T | (l : ℕ) < i ∧ (h l).1 = k} < #{l : Fin T | (l : ℕ) < j ∧ (h l).1 = k} := by
    intro i j hlt hik
    refine card_lt_card ((ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨i, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hlt, hx.2⟩
    · simp [hlt, hik]
    · simp
  rw [onlineCount_take, onlineCount_take] at hij
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd hij (key i j h' hi).ne
  · exact h'
  · exact absurd hij (key j i h' hj).ne'

/-- A history `h` of `T` rounds that follows the choice functions `f` (the arm of each round `i` is
`f i` of the first `i` rounds) is the history of `f` in the stack model for some realisation of the
stacks: the stack of `k` holds at the place `u` the reward of the `u + 1`-th pull of `k` in `h`. -/
lemma exists_stackHist_eq (f : (n : ℕ) → (Fin n → α × ℝ) → α) {T : ℕ} (h : Fin T → α × ℝ)
    (hf : ∀ i : Fin T, (h i).1 = f i (Fin.take i i.isLt.le h)) :
    ∃ X : α → ℕ → ℝ, stackHist f X T = h := by
  classical
  let X : α → ℕ → ℝ := fun k u ↦ if hx : ∃ i : Fin T, (h i).1 = k ∧
      onlineCount k (Fin.take i i.isLt.le h) = u then (h hx.choose).2 else 0
  have hX : ∀ i : Fin T,
      X (h i).1 (onlineCount (h i).1 (Fin.take i i.isLt.le h)) = (h i).2 := by
    intro i
    have hx : ∃ j : Fin T, (h j).1 = (h i).1 ∧ onlineCount (h i).1 (Fin.take j j.isLt.le h) =
        onlineCount (h i).1 (Fin.take i i.isLt.le h) := ⟨i, rfl, rfl⟩
    simp only [X, hx, ↓reduceDIte]
    rw [eq_of_onlineCount_take_eq hx.choose_spec.1 rfl hx.choose_spec.2]
  refine ⟨X, ?_⟩
  have key : ∀ m (hm : m ≤ T), stackHist f X m = Fin.take m hm h := by
    intro m
    induction m with
    | zero => exact fun _ ↦ funext fun i ↦ i.elim0
    | succ m ih =>
      intro hm
      have hm' : m < T := hm
      have h2 : f m (Fin.take m hm'.le h) = (h ⟨m, hm'⟩).1 := (hf ⟨m, hm'⟩).symm
      rw [stackHist_succ, ih hm'.le, show Fin.take (m + 1) hm h =
        Fin.snoc (Fin.take m hm'.le h) (h ⟨m, hm'⟩) from Fin.take_succ_eq_snoc m hm' h, h2,
        hX ⟨m, hm'⟩]
  simpa [Fin.take_eq_self] using key T le_rfl

/-- Almost every online history of a learner `π` whose kernels at the source data `s` are the Dirac
masses at `f n h` follows the choice functions `f`. -/
lemma ae_onlineKernel_follows [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {π : TransferAlgorithm α} {ν : Kernel α ℝ} [IsMarkovKernel ν] {s : Source α}
    {f : (n : ℕ) → (Fin n → α × ℝ) → α} (hfm : ∀ n, Measurable (f n))
    (hπ : ∀ n x, π.policy n (s, x) = Measure.dirac (f n x)) (T : ℕ) :
    ∀ᵐ h ∂(onlineKernel π ν T s), ∀ i : Fin T, (h i).1 = f i (Fin.take i i.isLt.le h) := by
  let alg : Algorithm Unit α ℝ := Algorithm.deterministic (fun n p ↦ f n (histPairs p.1))
    fun n ↦ (hfm n).comp ((measurable_histPairs n).comp measurable_fst)
  have halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) = π.policy n (s, x) := by
    intro n x
    rw [hπ]
    simp [alg, Kernel.deterministic_apply]
  have hS : MeasurableSet
      {h : Fin T → α × ℝ | ∀ i : Fin T, (h i).1 = f i (Fin.take i i.isLt.le h)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (by fun_prop)
      ((hfm i).comp (measurable_take _))
  rw [onlineKernel_apply_eq_map_trajMeasure π ν s alg halg T, ae_map_iff (by fun_prop) hS]
  have h1 : ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)),
      ∀ n, IT.action n ω = f n (histPairs (IT.hist n ω)) := by
    rw [ae_all_iff]
    exact fun n ↦ (IT.isAlgEnvSeq_trajMeasure alg _).action_ae_eq_deterministic n
  filter_upwards [h1] with ω hω i
  exact hω i

/-! ### The bound at one source data -/

variable [Fintype α]

omit [Fintype α] in
/-- A count of rounds of a history of `T` rounds that is measurable is integrable under every finite
measure. -/
lemma integrable_natCast_of_le [MeasurableSpace α] {T : ℕ} {Q : Measure (Fin T → α × ℝ)}
    [IsFiniteMeasure Q] {g : (Fin T → α × ℝ) → ℕ} (hg : Measurable fun h ↦ (g h : ℝ))
    (hle : ∀ h, g h ≤ T) : Integrable (fun h ↦ (g h : ℝ)) Q :=
  (integrable_const (T : ℝ)).mono' hg.aestronglyMeasurable
    (.of_forall fun h ↦ by rw [Real.norm_natCast]; exact_mod_cast hle h)

/-- [INC-P010, proof of Theorem `thm:main`(b), lines 2–3, at one source data] For every source data
`s`, `E_{π(s),ν}[N_a(T)] ≤ ℓ + 1/4 + E_cap(s) + T^{-3}`, `π = BC-UCB`: the decomposition
(Lemma `lem:decomposition`) holds almost surely, and Lemmas `lem:termA` and `lem:termC` bound the
expectations of `E_on` and `E_sub`. -/
lemma integral_onlineCount_bcucb_le [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {a k₀ : α} (ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ}
    (hT : 3 ≤ T) (s : Source α) :
    ∫ h, (onlineCount a h : ℝ) ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤
      ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ + 1 / 4 +
        capTerm L s k₀ (bestMean ν) T + 1 / (T : ℝ) ^ 3 := by
  have : IsMarkovKernel ν := hνν'.1.1
  set Q := onlineKernel (TransferAlgorithm.bcucb e L) ν T s with hQ
  set ℓ := ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ with hℓ
  have hcard : ∀ p : Fin T → Prop, ∀ [DecidablePred p], #{i | p i} ≤ T :=
    fun p _ ↦ (card_filter_le _ _).trans (card_fin T).le
  have hon : Integrable (fun h ↦ (onlineTerm k₀ (bestMean ν) h : ℝ)) Q :=
    integrable_natCast_of_le (measurable_onlineTerm k₀ _ T) fun h ↦ by
      unfold onlineTerm; exact hcard _
  have hsub : Integrable (fun h ↦ (subTerm a (bestMean ν) ℓ h : ℝ)) Q :=
    integrable_natCast_of_le (measurable_subTerm a _ ℓ T) fun h ↦ by
      unfold subTerm; exact hcard _
  have hcount : Integrable (fun h ↦ (onlineCount a h : ℝ)) Q :=
    integrable_natCast_of_le (measurable_from_nat.comp (measurable_onlineCount a))
      (P002.onlineCount_le a)
  have hae := ae_onlineKernel_follows (ν := ν) (f := fun n x ↦ bcucbArm e L n (s, x))
    (fun n ↦ (measurable_bcucbArm e L n).comp (measurable_const.prodMk measurable_id))
    (fun n x ↦ bcucb_policy e L n (s, x)) T
  have hdec : ∀ᵐ h ∂Q, (onlineCount a h : ℝ) ≤ ((ℓ : ℝ) + capTerm L s k₀ (bestMean ν) T) +
      (onlineTerm k₀ (bestMean ν) h + subTerm a (bestMean ν) ℓ h) := by
    filter_upwards [hae] with h hh
    obtain ⟨X, hX⟩ := exists_stackHist_eq (fun n x ↦ bcucbArm e L n (s, x)) h hh
    have := decomposition hK e hL hνν' ha hk₀ hT s X
    rw [hX] at this
    have h' : ((onlineCount a h : ℕ) : ℝ) ≤ ((ℓ + onlineTerm k₀ (bestMean ν) h +
        capTerm L s k₀ (bestMean ν) T + subTerm a (bestMean ν) ℓ h : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hA := online_term hK e hL hνν' ha hk₀ hT s
  have hC := sub_term hK e hL hνν' ha hk₀ hT s
  calc ∫ h, (onlineCount a h : ℝ) ∂Q
      ≤ ∫ h, (((ℓ : ℝ) + capTerm L s k₀ (bestMean ν) T) +
          (onlineTerm k₀ (bestMean ν) h + subTerm a (bestMean ν) ℓ h)) ∂Q :=
        integral_mono_ae hcount ((integrable_const _).add (hon.add hsub)) hdec
    _ = ((ℓ : ℝ) + capTerm L s k₀ (bestMean ν) T) +
          (∫ h, (onlineTerm k₀ (bestMean ν) h : ℝ) ∂Q +
            ∫ h, (subTerm a (bestMean ν) ℓ h : ℝ) ∂Q) := by
        rw [integral_add (integrable_const _) ?_, integral_add hon hsub, integral_const,
          probReal_univ, one_smul]
        exact hon.add hsub
    _ ≤ _ := by linarith

/-- `E_cap` at the source data of the constant sizes `n` is a measurable function of the source
point. -/
lemma measurable_capTerm_constSize (L : α → ℝ) (n : α → ℕ) (k : α) (m : ℝ)
    (T : ℕ) :
    Measurable fun ω : SourceSpace α ↦ (capTerm L (sourceData (constSize n) ω) k m T : ℝ) := by
  classical
  refine measurable_from_nat.comp ?_
  have : (fun ω : SourceSpace α ↦ capTerm L (sourceData (constSize n) ω) k m T) = fun ω ↦
      ∑ t ∈ Ico (Fintype.card α) T,
        if bcucbCap L (sourceData (constSize n) ω) t k < (m : EReal) then 1 else 0 := by
    funext ω
    rw [capTerm, card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun t _ ↦ Measurable.ite
    (measurableSet_lt (measurable_bcucbCap_constSize L n t k) measurable_const)
    measurable_const measurable_const

end Steps

/-- [INC-P010, Theorem `thm:main`(b)] For every `K ≥ 2` and every `L ∈ (0,1)^K`: for every
`(ν, ν') ∈ 𝒫_L`, every `n ∈ ℕ^K`, every suboptimal arm `a` and every `T ≥ 3`, the learner `BC-UCB`
with the deterministic sizes `N' ≡ n` satisfies `E[N_a(T)] ≤ 8 log T / Δ_a² + 2`; in particular
`BC-UCB` belongs to `𝒞^det_L`. The proof follows the paper, with the decomposition applied almost
surely to the histories of the game (`integral_onlineCount_bcucb_le`) instead of the stack model
of Lemma `lem:stack`; then `ℓ + 1/4 + 0.65 + 1/27 ≤ 8 log T / Δ_a² + 2`, and the bound
`(8 / Δ_a² + 2) log T` gives the consistency. -/
theorem bcucb_fixed_sizes {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (ν ν' : Kernel α ℝ), (ν, ν') ∈ meanBand L → ∀ (n : α → ℕ) (a : α),
      (∃ b, (ν a)[id] < (ν b)[id]) → ∀ T : ℕ, 3 ≤ T →
        ∫ p, (onlineCount a p.2 : ℝ)
            ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2) ∧
      IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.bcucb e L) := by
  have hbound : ∀ (ν ν' : Kernel α ℝ), (ν, ν') ∈ meanBand L → ∀ (n : α → ℕ) (a : α),
      (∃ b, (ν a)[id] < (ν b)[id]) → ∀ T : ℕ, 3 ≤ T →
        ∫ p, (onlineCount a p.2 : ℝ)
            ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2 := by
    intro ν ν' hνν' n a ha T hT
    have : IsMarkovKernel ν := hνν'.1.1
    have : IsMarkovKernel ν' := hνν'.2.1.1
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
    have hk₀' : (ν k₀)[id] = bestMean ν := hk₀
    have hΔ0 : 0 < bestMean ν - (ν a)[id] := by
      obtain ⟨b, hb⟩ := ha
      have := P008.integral_id_le_bestMean ν b
      linarith
    have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    set ℓ := ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ with hℓ
    set C : ℝ := ℓ + 1 / 4 + 1 / (T : ℝ) ^ 3 with hC
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    set D := sourceData (constSize n) (α := α) with hD
    set cap : SourceSpace α → ℝ := fun ω ↦ (capTerm L (D ω) k₀ (bestMean ν) T : ℝ) with hcap
    have hcapm : Measurable cap := measurable_capTerm_constSize L n k₀ _ T
    have hcapi : Integrable cap (sourceMeasure ν') :=
      (integrable_const (T : ℝ)).mono' hcapm.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [hcap, Real.norm_natCast]
        exact_mod_cast (card_filter_le _ _).trans ((Nat.card_Ico _ _).le.trans (Nat.sub_le _ _)))
    have hs : ∀ ω, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
        ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T (D ω)) ≤ ENNReal.ofReal (C + cap ω) := by
      intro ω
      have hint : Integrable (fun h ↦ (onlineCount a h : ℝ))
          (onlineKernel (TransferAlgorithm.bcucb e L) ν T (D ω)) :=
        integrable_natCast_of_le (measurable_from_nat.comp (measurable_onlineCount a))
          (P002.onlineCount_le a)
      have h1 := ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _)
      simp only [ENNReal.ofReal_natCast] at h1
      rw [← h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have := integral_onlineCount_bcucb_le hK e hL hνν' ha hk₀' hT (D ω)
      simp only [hC, hcap]
      linarith
    have hcap65 : ∫ ω, cap ω ∂(sourceMeasure ν') ≤ 0.65 :=
      (cap_term hK hL hνν' ha hk₀' hT n).2
    have hle : ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          ENNReal.ofReal (C + 0.65) := by
      rw [lintegral_onlineCount_gameMeasure (N := constSize n) measurable_const]
      calc ∫⁻ ω, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
            ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T (D ω)) ∂(sourceMeasure ν')
          ≤ ∫⁻ ω, ENNReal.ofReal (C + cap ω) ∂(sourceMeasure ν') := lintegral_mono hs
        _ = ENNReal.ofReal (∫ ω, (C + cap ω) ∂(sourceMeasure ν')) :=
            (ofReal_integral_eq_lintegral_ofReal ((integrable_const C).add hcapi)
              (.of_forall fun ω ↦ by
                change 0 ≤ C + cap ω
                exact add_nonneg hC0 (Nat.cast_nonneg _))).symm
        _ ≤ ENNReal.ofReal (C + 0.65) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add (integrable_const C) hcapi, integral_const, probReal_univ, one_smul]
            linarith
    have hreal : ∫ p, (onlineCount a p.2 : ℝ)
        ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤ C + 0.65 := by
      rw [P008.lintegral_onlineCount_eq_ofReal] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hℓ' : (ℓ : ℝ) < 8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hT3 : 1 / (T : ℝ) ^ 3 ≤ 1 / 27 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hT' 3]
    have h65 : (0.65 : ℝ) = 13 / 20 := by norm_num
    linarith
  refine ⟨hbound, ?_⟩
  rintro ν ν' hνν' ρ ⟨n, rfl⟩ a ha c hc
  have hΔ0 : 0 < bestMean ν - (ν a)[id] := by
    obtain ⟨b, hb⟩ := ha
    have := P008.integral_id_le_bestMean ν b
    linarith
  set M := 8 / (bestMean ν - (ν a)[id]) ^ 2 + 2 with hM
  have hlog : Tendsto (fun T : ℕ ↦ M * (Real.log T / (T : ℝ) ^ c)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have h1 := hbound ν ν' hνν' (n T) a ha T hT
  have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 = 8 / (bestMean ν - (ν a)[id]) ^ 2 *
      Real.log T := by ring
  rw [this] at h1
  simp only [hM]
  nlinarith

end Incognita.P010
