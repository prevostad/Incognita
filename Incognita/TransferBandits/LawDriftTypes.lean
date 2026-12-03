/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import Mathlib.Probability.Independence.Integration

/-! # The method of types on a finite support

[INC-P002, lem:types (a), (b)]: the empirical law of `n` independent draws from a law `P` carried
by the finite set `S` is a type (a vector with values in `ℕ / n`; there are at most `(n + 1)^|S|`
of them), and takes a given value `r` with probability at most `exp (-n KL(r, q))`,
`q = lawVec S P`. Part (c) of the lemma (`κ_q(θ) > 0` and the deviation of the empirical law in
total variation with rate `κ_q(θ)`) is not proved. LMLExplore's `ℓ¹` bound
`LMLExplore.measure_sum_abs_empirical_preimage_sub_ge_le` (prefactor `2^|S| - 2`, rate `2 θ²` in
total variation) is a substitute, not the same statement.

The draws are random variables `X j : Ω → ℝ` (`j ∈ ℕ`), independent, each with law `P`; the
empirical vector of the first `n` draws is `empVec (fun y ↦ #{j < n : X j = y}) n`, written with
the counts of `lawStat` (so that the lemmas apply to the source stacks and to the stacks of the
online rewards). Its values are the paper's `q̂_n` on the full-measure event that every draw lies
in `S`.

## Main statements

* `measure_empVec_eq_le`: [INC-P002, lem:types (b)] `P(q̂_n = r) ≤ exp (-n K)` for every
  `K ≤ KL(r, q)`, `r ∈ 𝒫_S` (so `≤ exp (-n KL(r, q))` when `KL(r, q) < ∞`, and `= 0` otherwise).
* `measure_empVec_mem_le`: [INC-P002, lem:types (a), (b)] the union bound over the at most
  `(n + 1)^|S|` types: if `KL(r, q) ≥ K` for every `r ∈ A ∩ 𝒫_S`, then
  `P(q̂_n ∈ A) ≤ (n + 1)^|S| exp (-n K)`.

## Implementation notes

The paper bounds `P(q̂_n = r)` by counting the sequences of type `r`. Here it is a likelihood-ratio
bound: on `{q̂_n = r}`, `∏_{j < n} r(X_j)/q(X_j) = exp (n KL(r, q))`, and the expectation of this
product is `(∑_{y : q(y) > 0} r(y))^n ≤ 1` by independence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- Almost surely every draw lies in `S` and has positive probability. -/
lemma ae_forall_mem_lawVec_pos [IsFiniteMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P) :
    ∀ᵐ ω ∂μ, ∀ j, ∃ y : S, X j ω = y ∧ 0 < lawVec S P y := by
  classical
  set G : Finset ℝ := S.filter fun y ↦ P {y} ≠ 0 with hG
  have hGc : P (↑G : Set ℝ)ᶜ = 0 := by
    have hsub : (↑G : Set ℝ)ᶜ ⊆ (↑S : Set ℝ)ᶜ ∪ ⋃ y ∈ S.filter (fun y ↦ P {y} = 0), {y} := by
      intro x hx
      by_cases hxS : x ∈ S
      · refine Or.inr (Set.mem_biUnion (x := x) ?_ rfl)
        refine Finset.mem_filter.2 ⟨hxS, ?_⟩
        by_contra h
        exact hx (by simp [hG, hxS, h])
      · exact Or.inl hxS
    refine measure_mono_null hsub (measure_union_null hP ?_)
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun y hy ↦
      (Finset.mem_filter.1 hy).2
  refine ae_all_iff.2 fun j ↦ ?_
  have h : ∀ᵐ x ∂(μ.map (X j)), x ∈ (↑G : Set ℝ) := by
    rw [hlaw j, ae_iff]
    exact hGc
  filter_upwards [ae_of_ae_map (hX j).aemeasurable h] with ω hω
  obtain ⟨hS, hpos⟩ := Finset.mem_filter.1 hω
  refine ⟨⟨X j ω, hS⟩, rfl, ?_⟩
  rw [lawVec, ENNReal.toReal_pos_iff]
  exact ⟨pos_iff_ne_zero.2 hpos, measure_lt_top P _⟩

/-- Regrouping a sum over the draws by the points of `S`: if the first `n` values of `x` lie in
`S`, then `∑_{j < n} F(x_j) = ∑_{y ∈ S} #{j < n : x_j = y} F(y)`. -/
lemma sum_range_eq_sum_count {x : ℕ → ℝ} {n : ℕ} (hx : ∀ j, ∃ y : S, x j = y) (F : ℝ → ℝ) :
    ∑ j ∈ Finset.range n, F (x j) =
      ∑ y : S, ((∑ j ∈ Finset.range n, if x j = (y : ℝ) then 1 else 0 : ℕ) : ℝ) * F y := by
  classical
  simp_rw [Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨y₀, hy₀⟩ := hx j
  rw [Finset.sum_eq_single y₀]
  · simp [hy₀]
  · intro y _ hy
    split_ifs with h
    · exact absurd (Subtype.ext (hy₀ ▸ h)).symm hy
    · rfl
  · simp

/-- The empirical vector of the first `n` draws is a probability vector when `n ≥ 1` and every
draw lies in `S`. -/
lemma empVec_mem_probVecs {x : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) (hx : ∀ j, ∃ y : S, x j = y) :
    empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if x j = (y : ℝ) then 1 else 0) n ∈
      probVecs S := by
  refine ⟨fun y ↦ by unfold empVec; positivity, ?_⟩
  unfold empVec
  rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.2 hn)]
  have h := sum_range_eq_sum_count (n := n) hx (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [← h]

/-- **Method of types, one type** [INC-P002, lem:types (b)]: for independent draws `X j` of a law
`P` carried by `S`, with vector `q = lawVec S P`, the empirical vector of the first `n` draws equals
a probability vector `r` with probability at most `exp (-n K)`, for every `K` with
`K ≤ KL(r, q)`. With `K = KL(r, q)` this is the paper's bound `exp (-n KL(r, q))` when
`KL(r, q) < ∞`; when `KL(r, q) = ∞` it holds for every `K`, so the probability is `0`. -/
lemma measure_empVec_eq_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) (n : ℕ) {r : S → ℝ} (hr : r ∈ probVecs S) {K : ℝ}
    (hK : ENNReal.ofReal K ≤ vecKL r (lawVec S P)) :
    μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n = r} ≤
      ENNReal.ofReal (Real.exp (-(n * K))) := by
  classical
  set q := lawVec S P with hq
  rcases le_or_gt K 0 with hK0 | hK0
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hK0))
  -- The likelihood ratio `R = r / q` on `S`, extended by `0`.
  set R : ℝ → ℝ := fun x ↦ ∑ y : S, ({(y : ℝ)} : Set ℝ).indicator (fun _ ↦ r y / q y) x with hRdef
  have hR : ∀ y : S, R y = r y / q y := by
    intro y
    rw [hRdef]
    beta_reduce
    rw [Finset.sum_eq_single y (fun z _ hz ↦ Set.indicator_of_notMem
      (fun h ↦ hz (Subtype.ext (Set.mem_singleton_iff.1 h).symm)) _) (by simp)]
    simp
  have hRm : Measurable R := Finset.measurable_sum _ fun y _ ↦
    measurable_const.indicator (measurableSet_singleton _)
  have hq0 : ∀ y, 0 ≤ q y := fun y ↦ ENNReal.toReal_nonneg
  -- Its expectation under `P` is at most `1`.
  have hint : ∫⁻ x, ENNReal.ofReal (R x) ∂P ≤ 1 := by
    have hrestr : P.restrict (↑S : Set ℝ) = P :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hP)
    rw [← hrestr, lintegral_finset, ← Finset.sum_coe_sort S]
    calc ∑ y : S, ENNReal.ofReal (R y) * P {(y : ℝ)}
        ≤ ∑ y : S, ENNReal.ofReal (r y) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hPy : P {(y : ℝ)} = ENNReal.ofReal (q y) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
          rw [hR, hPy, ← ENNReal.ofReal_mul (div_nonneg (hr.1 y) (hq0 y))]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases (hq0 y).eq_or_lt with h | h
          · rw [← h, mul_zero]; exact hr.1 y
          · rw [div_mul_cancel₀ _ h.ne']
      _ = 1 := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hr.1 y, hr.2, ENNReal.ofReal_one]
  -- The product of the likelihood ratios of the draws.
  set F : Ω → ℝ≥0∞ := fun ω ↦ ∏ j ∈ Finset.range n, ENNReal.ofReal (R (X j ω)) with hFdef
  have hFm : Measurable F := Finset.measurable_prod _ fun j _ ↦
    (hRm.comp (hX j)).ennreal_ofReal
  have hF : ∫⁻ ω, F ω ∂μ ≤ 1 := by
    rw [hFdef, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n)
      (fun j ω ↦ ENNReal.ofReal (R (X j ω)))
      (hind.comp (fun _ x ↦ ENNReal.ofReal (R x)) fun _ ↦ hRm.ennreal_ofReal)
      fun j ↦ (hRm.comp (hX j)).ennreal_ofReal]
    refine Finset.prod_le_one fun j _ ↦ ?_
    rw [← lintegral_map hRm.ennreal_ofReal (hX j), hlaw j]
    exact hint
  -- On `{q̂_n = r}`, the product is `exp (n KL(r, q)) ≥ exp (n K)`.
  have hpt : ∀ᵐ ω ∂μ, empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
      if X j ω = (y : ℝ) then 1 else 0) n = r → ENNReal.ofReal (Real.exp (n * K)) ≤ F ω := by
    filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω hE
    set cnt : S → ℕ := fun y ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0
      with hcnt
    have hn : n ≠ 0 := by
      rintro rfl
      have h1 := hr.2
      rw [← hE] at h1
      simp [empVec] at h1
    have hcr : ∀ y, (cnt y : ℝ) = n * r y := by
      intro y
      have h := congrFun hE y
      rw [empVec, div_eq_iff (Nat.cast_ne_zero.2 hn)] at h
      rw [h, mul_comm]
    -- every draw has a positive ratio
    have hpos : ∀ j ∈ Finset.range n, 0 < R (X j ω) := by
      intro j hj
      obtain ⟨y, hy, hqy⟩ := hω j
      have hc : 0 < cnt y := Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨j, hj, by simp [hy]⟩
      have hry : 0 < r y := by
        have h := hcr y
        have : (0 : ℝ) < cnt y := Nat.cast_pos.2 hc
        nlinarith [hr.1 y]
      rw [hy, hR]
      exact div_pos hry hqy
    have hx : ∀ j, ∃ y : S, X j ω = y := fun j ↦ (hω j).imp fun _ h ↦ h.1
    have hcond : ∀ y, 0 < r y → 0 < q y := by
      intro y hy
      have hc : 0 < cnt y := by
        have h := hcr y
        exact Nat.cast_pos.1 (h ▸ mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) hy)
      obtain ⟨j, hj, hjy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.ne'
      have hXy : X j ω = y := by by_contra h; simp [h] at hjy
      obtain ⟨y', hy', hqy'⟩ := hω j
      rwa [show y = y' from Subtype.ext (hXy.symm.trans hy')]
    have hsum : ∑ j ∈ Finset.range n, Real.log (R (X j ω)) =
        n * ∑ y : S, if 0 < r y then r y * Real.log (r y / q y) else 0 := by
      rw [sum_range_eq_sum_count hx (fun x ↦ Real.log (R x)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show ((∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0 : ℕ) : ℝ) = n * r y
        from hcr y, hR]
      split_ifs with h
      · ring
      · rw [le_antisymm (not_lt.1 h) (hr.1 y)]; simp
    have hKs : K ≤ ∑ y : S, if 0 < r y then r y * Real.log (r y / q y) else 0 := by
      unfold vecKL at hK
      split_ifs at hK
      exact (ENNReal.ofReal_le_ofReal_iff'.1 hK).resolve_right (not_le.2 hK0)
    simp only [hFdef]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j hj ↦ (hpos j hj).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.prod_congr rfl fun j hj ↦ Real.exp_log (hpos j hj), ← Real.exp_sum, hsum]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hKs (Nat.cast_nonneg n))
  -- Markov's inequality.
  have hc0 : ENNReal.ofReal (Real.exp (n * K)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  calc _ ≤ μ {ω | ENNReal.ofReal (Real.exp (n * K)) ≤ F ω} := measure_mono_ae (hpt.mono fun _ h ↦ h)
    _ ≤ (ENNReal.ofReal (Real.exp (n * K)))⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]
        exact (mul_meas_ge_le_lintegral₀ hFm.aemeasurable _).trans hF
    _ = ENNReal.ofReal (Real.exp (-(n * K))) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]

/-- **Method of types, union bound** [INC-P002, lem:types (a), (b)]: the empirical vector of the
first `n` draws takes at most `(n + 1)^|S|` values (the types `c / n`, `c : S → {0, …, n}`), so if
`KL(r, q) ≥ K` for every probability vector `r ∈ A`, then it lies in `A` with probability at most
`(n + 1)^|S| exp (-n K)`. -/
lemma measure_empVec_mem_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) (n : ℕ) {A : Set (S → ℝ)} {K : ℝ}
    (hA : ∀ r ∈ A, r ∈ probVecs S → ENNReal.ofReal K ≤ vecKL r (lawVec S P)) :
    μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈ A} ≤
      (n + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(n * K))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using prob_le_one
  set T : Ω → S → ℝ := fun ω ↦
    empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n with hT
  have hnull : μ {ω | T ω ∉ probVecs S} = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω
    exact empVec_mem_probVecs hn.ne' fun j ↦ (hω j).imp fun _ h ↦ h.1
  have hsub : {ω | T ω ∈ A} ⊆ ⋃ c : S → Fin (n + 1),
      {ω | T ω = empVec (fun y ↦ (c y : ℕ)) n ∧ empVec (fun y ↦ (c y : ℕ)) n ∈ A} := by
    intro ω hω
    have hle : ∀ y : S, ∑ j ∈ Finset.range n, (if X j ω = (y : ℝ) then 1 else 0) ≤ n := by
      intro y
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (by simp : ∑ _j ∈ Finset.range n, 1 ≤ n)
      split_ifs <;> simp
    refine Set.mem_iUnion.2 ⟨fun y ↦ ⟨_, Nat.lt_succ_of_le (hle y)⟩, ?_, ?_⟩
    · rfl
    · exact hω
  calc μ {ω | T ω ∈ A}
      ≤ μ (⋃ c : S → Fin (n + 1),
          {ω | T ω = empVec (fun y ↦ (c y : ℕ)) n ∧ empVec (fun y ↦ (c y : ℕ)) n ∈ A}) :=
        measure_mono hsub
    _ ≤ ∑ c : S → Fin (n + 1),
          μ {ω | T ω = empVec (fun y ↦ (c y : ℕ)) n ∧ empVec (fun y ↦ (c y : ℕ)) n ∈ A} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _c : S → Fin (n + 1), ENNReal.ofReal (Real.exp (-(n * K))) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        set rc : S → ℝ := empVec (fun y ↦ (c y : ℕ)) n
        by_cases hr : rc ∈ A ∧ rc ∈ probVecs S
        · exact (measure_mono (s := {ω | T ω = rc ∧ rc ∈ A}) (t := {ω | T ω = rc})
            fun _ h ↦ h.1).trans
            (measure_empVec_eq_le hP hX hlaw hind n hr.2 (hA _ hr.1 hr.2))
        · refine (measure_mono_null (s := {ω | T ω = rc ∧ rc ∈ A})
            (t := {ω | T ω ∉ probVecs S})
            (fun _ h hp ↦ hr ⟨h.2, h.1 ▸ hp⟩) hnull).trans_le bot_le
    _ = (n + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(n * K))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        rfl

end Incognita.TransferBandits
