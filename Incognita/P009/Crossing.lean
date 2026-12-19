/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.CrossingTail
public import TauCeti.Analysis.SpecialFunctions.Log.Base

/-! # P009, `lem:crossing`(i)–(ii): crossings of a boundary by a Gaussian random walk

The probabilistic half of [INC-P009, Lemma `lem:crossing`]. The random walk is
`S_n = ∑_{i < n} X_i`, with `X_0, X_1, …` independent of law `𝒩(0, 1)` (the paper indexes the steps
from `1`; `S_0 = 0`):

* `measureReal_sum_range_le`: `P(S_n ≤ y) = Φ(y / √n)` for `n ≥ 1`;
* `measureReal_exists_crossing_le`: (i), `P(∃ n ≥ 1, S_n ≤ -γ n - b √n) ≤ ∑_{n ≥ 1} Φ̄(b + γ √n)
  ≤ Ψ₂(-b) / γ²` (no upper bound `m` on `n`, which the paper notes is allowed);
* `measureReal_exists_le_le_two_mul`: Lévy's inequality `P(min_{n ≤ N} S_n ≤ x) ≤ 2 P(S_N ≤ x)`,
  by the first crossing time and the symmetry of `S_N - S_n`, independent of the past;
* `measureReal_exists_le_neg_mul_sqrt_le`: (ii) at a fixed `η > 0`, by blocks
  `[(1 + η)^j, (1 + η)^{j+1})`; `measureReal_exists_le_neg_mul_sqrt_le_iInf` takes the infimum,
  the paper's `p*(b, m)`;
* `pstar_le`: [INC-P009, Lemma `lem:3-pstar`],
  `p*(b, m) ≤ min {1, 4 √e ((b² + 1) log m + 1) φ(b) / b}`.

`Φ̄(x)` is written `cdf (gaussianReal 0 1) (-x)`, `φ` is `gaussianPDFReal 0 1`, `Ψ₂(-b)` is
`∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1` and `√e` is `exp (1 / 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real Set

open scoped ENNReal NNReal

namespace Incognita.P009

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- A sum of `k` independent `𝒩(0, 1)` steps has the law `𝒩(0, k)`. -/
lemma hasLaw_sum_gaussian (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (s : Finset ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal 0 s.card) P := by
  simpa using hind.hasLaw_sum_gaussianReal (m := fun _ ↦ 0) (v := fun _ ↦ 1) hlaw s

/-- `P(S_n ≤ y) = Φ(y / √n)` for `n ≥ 1`. -/
lemma measureReal_sum_range_le (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ y} = cdf (gaussianReal 0 1) (y / √(n : ℝ)) := by
  have h := (hasLaw_sum_gaussian hind hlaw (Finset.range n)).measureReal_eq
    (p := fun z : ℝ ↦ z ≤ y) measurableSet_Iic
  rw [h, Finset.card_range]
  change (gaussianReal 0 (n : ℝ≥0)).real (Iic y) = _
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 (by exact_mod_cast hn),
    sub_zero]
  rfl

/-- **[INC-P009, Lemma `lem:crossing`(i)], the union bound**: for `γ > 0` and every `b`,
`P(∃ n ≥ 1, S_n ≤ -γ n - b √n) ≤ ∑_{n ≥ 1} Φ̄(b + γ √n)`, and the series converges. The paper's
`b > 0` and the bound `n ≤ m` are not needed. -/
lemma measureReal_exists_crossing_le_tsum (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (b : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, X i ω ≤ -γ * n - b * √(n : ℝ)} ≤
      ∑' n : ℕ, cdf (gaussianReal 0 1) (-b - γ * √((n : ℝ) + 1)) := by
  obtain ⟨hsum, -⟩ := tsum_cdf_sub_mul_sqrt_le (-b) hγ
  have hterm : ∀ n : ℕ, P {ω | ∑ i ∈ Finset.range (n + 1), X i ω ≤
      -γ * ((n + 1 : ℕ) : ℝ) - b * √(((n + 1 : ℕ) : ℝ))} =
      ENNReal.ofReal (cdf (gaussianReal 0 1) (-b - γ * √((n : ℝ) + 1))) := by
    intro n
    rw [← ofReal_measureReal (measure_ne_top _ _),
      measureReal_sum_range_le hind hlaw (Nat.succ_ne_zero n)]
    congr 2
    push_cast
    have hs : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by positivity)
    have hs2 : ((n : ℝ) + 1) = √((n : ℝ) + 1) ^ 2 := (sq_sqrt (by positivity)).symm
    rw [div_eq_iff hs.ne']
    linear_combination (-γ) * hs2
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, X i ω ≤ -γ * n - b * √(n : ℝ)} ⊆
      ⋃ n : ℕ, {ω | ∑ i ∈ Finset.range (n + 1), X i ω ≤
        -γ * ((n + 1 : ℕ) : ℝ) - b * √(((n + 1 : ℕ) : ℝ))} := by
    rintro ω ⟨n, hn, h⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Set.mem_iUnion.2 ⟨k, h⟩
  have hle : P {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, X i ω ≤ -γ * n - b * √(n : ℝ)} ≤
      ENNReal.ofReal (∑' n : ℕ, cdf (gaussianReal 0 1) (-b - γ * √((n : ℝ) + 1))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ cdf_nonneg _ _) hsum]
    simp_rw [← hterm]
    exact (measure_mono hsub).trans (measure_iUnion_le _)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun n ↦ cdf_nonneg _ _) hle

/-- **[INC-P009, Lemma `lem:crossing`(i)]**: for `γ > 0` and every `b`,
`P(∃ n ≥ 1, S_n ≤ -γ n - b √n) ≤ Ψ₂(-b) / γ²`, with `Ψ₂(-b) = E[(Z - b)₊²]`. -/
lemma measureReal_exists_crossing_le (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (b : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, X i ω ≤ -γ * n - b * √(n : ℝ)} ≤
      (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) / γ ^ 2 := by
  refine (measureReal_exists_crossing_le_tsum hind hlaw b hγ).trans ?_
  simpa [sub_eq_add_neg] using (tsum_cdf_sub_mul_sqrt_le (-b) hγ).2

/-- `P(S_N - S_n ≤ 0) ≥ 1/2`: the increment `∑_{n ≤ i < N} X_i` has a centred Gaussian law. -/
lemma half_le_measureReal_sum_Ico_nonpos (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (n N : ℕ) :
    1 / 2 ≤ P.real {ω | ∑ i ∈ Finset.Ico n N, X i ω ≤ 0} := by
  have h := (hasLaw_sum_gaussian hind hlaw (Finset.Ico n N)).measureReal_eq
    (p := fun z : ℝ ↦ z ≤ 0) measurableSet_Iic
  rw [h]
  change 1 / 2 ≤ (gaussianReal 0 _).real (Iic 0)
  rw [← cdf_eq_real]
  rcases eq_or_ne ((Finset.Ico n N).card : ℝ≥0) 0 with h0 | h0
  · rw [h0, TauCeti.Probability.cdf_gaussianReal_zero]
    norm_num
  · rw [TauCeti.Probability.cdf_gaussianReal_self 0 h0]

/-- `{ω | ∀ k < n, x < f k ω}` is measurable when the `f k`, `k < n`, are. -/
lemma measurableSet_setOf_forall_range_lt {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} {n : ℕ}
    (hf : ∀ k < n, Measurable[m] (f k)) {x : ℝ} :
    MeasurableSet[m] {ω | ∀ k ∈ Finset.range n, x < f k ω} := by
  have h : {ω | ∀ k ∈ Finset.range n, x < f k ω} = ⋂ k ∈ Finset.range n, {ω | x < f k ω} := by
    ext ω; simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun k hk ↦
    measurableSet_lt measurable_const (hf k (Finset.mem_range.1 hk))

/-- **Lévy's inequality** for the Gaussian random walk, used in the proof of [INC-P009, Lemma
`lem:crossing`(ii)]: `P(∃ n ≤ N, S_n ≤ x) ≤ 2 P(S_N ≤ x)`. At the first `n` with `S_n ≤ x`, the
increment `S_N - S_n`, independent of the past and symmetric, is `≤ 0` with probability at least
`1/2`. -/
lemma measureReal_exists_le_le_two_mul (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (N : ℕ) (x : ℝ) :
    P.real {ω | ∃ n ≤ N, ∑ i ∈ Finset.range n, X i ω ≤ x} ≤
      2 * P.real {ω | ∑ i ∈ Finset.range N, X i ω ≤ x} := by
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, X i ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n ↦ Finset.measurable_sum _ fun i _ ↦ hmeas i
  -- the first crossing happens at `n`
  set A : ℕ → Set Ω := fun n ↦ {ω | S n ω ≤ x ∧ ∀ k ∈ Finset.range n, x < S k ω} with hA
  set B : Set Ω := {ω | S N ω ≤ x}
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦
    (measurableSet_le (hSm n) measurable_const).inter
      (measurableSet_setOf_forall_range_lt fun k _ ↦ hSm k)
  have hdisj : ∀ s : Set Ω,
      PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) (fun n ↦ A n ∩ s) := by
    intro s n _ n' _ hnn'
    refine Set.disjoint_left.2 fun ω h h' ↦ ?_
    rcases lt_or_gt_of_ne hnn' with hlt | hlt
    · exact absurd h.1.1 (not_le.2 (h'.1.2 n (Finset.mem_range.2 hlt)))
    · exact absurd h'.1.1 (not_le.2 (h.1.2 n' (Finset.mem_range.2 hlt)))
  -- the event is the union of the first crossings
  have hsub : {ω | ∃ n ≤ N, S n ω ≤ x} ⊆ ⋃ n ∈ Finset.range (N + 1), A n ∩ univ := by
    rintro ω ⟨n, hn, h⟩
    classical
    have hex : ∃ n, S n ω ≤ x := ⟨n, h⟩
    refine Set.mem_biUnion (x := Nat.find hex) (Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Nat.find_min' hex h).trans hn))) ⟨⟨Nat.find_spec hex, fun k hk ↦ ?_⟩, trivial⟩
    exact not_le.1 (Nat.find_min hex (Finset.mem_range.1 hk))
  -- each first crossing keeps half of its probability on `{S_N ≤ x}`
  have hhalf : ∀ n ∈ Finset.range (N + 1), P.real (A n ∩ univ) ≤ 2 * P.real (A n ∩ B) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    set f : Ω → (Finset.range n → ℝ) := fun ω i ↦ X i ω
    set g : Ω → (Finset.Ico n N → ℝ) := fun ω i ↦ X i ω
    have hfg : IndepFun f g P := hind.indepFun_finset _ _
      (Finset.disjoint_left.2 fun i hi hi' ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hi hi'; omega) hmeas
    have hAf : MeasurableSet[MeasurableSpace.comap f inferInstance] (A n) := by
      have hXf : ∀ i ∈ Finset.range n, Measurable[MeasurableSpace.comap f inferInstance] (X i) :=
        fun i hi ↦ (measurable_pi_apply (⟨i, hi⟩ : Finset.range n)).comp (comap_measurable f)
      have hSf : ∀ k ≤ n, Measurable[MeasurableSpace.comap f inferInstance] (S k) :=
        fun k hk ↦ Finset.measurable_sum _ fun i hi ↦
          hXf i (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hk))
      exact (measurableSet_le (hSf n le_rfl) measurable_const).inter
        (measurableSet_setOf_forall_range_lt fun k hk ↦ hSf k hk.le)
    obtain ⟨t, ht, hft⟩ := MeasurableSpace.measurableSet_comap.1 hAf
    set C : Set (Finset.Ico n N → ℝ) := {y | ∑ i, y i ≤ 0}
    have hC : MeasurableSet C :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
    have hgC : g ⁻¹' C = {ω | ∑ i ∈ Finset.Ico n N, X i ω ≤ 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, C, g]
      rw [Finset.sum_coe_sort (Finset.Ico n N) (fun i ↦ X i ω)]
    have hmul : P.real (A n ∩ g ⁻¹' C) = P.real (A n) * P.real (g ⁻¹' C) := by
      rw [← hft, measureReal_def, measureReal_def, measureReal_def,
        hfg.measure_inter_preimage_eq_mul _ _ ht hC, ENNReal.toReal_mul]
    have hsubB : A n ∩ g ⁻¹' C ⊆ A n ∩ B := by
      rintro ω ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hgC] at h2
      have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hnN
      change S N ω ≤ x
      simp only [hS, ← hsplit]
      linarith [h1.1, show ∑ i ∈ Finset.Ico n N, X i ω ≤ 0 from h2]
    have h12 := half_le_measureReal_sum_Ico_nonpos hind hlaw n N
    rw [← hgC] at h12
    rw [Set.inter_univ]
    calc P.real (A n) = 2 * (P.real (A n) * (1 / 2)) := by ring
      _ ≤ 2 * (P.real (A n) * P.real (g ⁻¹' C)) := by gcongr
      _ = 2 * P.real (A n ∩ g ⁻¹' C) := by rw [hmul]
      _ ≤ 2 * P.real (A n ∩ B) :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsubB (measure_ne_top P _)) (by norm_num)
  calc P.real {ω | ∃ n ≤ N, S n ω ≤ x}
      ≤ P.real (⋃ n ∈ Finset.range (N + 1), A n ∩ univ) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ n ∈ Finset.range (N + 1), P.real (A n ∩ univ) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range (N + 1), 2 * P.real (A n ∩ B) := Finset.sum_le_sum hhalf
    _ = 2 * P.real (⋃ n ∈ Finset.range (N + 1), A n ∩ B) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset (hdisj B)
          fun n _ ↦ (hAm n).inter (measurableSet_le (hSm N) measurable_const)]
    _ ≤ 2 * P.real B := by
        exact mul_le_mul_of_nonneg_left (measureReal_mono
          (Set.iUnion₂_subset fun n _ ↦ Set.inter_subset_right) (measure_ne_top P B)) (by norm_num)

/-- **[INC-P009, Lemma `lem:crossing`(ii)] at a fixed `η > 0`**: for `b ≥ 0` and `m`,
`P(∃ n ∈ [1, m], S_n ≤ -b √n) ≤ 2 (⌊log m / log (1 + η)⌋₊ + 1) Φ̄(b / √(1 + η))`. On the block of
the `n` with `(1 + η)^j ≤ n < (1 + η)^{j+1}`, whose end is `N = ⌊(1 + η)^{j+1}⌋₊ ≤ (1 + η) n`, the
event implies `min_{n' ≤ N} S_{n'} ≤ -(b / √(1 + η)) √N`, of probability at most
`2 Φ̄(b / √(1 + η))` by Lévy's inequality. -/
lemma measureReal_exists_le_neg_mul_sqrt_le (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ Finset.range n, X i ω ≤ -b * √(n : ℝ)} ≤
      2 * (⌊log m / log (1 + η)⌋₊ + 1) * cdf (gaussianReal 0 1) (-(b / √(1 + η))) := by
  set J := ⌊log m / log (1 + η)⌋₊
  set Nb : ℕ → ℕ := fun j ↦ ⌊(1 + η) ^ (j + 1)⌋₊
  set c := b / √(1 + η) with hcdef
  set E : ℕ → Set Ω := fun j ↦
    {ω | ∃ n ≤ Nb j, ∑ i ∈ Finset.range n, X i ω ≤ -c * √((Nb j : ℕ) : ℝ)}
  have hl : 0 < log (1 + η) := log_pos (by linarith)
  have hs1 : 0 < √(1 + η) := sqrt_pos.2 (by linarith)
  have hNb : ∀ j, Nb j ≠ 0 := fun j ↦ Nat.one_le_iff_ne_zero.1
    (Nat.le_floor (by simpa using one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + η)))
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ Finset.range n, X i ω ≤ -b * √(n : ℝ)} ⊆
      ⋃ j ∈ Finset.range (J + 1), E j := by
    rintro ω ⟨n, hn1, hnm, h⟩
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : (1 + η) ^ ⌊log n / log (1 + η)⌋₊ ≤ (n : ℝ) := by
      rw [log_div_log]; exact pow_natFloor_logb_le_self (by linarith) hn1'
    have h2 : (n : ℝ) < (1 + η) ^ (⌊log n / log (1 + η)⌋₊ + 1) := by
      rw [log_div_log]; exact lt_pow_natFloor_logb_add_one (by linarith) (by linarith)
    set j := ⌊log n / log (1 + η)⌋₊
    have hjJ : j ≤ J := Nat.floor_mono (div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnm)) hl.le)
    refine Set.mem_biUnion (x := j) (Finset.mem_range.2 (Nat.lt_succ_of_le hjJ))
      ⟨n, Nat.le_floor h2.le, h.trans ?_⟩
    have hN : ((Nb j : ℕ) : ℝ) ≤ (1 + η) * n :=
      (Nat.floor_le (by positivity)).trans (by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left h1 (by linarith))
    have hsq : √((Nb j : ℕ) : ℝ) ≤ √(1 + η) * √(n : ℝ) := by
      rw [← sqrt_mul (by linarith)]; exact sqrt_le_sqrt hN
    have hc : c * √((Nb j : ℕ) : ℝ) ≤ b * √(n : ℝ) :=
      (mul_le_mul_of_nonneg_left hsq (div_nonneg hb hs1.le)).trans_eq
        (by field_simp)
    linarith
  have hE : ∀ j ∈ Finset.range (J + 1), P.real (E j) ≤
      2 * cdf (gaussianReal 0 1) (-(b / √(1 + η))) := by
    intro j _
    refine (measureReal_exists_le_le_two_mul hmeas hind hlaw (Nb j) _).trans_eq ?_
    rw [measureReal_sum_range_le hind hlaw (hNb j)]
    congr 2
    have : 0 < √((Nb j : ℕ) : ℝ) := sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (hNb j))
    rw [hcdef]
    field_simp
  calc P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ Finset.range n, X i ω ≤ -b * √(n : ℝ)}
      ≤ P.real (⋃ j ∈ Finset.range (J + 1), E j) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ j ∈ Finset.range (J + 1), P.real (E j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * cdf (gaussianReal 0 1) (-(b / √(1 + η))) :=
        Finset.sum_le_sum hE
    _ = 2 * (J + 1) * cdf (gaussianReal 0 1) (-(b / √(1 + η))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **[INC-P009, Lemma `lem:crossing`(ii)]**: for `b ≥ 0` and `m`,
`P(∃ n ∈ [1, m], S_n ≤ -b √n) ≤ p*(b, m)`, with the paper's
`p*(b, m) = inf_{η > 0} 2 (⌊log m / log (1 + η)⌋ + 1) Φ̄(b / √(1 + η))`. -/
lemma measureReal_exists_le_neg_mul_sqrt_le_iInf (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ Finset.range n, X i ω ≤ -b * √(n : ℝ)} ≤
      ⨅ η : Ioi (0 : ℝ), 2 * (⌊log m / log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) :=
  le_ciInf fun η ↦ measureReal_exists_le_neg_mul_sqrt_le hmeas hind hlaw hb m η.property

/-- The tail factor of [INC-P009, Lemma `lem:3-pstar`]: for `b ≥ 1`,
`Φ̄(b / √(1 + 1/b²)) ≤ Φ̄(b - 1/(2b)) ≤ 2 √e φ(b) / b`. -/
lemma cdf_neg_div_sqrt_le {b : ℝ} (hb : 1 ≤ b) :
    cdf (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2))) ≤
      2 * exp (1 / 2) * (gaussianPDFReal 0 1 b / b) := by
  have hb0 : 0 < b := by linarith
  set u := b - 1 / (2 * b) with hudef
  have hu : b / 2 ≤ u := by
    have : 1 / (2 * b) ≤ b / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  have hu0 : 0 < u := by linarith
  have hle : u ≤ b / √(1 + 1 / b ^ 2) := by
    rw [le_div_iff₀ (sqrt_pos.2 (by positivity))]
    have hsq : √(1 + 1 / b ^ 2) ≤ 1 + 1 / (2 * b ^ 2) := by
      calc √(1 + 1 / b ^ 2) ≤ √((1 + 1 / (2 * b ^ 2)) ^ 2) := by
            refine sqrt_le_sqrt ?_
            have : (1 + 1 / (2 * b ^ 2)) ^ 2 = 1 + 1 / b ^ 2 + 1 / (4 * b ^ 4) := by
              field_simp; ring
            have : 0 ≤ 1 / (4 * b ^ 4) := by positivity
            linarith
        _ = 1 + 1 / (2 * b ^ 2) := sqrt_sq (by positivity)
    have heq : u * (1 + 1 / (2 * b ^ 2)) = b - 1 / (4 * b ^ 3) := by
      rw [hudef]; field_simp; ring
    have : 0 ≤ 1 / (4 * b ^ 3) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hu0.le]
  have hcdf : cdf (gaussianReal 0 1) (-u) = (gaussianReal 0 1).real (Ici u) := by
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]; simp
  have hφ : gaussianPDFReal 0 1 u ≤ exp (1 / 2) * gaussianPDFReal 0 1 b := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, mul_left_comm, ← exp_add]
    have hu2 : u ^ 2 = b ^ 2 - 1 + 1 / (4 * b ^ 2) := by rw [hudef]; field_simp; ring
    have : 0 ≤ 1 / (4 * b ^ 2) := by positivity
    gcongr
    linarith
  have hinv : 1 / u ≤ 2 / b := by
    calc 1 / u ≤ 1 / (b / 2) := one_div_le_one_div_of_le (by positivity) hu
      _ = 2 / b := by field_simp
  calc cdf (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2)))
      ≤ cdf (gaussianReal 0 1) (-u) := monotone_cdf _ (neg_le_neg hle)
    _ ≤ gaussianPDFReal 0 1 u / u := by
        rw [hcdf]; exact LMLExplore.measureReal_Ici_gaussianReal_zero_one_le_div hu0
    _ = gaussianPDFReal 0 1 u * (1 / u) := by ring
    _ ≤ exp (1 / 2) * gaussianPDFReal 0 1 b * (2 / b) := by
        exact mul_le_mul hφ hinv (by positivity)
          (mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg 0 1 b))
    _ = 2 * exp (1 / 2) * (gaussianPDFReal 0 1 b / b) := by ring

/-- **[INC-P009, Lemma `lem:3-pstar`]**: for `b ≥ 1` and `m ≥ 1`,
`p*(b, m) ≤ min {1, 4 √e ((b² + 1) log m + 1) φ(b) / b}` (`√e = exp (1 / 2)`). The paper's first
entry is the limit `η → ∞`; here it is the value at `η = m`, a single block. The second entry is
the value at `η = 1 / b²`. -/
lemma pstar_le {b : ℝ} (hb : 1 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ⨅ η : Ioi (0 : ℝ), 2 * (⌊log m / log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) ≤
      min 1 (4 * exp (1 / 2) * ((b ^ 2 + 1) * log m + 1) * (gaussianPDFReal 0 1 b / b)) := by
  have hb0 : 0 < b := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have hbdd : BddBelow (Set.range fun η : Ioi (0 : ℝ) ↦
      2 * (⌊log m / log (1 + (η : ℝ))⌋₊ + 1 : ℝ) *
        cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) :=
    ⟨0, by rintro _ ⟨η, rfl⟩; exact mul_nonneg (by positivity) (cdf_nonneg _ _)⟩
  refine le_min ?_ ?_
  · -- `η = m`: a single block, and `Φ̄ ≤ 1/2`
    refine (ciInf_le hbdd ⟨(m : ℝ), hm0⟩).trans ?_
    have hfl : ⌊log m / log (1 + (m : ℝ))⌋₊ = 0 :=
      Nat.floor_eq_zero.2 ((div_lt_one (log_pos (by linarith))).2 (log_lt_log hm0 (by linarith)))
    have hhalf : cdf (gaussianReal 0 1) (-(b / √(1 + (m : ℝ)))) ≤ 1 / 2 := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have : 0 ≤ b / √(1 + (m : ℝ)) := by positivity
      exact monotone_cdf _ (by linarith)
    simp only [hfl, Nat.cast_zero, zero_add, mul_one]
    linarith
  · -- `η = 1 / b²`
    refine (ciInf_le hbdd ⟨1 / b ^ 2, (by positivity : (0 : ℝ) < 1 / b ^ 2)⟩).trans ?_
    have hl : 1 / (b ^ 2 + 1) ≤ log (1 + 1 / b ^ 2) := by
      have h := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / b ^ 2)
      have : 1 - (1 + 1 / b ^ 2)⁻¹ = 1 / (b ^ 2 + 1) := by field_simp; ring
      linarith
    have hlpos : 0 < log (1 + 1 / b ^ 2) :=
      (by positivity : (0 : ℝ) < 1 / (b ^ 2 + 1)).trans_le hl
    have hfl : (⌊log m / log (1 + 1 / b ^ 2)⌋₊ : ℝ) + 1 ≤ (b ^ 2 + 1) * log m + 1 := by
      have h1 := Nat.floor_le (div_nonneg hlogm hlpos.le)
      have h2 : log m / log (1 + 1 / b ^ 2) ≤ (b ^ 2 + 1) * log m := by
        rw [div_le_iff₀ hlpos]
        have : 1 ≤ (b ^ 2 + 1) * log (1 + 1 / b ^ 2) := by
          rw [div_le_iff₀ (by positivity)] at hl; linarith
        nlinarith
      linarith
    have hc := cdf_neg_div_sqrt_le hb
    have hc0 := cdf_nonneg (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2)))
    calc 2 * ((⌊log m / log (1 + 1 / b ^ 2)⌋₊ : ℝ) + 1) *
          cdf (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2)))
        ≤ 2 * ((b ^ 2 + 1) * log m + 1) * (2 * exp (1 / 2) * (gaussianPDFReal 0 1 b / b)) := by
          gcongr
      _ = 4 * exp (1 / 2) * ((b ^ 2 + 1) * log m + 1) * (gaussianPDFReal 0 1 b / b) := by ring

end Incognita.P009
