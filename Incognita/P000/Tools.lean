/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Counting
public import Incognita.BatchedBandits.DualGrid
public import Incognita.BatchedBandits.KInf.Dual
public import Incognita.BatchedBandits.KInf.Shift
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Tilt
public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Mathlib.Probability.HasLaw
public import LeanMachineLearning.SequentialLearning.FiniteActions

/-! # P000: tools lemmas

Proofs of frozen statements of the tools lemmas of [INC-P000] with exactly the frozen types,
from the general forms of `Incognita.BatchedBandits.Counting`, `Sums` and `Tilt`:

* `exists_seq_tendsto_zero` (Lemma `lem:diag`), from `Grid.exists_seq_tendsto_zero_div_log_t`;
* `chain` (Lemma `lem:chain`), from `exists_le_mul_or_forall_le_mul_of_monotone` (indices in `ℕ`)
  by shifting the integer indices by a lower bound of `S`;
* `distinct_counts` (Lemma `lem:distinct`), from `sum_ite_le_sum_Icc_of_monotone` and
  `sum_ite_sub_le_of_monotone` applied to the counts of the run at the batch ends;
* `sums_grid`, `sums_integral`, `sums_counting` (Lemma `lem:sums`), the last by reindexing the
  integer interval `[i₀, j]` as `[1, j - i₀ + 1]`;
* `exists_good_tilt` (Lemma `lem:theta`), from `exists_tilt` and its companions in `Tilt`;
* `hoeffding` (Lemma `lem:hoeffding`), from `Incognita.ForMathlib.Probability.Moments.Hoeffding`;
* `dual_grid` (Lemma `lem:grid`), from the dual formula `exists_dInf_sub_lt_dual` and the grid
  lemmas of `DualGrid`, with the empirical law written as an average of Dirac masses.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Incognita.P000

/-- [INC-P000, Lemma `lem:diag`] For `ε̄ > 0` and any `f`, some `(ε_L)` in `(0, ε̄]` has `ε_L → 0`
and `f(ε_L) / log t_L → 0`. The hypothesis `f ≥ 0` is not used. -/
theorem exists_seq_tendsto_zero {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {εb : ℝ} (hεb : 0 < εb) (f : ℝ → ℝ)
    (_hf : ∀ ε ∈ Set.Ioc 0 εb, 0 ≤ f ε) :
    ∃ e : ℕ → ℝ, (∀ L : ℕ, 1 ≤ L → e L ∈ Set.Ioc 0 εb) ∧
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L ↦ f (e L) / Real.log (g.t L)) Filter.atTop (nhds 0) := by
  obtain ⟨e, he, h0, hf⟩ := g.exists_seq_tendsto_zero_div_log_t hεb f
  exact ⟨e, fun L _ ↦ he L, h0, hf⟩

/-- [INC-P000, Lemma `lem:chain`] Let `Y ≥ 0`, `δ' < 1`, `D_max > 0`, `(w_j)` non-decreasing and
`S` a finite non-empty set of integers with `0 < D_j ≤ D_max` and `w_(j+1) D_j ≥ Y` for `j ∈ S`.
Then either some `j ∈ S` has `w_j D_j ≥ (1 - δ') Y`, or
`w_(j'+1) ≥ (1 - δ')^(-(|S| - 1)) Y / D_max` for every `j' ≥ max S`. From
`Incognita.BatchedBandits.exists_le_mul_or_forall_le_mul_of_monotone` (indices in `ℕ`), applied to
`n ↦ w (m + n)`, `n ↦ D (m + n)` and the image of `S` under `j ↦ j - m`, for `m` a lower bound of
`S`. -/
theorem chain {Y δ' Dmax : ℝ} (hY : 0 ≤ Y) (hδ' : δ' < 1)
    (_hDmax : 0 < Dmax) {w D : ℤ → ℝ} (hw : Monotone w) (S : Finset ℤ) (hS : S.Nonempty)
    (hD : ∀ j ∈ S, 0 < D j ∧ D j ≤ Dmax) (hwD : ∀ j ∈ S, Y ≤ w (j + 1) * D j) :
    (∃ j ∈ S, (1 - δ') * Y ≤ w j * D j) ∨
      ∀ j' : ℤ, S.max' hS ≤ j' →
        (1 - δ') ^ (-((S.card : ℤ) - 1)) * Y / Dmax ≤ w (j' + 1) := by
  -- shift the indices by a lower bound `m` of `S` and apply the `ℕ` form
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ j ∈ S, m ≤ j := ⟨S.min' hS, fun j hj ↦ S.min'_le j hj⟩
  have hback : ∀ j ∈ S, m + ((j - m).toNat : ℤ) = j := fun j hj ↦ by have := hm j hj; omega
  have hinj : Set.InjOn (fun j : ℤ ↦ (j - m).toNat) S := fun a ha b hb hab ↦ by
    have := hm a ha; have := hm b hb; simp only at hab; omega
  rcases Incognita.BatchedBandits.exists_le_mul_or_forall_le_mul_of_monotone hY hδ'
      (w := fun n ↦ w (m + n)) (D := fun n ↦ D (m + n)) (fun a b hab ↦ hw (by omega))
      (S.image fun j ↦ (j - m).toNat) (hS.image _) (by
        simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro j hj
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hback j hj]
        exact ⟨(hD j hj).1, (hD j hj).2, hwD j hj⟩) with h | h
  · obtain ⟨n, hn, hle⟩ := h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact Or.inl ⟨j, hj, by simpa only [hback j hj] using hle⟩
  right
  intro j' hj'
  have hmj' : m ≤ j' := (hm _ (S.max'_mem hS)).trans hj'
  have h' := h (j' - m).toNat (by
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro j hj
    have := S.le_max' j hj
    omega)
  rw [Finset.card_image_of_injOn hinj, Nat.cast_add, Nat.cast_one, ← add_assoc,
    show m + ((j' - m).toNat : ℤ) = j' by omega] at h'
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hpow : (1 - δ') ^ (-((S.card : ℤ) - 1)) = ((1 - δ')⁻¹) ^ (S.card - 1) := by
    rw [show ((S.card : ℤ) - 1) = ((S.card - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      inv_pow]
  rw [hpow]
  exact h'

/-- [INC-P000, Lemma `lem:distinct`(i), (ii)] For the counts `N_a(t_j)` of any run at the batch
ends: (i) if `N_a(t_1) ≥ 1`, the batches in which the count grows from a value satisfying `Q`
contribute at most `∑_{n=1}^{t_L} g(n) 1(Q(n))`; (ii) if `N_a(t_j) ≤ M` (with `M ≥ 0`) whenever
`P(j)` holds and the count grows in batch `j`, then `∑_{j=2}^L n_j(a) 1(P(j)) ≤ M`. -/
theorem distinct_counts {α Ω : Type*} [DecidableEq α] {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) (A : ℕ → Ω → α) (a : α) (ω : Ω) (L : ℕ) :
    (1 ≤ Learning.pullCount A a (g.t 1) ω → ∀ (G : ℕ → ℝ), (∀ n, 0 ≤ G n) →
        ∀ (Q : ℕ → Prop) [DecidablePred Q],
          ∑ j ∈ Finset.Icc 2 L,
              (if Q (Learning.pullCount A a (g.t (j - 1)) ω) ∧
                  Learning.pullCount A a (g.t (j - 1)) ω < Learning.pullCount A a (g.t j) ω
                then G (Learning.pullCount A a (g.t (j - 1)) ω) else 0) ≤
            ∑ n ∈ Finset.Icc 1 (g.t L), if Q n then G n else 0) ∧
      ∀ (P : ℕ → Prop) [DecidablePred P] (M : ℝ), 0 ≤ M →
        (∀ j ∈ Finset.Icc 2 L, P j →
          Learning.pullCount A a (g.t (j - 1)) ω < Learning.pullCount A a (g.t j) ω →
          (Learning.pullCount A a (g.t j) ω : ℝ) ≤ M) →
        ∑ j ∈ Finset.Icc 2 L,
            (if P j then ((Learning.pullCount A a (g.t j) ω : ℝ) -
              Learning.pullCount A a (g.t (j - 1)) ω) else 0) ≤ M := by
  set N : ℕ → ℕ := fun j ↦ Learning.pullCount A a (g.t j) ω
  have hN : Monotone N := (Learning.monotone_pullCount a ω).comp g.strictMono.monotone
  have hIcc : Finset.Icc 2 L = Finset.Ico 2 (L + 1) := (Finset.Ico_add_one_right_eq_Icc 2 L).symm
  refine ⟨fun hN1 G hG Q _ ↦ ?_, fun P _ M hM0 hM ↦ ?_⟩
  · rw [hIcc]
    exact Incognita.BatchedBandits.sum_ite_le_sum_Icc_of_monotone hN hN1
      (Learning.pullCount_le a (g.t L) ω) hG Q
  · have hM' : ∀ j ∈ Finset.Ico 2 (L + 1), P j → N (j - 1) < N j → N j ≤ ⌊M⌋₊ :=
      fun j hj hP hlt ↦ Nat.le_floor (hM j (hIcc ▸ hj) hP hlt)
    have hnat := Incognita.BatchedBandits.sum_ite_sub_le_of_monotone hN P L hM'
    have hcast : ∑ j ∈ Finset.Icc 2 L,
        (if P j then ((N j : ℝ) - N (j - 1)) else 0) =
        ((∑ j ∈ Finset.Ico 2 (L + 1), (if P j then N j - N (j - 1) else 0) : ℕ) : ℝ) := by
      rw [hIcc, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [Nat.cast_sub (hN (Nat.sub_le j 1))]
      · simp
    calc _ = _ := hcast
      _ ≤ (⌊M⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ M := Nat.floor_le hM0

/-- [INC-P000, Lemma `lem:sums`(i), (ii), (vi)] The sums over the grid, as partial sums, from
`Grid.sum_mul_rpow_le`, `Grid.rpow_neg_div_le`, `Grid.sum_mul_one_add_log_rpow_le`,
`Grid.sum_mul_log_pow_four_le` and `Grid.sum_mul_rpow_le_one_add`. -/
theorem sums_grid {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ θ : ℝ, 0 < θ → ∀ L : ℕ,
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤
          (g.t 1 : ℝ) ^ (-θ) / θ ∧ (g.t 1 : ℝ) ^ (-θ) / θ ≤ 1 / θ) ∧
      (∀ p θ : ℝ, 0 < p → 0 < θ → ∀ L : ℕ,
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * (1 + Real.log (g.t ℓ)) ^ p *
            (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤
          2 / θ * Real.exp (θ / 2) * (2 * p / (Real.exp 1 * θ)) ^ p) ∧
      ∀ θ : ℝ, 0 < θ → ∀ L : ℕ,
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * Real.log (g.t ℓ) ^ 4 *
            (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤ (8 / (Real.exp 1 * θ)) ^ 4 * (1 + 2 / θ) ∧
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤
          1 + 2 / θ :=
  ⟨fun _ hθ L ↦ ⟨g.sum_mul_rpow_le hθ L, g.rpow_neg_div_le hθ⟩,
    fun _ _ hp hθ L ↦ g.sum_mul_one_add_log_rpow_le hp hθ L,
    fun _ hθ L ↦ ⟨g.sum_mul_log_pow_four_le hθ L, g.sum_mul_rpow_le_one_add hθ L⟩⟩

/-- [INC-P000, Lemma `lem:sums`(iii)] If `f ≥ 0` is non-increasing on `[0, ∞)`, then
`∑_{n≥0} f(n) ≤ f(0) + ∫_0^∞ f` in `ℝ≥0∞`; and `∫_0^∞ e^(-c s^(1/p)) ds = Γ(p + 1) c^(-p)`.
When `∫_0^∞ f < ∞`, `f` is integrable on `(0, ∞)` (it is measurable there, being monotone) and
the partial sums are bounded by `Incognita.BatchedBandits.sum_range_le_add_integral`. -/
theorem sums_integral :
    (∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) → AntitoneOn f (Set.Ici 0) →
        ∑' n : ℕ, ENNReal.ofReal (f n) ≤
          ENNReal.ofReal (f 0) + ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (f x)) ∧
      ∀ c p : ℝ, 0 < c → 0 < p →
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c * s ^ (1 / p)) = Real.Gamma (p + 1) * c ^ (-p) := by
  refine ⟨fun f hf0 hf ↦ ?_, fun _ _ hc hp ↦
    Incognita.BatchedBandits.integral_exp_neg_mul_rpow_inv hc hp⟩
  set I := ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f x)
  rcases eq_top_or_lt_top I with hI | hI
  · rw [hI, add_top]
    exact le_top
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] f :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (MeasureTheory.ae_of_all _ fun x hx ↦ hf0 x (le_of_lt hx))
  have hfi : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    ⟨(aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        (hf.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable,
      (MeasureTheory.hasFiniteIntegral_iff_ofReal hnn).mpr hI⟩
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun n : ℕ ↦ f n)
    fun n _ ↦ hf0 n (Nat.cast_nonneg n)]
  calc ENNReal.ofReal (∑ n ∈ Finset.range N, f n)
      ≤ ENNReal.ofReal (f 0 + ∫ x in Set.Ioi (0 : ℝ), f x) :=
        ENNReal.ofReal_le_ofReal
          (Incognita.BatchedBandits.sum_range_le_add_integral hf0 hf hfi N)
    _ ≤ ENNReal.ofReal (f 0) + ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), f x) :=
        ENNReal.ofReal_add_le
    _ = _ := by rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi hnn]

/-- Reindexing an integer interval `[i₀, j]` by `k ↦ i₀ - 1 + k`, `k ∈ [1, j - i₀ + 1]`. -/
private lemma sum_Icc_int_eq {i₀ j : ℤ} (hij : i₀ - 1 ≤ j) (F : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc i₀ j, F i =
      ∑ k ∈ Finset.Icc 1 (j - i₀ + 1).toNat, F (i₀ - 1 + k) := by
  refine Finset.sum_nbij' (fun i ↦ (i - i₀ + 1).toNat) (fun k ↦ i₀ - 1 + k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1
    omega

/-- [INC-P000, Lemma `lem:sums`(iv), (v)] on integer indices, from the forms indexed by `ℕ`
(`Incognita.BatchedBandits.sum_ceil_sub_mul_le`, `Incognita.BatchedBandits.le_sum_mul_ite_exists`)
applied to the sequences `k ↦ λ_(i₀-1+k)`, `k ↦ v_(i₀-1+k)` on `[0, j - i₀ + 1]`. In (iv) the
finite sum `∑_{n < v_j} g(n^(1/β))` bounds the left side, and the series bounds it; in (v) the
claim for `ω ∉ E_i` holds since the right side is nonnegative. -/
theorem sums_counting :
    (∀ (i₀ j : ℤ) (lam : ℤ → ℝ) (β : ℝ) (g : ℝ → ℝ), i₀ ≤ j → lam (i₀ - 1) = 0 →
        MonotoneOn lam (Set.Icc (i₀ - 1) j) → 0 < β → (∀ x, 0 ≤ x → 0 ≤ g x) →
        AntitoneOn g (Set.Ici 0) →
        ENNReal.ofReal (∑ i ∈ Finset.Icc i₀ j,
            ((⌈lam i⌉ : ℝ) - ⌈lam (i - 1)⌉) * g (lam i ^ (1 / β))) ≤
          ∑' n : ℕ, ENNReal.ofReal (g ((n : ℝ) ^ (1 / β)))) ∧
      ∀ {Ω : Type*} (i₀ j : ℤ) (v : ℤ → ℝ) (E : ℤ → Set Ω), i₀ ≤ j → v (i₀ - 1) = 0 →
        MonotoneOn v (Set.Icc (i₀ - 1) j) → ∀ ω : Ω, ∀ i ∈ Finset.Icc i₀ j,
          v i * (E i).indicator (fun _ ↦ (1 : ℝ)) ω ≤
            ∑ k ∈ Finset.Icc i₀ j,
              (v k - v (k - 1)) * (⋃ i' ∈ Finset.Icc k j, E i').indicator (fun _ ↦ (1 : ℝ)) ω := by
  refine ⟨fun i₀ j lam β g hij hl0 hl hβ hg0 hg ↦ ?_,
    fun {Ω} i₀ j v E hij hv0 hv ω i hi ↦ ?_⟩
  · set J := (j - i₀ + 1).toNat with hJ
    set lam' : ℕ → ℝ := fun k ↦ lam (i₀ - 1 + k) with hlam'
    have hlam'0 : lam' (1 - 1) = 0 := by simpa [hlam'] using hl0
    have hlamm : MonotoneOn lam' (Set.Icc (1 - 1) J) := by
      intro a ha b hb hab
      simp only [Set.mem_Icc] at ha hb
      exact hl ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    have hlnn : ∀ i ∈ Set.Icc (i₀ - 1) j, 0 ≤ lam i := fun i hi ↦
      hl0 ▸ hl ⟨le_rfl, by omega⟩ hi hi.1
    have h := Incognita.BatchedBandits.sum_ceil_sub_mul_le (by omega : 1 ≤ J) hlam'0 hlamm hβ hg
    have hsum : ∑ i ∈ Finset.Icc i₀ j, ((⌈lam i⌉ : ℝ) - ⌈lam (i - 1)⌉) * g (lam i ^ (1 / β)) =
        ∑ k ∈ Finset.Icc 1 J, (((⌈lam' k⌉₊ : ℕ) : ℝ) - ⌈lam' (k - 1)⌉₊) * g (lam' k ^ (1 / β)) := by
      rw [sum_Icc_int_eq (by omega)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have h1 : 0 ≤ lam (i₀ - 1 + k) := hlnn _ ⟨by omega, by omega⟩
      have h2 : 0 ≤ lam (i₀ - 1 + k - 1) := hlnn _ ⟨by omega, by omega⟩
      simp only [hlam']
      rw [show i₀ - 1 + ((k - 1 : ℕ) : ℤ) = i₀ - 1 + k - 1 by omega]
      rw [← Int.natCast_ceil_eq_ceil h1, ← Int.natCast_ceil_eq_ceil h2]
      push_cast
      rfl
    rw [hsum]
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range ⌈lam' J⌉₊, g ((n : ℝ) ^ (1 / β))) :=
          ENNReal.ofReal_le_ofReal h
      _ = ∑ n ∈ Finset.range ⌈lam' J⌉₊, ENNReal.ofReal (g ((n : ℝ) ^ (1 / β))) :=
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hg0 _ (by positivity)
      _ ≤ _ := sum_le_tsum _
  · classical
    have hi' := Finset.mem_Icc.mp hi
    have hnonneg : ∀ k ∈ Finset.Icc i₀ j, 0 ≤ (v k - v (k - 1)) *
        (⋃ i' ∈ Finset.Icc k j, E i').indicator (fun _ ↦ (1 : ℝ)) ω := fun k hk ↦ by
      have := Finset.mem_Icc.mp hk
      exact mul_nonneg (sub_nonneg.mpr (hv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega))) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    by_cases hE : ω ∈ E i
    swap
    · rw [Set.indicator_of_notMem hE, mul_zero]
      exact Finset.sum_nonneg hnonneg
    rw [Set.indicator_of_mem hE, mul_one]
    set J := (j - i₀ + 1).toNat with hJ
    set v' : ℕ → ℝ := fun k ↦ v (i₀ - 1 + k) with hv'
    have hv'0 : v' (1 - 1) = 0 := by simpa [hv'] using hv0
    have hv'm : MonotoneOn v' (Set.Icc (1 - 1) J) := by
      intro a ha b hb hab
      simp only [Set.mem_Icc] at ha hb
      exact hv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    have h := Incognita.BatchedBandits.le_sum_mul_ite_exists hv'0 hv'm
      (fun n : ℕ ↦ ω ∈ E (i₀ - 1 + n)) (i := (i - i₀ + 1).toNat)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
        rw [show i₀ - 1 + (((i - i₀ + 1).toNat : ℕ) : ℤ) = i by omega]; exact hE)
    have hvi : v' (i - i₀ + 1).toNat = v i := by
      simp only [hv']
      congr 1
      omega
    rw [hvi] at h
    rw [sum_Icc_int_eq (by omega)]
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_))
    simp only [Finset.mem_Icc] at hk
    simp only [hv']
    rw [show i₀ - 1 + ((k - 1 : ℕ) : ℤ) = i₀ - 1 + k - 1 by omega]
    congr 1
    simp only [Set.indicator_apply, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine if_congr ⟨fun ⟨n, hn, hEn⟩ ↦ ⟨i₀ - 1 + n, ⟨by omega, by omega⟩, hEn⟩,
      fun ⟨i', hi', hEi'⟩ ↦ ⟨(i' - i₀ + 1).toNat, ⟨by omega, by omega⟩, ?_⟩⟩ rfl rfl
    rw [show i₀ - 1 + (((i' - i₀ + 1).toNat : ℕ) : ℤ) = i' by omega]
    exact hEi'

/-- For a law `ν` on `[0, 1]` with mean `< 1` and any `θ`, `q`: `Φ_ν(θ, q) > 0` and
`Ψ_ν(θ, q) = E_ν[(1 - Y) e^(θ(Y - q))] > 0` (`Ψ = 0` would force `Y = 1` almost surely), with the
integrability of both integrands. Step 3 of the proof of [INC-P000, Lemma `lem:theta`]. -/
private lemma tilt_moments_pos {ν : MeasureTheory.Measure ℝ}
    (hν : ν ∈ Incognita.BatchedBandits.unitLaws) (hm1 : ∫ x, x ∂ν < 1) (θ q : ℝ) :
    0 < ∫ y, Real.exp (θ * (y - q)) ∂ν ∧ 0 < ∫ y, (1 - y) * Real.exp (θ * (y - q)) ∂ν := by
  have := hν.1
  have hint : MeasureTheory.Integrable (fun y ↦ Real.exp (θ * (y - q))) ν :=
    MeasureTheory.Integrable.of_bound (by fun_prop) (Real.exp (|θ| * 2 + |θ * q|)) (by
      filter_upwards [hν.2] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : θ * (y - q) = θ * y - θ * q := by ring
      have h2 : θ * y ≤ |θ| * 2 := by
        calc θ * y ≤ |θ * y| := le_abs_self _
          _ = |θ| * |y| := abs_mul _ _
          _ ≤ |θ| * 2 := mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg hy.1]; linarith [hy.2]) (abs_nonneg _)
      rw [h1]
      linarith [neg_abs_le (θ * q)])
  have hnn : 0 ≤ᵐ[ν] fun y ↦ (1 - y) * Real.exp (θ * (y - q)) := by
    filter_upwards [hν.2] with y hy
    exact mul_nonneg (by linarith [hy.2]) (Real.exp_pos _).le
  have hint' : MeasureTheory.Integrable (fun y ↦ (1 - y) * Real.exp (θ * (y - q))) ν := by
    refine MeasureTheory.Integrable.mono' hint (by fun_prop) ?_
    filter_upwards [hν.2] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hy.2]) (Real.exp_pos _).le)]
    calc (1 - y) * Real.exp (θ * (y - q)) ≤ 1 * Real.exp (θ * (y - q)) :=
          mul_le_mul_of_nonneg_right (by linarith [hy.1]) (Real.exp_pos _).le
      _ = _ := one_mul _
  refine ⟨MeasureTheory.integral_exp_pos hint, ?_⟩
  refine lt_of_le_of_ne (MeasureTheory.integral_nonneg_of_ae hnn) fun h0 ↦ ?_
  have hzero := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hint').mp h0.symm
  have hone : ∀ᵐ y ∂ν, y = 1 := by
    filter_upwards [hzero] with y hy
    have := (mul_eq_zero.mp hy).resolve_right (Real.exp_pos _).ne'
    linarith
  have : ∫ y, y ∂ν = 1 := by
    rw [MeasureTheory.integral_congr_ae (hone.mono fun y hy ↦
      (by simp [hy] : y = (fun _ ↦ (1 : ℝ)) y))]
    simp
  linarith

/-- [INC-P000, Lemma `lem:theta`(i), (ii)] For a law `ν` on `[0, 1]` with mean `m < m⋆ < 1`:
(i) some `θ > 0` has `Φ_ν(θ, m⋆) < 1` and `Ψ_ν(θ, m⋆) < 1 - m⋆`; (ii) for such a `θ`, `c_θ > 0`,
`ε_θ > 0`, and the moment conditions hold at the level `m⋆ - 3ε` for `ε ∈ (0, ε_θ]`. From
`exists_tilt`, `half_mul_min_log_pos_and_min_pos` and
`exp_mul_integral_exp_le_one_and_le_one_sub` (for `Y = id` under `ν`). -/
theorem exists_good_tilt {ν : MeasureTheory.Measure ℝ}
    (hν : ν ∈ Incognita.BatchedBandits.unitLaws) {ms : ℝ} (hm : ∫ x, x ∂ν < ms) (hms : ms < 1) :
    (∃ θ : ℝ, 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂ν < 1 ∧
        ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂ν < 1 - ms) ∧
      ∀ θ cθ εθ : ℝ, 0 < θ → ∫ y, Real.exp (θ * (y - ms)) ∂ν < 1 →
        ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂ν < 1 - ms →
        cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂ν))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂ν)) →
        εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))) →
        0 < cθ ∧ 0 < εθ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) εθ,
          Real.exp cθ * ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂ν ≤ 1 ∧
          Real.exp cθ * ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂ν ≤ 1 - (ms + ε) := by
  have := hν.1
  have hb : ∀ᵐ y ∂ν, id y ∈ Set.Icc (0 : ℝ) 1 := hν.2
  refine ⟨Incognita.BatchedBandits.exists_tilt (P := ν) (Y := id) measurable_id hb rfl hm hms,
    fun θ cθ εθ hθ hΦ1 hΨ1 hc hε ↦ ?_⟩
  obtain ⟨hΦ0, hΨ0⟩ := tilt_moments_pos hν (hm.trans hms) θ ms
  obtain ⟨hc0, hε0⟩ := Incognita.BatchedBandits.half_mul_min_log_pos_and_min_pos hΦ0 hΦ1 hΨ0
    hΨ1 hθ
  subst hc hε
  refine ⟨hc0, hε0, fun ε hεmem ↦ ?_⟩
  exact Incognita.BatchedBandits.exp_mul_integral_exp_le_one_and_le_one_sub (P := ν) (Y := id)
    hθ hΦ0 hΦ1 hΨ0 hΨ1 hεmem.2

/-- [INC-P000, Lemma `lem:hoeffding`(a), (b)] For `Z_i` i.i.d. of law `ν` on `[0, 1]`: the two
tails of `S_n` at `n μ_Z ± y` are at most `e^(-2y²/n)`, and
`P(∃ n ≥ u, |S_n / n - μ_Z| > ρ) ≤ 2 e^(-2ρ²u) / (1 - e^(-2ρ²))`. From
`Incognita.measureReal_add_le_sum_range_le`, `Incognita.measureReal_sum_range_le_sub_le` and
`Incognita.measure_exists_ge_abs_div_sub_gt_le` (independent variables in `[0, 1]` with a common
mean), whose hypotheses follow from `HasLaw (Z i) ν P`. -/
theorem hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Z : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) ν P) :
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
        P {ω | n * (∫ x, x ∂ν) + y ≤ ∑ i ∈ Finset.range n, Z i ω} ≤
          ENNReal.ofReal (Real.exp (-(2 * y ^ 2 / n))) ∧
        P {ω | ∑ i ∈ Finset.range n, Z i ω ≤ n * (∫ x, x ∂ν) - y} ≤
          ENNReal.ofReal (Real.exp (-(2 * y ^ 2 / n)))) ∧
      ∀ ρ u : ℝ, 0 < ρ → 0 < u →
        P {ω | ∃ n : ℕ, u ≤ n ∧
            ρ < |(∑ i ∈ Finset.range n, Z i ω) / n - ∫ x, x ∂ν|} ≤
          ENNReal.ofReal (2 * Real.exp (-(2 * ρ ^ 2 * u)) / (1 - Real.exp (-(2 * ρ ^ 2)))) := by
  have hm : ∀ i, AEMeasurable (Z i) P := fun i ↦ (hlaw i).aemeasurable
  have hb : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ((hlaw i).ae_iff (p := fun x ↦ x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc.mem).mpr hν.2
  have hmean : ∀ i, ∫ ω, Z i ω ∂P = ∫ x, x ∂ν := fun i ↦ (hlaw i).integral_eq
  have hexp : ∀ (n : ℕ) (y : ℝ), Real.exp (-2 * y ^ 2 / n) = Real.exp (-(2 * y ^ 2 / n)) :=
    fun n y ↦ by rw [neg_mul, neg_div]
  refine ⟨fun n _ y hy ↦ ⟨?_, ?_⟩, fun ρ u hρ hu ↦
    Incognita.measure_exists_ge_abs_div_sub_gt_le hind hm hb hmean hρ hu⟩
  · rw [← MeasureTheory.ofReal_measureReal, ← hexp]
    exact ENNReal.ofReal_le_ofReal
      (Incognita.measureReal_add_le_sum_range_le hind hm hb hmean n hy)
  · rw [← MeasureTheory.ofReal_measureReal, ← hexp]
    exact ENNReal.ofReal_le_ofReal
      (Incognita.measureReal_sum_range_le_sub_le hind hm hb hmean n hy)

/-- [INC-P000, Lemma `lem:grid`] For `y_1, …, y_n ∈ [0, 1]` with empirical law `Ĝ`, `r ∈ [0, 1)`,
`n ≥ 1` and `z ≥ 2`: if `n 𝒦_inf(Ĝ, r) ≥ z`, some `k ∈ [1, k_n]` has `F(λ^(k)) ≥ z - 2`; the
`λ^(k)` lie in `[0, 1/(1-r))`, and `k_n ≤ (4 + 2κ(r)) n²`. The dual formula
(`exists_dInf_sub_lt_dual` at accuracy `1/n`) gives `λ` with `F(λ) ≥ z - 1`, and
`exists_dualGrid_le_sum_log` rounds it to the grid; `dualGrid_mem`, `dualGridSize_le` give the
other two claims. -/
theorem dual_grid {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 2 ≤ z) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {y : ℕ → ℝ} (hy : ∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) :
    (ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
        ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (y i)) r →
      ∃ k ∈ Finset.Icc 1 (⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1),
        z - 2 ≤ ∑ i ∈ Finset.range n,
          Real.log (1 - (1 - 1 / (2 * n)) ^ k / (1 - r) * (y i - r))) ∧
      (∀ k : ℕ, 1 ≤ k → (1 - 1 / (2 * (n : ℝ))) ^ k / (1 - r) ∈ Set.Ico (0 : ℝ) (1 / (1 - r))) ∧
      ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) ≤
        (4 + 2 * Real.log (1 / (1 - r))) * n ^ 2 := by
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1r : 0 < 1 - r := by linarith
  refine ⟨fun hK ↦ ?_, fun k hk ↦ ?_, Incognita.BatchedBandits.dualGridSize_le hn hr0 hr1⟩
  · set G : MeasureTheory.Measure ℝ :=
      (n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (y i) with hGdef
    -- `Ĝ` is a law on `[0, 1]`
    have hG : G ∈ Incognita.BatchedBandits.unitLaws := by
      refine ⟨⟨?_⟩, ?_⟩
      · rw [hGdef, smul_apply, sum_apply, smul_eq_mul]
        simp only [MeasureTheory.measure_univ, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
        exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
      · rw [MeasureTheory.ae_iff, hGdef, smul_apply, ← Set.compl_ofPred, Set.ofPred_mem_eq,
          sum_apply, smul_eq_mul, Finset.sum_eq_zero fun i hi ↦ ?_, mul_zero]
        rw [MeasureTheory.Measure.dirac_apply' _ measurableSet_Icc.compl]
        exact Set.indicator_of_notMem (not_not.mpr (hy i (Finset.mem_range.mp hi))) _
    -- the dual formula at accuracy `1/n`
    have hfin := Incognita.BatchedBandits.dInf_unitLaws_ne_top hG hr1
    obtain ⟨lam, hlam0, hlam1, hlam⟩ :=
      Incognita.BatchedBandits.exists_dInf_sub_lt_dual hG hr0 hr1 (ε := 1 / n) (by positivity)
    have hint : ∫ x, Real.log (1 - lam * (x - r)) ∂G =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (1 - lam * (y i - r)) := by
      rw [hGdef, MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_finsetSum_measure
          fun i _ ↦ MeasureTheory.integrable_dirac eNorm_lt_top,
        Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_dirac _ _,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    have hzK : z ≤ n * (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws G r).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin) hK
      rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_mul, ENNReal.toReal_natCast]
        at this
    have hF : z - 1 ≤ ∑ i ∈ Finset.range n, Real.log (1 - lam * (y i - r)) := by
      rw [hint] at hlam
      have h := mul_lt_mul_of_pos_left hlam hnR
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul, mul_one_div_cancel hnR.ne']
        at h
      linarith
    obtain ⟨k, hk1, hk2, hk⟩ := Incognita.BatchedBandits.exists_dualGrid_le_sum_log hn hy hr0 hr1
      (by linarith) hlam0 hlam1 hF
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, by linarith⟩
  · obtain ⟨h0, h1⟩ := Incognita.BatchedBandits.dualGrid_mem hn hr1 hk
    refine ⟨h0, ?_⟩
    rw [lt_div_iff₀ h1r]
    simpa using h1

end Incognita.P000
