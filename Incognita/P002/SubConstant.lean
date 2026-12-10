/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Constant
public import Incognita.P002.LSC
public import Incognita.P002.UpperBound
public import Incognita.TransferBandits.LawTransferReduction
public import Incognita.TransferBandits.LawTransferSubKL
public import Mathlib.Data.Fin.Tuple.Take

/-! # P002: the constant term of the suboptimal arm

Proof of [INC-P002, lem:sub-constant] (`sub_constant`), the paper's argument.

* Step 1 (`exists_lt_mul_vecKL_add_mul_vecKL`): the margin `J_a(D + γ, c) > 1` of lem:D (b)
  survives near the true laws, the true rate and the true level: there is `ϱ > 0` such that every
  pair of `Γ_a(μ)` costs more than `M > 1` in `(D + γ) KL(r, q) + β KL(r', q')` when `r`, `r'` are
  within `ϱ` of `ν_a`, `ν'_a` in `ℓ¹`, `β > c - ϱ` and `μ > μ⋆ - ϱ`. The paper's lower
  semicontinuous function `ψ` (lem:lsc (b)) is replaced by a compactness argument on the pairs
  (Mathlib's `IsCompact.eventually_forall_of_forall_eventually`) with the semicontinuity of lem:lsc
  (a) (`lsc_vecKL`); only the lower bounds on `β` and `μ` are used (`ψ` is monotone in both).
* Steps 2–3 (`sum_measure_exists_altPairs_le`): when the source law of `a` is near `ν'_a`, the
  sizes `m ≥ (D + γ) log T` at which a pair fits in the budget `δ_T ≤ M log T` have an empirical
  law far from `ν_a`, whose probability is bounded by the method of types with Pinsker's rate
  `ϱ² / 2` (as in `exists_sum_measure_mul_vecKs_le`, lem:sub-kl, instead of `κ_{ν_a}(ϱ)`).
* Step 4 (`sub_constant`): the reduction `sum_measure_action_eq_and_lt_statIndex_le`
  (lem:sub-reduction) source by source; on the source samples of `a` far from `ν'_a`, of
  probability at most `(N'_a + 1)^|S| e^{-N'_a ϱ² / 2} → 0`, the bound `O(log T)` of lem:sub-kl.

The frozen `B_T` counts the rounds with `U_a(t) ≥ μ⋆ - ε`; the library's reduction is stated for a
strict level, so it is applied at the level `μ⋆ - ε'` with `ε < ε' < ϱ₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

section Steps

variable {S : Finset ℝ}

/-- **The margin survives near the true values** [INC-P002, proof of lem:sub-constant, Step 1].
If `M < J(x, c; μ₀)` for the laws `r₀`, `r₀'` and `c > 0`, there is `ϱ > 0` such that, for all
laws `r`, `r'` within `ϱ` of `r₀`, `r₀'` in `ℓ¹`, every `β > c - ϱ` and every level `μ > μ₀ - ϱ`,
each pair `(q, q') ∈ Γ(μ)` has `x KL(r, q) + β KL(r', q') > M`. -/
lemma exists_lt_mul_vecKL_add_mul_vecKL (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {r₀ r₀' : S → ℝ}
    (hr₀ : r₀ ∈ probVecs S) (hr₀' : r₀' ∈ probVecs S) {l μ₀ x c : ℝ} {M : ℝ≥0∞} (hx : 0 ≤ x)
    (hc : 0 < c) (hM : M < programme 𝓕 l r₀ r₀' μ₀ x c) :
    ∃ ϱ > 0, ∀ r ∈ probVecs S, ∀ r' ∈ probVecs S, ∑ y, |r y - r₀ y| < ϱ →
      ∑ y, |r' y - r₀' y| < ϱ → ∀ β : ℝ, c - ϱ < β → ∀ μ : ℝ, μ₀ - ϱ < μ →
        ∀ pr ∈ altPairs 𝓕 l μ,
          M < ENNReal.ofReal x * vecKL r pr.1 + ENNReal.ofReal β * vecKL r' pr.2 := by
  -- the parameters `(r, r', β, μ)` and the pairs `z = (q, q')`
  set p₀ : (S → ℝ) × (S → ℝ) × ℝ × ℝ := (r₀, r₀', c, μ₀) with hp₀
  set P : (S → ℝ) × (S → ℝ) × ℝ × ℝ → (S → ℝ) × (S → ℝ) → Prop := fun p z ↦
    p.1 ∈ probVecs S → p.2.1 ∈ probVecs S → z.1 ∈ probVecs S → z.2 ∈ probVecs S →
      p.2.2.2 ≤ vecMean z.1 →
        M < ENNReal.ofReal x * vecKL p.1 z.1 + ENNReal.ofReal p.2.2.1 * vecKL p.2.1 z.2 with hP
  -- the lower semicontinuous cost
  set U : Set (((S → ℝ) × (S → ℝ) × ℝ × ℝ) × ((S → ℝ) × (S → ℝ))) :=
    {w | w.1.1 ∈ probVecs S ∧ w.1.2.1 ∈ probVecs S ∧ 0 ≤ w.1.2.2.1 ∧ w.2.1 ∈ probVecs S ∧
      w.2.2 ∈ probVecs S} with hU
  have hG := (lsc_vecKL hS hS2).2
  have hF : LowerSemicontinuousOn (fun w : ((S → ℝ) × (S → ℝ) × ℝ × ℝ) × ((S → ℝ) × (S → ℝ)) ↦
      ENNReal.ofReal x * vecKL w.1.1 w.2.1 + ENNReal.ofReal w.1.2.2.1 * vecKL w.1.2.1 w.2.2) U := by
    refine LowerSemicontinuousOn.add
      (hG.comp (g := fun w : ((S → ℝ) × (S → ℝ) × ℝ × ℝ) × ((S → ℝ) × (S → ℝ)) ↦
        (x, w.1.1, w.2.1)) (by fun_prop) fun w hw ↦ ⟨hx, hw.1, hw.2.2.2.1⟩)
      (hG.comp (g := fun w : ((S → ℝ) × (S → ℝ) × ℝ × ℝ) × ((S → ℝ) × (S → ℝ)) ↦
        (w.1.2.2.1, w.1.2.1, w.2.2)) (by fun_prop) fun w hw ↦ ⟨hw.2.2.1, hw.2.1, hw.2.2.2.2⟩)
  -- the compact set of pairs
  have hK := isCompact_altPairs h𝓕 l (μ₀ - 1)
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ altPairs 𝓕 l (μ₀ - 1), P p z := by
    refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    rcases lt_or_ge (vecMean z.1) μ₀ with hlt | hge
    · -- below the level: the constraint `μ ≤ m(q)` fails nearby
      have ho : IsOpen {w : ((S → ℝ) × (S → ℝ) × ℝ × ℝ) × ((S → ℝ) × (S → ℝ)) |
          vecMean w.2.1 < w.1.2.2.2} :=
        isOpen_lt (continuous_vecMean.comp (by fun_prop)) (by fun_prop)
      filter_upwards [ho.mem_nhds hlt] with w hw
      intro _ _ _ _ hle
      exact absurd hle (not_le.2 hw)
    · -- above the level: the pair is in `Γ(μ₀)`, and the cost is lower semicontinuous
      have hz0 : z ∈ altPairs 𝓕 l μ₀ := ⟨hz.1, hz.2.1, hge, hz.2.2.2⟩
      have hMz : M < ENNReal.ofReal x * vecKL r₀ z.1 + ENNReal.ofReal c * vecKL r₀' z.2 :=
        hM.trans_le (biInf_le (fun pr : (S → ℝ) × (S → ℝ) ↦
          ENNReal.ofReal x * vecKL r₀ pr.1 + ENNReal.ofReal c * vecKL r₀' pr.2) hz0)
      have hmem : (p₀, z) ∈ U := ⟨hr₀, hr₀', hc.le, hz.1, hz.2.1⟩
      have h1 := hF (p₀, z) hmem M hMz
      rw [eventually_nhdsWithin_iff] at h1
      have hcpos : ∀ᶠ w : ((S → ℝ) × (S → ℝ) × ℝ × ℝ) × ((S → ℝ) × (S → ℝ)) in 𝓝 (p₀, z),
          0 < w.1.2.2.1 :=
        (continuous_fst.snd.snd.fst.tendsto (p₀, z)).eventually (lt_mem_nhds hc)
      filter_upwards [h1, hcpos] with w hw hwc
      intro h1 h2 h3 h4 _
      exact hw ⟨h1, h2, hwc.le, h3, h4⟩
  -- a ball around `p₀`
  obtain ⟨ϱ, hϱ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ϱ 1, lt_min hϱ one_pos, fun r hr r' hr' hd hd' β hβ μ hμ pr hpr ↦ ?_⟩
  have hl1 (q q₀ : S → ℝ) (h : ∑ y, |q y - q₀ y| < min ϱ 1) : dist q q₀ < ϱ := by
    refine lt_of_le_of_lt ((dist_pi_le_iff (sum_nonneg fun _ _ ↦ abs_nonneg _)).2
      fun y ↦ ?_) (h.trans_le (min_le_left _ _))
    rw [Real.dist_eq]
    exact single_le_sum (f := fun y ↦ |q y - q₀ y|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)
  -- the cost is monotone in `β` and the constraint in `μ`: cut them at `c` and `μ₀`
  have hρ1 := min_le_left ϱ 1
  have hρ2 := min_le_right ϱ 1
  have hdist : dist (r, r', min β c, min μ μ₀) p₀ < ϱ := by
    simp only [hp₀, Prod.dist_eq]
    refine max_lt (hl1 r r₀ hd) (max_lt (hl1 r' r₀' hd') (max_lt ?_ ?_)) <;>
      rw [Real.dist_eq, abs_lt]
    · constructor <;> [skip; linarith [min_le_right β c, hϱ]]
      rcases le_total β c with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · constructor <;> [skip; linarith [min_le_right μ μ₀, hϱ]]
      rcases le_total μ μ₀ with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  have hpr1 : pr ∈ altPairs 𝓕 l (μ₀ - 1) :=
    ⟨hpr.1, hpr.2.1, by linarith [hpr.2.2.1], hpr.2.2.2⟩
  refine (hball hdist pr hpr1 hr hr' hpr.1 hpr.2.1
    ((min_le_left μ μ₀).trans hpr.2.2.1)).trans_le ?_
  gcongr
  exact min_le_left β c

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- **The sizes above `x log T`** [INC-P002, proof of lem:sub-constant, Steps 2–3]. Let `X j` be
independent draws of a law `P` carried by `S`, with vector `p`, and let `r'` be a source law with
`n` samples. Assume the margin of Step 1 on the `ℓ¹` ball of radius `ϱ` around `p`: every pair of
`Γ(ℓ)` has `x KL(r, q) + β KL(r', q') > M`. If `β t ≤ n` and the budget satisfies `u ≤ t M`
(`t = log T`), the expected number of sizes `m < T` at which some pair of `Γ(ℓ)` fits in the
budget, `m KL(p̂_m, q) + n KL(r', q') ≤ u`, is at most `x t + 1 + ∑_m (m + 1)^|S| e^{-m ϱ² / 2}`:
a size `m ≥ x t` has `m KL + n KL' ≥ t (x KL + β KL') > t M ≥ u` when `p̂_m` is in the ball. -/
lemma sum_measure_exists_altPairs_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {𝓕 : Set (S → ℝ)} {l ℓ x β ϱ t u : ℝ} {M : ℝ≥0∞} {r' : S → ℝ}
    {n : ℕ}
    (hball : ∀ r ∈ probVecs S, ∑ y, |r y - lawVec S P y| < ϱ → ∀ pr ∈ altPairs 𝓕 l ℓ,
      M < ENNReal.ofReal x * vecKL r pr.1 + ENNReal.ofReal β * vecKL r' pr.2)
    (hϱ : 0 < ϱ) (ht : 0 < t) (hβ : β * t ≤ n) (hu : ENNReal.ofReal u ≤ ENNReal.ofReal t * M)
    (T : ℕ) :
    ∑ m ∈ range T, μ {ω | ∃ pr ∈ altPairs 𝓕 l ℓ, (m : ℝ≥0∞) * vecKL (empVec (fun y : S ↦
        ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) pr.1 + (n : ℝ≥0∞) * vecKL r' pr.2 ≤
          ENNReal.ofReal u} ≤
      ENNReal.ofReal (x * t) + 1 +
        ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) := by
  classical
  set p := lawVec S P with hp_def
  have hp : p ∈ probVecs S := lawVec_mem_probVecs hP
  -- one size: probability at most `1` if `m < x t`, the deviation bound otherwise
  have hm (m : ℕ) : μ {ω | ∃ pr ∈ altPairs 𝓕 l ℓ, (m : ℝ≥0∞) * vecKL (empVec (fun y : S ↦
        ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) pr.1 + (n : ℝ≥0∞) * vecKL r' pr.2 ≤
          ENNReal.ofReal u} ≤
      (if (m : ℝ) < x * t then 1 else 0) +
        ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) := by
    by_cases hmx : (m : ℝ) < x * t
    · simp only [hmx, ite_true]
      exact prob_le_one.trans le_self_add
    simp only [hmx, ite_false, zero_add]
    push Not at hmx
    refine le_trans (measure_mono fun ω hω ↦ ?_) (measure_empVec_mem_le hP hX hlaw hind m
      (A := {r | r ∈ probVecs S → ϱ ≤ ∑ y, |r y - p y|}) (K := ϱ ^ 2 / 2) fun r hrA hr ↦ ?_)
    · -- on the event, the empirical vector is outside the ball
      intro hr
      by_contra hlt
      push Not at hlt
      obtain ⟨pr, hpr, hle⟩ := hω
      have hM := hball _ hr hlt pr hpr
      have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
      refine (not_lt.2 (hu.trans' hle)) ?_
      calc ENNReal.ofReal t * M
      _ < ENNReal.ofReal t * (ENNReal.ofReal x * vecKL (empVec (fun y : S ↦
            ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) pr.1 +
              ENNReal.ofReal β * vecKL r' pr.2) := by
        rw [mul_comm _ M, mul_comm (ENNReal.ofReal t)]
        exact ENNReal.mul_lt_mul_left ht0 ENNReal.ofReal_ne_top hM
      _ = ENNReal.ofReal (x * t) * vecKL (empVec (fun y : S ↦
            ∑ j ∈ range m, if X j ω = (y : ℝ) then 1 else 0) m) pr.1 +
              ENNReal.ofReal (β * t) * vecKL r' pr.2 := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ht.le,
          ← ENNReal.ofReal_mul ht.le, mul_comm t, mul_comm t]
      _ ≤ _ := by
        gcongr
        · exact (ENNReal.ofReal_le_ofReal hmx).trans_eq (ENNReal.ofReal_natCast m)
        · exact (ENNReal.ofReal_le_ofReal hβ).trans_eq (ENNReal.ofReal_natCast n)
    · -- Pinsker: far from `p` in `ℓ¹` gives a divergence at least `ϱ² / 2`
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_sq_sum_abs_sub_div_two_le_vecKL hr hp)
      have := pow_le_pow_left₀ hϱ.le (hrA hr) 2
      linarith
  -- the sizes with `m < x t` are at most `x t + 1`
  have hcount : (#((range T).filter fun m : ℕ ↦ (m : ℝ) < x * t) : ℝ≥0∞) ≤
      ENNReal.ofReal (x * t) + 1 := by
    rcases lt_or_ge (x * t) 0 with hneg | hxt
    · have : (range T).filter (fun m : ℕ ↦ (m : ℝ) < x * t) = ∅ :=
        filter_false_of_mem fun m _ ↦ not_lt.2 (hneg.le.trans (Nat.cast_nonneg m))
      rw [this, card_empty, Nat.cast_zero]
      exact zero_le
    have hsub : (range T).filter (fun m : ℕ ↦ (m : ℝ) < x * t) ⊆ range (⌊x * t⌋₊ + 1) := by
      intro m hmem
      rw [mem_range, Nat.lt_add_one_iff]
      exact Nat.le_floor (mem_filter.1 hmem).2.le
    calc (#((range T).filter fun m : ℕ ↦ (m : ℝ) < x * t) : ℝ≥0∞)
    _ ≤ ((⌊x * t⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    _ = ENNReal.ofReal (⌊x * t⌋₊ : ℝ) + 1 := by
      rw [ENNReal.ofReal_natCast]
      push_cast
      rfl
    _ ≤ ENNReal.ofReal (x * t) + 1 := by
      gcongr
      exact Nat.floor_le hxt
  calc _
  _ ≤ ∑ m ∈ range T, ((if (m : ℝ) < x * t then 1 else 0) +
        ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2))))) :=
    sum_le_sum fun m _ ↦ hm m
  _ = (#((range T).filter fun m : ℕ ↦ (m : ℝ) < x * t) : ℝ≥0∞) + ∑ m ∈ range T,
        ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) := by
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_one]
  _ ≤ _ := add_le_add hcount (_root_.sum_le_tsum _)

end Steps

/-- **One horizon** [INC-P002, proof of lem:sub-constant, Steps 3–4]. On the law of the game with
sizes `n`, let `B_T` count the rounds `t ∈ [K, T)` at which `a` is pulled with `U_a(t) ≥ ℓ₀`, and
let `ℓ < ℓ₀`. Assume the margin of Step 1 at the level `ℓ` on the `ℓ¹` balls of radius `ϱ` around
`ν_a` and `ν'_a`, `β w ≤ N'_a`, `δ_T ≤ w M`, and a bound `H` on the expected `B^0_T` at the level
`ℓ` (lem:sub-kl). Then `E B_T ≤ x w + 1 + C + H P(E'^c)`, with `P(E'^c)` bounded by
`(N'_a + 1)^|S| e^{-N'_a ϱ² / 2}`: source by source, the reduction (lem:sub-reduction, at the
strict level `ℓ`) and Steps 2–3 (`sum_measure_exists_altPairs_le`) when the source law of `a` is in
the ball (the event `E'`), the bound `H` otherwise. -/
lemma lintegral_card_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset ℝ} {𝓕 : Set (S → ℝ)} {L : α → ℝ}
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    (a : α) {ℓ₀ ℓ x β ϱ w : ℝ} (hℓ : ℓ < ℓ₀) {M H : ℝ≥0∞} (n : α → ℕ) (T : ℕ)
    (hball : ∀ r ∈ probVecs S, ∑ y, |r y - lawVec S (ν a) y| < ϱ → ∀ r' ∈ probVecs S,
      ∑ y, |r' y - lawVec S (ν' a) y| < ϱ → ∀ pr ∈ altPairs 𝓕 (L a) ℓ,
        M < ENNReal.ofReal x * vecKL r pr.1 + ENNReal.ofReal β * vecKL r' pr.2)
    (hϱ : 0 < ϱ) (hw : 0 < w) (hβ : β * w ≤ n a)
    (hu : ENNReal.ofReal (explorationRate T) ≤ ENNReal.ofReal w * M)
    (hH : ∑ m ∈ range T, Bandits.streamMeasure ν {z | (m : ℝ≥0∞) * vecKs S
      (empVec (fun y : S ↦ ∑ j ∈ range m, if z j a = (y : ℝ) then 1 else 0) m) ℓ ≤
        ENNReal.ofReal (explorationRate T)} ≤ H) :
    ∫⁻ z, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (z.2 t).1 = a ∧
        (ℓ₀ : EReal) ≤ statIndex 𝓕 L t (lawStat S t (z.1, Fin.take t t.isLt.le z.2)) a).card : ℝ≥0∞)
      ∂(gameMeasure ν' (constSize n) ν (klucbLawTransfer 𝓕 L) T) ≤
    ENNReal.ofReal (x * w) + 1 +
      ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2)))) +
    H * ((n a + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(n a * (ϱ ^ 2 / 2))))) := by
  obtain ⟨hνm, hνS⟩ := hν
  obtain ⟨hν'm, hν'S⟩ := hν'
  set p' := lawVec S (ν' a) with hp'_def
  have hp' : p' ∈ probVecs S := lawVec_mem_probVecs (hν'S a)
  set G₀ : ℝ≥0∞ := ENNReal.ofReal (x * w) + 1 +
    ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2))))
    with hG₀
  -- the source law of `a` and the event `E'^c` that it is far from `ν'_a`
  set r' : SourceSpace α → S → ℝ := fun ω ↦
    empVec (fun y : S ↦ ∑ j ∈ range (n a), if ω.2 a j = (y : ℝ) then 1 else 0) (n a) with hr'
  set B : Set (SourceSpace α) := {ω | r' ω ∈ {r | r ∈ probVecs S → ϱ ≤ ∑ y, |r y - p' y|}}
    with hB_def
  -- the events `B_T` counts, on the law of the game
  set G : Fin T → Set (Source α × (Fin T → α × ℝ)) := fun t ↦ {z | Fintype.card α ≤ (t : ℕ) ∧
    (z.2 t).1 = a ∧ (ℓ₀ : EReal) ≤ statIndex 𝓕 L t (lawStat S t (z.1, Fin.take t t.isLt.le z.2)) a}
    with hG_def
  have hGm (t : Fin T) : MeasurableSet (G t) := by
    let f : Source α × (Fin T → α × ℝ) → (α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ) :=
      fun z ↦ lawStat S t (z.1, Fin.take t t.isLt.le z.2)
    have hf : Measurable f := (measurable_lawStat S t).comp (measurable_fst.prodMk
      ((Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE t.isLt.le j)).comp
        measurable_snd))
    have h1 := (Set.to_countable {v | Fintype.card α ≤ (t : ℕ) ∧
      (ℓ₀ : EReal) ≤ statIndex 𝓕 L t v a}).measurableSet.preimage hf
    have h2 : MeasurableSet {z : Source α × (Fin T → α × ℝ) | (z.2 t).1 = a} :=
      (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
        (measurableSet_singleton a)
    convert h1.inter h2 using 1
    ext z
    simp only [hG_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, f]
    tauto
  set F : Source α × (Fin T → α × ℝ) → ℝ≥0∞ := fun z ↦ ∑ t : Fin T,
    (G t).indicator (1 : Source α × (Fin T → α × ℝ) → ℝ≥0∞) z with hF_def
  have hcard (z : Source α × (Fin T → α × ℝ)) :
      ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (z.2 t).1 = a ∧
        (ℓ₀ : EReal) ≤ statIndex 𝓕 L t (lawStat S t (z.1, Fin.take t t.isLt.le z.2)) a).card :
          ℝ≥0∞) = F z := by
    rw [hF_def, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [Set.indicator_apply, hG_def, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun t _ ↦ measurable_one.indicator (hGm t)
  -- the bound at a source sample
  have hpt (ω : SourceSpace α) : ∫⁻ h, F (sourceData (constSize n) ω, h)
      ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T (sourceData (constSize n) ω)) ≤
        G₀ + B.indicator (fun _ ↦ H) ω := by
    set s := sourceData (constSize n) ω with hs
    obtain ⟨alg, halg⟩ := exists_algorithm_section (klucbLawTransfer 𝓕 L) s
    have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
    set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω' | IT.action t ω' = a ∧
      (ℓ₀ : EReal) ≤ statIndex 𝓕 L t (lawStat S t
        (s, histPairs (history IT.obs IT.action IT.feedback t ω'))) a} with hE
    have hEm (t : ℕ) : MeasurableSet (E t) :=
      ((IT.measurable_action t) (measurableSet_singleton a)).inter
        (measurableSet_le measurable_const (measurable_statIndex_history hseq t a))
    have hsum (ω' : ℕ → Round Unit α ℝ) : F (s, histPairs (IT.hist T ω')) =
        ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' := by
      calc F (s, histPairs (IT.hist T ω'))
      _ = ∑ t : Fin T, (fun m : ℕ ↦ if Fintype.card α ≤ m then (E m).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' else 0) t := by
        refine sum_congr rfl fun t _ ↦ ?_
        by_cases htK : Fintype.card α ≤ (t : ℕ)
        · simp only [htK, ite_true, Set.indicator_apply, hG_def, hE, Set.mem_ofPred_eq, true_and]
          rfl
        · simp [htK, hG_def]
      _ = ∑ m ∈ range T, if Fintype.card α ≤ m then (E m).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' else 0 :=
        Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ if Fintype.card α ≤ m then (E m).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' else 0) T
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext m
        simp only [mem_filter, mem_range, mem_Ico]
        omega
    have hQ : Measurable fun ω' : ℕ → Round Unit α ℝ ↦ histPairs (IT.hist T ω') :=
      (measurable_histPairs T).comp (IT.measurable_hist T)
    rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg T,
      lintegral_map (f := fun h ↦ F (s, h)) (hFm.comp measurable_prodMk_left) hQ]
    simp_rw [hsum]
    rw [lintegral_finsetSum _ fun t _ ↦ measurable_one.indicator (hEm t)]
    simp only [lintegral_indicator_one (hEm _)]
    -- the strict level `ℓ < ℓ₀` of the library's reduction
    refine (sum_le_sum fun t _ ↦ measure_mono (t := {ω' | IT.action t ω' = a ∧
      (ℓ : EReal) < statIndex 𝓕 L t (lawStat S t
        (s, histPairs (history IT.obs IT.action IT.feedback t ω'))) a})
      fun ω' (hω' : ω' ∈ E t) ↦ ⟨hω'.1, (EReal.coe_lt_coe_iff.2 hℓ).trans_le hω'.2⟩).trans ?_
    by_cases hBω : ω ∈ B
    · -- the source of `a` is far from `ν'_a`: lem:sub-kl
      rw [Set.indicator_of_mem hBω]
      exact (sum_measure_action_eq_and_lt_statIndex_le_vecKs (𝓕 := 𝓕) (L := L) (s := s) hseq a ℓ
        T).trans (hH.trans le_add_self)
    · -- the source of `a` is near `ν'_a`: Steps 2–3
      rw [Set.indicator_of_notMem hBω, add_zero]
      have hgood : r' ω ∈ probVecs S ∧ ∑ y, |r' ω y - p' y| < ϱ := by
        simp only [hB_def, Set.mem_ofPred_eq, not_imp, not_le] at hBω
        exact hBω
      have hsrcvec : (fun z : S ↦ ∑ j ∈ range (s.1 a), if s.2 a j = (z : ℝ) then 1 else 0) =
          fun z : S ↦ ∑ j ∈ range (n a), if ω.2 a j = (z : ℝ) then 1 else 0 := by
        funext z
        refine sum_congr rfl fun j hj ↦ ?_
        simp [hs, sourceData_constSize, mem_range.1 hj]
      refine (sum_measure_action_eq_and_lt_statIndex_le (𝓕 := 𝓕) (L := L) (s := s) hseq a ℓ
        T).trans ?_
      rw [hsrcvec]
      exact sum_measure_exists_altPairs_le (μ := Bandits.streamMeasure ν) (P := ν a)
        (X := fun j z ↦ z j a) (hνS a) (fun j ↦ by fun_prop)
        (fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j a).map_eq)
        (Bandits.iIndepFun_eval_streamMeasure'' ν a)
        (fun r hr hd pr hpr ↦ hball r hr hd (r' ω) hgood.1 hgood.2 pr hpr) hϱ hw hβ hu T
  -- integrate over the source space
  calc ∫⁻ z, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (z.2 t).1 = a ∧
        (ℓ₀ : EReal) ≤ statIndex 𝓕 L t (lawStat S t (z.1, Fin.take t t.isLt.le z.2)) a).card : ℝ≥0∞)
      ∂(gameMeasure ν' (constSize n) ν (klucbLawTransfer 𝓕 L) T)
  _ = ∫⁻ s, ∫⁻ h, F (s, h)
        ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T s) ∂(sourceLaw ν' (constSize n)) := by
    simp_rw [hcard]
    rw [gameMeasure, Measure.lintegral_compProd hFm]
  _ ≤ ∫⁻ ω, ∫⁻ h, F (sourceData (constSize n) ω, h)
        ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T (sourceData (constSize n) ω))
          ∂(sourceMeasure ν') :=
    lintegral_map_le _ (measurable_sourceData measurable_const).aemeasurable
  _ ≤ ∫⁻ ω, (G₀ + B.indicator (fun _ ↦ H) ω) ∂(sourceMeasure ν') := lintegral_mono hpt
  _ ≤ G₀ + H * sourceMeasure ν' B := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    gcongr
    exact lintegral_indicator_const_le B H
  _ ≤ _ := by
    gcongr
    refine measure_empVec_mem_le (μ := sourceMeasure ν') (P := ν' a) (hν'S a)
      (X := fun j ω ↦ ω.2 a j) (fun j ↦ by fun_prop) (fun j ↦ map_eval_sourceMeasure ν' a j)
      (iIndepFun_stack_sourceMeasure ν' a) (n a) (K := ϱ ^ 2 / 2) fun r hrA hr ↦ ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_sq_sum_abs_sub_div_two_le_vecKL hr hp')
    have := pow_le_pow_left₀ hϱ.le (hrA hr) 2
    linarith

/-- [INC-P002, Lemma `lem:sub-constant`] If `μ⋆ < x_max` and `N'_a(T) / log T → c_a > 0`, then for
every `γ > 0` some `ϱ₀ > 0` gives `E B_T ≤ (D_a(c_a) + γ) log T + o(log T)` for every admissible
`ε < ϱ₀`. The paper's argument: Step 1 (`exists_lt_mul_vecKL_add_mul_vecKL`) from the margin
`J_a(D + γ, c) ≥ 1 + γ 𝒦₀` of lem:D (b) (`constant_sup`), giving `ϱ`, and `ϱ₀ = min (ϱ, Δ_a)`; for a
given `ε`, the level `μ⋆ - ε'` with `ε < ε' < ϱ₀` (the library's reduction is for a strict level);
then `lintegral_card_le` at each horizon, with lem:sub-kl (`exists_sum_measure_mul_vecKs_le`) on
the bad source samples, whose probability `(N'_a + 1)^|S| e^{-N'_a ϱ² / 2}` tends to `0` since
`N'_a(T) → ∞`. The optimal arm `i` is not used (`nolint unusedArguments`: the signature is fixed by
the frozen statement). -/
@[nolint unusedArguments]
theorem sub_constant
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) (hSne : S.Nonempty)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (_hi : (ν i)[id] = bestMean ν)
    (_hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) {c : ℝ} (hc : 0 < c)
    (hN' : Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε < bestMean ν - (ν a)[id] → ε < ϱ₀ →
      limsup (fun T : ℕ ↦
          (∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
              ((bestMean ν - ε : ℝ) : EReal) ≤
                statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) a).card : ℝ≥0∞)
            ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
          ENNReal.ofReal (Real.log T)) atTop ≤
        ENNReal.ofReal (armConstant 𝓕 L ν ν' a c + γ) := by
  have := hν.1
  have := hν'.1
  set p := lawVec S (ν a) with hp_def
  set p' := lawVec S (ν' a) with hp'_def
  have hp : p ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  have hp' : p' ∈ probVecs S := lawVec_mem_probVecs (hν'.2 a)
  set D := armConstant 𝓕 L ν ν' a c with hD_def
  have hD0 : 0 ≤ D := Real.sInf_nonneg fun y hy ↦ hy.1.le
  set xD := D + γ with hxD_def
  have hxD : 0 < xD := by positivity
  -- the margin of lem:D (b), and a real level `M > 1` below it
  have hK0 := vecKs_lawVec_pos hS hν ha
  have hJ := (constant_sup hK hS hS2 hSne hL hν hν' ha hmax h𝓕 hc.le).2.2.2 γ hγ
  have h1 : (1 : ℝ≥0∞) < 1 + ENNReal.ofReal γ * vecKs S p (bestMean ν) :=
    ENNReal.lt_add_right ENNReal.one_ne_top (mul_ne_zero (ENNReal.ofReal_pos.2 hγ).ne' hK0.ne')
  obtain ⟨M, -, hM1, hM2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h1
  have hM : 1 < M := ENNReal.one_lt_ofReal.1 hM1
  -- Step 1
  obtain ⟨ϱ, hϱ, hball⟩ :=
    exists_lt_mul_vecKL_add_mul_vecKL hS hS2 h𝓕 hp hp' hxD.le hc (hM2.trans_le hJ)
  have hgap : 0 < bestMean ν - (ν a)[id] := sub_pos.2 ha
  refine ⟨min ϱ (bestMean ν - (ν a)[id]), lt_min hϱ hgap, fun ε hε hε1 hεa hερ ↦ ?_⟩
  have hϱ₁ := min_le_left ϱ (bestMean ν - (ν a)[id])
  have hϱ₂ := min_le_right ϱ (bestMean ν - (ν a)[id])
  -- the strict level `ℓ = μ⋆ - ε'`, `ε < ε' < ϱ₀`
  set ε' := (ε + min ϱ (bestMean ν - (ν a)[id])) / 2 with hε'_def
  set ℓ := bestMean ν - ε' with hℓ_def
  have hmean : vecMean p = (ν a)[id] := (integral_id_eq_vecMean (hν.2 a)).symm
  have hpℓ : vecMean p < ℓ := by rw [hmean]; linarith
  -- lem:sub-kl at the level `ℓ`
  obtain ⟨x₀, -, hx₀0, hx₀K⟩ := ENNReal.lt_iff_exists_real_btwn.1 (vecKs_pos hS hp hpℓ)
  have hx₀ : 0 < x₀ := ENNReal.ofReal_pos.1 hx₀0
  obtain ⟨ϱ₃, hϱ₃, hsubkl⟩ := exists_sum_measure_mul_vecKs_le (μ := Bandits.streamMeasure ν)
    (P := ν a) (X := fun j z ↦ z j a) (hν.2 a) (fun j ↦ by fun_prop)
    (fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j a).map_eq)
    (Bandits.iIndepFun_eval_streamMeasure'' ν a) hx₀ hx₀K
  set C₁ := ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * (ϱ ^ 2 / 2))))
    with hC₁_def
  set C₃ := ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
    ENNReal.ofReal (Real.exp (-(m * (ϱ₃ ^ 2 / 2)))) with hC₃_def
  have hC₁ : C₁ ≠ ∞ := tsum_add_one_pow_mul_exp_neg_ne_top _ (by positivity)
  have hC₃ : C₃ ≠ ∞ := tsum_add_one_pow_mul_exp_neg_ne_top _ (by positivity)
  -- the probability of the bad source samples, and the bound divided by `log T`
  set π : ℕ → ℝ := fun T ↦ ((N' T a : ℝ) + 1) ^ S.card * Real.exp (-(N' T a * (ϱ ^ 2 / 2)))
    with hπ_def
  set g : ℕ → ℝ := fun T ↦ xD + (1 + C₁.toReal) / Real.log T +
    π T * (explorationRate T / Real.log T / x₀ + (1 + C₃.toReal) / Real.log T) with hg_def
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `N'_a(T) → ∞`, so the bad source samples are rare
  have hNat : Tendsto (fun T ↦ N' T a) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((hN'.pos_mul_atTop hc hlog).congr' ?_)
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    field_simp
  have hπ : Tendsto π atTop (𝓝 0) := by
    have hsum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ S.card * Real.exp (-(m * (ϱ ^ 2 / 2))) := by
      have h := (summable_nat_add_iff 1).2
        (Real.summable_pow_mul_exp_neg_nat_mul S.card (by positivity : 0 < ϱ ^ 2 / 2))
      refine (h.mul_left (Real.exp (ϱ ^ 2 / 2))).congr fun m ↦ ?_
      push_cast
      rw [show -(ϱ ^ 2 / 2) * ((m : ℝ) + 1) = -(m * (ϱ ^ 2 / 2)) + -(ϱ ^ 2 / 2) by ring,
        Real.exp_add, Real.exp_neg (ϱ ^ 2 / 2)]
      field_simp
    exact hsum.tendsto_atTop_zero.comp hNat
  have hg : Tendsto g atTop (𝓝 xD) := by
    have h0 : Tendsto (fun T : ℕ ↦ (1 + C₁.toReal) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h3 : Tendsto (fun T : ℕ ↦ (1 + C₃.toReal) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h := ((tendsto_const_nhds (x := xD)).add h0).add
      (hπ.mul ((tendsto_explorationRate_div_log.div_const x₀).add h3))
    simpa using h
  -- the bound at each large horizon
  have hbound : ∀ᶠ T : ℕ in atTop,
      (∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
          ((bestMean ν - ε : ℝ) : EReal) ≤
            statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) a).card : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T) ≤ ENNReal.ofReal (g T) := by
    have hβev : ∀ᶠ T : ℕ in atTop, c - ϱ < (N' T a : ℝ) / Real.log T :=
      hN'.eventually (lt_mem_nhds (by linarith))
    have hδev : ∀ᶠ T : ℕ in atTop, explorationRate T / Real.log T < M :=
      tendsto_explorationRate_div_log.eventually (gt_mem_nhds hM)
    filter_upwards [hβev, hδev, eventually_ge_atTop 3] with T hβT hδT hT
    have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hδ0 : 0 ≤ explorationRate T := by
      have hm : (3 : ℝ) ≤ max (T : ℝ) 3 := le_max_right _ _
      have hl : 1 ≤ Real.log (max (T : ℝ) 3) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        linarith [Real.exp_one_lt_d9]
      rw [explorationRate]
      linarith [Real.log_nonneg hl]
    have hu : ENNReal.ofReal (explorationRate T) ≤
        ENNReal.ofReal (Real.log T) * ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hlogT.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_lt_iff₀ hlogT] at hδT
      linarith
    have hone := lintegral_card_le (𝓕 := 𝓕) (L := L) hν hν' a (ℓ₀ := bestMean ν - ε) (ℓ := ℓ)
      (by linarith) (x := xD) (β := N' T a / Real.log T) (ϱ := ϱ) (w := Real.log T)
      (M := ENNReal.ofReal M) (H := ENNReal.ofReal (explorationRate T / x₀) + 1 + C₃) (N' T) T
      (fun r hr hd r' hr' hd' pr hpr ↦ hball r hr r' hr' hd hd' _ hβT ℓ (by linarith) pr hpr)
      hϱ hlogT (by rw [div_mul_cancel₀ _ hlogT.ne']) hu (hsubkl T hδ0)
    refine ENNReal.div_le_of_le_mul (hone.trans_eq ?_)
    have hπT : ENNReal.ofReal (π T) = ((N' T a : ℝ≥0∞) + 1) ^ S.card *
        ENNReal.ofReal (Real.exp (-(N' T a * (ϱ ^ 2 / 2)))) := by
      rw [hπ_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hgT : g T * Real.log T = xD * Real.log T + (1 + C₁.toReal) +
        π T * (explorationRate T / x₀ + 1 + C₃.toReal) := by
      rw [hg_def]
      field_simp
      ring
    have e1 : ENNReal.ofReal (1 + C₁.toReal) = 1 + C₁ := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hC₁]
    have hδx : 0 ≤ explorationRate T / x₀ := div_nonneg hδ0 hx₀.le
    have e3 : ENNReal.ofReal (explorationRate T / x₀ + 1 + C₃.toReal) =
        ENNReal.ofReal (explorationRate T / x₀) + 1 + C₃ := by
      rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
        ENNReal.ofReal_add hδx zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_toReal hC₃]
    have hπ0 : 0 ≤ π T := by positivity
    have e2 : ENNReal.ofReal (π T * (explorationRate T / x₀ + 1 + C₃.toReal)) =
        (ENNReal.ofReal (explorationRate T / x₀) + 1 + C₃) *
          (((N' T a : ℝ≥0∞) + 1) ^ S.card *
            ENNReal.ofReal (Real.exp (-(N' T a * (ϱ ^ 2 / 2))))) := by
      rw [ENNReal.ofReal_mul hπ0, e3, hπT, mul_comm]
    have hxl : 0 ≤ xD * Real.log T := by positivity
    rw [← ENNReal.ofReal_mul' hlogT.le, hgT,
      ENNReal.ofReal_add (add_nonneg hxl (by positivity)) (by positivity),
      ENNReal.ofReal_add hxl (by positivity), e1, e2, add_assoc (ENNReal.ofReal _) 1 C₁]
  rw [← (ENNReal.tendsto_ofReal hg).limsup_eq]
  exact limsup_le_limsup hbound

end Incognita.P002
