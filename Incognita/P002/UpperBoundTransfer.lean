/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.SubConstant
public import Incognita.P002.Decomposition
public import Incognita.P002.OptimalArm
public import Incognita.P002.SourceMoment
public import Incognita.P002.Optimal
public import Incognita.P002.LowerBound

/-! # P002: the upper bound of KL-UCB-`d`-Transfer, second part

Proof of [INC-P002, thm:main (ii)] (`upper_bound_transfer`), as in the paper. If `c_a = 0` or
`μ⋆ = x_max`, then `D_a(c_a) ≥ 1/K_S(ν_a, μ⋆)` (`J(x, 0) = x K_S`, `programme_zero`; at
`μ⋆ = x_max`, `K_S = ∞` by lem:D, `constant_degenerate`), and thm:main (i) gives (ii). Otherwise,
for every `γ > 0`, the decomposition (lem:decomposition) at the admissible
`ε = min (ϱ₀, 1, Δ_a) / 2` of lem:sub-constant, the bound `E A_T = O(log log T)` of
lem:optimal-arm and `E B_T ≤ (D_a(c_a) + γ) log T + o(log T)` of lem:sub-constant give
`limsup E N_a(T) / log T ≤ D_a(c_a) + γ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

/-- The counts of rounds of the game defined through the statistics read by the index and the
action of the round are measurable. -/
lemma measurable_card_filter_lawStat {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset ℝ} {T : ℕ}
    (P : Fin T → (α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ) → α → Prop)
    [∀ t z k, Decidable (P t z k)] :
    Measurable fun x : Source α × (Fin T → α × ℝ) ↦
      ((Finset.univ.filter fun t : Fin T ↦
        P t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) (x.2 t).1).card : ℝ≥0∞) := by
  simp_rw [card_filter, Nat.cast_sum]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hf : Measurable fun x : Source α × (Fin T → α × ℝ) ↦
      (lawStat S t (x.1, Fin.take t t.isLt.le x.2), (x.2 t).1) :=
    ((measurable_lawStat S t).comp (measurable_fst.prodMk
      ((Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE t.isLt.le j)).comp
        measurable_snd))).prodMk (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
  exact (measurable_of_countable (fun w : ((α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) × α ↦
    (((if P t w.1 w.2 then 1 else 0 : ℕ)) : ℝ≥0∞))).comp hf

/-- Without source data, or when `μ⋆ = x_max`, the constant is at least `1 / K_S(ν_a, μ⋆)`
[INC-P002, proof of thm:main (ii), first cases]: `J(x, 0) = x K_S` (`programme_zero`), so
`D_a(0) = 1 / K_S` (lem:criterion-point, `driftConstant_lt_iff_one_lt_programme`); at
`μ⋆ = x_max`, `J(1, 0) = ∞` (lem:D, `constant_degenerate`), so `K_S = ∞`. -/
lemma inv_vecKs_le_armConstant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    (hS2 : 2 ≤ S.card) (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν) {c : ℝ} (hc : 0 ≤ c)
    (hcase : c = 0 ∨ ¬ bestMean ν < S.max' hSne) :
    (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ ≤ ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) := by
  have := hν.1
  have hK0 := vecKs_lawVec_pos hS hν ha
  rcases hcase with rfl | hmax
  · -- `D(0) ≥ 1 / K_S`
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · exact zero_le
    have hx₀ : 0 < (r : ℝ) := lt_of_le_of_ne r.property (Ne.symm (by exact_mod_cast hr0))
    rw [← ENNReal.ofReal_coe_nnreal] at hr ⊢
    have hlt : ENNReal.ofReal r * vecKs S (lawVec S (ν a)) (bestMean ν) < 1 :=
      ENNReal.mul_lt_of_lt_div (by rwa [← one_div] at hr)
    rw [← programme_zero (𝓕 := 𝓕) (hL a).le _ (lawVec S (ν' a)) _ hx₀] at hlt
    refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hD ↦ ?_)
    exact (not_lt.2 hlt.le) ((driftConstant_lt_iff_one_lt_programme hK0 hx₀ le_rfl).1 hD)
  · -- `μ⋆ = x_max`: `K_S = ∞`
    have hle : bestMean ν ≤ S.max' hSne := ciSup_le fun k ↦ by
      rw [integral_id_eq_vecMean (hν.2 k)]
      exact vecMean_le_of_le (fun y hy ↦ S.le_max' y hy) (lawVec_mem_probVecs (hν.2 k))
    have heq : bestMean ν = S.max' hSne := le_antisymm hle (not_lt.1 hmax)
    have hdeg := (constant_degenerate hK hS hS2 hSne hL hν hν' ha heq h𝓕 le_rfl).2.1 1 one_pos
    rw [programme_zero (hL a).le _ _ _ one_pos, ENNReal.ofReal_one, one_mul] at hdeg
    rw [hdeg, ENNReal.inv_top]
    exact zero_le

/-- [INC-P002, thm:main (ii)] If `N'_a(T) / log T → c`, KL-UCB-`d`-Transfer pulls the suboptimal
arm `a` at most `(D_a(c) + o(1)) log T` times in expectation. When `c = 0` or `μ⋆ = x_max`, from
thm:main (i) (`upper_bound_klucb`) and `inv_vecKs_le_armConstant`; otherwise, for every `γ > 0`,
the decomposition (`decomposition`, lem:decomposition) at `ε = min (ϱ₀, 1, Δ_a) / 2`, with
`E A_T ≤ C₁ (1 + C₂ (1 + log log T))` (`optimal_arm`, lem:optimal-arm; `C₁ < ∞` by
`source_moment`) and lem:sub-constant (`sub_constant`) for `B_T`. -/
theorem upper_bound_transfer {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    (hopt : ∃ i, (ν i)[id] = bestMean ν ∧ ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν) {c : ℝ}
    (hc : Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c)) :
    limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν
          (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T)) atTop ≤
      ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) := by
  classical
  obtain ⟨i, hi, hdi⟩ := hopt
  have := hν.1
  have := hν'.1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hc0 : 0 ≤ c := ge_of_tendsto' hc fun T ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  by_cases hcase : c = 0 ∨ ¬ bestMean ν < S.max' hSne
  · exact (upper_bound_klucb hK hS hS2 h𝓕 hL hν hν' ⟨i, hi, hdi⟩ N' ha).trans
      (inv_vecKs_le_armConstant hK hS hS2 hSne h𝓕 hL hν hν' ha hc0 hcase)
  push Not at hcase
  obtain ⟨hc0', hmax⟩ := hcase
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc0')
  set D := armConstant 𝓕 L ν ν' a c with hD_def
  have hD0 : 0 ≤ D := Real.sInf_nonneg fun y hy ↦ hy.1.le
  -- `C₁ < ∞` (lem:source)
  have hη0 : 0 < min 1 (L i - ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i))) :=
    lt_min one_pos (sub_pos.2 hdi)
  have hC₁ := (source_moment hS hS2 h𝓕 (μ := sourceMeasure ν') (P := ν' i) (hν'.2 i)
    (X := fun j ω ↦ ω.2 i j) (fun j ↦ by fun_prop) (fun j ↦ map_eval_sourceMeasure ν' i j)
    (iIndepFun_stack_sourceMeasure ν' i) hη0 (min_le_left _ _) 0).2.2
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- for every `γ > 0`, the bound `D + γ`
  have key (γ : ℝ) (hγ : 0 < γ) : limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T)) atTop ≤ ENNReal.ofReal (D + γ) := by
    obtain ⟨ϱ₀, hϱ₀, hsub⟩ :=
      sub_constant hK hS hS2 hSne h𝓕 hL hν hν' hi hdi N' ha hmax hcpos hc hγ
    have hgap : 0 < bestMean ν - (ν a)[id] := sub_pos.2 ha
    have hm := min_le_left ϱ₀ (min 1 (bestMean ν - (ν a)[id]))
    have hm1 := min_le_left 1 (bestMean ν - (ν a)[id])
    have hm2 := min_le_right 1 (bestMean ν - (ν a)[id])
    have hm3 := min_le_right ϱ₀ (min 1 (bestMean ν - (ν a)[id]))
    have hmpos : 0 < min ϱ₀ (min 1 (bestMean ν - (ν a)[id])) :=
      lt_min hϱ₀ (lt_min one_pos hgap)
    set ε := min ϱ₀ (min 1 (bestMean ν - (ν a)[id])) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hε1 : ε ≤ 1 := by linarith
    have hεa : ε < bestMean ν - (ν a)[id] := by linarith
    have hB := hsub ε hε hε1 hεa (by linarith)
    obtain ⟨hC₂, hA⟩ := optimal_arm hK hS hS2 h𝓕 hL hν hν' hi hdi ha hε hε1 hεa
    obtain ⟨C₁, C₂, hC₁', hC₂', hA'⟩ : ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ∞ ∧ C₂ ≠ ∞ ∧ ∀ T : ℕ, 3 ≤ T →
        ∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i <
            ((bestMean ν - ε : ℝ) : EReal)).card : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T) ≤
        C₁ * (1 + C₂ * (1 + ENNReal.ofReal (Real.log (Real.log T)))) :=
      ⟨_, _, hC₁.ne, hC₂.ne, fun T hT ↦ hA N' T hT⟩
    -- the decomposition in expectation, divided by `log T`
    set u : ℕ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal
      ((1 + C₁.toReal * (1 + C₂.toReal * (1 + Real.log (Real.log T)))) / Real.log T) with hu_def
    set v : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦
        Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧ ((bestMean ν - ε : ℝ) : EReal) ≤
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) a).card : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
          ENNReal.ofReal (Real.log T) with hv_def
    have hev : ∀ᶠ T : ℕ in atTop, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
          ENNReal.ofReal (Real.log T) ≤ (u + v) T := by
      filter_upwards [eventually_ge_atTop (max (Fintype.card α) 3)] with T hT
      have hTK : Fintype.card α ≤ T := le_of_max_le_left hT
      have hT3 : 3 ≤ T := le_of_max_le_right hT
      have hlogT : 1 ≤ Real.log T := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT3
        linarith [Real.exp_one_lt_d9]
      have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlogT
      have hdec := decomposition hK hS hS2 h𝓕 hL hν hν' hi hdi N' ha hε hε1 hεa T hTK
      have hAm : Measurable fun x : Source α × (Fin T → α × ℝ) ↦
          ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
            statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i <
              ((bestMean ν - ε : ℝ) : EReal)).card : ℝ≥0∞) :=
        measurable_card_filter_lawStat (S := S) (T := T) fun t z _ ↦
          Fintype.card α ≤ (t : ℕ) ∧ statIndex 𝓕 L t z i < ((bestMean ν - ε : ℝ) : EReal)
      -- `E N_a(T) ≤ 1 + E A_T + E B_T`
      have hint := lintegral_mono_ae (μ := gameMeasure ν' (constSize (N' T)) ν
        (klucbLawTransfer 𝓕 L) T) (hdec.mono fun x hx ↦ (by exact_mod_cast hx :
          (onlineCount a x.2 : ℝ≥0∞) ≤ ((1 +
            (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
              statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i <
                ((bestMean ν - ε : ℝ) : EReal)).card +
            (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
              ((bestMean ν - ε : ℝ) : EReal) ≤
                statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) a).card : ℕ) :
                  ℝ≥0∞)))
      simp only [Nat.cast_add, Nat.cast_one] at hint
      rw [lintegral_add_left (hAm.const_add 1), lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one] at hint
      -- the optimal-arm term, as a real number
      have hAr : 1 + C₁ * (1 + C₂ * (1 + ENNReal.ofReal (Real.log (Real.log T)))) =
          ENNReal.ofReal (1 + C₁.toReal * (1 + C₂.toReal * (1 + Real.log (Real.log T)))) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC₁',
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC₂',
          ENNReal.ofReal_add zero_le_one hll, ENNReal.ofReal_one]
      have hlogpos : 0 < Real.log T := by linarith
      refine (ENNReal.div_le_div_right (hint.trans
        (add_le_add (add_le_add le_rfl (hA' T hT3)) le_rfl)) _).trans_eq ?_
      rw [ENNReal.add_div, hAr, ← ENNReal.ofReal_div_of_pos hlogpos]
      rfl
    -- the optimal-arm term is `o(log T)`
    have hu : Tendsto u atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℕ ↦ (1 + C₁.toReal + C₁.toReal * C₂.toReal) / Real.log T +
          C₁.toReal * C₂.toReal * (Real.log (Real.log T) / Real.log T)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop hlog).add
          (tendsto_log_log_div_log.const_mul (C₁.toReal * C₂.toReal))
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (h0.congr fun T ↦ ?_)
      ring
    calc _ ≤ limsup (u + v) atTop := limsup_le_limsup hev
      _ = limsup v atTop := ENNReal.limsup_add_of_left_tendsto_zero hu v
      _ ≤ ENNReal.ofReal (D + γ) := hB
  -- let `γ → 0`
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨r, -, hDr, hrb⟩ := ENNReal.lt_iff_exists_real_btwn.1 hb
  have hr : D < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hDr).1
  refine (key (r - D) (sub_pos.2 hr)).trans ?_
  rw [add_sub_cancel]
  exact hrb.le

/-- [INC-P002, cor:optimal, claim 2] On `Θ`, with rates `c_k`, KL-UCB-`d`-Transfer pulls every
suboptimal arm `a` `(D_a(c_a) + o(1)) log T` times in expectation: the `liminf` from prop:lower
(`lower_bound`, with `c̄_a = c_a`, the learner being in `Cons(N')` by `optimal_isLawConsistent`),
the `limsup` from thm:main (ii) (`upper_bound_transfer`, with an optimal arm, which satisfies the
drift condition on `Θ`). -/
theorem optimal_tendsto_pulls {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k)))
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν
          (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (ENNReal.ofReal (armConstant 𝓕 L ν ν' a (c a)))) := by
  -- the lower bound, with `c̄_a = c_a`
  have hπ := optimal_isLawConsistent hK hS hS2 h𝓕 hL hνν' N' hc N'
  have hlim := limsup_div_log_eq_ofReal (hc a ha)
  have hc0 : 0 ≤ c a := ge_of_tendsto' (hc a ha) fun T ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  have hlow := lower_bound hK hS hS2 h𝓕 hL N' hπ hνν' ha
    (by rw [hlim]; exact ENNReal.ofReal_lt_top)
  rw [hlim, ENNReal.toReal_ofReal hc0] at hlow
  -- the upper bound, with an optimal arm
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
  have hup := upper_bound_transfer hK hS hS2 h𝓕 hL hνν'.1 hνν'.2.1 ⟨i, hi, hνν'.2.2 i⟩ N' ha
    (hc a ha)
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

/-- [INC-P002, cor:optimal, claim 3] On `Θ`, with rates `c_k`, the regret of KL-UCB-`d`-Transfer
is `(𝓡 + o(1)) log T`: the regret is `∑_k Δ_k E[N_k(T)]`, each suboptimal arm contributes
`Δ_a D_a(c_a)` (`optimal_tendsto_pulls`), each optimal arm has `Δ_k = 0`. -/
theorem optimal_tendsto_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) (N' : ℕ → α → ℕ) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    Tendsto (fun T : ℕ ↦ (∑ k, ENNReal.ofReal (Bandits.gap ν k) *
          ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞)
            ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (∑ a ∈ Finset.univ.filter (fun a ↦ (ν a)[id] < bestMean ν),
        ENNReal.ofReal (Bandits.gap ν a) *
          ENNReal.ofReal (armConstant 𝓕 L ν ν' a (c a)))) := by
  classical
  -- the regret divided by `log T`, arm by arm
  have heq (E : α → ℝ≥0∞) (l : ℝ≥0∞) : (∑ k, ENNReal.ofReal (Bandits.gap ν k) * E k) / l =
      ∑ k, ENNReal.ofReal (Bandits.gap ν k) * (E k / l) := by
    simp_rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [heq, Finset.sum_filter]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  split_ifs with hk
  · exact ENNReal.Tendsto.const_mul (optimal_tendsto_pulls hK hS hS2 h𝓕 hL hνν' N' hc hk)
      (Or.inr ENNReal.ofReal_ne_top)
  · -- an optimal arm has no gap
    have hgap : ENNReal.ofReal (Bandits.gap ν k) = 0 :=
      ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (not_lt.1 hk))
    refine tendsto_const_nhds.congr fun T ↦ ?_
    rw [hgap, zero_mul]

end Incognita.P002
