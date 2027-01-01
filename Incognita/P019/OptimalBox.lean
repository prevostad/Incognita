/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Relations
public import Incognita.P019.LowerBound
public import Incognita.P019.MainUpper

/-! # P019: the learners `Lift` with an optimal box

With an optimal box the constant `C_a` of the upper bounds is at most `1 / 𝒦_a`, the constant of the
lower bounds. The upper bounds hold on all the instances of the class, so the learners are
consistent at the batch ends and the lower bounds apply to them.

* `boxConstant_lt_top`: `C_a < ∞` for a logarithmic box.
* `isBigO_log_t_of_limsup_lt_top`, `isConsistentAtBatchEnds_of_limsup_lt_top`: on a grid with
  bounded ratios, a finite upper limit of `E[N_a(t_ℓ)] / log t_{ℓ+2}` gives logarithmic counts, and
  consistency if it holds for all the instances.
* `le_liminf_div_log_t`: the lower bound `x² / 𝒦_a` on a grid with limit `x`.
* `main_optimal_box`: the frozen statement of [INC-P019, Theorem `thm:main`(iii)].
* `price_upper`: the frozen statement of [INC-P019, Theorem `thm:price`(ii)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

/-- The rate of a logarithmic box is finite. -/
lemma boxRate_lt_top {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F) (hPQ : P[id] < Q[id]) :
    boxRate box P Q < ∞ := by
  obtain ⟨C, hC⟩ := (hbox P hP Q hQ hPQ).1
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_)
    (ENNReal.ofReal_lt_top (r := C))
  filter_upwards [eventually_ge_atTop 2] with T hT
  exact ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (Real.log_pos (by exact_mod_cast hT))).2 (hC T hT))

/-- The constant `C_a` of a logarithmic box is finite [INC-P019, after Definition `def:box`]. -/
lemma boxConstant_lt_top {F : Set (Measure ℝ)} {α : Type*} [Finite α] [MeasurableSpace α]
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hν : ν ∈ productClass fun _ ↦ F) {a : α} (ha : 0 < gap ν a) :
    boxConstant box ν a < ∞ := by
  have : Nonempty α := ⟨a⟩
  refine Finite.ciSup_lt_iff.2 fun o ↦ iSup_lt_iff.2 ?_
  by_cases ho : gap ν o = 0
  swap
  · exact ⟨0, ENNReal.zero_lt_top, fun h ↦ absurd h ho⟩
  refine ⟨_, ?_, fun _ ↦ le_rfl⟩
  have h1 : (⨆ b, (ν b)[id]) = (ν o)[id] := sub_eq_zero.mp ho
  exact boxRate_lt_top hbox (hν a) (hν o) (by rw [← h1]; exact sub_pos.mp ha)

section Counts

variable {K : ℕ} {g : Grid K} {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-- On a grid with bounded ratios, a nonnegative sequence `u` with
`limsup u_ℓ / log t_{ℓ+2} < ∞` is `O(log t_ℓ)`. -/
lemma isBigO_log_t_of_limsup_lt_top (hX : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {u : ℕ → ℝ}
    (hu : ∀ ℓ, 0 ≤ u ℓ)
    (h : limsup (fun ℓ ↦ ENNReal.ofReal (u ℓ / Real.log (g.t (ℓ + 2)))) atTop < ∞) :
    u =O[atTop] fun ℓ ↦ Real.log (g.t ℓ) := by
  obtain ⟨X, hX⟩ := hX
  refine (isBigO_of_limsup_ofReal_div_lt_top (.of_forall hu)
    (.of_forall fun ℓ ↦ g.logEnd_pos (ℓ := ℓ + 2) (by omega)) h).trans (.of_bound (X ^ 2) ?_)
  filter_upwards [eventually_logEnd_add_le hX 2] with ℓ hℓ
  rwa [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (g.logEnd_nonneg _)]

/-- **Consistency from the upper bounds** [INC-P019, proof of Theorem `thm:main`(iii)]: on a grid
with bounded ratios, a learner for which `limsup E[N_a(t_ℓ)] / log t_{ℓ+2} < ∞`, for all the
instances of a class and all their sub-optimal arms, is consistent at the batch ends. -/
lemma isConsistentAtBatchEnds_of_limsup_lt_top (hX : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    {π : Algorithm Unit α ℝ} {E : Set (Kernel α ℝ)}
    (h : ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a →
      limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop < ∞) :
    IsConsistentAtBatchEnds π g E :=
  isConsistentAtBatchEnds_of_isBigO g fun ν hν _ a ha ↦
    isBigO_log_t_of_limsup_lt_top hX (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (h ν hν a ha)

/-- As `log t_ℓ ≤ log t_{ℓ+2}`, the upper limit of a nonnegative sequence over `log t_{ℓ+2}` is at
most the one over `log t_ℓ`. -/
lemma limsup_div_log_t_add_two_le {u : ℕ → ℝ} (hu : ∀ ℓ, 0 ≤ u ℓ) :
    limsup (fun ℓ ↦ ENNReal.ofReal (u ℓ / Real.log (g.t (ℓ + 2)))) atTop ≤
      limsup (fun ℓ ↦ ENNReal.ofReal (u ℓ / Real.log (g.t ℓ))) atTop := by
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (hu ℓ) (g.logEnd_pos hℓ)
    (g.logEnd_monotone (Nat.le_add_right ℓ 2)))

end Counts

section Lower

variable {F : Set (Measure ℝ)} {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {g : Grid (Fintype.card α)} {π : Algorithm Unit α ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {a : α}

/-- `lower_liminf` when the counts at the ends are `O(log t_ℓ)`. -/
lemma lower_liminf_of_isBigO (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α) (hb : IsBatched π g)
    (hc : IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F)))
    (hν : ν ∈ productClass (fun _ ↦ F)) (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hlog : (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)) :
    (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
      liminf (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop := by
  refine lower_liminf hF hK g π hb hc ν hν ha hreg
    ((hlog.comp_tendsto (tendsto_add_atTop_nat 1)).trans (.of_bound 1 (.of_forall fun ℓ ↦ ?_)))
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    Real.norm_of_nonneg (Real.log_natCast_nonneg _), one_mul]
  exact g.logEnd_monotone (Nat.le_succ (ℓ + 1))

/-- **The lower bound on a grid with limit `x`** [INC-P019, proof of Theorem `thm:main`(iii)]: if
the counts at the ends are `O(log t_ℓ)`, `liminf E[N_a(t_ℓ)] / log t_ℓ ≥ x² / 𝒦_a`, since
`log t_{ℓ+2} / log t_ℓ → x²`. -/
lemma le_liminf_div_log_t (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α) {x : ℝ}
    (hg : Tendsto g.ratio atTop (𝓝 x)) (hb : IsBatched π g)
    (hc : IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F)))
    (hν : ν ∈ productClass (fun _ ↦ F)) (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hlog : (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)) :
    ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
      liminf (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop := by
  have h1 := (ENNReal.tendsto_ofReal (g.tendsto_log_t_add_two_div_log_t hg)).liminf_eq
  rw [← h1]
  refine (mul_le_mul_right (lower_liminf_of_isBigO hF hK hb hc hν ha hreg hlog) _).trans
    (ENNReal.le_liminf_mul.trans (liminf_le_liminf ?_))
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have h2 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  have h3 : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (by omega)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end Lower

/-- [INC-P019, Theorem `thm:main`(iii)] Let `F` be a class, `K ≥ 2` and `box` an optimal box on
`F`. Let `ν` be an instance of elements of `F` and `a` a sub-optimal arm such that `(ν_a, m⋆)` is
regular in `F`.
1. On every grid with bounded ratios and long batches, `E_ν[N_a(t_ℓ)] / log t_{ℓ+2} → 1 / 𝒦_a`
   for `Lift_3`.
2. For every `ε > 0`, every `x ∈ [1, ∞)` and every grid with limit `x`, for `Lift_0^ε`,
   `x² / 𝒦_a ≤ liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ` and
   `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ (1 + ε) x² / 𝒦_a`.
3. On these grids, every learner batched on `g` and consistent at the batch ends of `g` on `F` has
   `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`. -/
theorem main_optimal_box {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id])) :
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
  have hlogb := hbox.isLogarithmicBox
  have hCa := boxConstant_le_of_isOptimalBox hbox hν ha
  have hbdd {g : Grid (Fintype.card α)} {x : ℝ} (hg : Tendsto g.ratio atTop (𝓝 x)) :
      ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X :=
    ⟨x + 1, hg.eventually_le_const (lt_add_one x)⟩
  refine ⟨fun g hX hlong ↦ ?_, fun ε hε x hx g hg ↦ ?_, fun g hg π hb hc ↦ ?_⟩
  · obtain ⟨hinfo, hup⟩ := main_three_ends hF hK e hlogb hβ₀
    have h1 (ν' : Kernel α ℝ) (hν' : ν' ∈ productClass (fun _ ↦ F)) [IsMarkovKernel ν'] (c : α)
        (hc : 0 < gap ν' c) := (hup g hX hlong ν' hν' c hc).trans_lt
      (boxConstant_lt_top hlogb hν' hc)
    have hlow := lower_liminf_of_isBigO hF hK (hinfo.isBatched g)
      (isConsistentAtBatchEnds_of_limsup_lt_top hX h1) hν ha hreg
      (isBigO_log_t_of_limsup_lt_top hX (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        (h1 ν hν a ha))
    exact tendsto_of_le_liminf_of_limsup_le hlow ((hup g hX hlong ν hν a ha).trans hCa)
  · obtain ⟨hinfo, hup⟩ := main_no_end hF hK e hlogb hβ₀ hε
    have hupt (ν' : Kernel α ℝ) (hν' : ν' ∈ productClass (fun _ ↦ F)) [IsMarkovKernel ν'] (c : α)
        (hc : 0 < gap ν' c) :
        limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (liftZero e box β₀ ε g) (Environment.bandit ν'))) / Real.log (g.t ℓ)))
            atTop ≤ ENNReal.ofReal ((1 + ε) * x ^ 2) * boxConstant box ν' c :=
      (limsup_le_limsup_of_le (f := map g.t atTop) g.strictMono.tendsto_atTop).trans
        (hup x hx g hg ν' hν' c hc)
    have h1 (ν' : Kernel α ℝ) (hν' : ν' ∈ productClass (fun _ ↦ F)) [IsMarkovKernel ν'] (c : α)
        (hc : 0 < gap ν' c) :=
      ((limsup_div_log_t_add_two_le (g := g)
        fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _).trans (hupt ν' hν' c hc)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (boxConstant_lt_top hlogb hν' hc))
    refine ⟨?_, (hupt ν hν a ha).trans (mul_le_mul_right hCa _)⟩
    exact le_liminf_div_log_t hF hK hg (hinfo.isBatched g)
      (isConsistentAtBatchEnds_of_limsup_lt_top (hbdd hg) h1) hν ha hreg
      (isBigO_log_t_of_limsup_lt_top (hbdd hg)
        (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) (h1 ν hν a ha))
  · exact lower_limsup hF hK g π hb hc ν hν ha hreg
      (hg.elim (fun h ↦ h.1) fun ⟨_, _, h⟩ ↦ hbdd h)

section Price

variable {F : Set (Measure ℝ)} {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {X : ℝ}

omit [MeasurableSingletonClass α] in
/-- [INC-P019, proof of Theorem `thm:price`(ii)] Let `box` be optimal and `κ ≥ 0`. If the counts of
a learner for imposed grids satisfy `limsup E[N_a(t_ℓ)] / log t_{ℓ+2} ≤ κ C_a` on the grids of
`𝒢_X`, for all the instances of the class, it is consistent at the batch ends of these grids, and
its factor is at most `κ` when `0 < 𝒦_a < ∞`. -/
lemma consistent_and_classPriceFactor_le {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsOptimalBox F box) {κ : ℝ} {π : Grid (Fintype.card α) → Algorithm Unit α ℝ}
    (h : ∀ g ∈ longGridClass (Fintype.card α) X, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
      ν ∈ productClass (fun _ ↦ F) → ∀ a : α, 0 < gap ν a →
        limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop ≤
            ENNReal.ofReal κ * boxConstant box ν a) :
    (∀ g ∈ longGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (productClass (fun _ ↦ F))) ∧
    ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
      0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
        0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
          classPriceFactor F π ν a X ≤ ENNReal.ofReal κ := by
  refine ⟨fun g hg ↦ isConsistentAtBatchEnds_of_limsup_lt_top
    ⟨X + 1, P014.eventually_ratio_le_of_mem_gridClass (longGridClass_subset_gridClass _ _ hg)
      (lt_add_one X)⟩ fun ν hν _ a ha ↦ (h g hg ν hν a ha).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (boxConstant_lt_top hbox.isLogarithmicBox hν ha)),
    fun ν _ hν a ha hreg hpos ↦ iSup₂_le fun g hg ↦ ?_⟩
  have htop := hreg.dInf_ne_top
  simp_rw [mul_div_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_toReal htop]
  calc _ ≤ LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) * (ENNReal.ofReal κ *
        (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹) := by
        gcongr
        exact (h g hg ν hν a ha).trans
          (mul_le_mul_right (boxConstant_le_of_isOptimalBox hbox hν ha) _)
    _ = ENNReal.ofReal κ := by
        rw [mul_left_comm, ENNReal.mul_inv_cancel hpos.ne' htop, mul_one]

/-- [INC-P019, proof of Theorem `thm:price`(ii)] `schedule_transfer` without a guard, along the ends
of the grid and with the normalisation `log t_{ℓ+2}`. -/
lemma limsup_lift_div_log_t_add_two_le [Nonempty α] (hF : IsLawClass F)
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {g : Grid (Fintype.card α)}
    {D : LiftSchedule} (hD : D.IsSchedule g) (hadm : D.IsAdmissible (Fintype.card α) β₀)
    (hconf : ∀ k, 1 ≤ k → D.conf k = 0) {κ : ℝ} (hκ : 0 < κ)
    (hlev : limsup (fun ℓ ↦ ENNReal.ofReal ((D.level (g.t ℓ) : ℝ) / Real.log (g.t (ℓ + 2))))
      atTop ≤ ENNReal.ofReal κ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ productClass (fun _ ↦ F)) {a : α} (ha : 0 < gap ν a) :
    limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (lift e box β₀ 0 D) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop ≤
        ENNReal.ofReal κ * boxConstant box ν a := by
  refine limsup_ofReal_div_le g.strictMono.tendsto_atTop hκ
    (schedule_transfer hF hK e hbox hβ₀ g D hD hadm 0 (Or.inl ⟨rfl, hconf⟩) ν hν ha) ?_
    (.of_forall fun ℓ ↦ g.logEnd_pos (ℓ := ℓ + 2) (by omega)) hlev
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact_mod_cast hD.one_le_level _ (by have := g.two_le_t hℓ; omega)

end Price

/-- [INC-P019, Theorem `thm:price`(ii)] Let `F` be a class, `X ≥ 1`, `box` an optimal box on `F` and
`ε > 0`. The learners `Lift_0^{X,ε} ∈ 𝓜_0 ⊂ 𝓜_1`, `Lift_2^{X,ε} ∈ 𝓜_2` and `Lift_3 ∈ 𝓜_3` are
consistent at the batch ends of every grid of `𝒢_X` on `F` and, for every instance `ν` of elements
of `F` and every sub-optimal arm `a` such that `(ν_a, m⋆)` is regular in `F` and `𝒦_a > 0`, their
factors `ϱ_{ν,a}(·, X)` are at most `(1 + ε) X²`, `(1 + ε) X` and `1`. -/
theorem price_upper {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {X : ℝ} (hX : 1 ≤ X) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {ε : ℝ} (hε : 0 < ε) :
    (InfoModel (0 : ℕ∞) (liftZeroFactor e box β₀ X ε) ∧
      InfoModel (1 : ℕ∞) (liftZeroFactor e box β₀ X ε) ∧
      (∀ g ∈ longGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (liftZeroFactor e box β₀ X ε g) g (productClass (fun _ ↦ F))) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
        0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
          0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
            classPriceFactor F (liftZeroFactor e box β₀ X ε) ν a X ≤
              ENNReal.ofReal ((1 + ε) * X ^ 2)) ∧
    (InfoModel (2 : ℕ∞) (liftTwoFactor e box β₀ X ε) ∧
      (∀ g ∈ longGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (liftTwoFactor e box β₀ X ε g) g (productClass (fun _ ↦ F))) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
        0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
          0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
            classPriceFactor F (liftTwoFactor e box β₀ X ε) ν a X ≤
              ENNReal.ofReal ((1 + ε) * X)) ∧
    (InfoModel (3 : ℕ∞) (liftThree e box β₀) ∧
      (∀ g ∈ longGridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (liftThree e box β₀ g) g (productClass (fun _ ↦ F))) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) → ∀ a : α,
        0 < gap ν a → IsRegularPair F (ν a) (⨆ b, (ν b)[id]) →
          0 < LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]) →
            classPriceFactor F (liftThree e box β₀) ν a X ≤ 1) := by
  have hlogb := hbox.isLogarithmicBox
  have hε1 : 0 < 1 + ε := by linarith
  have hX0 : 0 < X := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hinfo, hlevels⟩ := levels_zero_factor hK e box hβ₀ hX hε
    refine ⟨hinfo, hinfo.mono zero_le_one,
      consistent_and_classPriceFactor_le hbox fun g hg ν _ hν a ha ↦ ?_⟩
    obtain ⟨hD, hadm, hlev⟩ := hlevels g hg.2
    refine limsup_lift_div_log_t_add_two_le hF hK e hlogb hβ₀ hD hadm (fun _ _ ↦ rfl)
      (by positivity) ((limsup_div_log_t_add_two_le fun _ ↦ Nat.cast_nonneg _).trans ?_) ν hν ha
    exact (ENNReal.tendsto_ofReal (hlev.comp g.strictMono.tendsto_atTop)).limsup_eq.le
  · obtain ⟨hinfo, hlevels⟩ := levels_two_factor hK e box hβ₀ hX hε
    refine ⟨hinfo, consistent_and_classPriceFactor_le hbox fun g hg ν _ hν a ha ↦ ?_⟩
    obtain ⟨hD, hadm, hlev⟩ := hlevels g hg
    refine limsup_lift_div_log_t_add_two_le hF hK e hlogb hβ₀ hD hadm (fun _ _ ↦ rfl)
      (by positivity) ?_ ν hν ha
    have h1 := ENNReal.tendsto_ofReal ((tendsto_nat_ceil_mul_div_atTop
      (show 0 ≤ (1 + ε) * X by positivity)).comp
        (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [← h1.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [hlev ℓ hℓ]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (g.logEnd_pos (ℓ := ℓ + 1) (by omega)) (g.logEnd_monotone (Nat.le_succ (ℓ + 1))))
  · obtain ⟨hinfo, hup⟩ := main_three_ends hF hK e hlogb hβ₀
    have h := consistent_and_classPriceFactor_le (X := X) (κ := 1) (π := liftThree e box β₀) hbox
      fun g hg ν _ hν a ha ↦ (hup g ⟨X + 1, P014.eventually_ratio_le_of_mem_gridClass
        (longGridClass_subset_gridClass _ _ hg) (lt_add_one X)⟩ hg.1 ν hν a ha).trans_eq
          (by rw [ENNReal.ofReal_one, one_mul])
    rw [ENNReal.ofReal_one] at h
    exact ⟨hinfo, h⟩

end Incognita.P019
