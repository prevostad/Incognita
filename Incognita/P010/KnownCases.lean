/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.ClassesNested
public import Incognita.P010.FixedSizes
public import Incognita.P010.Separation
public import Incognita.P010.SubpolynomialSizes
public import Incognita.P003.SourceIgnoring
public import Incognita.TransferBandits.RelationsP010

/-! # P010: the verified statements on known cases

Checks of [INC-P010] on cases with a known answer: the frozen statements of the paper, used
through their proofs `Incognita.P010.<name>` (whose types are exactly those of
`Incognita.Statements.P010.<name>`), are instantiated on cases whose answer is known independently,
and the instances are proved.

* `bcucbArm_zero_source_eq_ucbArm`: with empty source data (`n ≡ 0`), for `K ≥ 2` and `L ∈ (0,1)^K`,
  the cap is `+∞` at every round `t ≥ K ≥ 2`, so `BC-UCB` pulls the exact same arm as P006's
  classical `UCB` (`Incognita.BatchedBandits.ucbArm`) at every round.
* `bcucb_no_source_bound`: instantiating [INC-P010, Theorem `thm:main`(b)] at `n = 0` and `ν' = ν`
  recovers the classical UCB1 bound `E[N_a(T)] ≤ 8 log T / Δ_a² + 2` [ACF02, Theorem 1] on every
  instance `ν ∈ 𝒫^K`.
* `example_k2_fixed_sizes` and `example_k2_separation`: instantiating [INC-P010, Theorem
  `thm:main`(b)-(c)] on [INC-P010, Example `ex:instance`] (`K = 2`, `L = (1/5, 1/5)`, `w = 1/5`,
  `ν_1 = Ber(4/5)`, `ν_2 = δ_{3/5}`): `E[N_2(T)] ≤ 200 log T + 2` for every fixed size, against
  `E[N_2(T)] ≥ (1 - e^{-T})(T - 1)` for a prior bandit game.
* `subpolynomial_sizes_const` and `subpolynomial_sizes_log`: instantiating [INC-P010, Proposition
  `prop:subpoly`] on bounded source sizes (`N'^{(T)}_k ≤ C`) and on logarithmic source sizes
  (`N'^{(T)}_k ≤ ⌊c log T⌋`).
* `klucb_mem_three_classes`: instantiating [INC-P010, Theorem `thm:main`(a)] and [INC-P003,
  Proposition `prop:witness`] on LMLExplore's KL-UCB shows that all three nested classes
  `𝒞_L ⊆ 𝒞^game_L ⊆ 𝒞^det_L` contain its source-ignoring learner.
* `armConstant_le_eight_div_gap_sq_bcucb`: instantiating
  `Relations.armConstant_le_eight_div_gap_sq_of_p002_p010` with the frozen proofs
  `Incognita.P002.lower_bound` and `Incognita.P010.bcucb_fixed_sizes` confirms no contradiction
  between P002's lower bound over `Cons(N')` and P010's upper bound for `BC-UCB`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Incognita.TransferBandits

open scoped Topology ENNReal

namespace Incognita.P010.KnownCases

section EmptySource

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- **Known case** [INC-P010, Definition `def:bcucb`]: with empty source data (`n ≡ 0`), `K ≥ 2`
and `L ∈ (0,1)^K`, at every round `t ≥ K ≥ 2` the block length `b_t = ⌈log t / w²⌉ ≥ 1 > 0`, so the
cap is `+∞` and `BC-UCB` coincides round by round with P006's classical UCB1
(`Incognita.BatchedBandits.ucbArm`). -/
lemma bcucbArm_zero_source_eq_ucbArm (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {s : Source α} (hs : s.1 = 0) (t : ℕ)
    (h : Fin t → α × ℝ) :
    bcucbArm e L t (s, h) = BatchedBandits.ucbArm e t (pairsHist h) := by
  unfold bcucbArm BatchedBandits.ucbArm
  split_ifs with ht
  · rfl
  · have ht2 : 2 ≤ t := hK.trans (not_lt.mp ht)
    have hw : 0 < bcucbMargin L := bcucbMargin_pos hL
    have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hb : 1 ≤ bcucbBlock L t :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hidx : bcucbIndex L s h = BatchedBandits.ucbIndex (pairsHist h) := by
      funext k
      unfold bcucbIndex
      have hk0 : ¬ bcucbBlock L t ≤ s.1 k := by rw [hs]; simp; omega
      simp [hk0]
    rw [hidx]

/-- **Known case** [INC-P010, Theorem `thm:main`(b)] with no source data (`n = 0`, `ν' = ν`):
for every instance `ν ∈ 𝒫^K`, every suboptimal arm `a` and every `T ≥ 3`, `BC-UCB` satisfies
`E[N_a(T)] ≤ 8 log T / Δ_a² + 2`, recovering the classical UCB1 bound [ACF02, Theorem 1]. -/
theorem bcucb_no_source_bound [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) {a : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) {T : ℕ} (hT : 3 ≤ T) :
    ∫ p, (onlineCount a p.2 : ℝ)
        ∂(gameMeasure ν (constSize 0) ν (TransferAlgorithm.bcucb e L) T) ≤
      8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2 :=
  (Incognita.P010.bcucb_fixed_sizes hK e hL).1 ν ν
    (mem_meanBand_self (fun k ↦ (hL k).1.le) hν) 0 a ha T hT

end EmptySource

section ExampleK2

/-- **Known case** [INC-P010, Example `ex:instance`]: for `K = 2` (`Bool`), `L ≡ 1/5`, `w = 1/5`,
`ν true = Ber(4/5)` and `ν false = δ_{3/5}`, Theorem `thm:main`(b) gives
`E[N_false(T)] ≤ 200 log T + 2` for every fixed size `n` and every `T ≥ 3`. -/
theorem example_k2_fixed_sizes (e : Fin (Fintype.card Bool) ≃ Bool)
    (ν : Kernel Bool ℝ)
    (hν₁ : ν true = bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (4 / 5)))
    (hν₂ : ν false = Measure.dirac (3 / 5)) (n : Bool → ℕ) {T : ℕ} (hT : 3 ≤ T) :
    ∫ p, (onlineCount false p.2 : ℝ)
        ∂(gameMeasure ν (constSize n) ν (TransferAlgorithm.bcucb e fun _ ↦ 1 / 5) T) ≤
      200 * Real.log T + 2 := by
  have hK : 2 ≤ Fintype.card Bool := by simp
  have hL : ∀ k : Bool, (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by constructor <;> norm_num
  have hw : bcucbMargin (fun _ : Bool ↦ (1 / 5 : ℝ)) = 1 / 5 := by
    unfold bcucbMargin; rw [ciSup_const]; norm_num
  have h1 : ν true = bernoulliMeasure (1 : ℝ) 0
      (Set.projIcc 0 1 zero_le_one (1 - bcucbMargin (fun _ : Bool ↦ (1 / 5 : ℝ)))) := by
    rw [hw]; convert hν₁ using 3; norm_num
  have h2 : ν false = Measure.dirac (1 - 2 * bcucbMargin (fun _ : Bool ↦ (1 / 5 : ℝ))) := by
    rw [hw]; convert hν₂ using 1; norm_num
  have hsep := Incognita.P010.separation hK e hL (by decide : true ≠ false) ν h1 h2
    (fun k hk1 hk2 ↦ by cases k <;> contradiction)
  have hfix := (Incognita.P010.bcucb_fixed_sizes hK e hL).1 ν ν hsep.1 n false hsep.2.1 T hT
  have hm1 : (ν true)[id] = 4 / 5 := by
    rw [hν₁]
    have h45 : (Set.projIcc 0 1 zero_le_one (4 / 5 : ℝ) : ℝ) = 4 / 5 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by constructor <;> norm_num))
    simpa [id] using (TauCeti.Probability.integral_id_bernoulliMeasure
      (Set.projIcc 0 1 zero_le_one (4 / 5))).trans h45
  have hm2 : (ν false)[id] = 3 / 5 := by rw [hν₂, integral_dirac]; rfl
  have hbest : bestMean ν = 4 / 5 := by
    refine le_antisymm (ciSup_le fun b ↦ ?_)
      (le_ciSup_of_le (Set.finite_range _).bddAbove true (by rw [hm1]))
    cases b
    · rw [hm2]; norm_num
    · rw [hm1]
  rw [hbest, hm2] at hfix
  convert hfix using 1
  ring

/-- **Known case** [INC-P010, Example `ex:instance`]: on the same `K = 2` instance, Theorem
`thm:main`(c) gives a prior bandit game with `E[N_false(T)] ≥ (1 - e^{-T}) (T - 1)` for `T ≥ 3`. -/
theorem example_k2_separation (e : Fin (Fintype.card Bool) ≃ Bool)
    (ν : Kernel Bool ℝ)
    (hν₁ : ν true = bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (4 / 5)))
    (hν₂ : ν false = Measure.dirac (3 / 5)) :
    ∃ (g : ℕ → PriorStrategy Bool) (T' : ℕ → ℕ), (∀ T ≤ 2, T' T = 0) ∧
      ∀ T : ℕ, 3 ≤ T →
        (1 - Real.exp (-(T : ℝ))) * ((T : ℝ) - 1) ≤
          ∫ p, (onlineCount false p.2 : ℝ)
            ∂(gameMeasure ν ((g T).counts (T' T)) ν
              (TransferAlgorithm.bcucb e fun _ ↦ 1 / 5) T) := by
  have hK : 2 ≤ Fintype.card Bool := by simp
  have hL : ∀ k : Bool, (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by constructor <;> norm_num
  have hw : bcucbMargin (fun _ : Bool ↦ (1 / 5 : ℝ)) = 1 / 5 := by
    unfold bcucbMargin; rw [ciSup_const]; norm_num
  have h1 : ν true = bernoulliMeasure (1 : ℝ) 0
      (Set.projIcc 0 1 zero_le_one (1 - bcucbMargin (fun _ : Bool ↦ (1 / 5 : ℝ)))) := by
    rw [hw]; convert hν₁ using 3; norm_num
  have h2 : ν false = Measure.dirac (1 - 2 * bcucbMargin (fun _ : Bool ↦ (1 / 5 : ℝ))) := by
    rw [hw]; convert hν₂ using 1; norm_num
  obtain ⟨-, -, ⟨g, T', hT0, hbd⟩, -⟩ := Incognita.P010.separation hK e hL
    (by decide : true ≠ false) ν h1 h2 (fun k hk1 hk2 ↦ by cases k <;> contradiction)
  exact ⟨g, T', hT0, fun T hT ↦ by simpa using hbd T hT⟩

end ExampleK2

section SubpolyAndClasses

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Known case** [INC-P010, Proposition `prop:subpoly`] for uniformly bounded source sizes
`N'^{(T)}_k ≤ C`: every learner of `𝒞^det_L` is consistent against such a source strategy. -/
theorem subpolynomial_sizes_const (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {π : TransferAlgorithm α} (hπ : IsConsistentAgainst L deterministicStrategies π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) (C : ℕ) (hbound : ∀ T ω k, ρ T ω k ≤ C) :
    ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
        atTop (𝓝 0) :=
  Incognita.P010.subpolynomial_sizes hK hL hπ hνν' hρ (fun _ ↦ C) hbound
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- **Known case** [INC-P010, Proposition `prop:subpoly`] for logarithmic source sizes
`N'^{(T)}_k ≤ ⌊c log T⌋` (the regime of [INC-P002] and [INC-P008]): every learner of `𝒞^det_L` is
consistent against any source strategy with logarithmic sizes. -/
theorem subpolynomial_sizes_log (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {π : TransferAlgorithm α} (hπ : IsConsistentAgainst L deterministicStrategies π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ T ω k, ρ T ω k ≤ ⌊C * Real.log T⌋₊) :
    ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
        atTop (𝓝 0) := by
  refine Incognita.P010.subpolynomial_sizes hK hL hπ hνν' hρ (fun T ↦ ⌊C * Real.log T⌋₊) hbound ?_
  have hupper : Tendsto (fun T : ℕ ↦ Real.log (C * Real.log T + 1) / Real.log T) atTop (𝓝 0) := by
    have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (C * x + 1) / x) atTop (𝓝 0) := by
      have hle : ∀ᶠ x : ℝ in atTop, Real.log (C * x + 1) / x ≤
          Real.log ((C + 1) * x) / x := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        gcongr
        nlinarith
      have htop : Tendsto (fun x : ℝ ↦ Real.log ((C + 1) * x) / x) atTop (𝓝 0) := by
        have heq : ∀ᶠ x : ℝ in atTop,
            Real.log ((C + 1) * x) / x = Real.log (C + 1) / x + Real.log x / x := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.log_mul (by linarith) hx.ne', add_div]
        have hlim : Tendsto (fun x : ℝ ↦ Real.log (C + 1) / x + Real.log x / x) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
            Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        exact hlim.congr' (heq.mono fun _ h ↦ h.symm)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ hle
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg (by nlinarith)) hx.le
    exact h1.comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with T hT
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊C * Real.log T⌋₊]))
      hlog.le
  · filter_upwards [eventually_ge_atTop 2] with T hT
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog.le
    linarith [Nat.floor_le (mul_nonneg hC hlog.le)]

/-- **Known case** [INC-P010, Theorem `thm:main`(a)] and [INC-P003, Proposition `prop:witness`]:
the source-ignoring learner of LMLExplore's KL-UCB belongs to all three nested classes
`𝒞_L ⊆ 𝒞^game_L ⊆ 𝒞^det_L`. -/
theorem klucb_mem_three_classes [DecidableEq α] [Nonempty α] [StandardBorelSpace α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) :
    let π := TransferAlgorithm.ofAlgorithm (LMLExplore.Bandits.klucb (α := α))
    IsConsistent L π ∧ IsConsistentAgainst L priorGameStrategies π ∧
      IsConsistentAgainst L deterministicStrategies π := by
  have h1 : IsConsistent L
      (TransferAlgorithm.ofAlgorithm (LMLExplore.Bandits.klucb (α := α))) :=
    (Incognita.P003.ofAlgorithm_isConsistent hK Relations.isConsistentOnUnit_klucb).2 L
      fun k ↦ (hL k).1
  have hnest := Incognita.P010.classes_nested hK hL
  exact ⟨h1, hnest.1 h1, hnest.2 (hnest.1 h1)⟩

/-- **Lower against upper bound** [INC-P002, `prop:lower` and INC-P010, `thm:main`(b)] applied
directly to their frozen proofs on `BC-UCB`: `D_a(c̄_a) ≤ 8 / Δ_a²` (no contradiction). -/
theorem armConstant_le_eight_div_gap_sq_bcucb [Nonempty α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (hM : HasMeanProperty 𝓕)
    {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) (N' : ℕ → α → ℕ)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hcbar : limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞) :
    armConstant 𝓕 L ν ν' a
        (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal ≤
      8 / (bestMean ν - (ν a)[id]) ^ 2 := by
  classical
  exact Relations.armConstant_le_eight_div_gap_sq_of_p002_p010 e hS hM N' hνν' ha
    (Incognita.P010.bcucb_fixed_sizes hK e hL)
    (fun hcons ↦ Incognita.P002.lower_bound hK hS hS2 h𝓕 (fun k ↦ (hL k).1) N' hcons hνν' ha
      hcbar)

end SubpolyAndClasses

end Incognita.P010.KnownCases
