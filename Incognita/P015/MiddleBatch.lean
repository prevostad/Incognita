/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.CheapPath

/-! # P015, `lem:middle`: few pulls in the middle batch

Proof of the frozen statement `Incognita.Statements.P015.middle_batch` [INC-P015, Lemma
`lem:middle`].

* `exists_middle_bound` (Step 2): under the law `Q_ℓ` with a tilted batch, a slice of the cost
  against `ξ` and many pulls in the batch `ℓ + 2` have together a probability that tends to `0`,
  since a consistent learner would pull `a` rarely if its mean was `ξ`.
* `middle_batch`: one of the finitely many slices has a large probability
  (`measureReal_cheap_le_sum`, Step 1), and the event is this slice with few pulls in the batch
  `ℓ + 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits Incognita.P012

open scoped Topology

namespace Incognita.P015

section Slice

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The counts of a path that costs at most `(1 - ε) L`, with a part of at least `ζ L` against `ξ`
[INC-P015, proof of Lemma `lem:middle`, Step 1]: `n₀` and `n₁` are the counts at `t_ℓ` and
`t_{ℓ+1}`, `k₀, k₁` the divergences to `μ⋆` and `c₀, c₁` those to `ξ`. -/
lemma counts_of_cheap {β ε ζ L k₀ k₁ c₀ c₁ n₀ n₁ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hL : 0 < L)
    (hn₀ : 0 ≤ n₀) (hn : n₀ ≤ n₁)
    (hcost : (k₀ + β * c₀) * n₀ + (k₁ + β * c₁) * (n₁ - n₀) ≤ (1 - ε) * L)
    (hslice : ζ * L ≤ c₀ * n₀ + c₁ * (n₁ - n₀)) :
    min (k₀ + β * c₀) (k₁ + β * c₁) * n₁ ≤ L ∧
      n₀ * k₀ + (n₁ - n₀) * k₁ ≤ (1 - ε - β * ζ) * L := by
  constructor
  · nlinarith [mul_pos hε hL, mul_le_mul_of_nonneg_right
      (min_le_left (k₀ + β * c₀) (k₁ + β * c₁)) hn₀, mul_le_mul_of_nonneg_right
      (min_le_right (k₀ + β * c₀) (k₁ + β * c₁)) (sub_nonneg.2 hn)]
  · linarith [mul_le_mul_of_nonneg_left hslice hβ.le]

/-- [INC-P015, proof of Lemma `lem:middle`, Step 2] For a consistent learner, the event that the
path costs at most `(1 - ε) log T`, `T = t_{ℓ+3}`, with a part against `ξ` in `[ζ, ζ + η) log T`,
and that `a` has more than `T^{ζ + 4 η}` pulls in the batch `ℓ + 2`, has under `Q_ℓ` a probability
of at most a null sequence that does not depend on `ε`. -/
lemma exists_middle_bound {ρ : Measure ℝ} {j₀ j₁ : ℝ} (hj : j₀ < j₁)
    (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) (g : Grid (Fintype.card α)) {β : ℝ} (hβ : 0 < β)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)))
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) {r ξ : ℝ}
    (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c))
    [∀ ℓ n, IsMarkovKernel (meanBandit ρ (batchTiltedMeans g μ a r ℓ n))] {ζ η : ℝ}
    (hη : 0 < η) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ ℓ, ∀ ε > 0,
      (trajMeasure alg (Environment.banditSeq fun n ↦
        meanBandit ρ (batchTiltedMeans g μ a r ℓ n))).real
        ({ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3)) ∧
          ζ * Real.log (g.t (ℓ + 3)) ≤
            ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω +
              ρ.expFamilyDiv id r ξ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
                pullCount IT.action a (g.t ℓ) ω) ∧
          ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω +
            ρ.expFamilyDiv id r ξ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
              pullCount IT.action a (g.t ℓ) ω) < (ζ + η) * Real.log (g.t (ℓ + 3))} ∩
        {ω | (g.t (ℓ + 3) : ℝ) ^ (ζ + 4 * η) < (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) -
          pullCount IT.action a (g.t (ℓ + 1)) ω}) ≤ v ℓ := by
  have hne := neZero_of_Icc_subset hj hJ
  set M := ⨆ c, μ c with hMdef
  have hMJ : M ∈ Set.Icc j₀ j₁ := ⟨(hμ a).1.trans ha.le, hM.le⟩
  have hrJ : r ∈ Set.Icc j₀ j₁ := ⟨(hμ a).1.trans hr.1, hr.2.trans hM.le⟩
  have hξJ : ξ ∈ Set.Icc j₀ j₁ := ⟨(hμ a).1.trans hξ.1, hξ.2.le.trans hM.le⟩
  have hup : ∀ w ∈ Set.Icc j₀ j₁, ∀ c, Function.update μ a w c ∈ Set.Icc j₀ j₁ := fun w hw ↦
    (Function.forall_update_iff μ fun _ y ↦ y ∈ Set.Icc j₀ j₁).2 ⟨hw, fun c _ ↦ hμ c⟩
  have hmk : ∀ w ∈ Set.Icc j₀ j₁, IsMarkovKernel (meanBandit ρ (Function.update μ a w)) :=
    fun w hw ↦ isMarkovKernel_meanBandit fun c ↦ hJ (hup w hw c)
  have := hmk ξ hξJ
  obtain ⟨C, hC, s₀, hs₀, -, hpath⟩ := exists_measureReal_le_exp_add (α := α) hj hJ
  -- the parameter `s` of Chernoff's inequality
  set m₀ := min (tiltCost ρ β M (μ a) ξ) (tiltCost ρ β M r ξ) with hm₀
  have hm₀pos : 0 < m₀ := lt_min (tiltCost_pos hβ (hJ hMJ) (hJ (hμ a)) (hJ hξJ) hξ.2.ne)
    (tiltCost_pos hβ (hJ hMJ) (hJ hrJ) (hJ hξJ) hξ.2.ne)
  have hD : 0 < j₁ - j₀ := sub_pos.2 hj
  set s := min s₀ (η * m₀ / (C * (j₁ - j₀) ^ 2)) with hs
  have hspos : 0 < s := by positivity
  have hquad : ∀ u ∈ Set.Icc j₀ j₁, C * s * (u - ξ) ^ 2 ≤ η * m₀ := fun u hu ↦ by
    have h1 : (u - ξ) ^ 2 ≤ (j₁ - j₀) ^ 2 := sq_le_sq'
      (by linarith [hu.1, hξJ.2]) (by linarith [hu.2, hξJ.1])
    calc C * s * (u - ξ) ^ 2 ≤ C * (η * m₀ / (C * (j₁ - j₀) ^ 2)) * (j₁ - j₀) ^ 2 := by
          gcongr
          exact min_le_right _ _
      _ = η * m₀ := by field_simp
  have hgapξ : 0 < gap (meanBandit ρ (Function.update μ a ξ)) a := by
    rw [gap_meanBandit fun c ↦ hJ (hup ξ hξJ c), Function.update_self, sub_pos]
    obtain ⟨b, hba, hbM⟩ := exists_ne_eq_iSup ha
    refine lt_of_lt_of_le ?_ (le_ciSup (Set.finite_range _).bddAbove b)
    rw [Function.update_of_ne hba, hbM]
    exact hξ.2
  have hTt : Tendsto (fun ℓ ↦ (g.t (ℓ + 3) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 3))
  refine ⟨fun ℓ ↦ (g.t (ℓ + 3) : ℝ) ^ (-(s * η)) +
    (∫ ω, (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit
      (meanBandit ρ (Function.update μ a ξ))))) / (g.t (ℓ + 2) : ℝ) ^ η, ?_, fun ℓ ε hε ↦ ?_⟩
  · simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < s * η)).comp hTt).add
      ((hc _ (meanBandit_mem_meanClass (hup ξ hξJ)) a hgapξ η hη).comp (tendsto_add_atTop_nat 2))
  have h01 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (by omega)
  have h12 : g.t (ℓ + 1) ≤ g.t (ℓ + 2) := g.strictMono.monotone (by omega)
  have ht2 : (0 : ℝ) < g.t (ℓ + 2) := g.t_pos (by omega)
  have hT0 : (0 : ℝ) < g.t (ℓ + 3) := g.t_pos (by omega)
  have hL0 : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
  set T := (g.t (ℓ + 3) : ℝ) with hT
  set L := Real.log T with hL
  have hexp : ∀ u, Real.exp (u * L) = T ^ u := fun u ↦ by rw [Real.rpow_def_of_pos hT0, mul_comm]
  set W := {ω : ℕ → Round Unit α ℝ | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * L ∧ _}
  set X := {ω : ℕ → Round Unit α ℝ | T ^ (ζ + 4 * η) <
    (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) - pullCount IT.action a (g.t (ℓ + 1)) ω} with hX
  have hWXm : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] (W ∩ X) :=
    MeasurableSet.inter
      (((measurable_comap_pullCount_of_le a _ (h01.trans h12)).prodMk
        (measurable_comap_pullCount_of_le a _ h12)) (.of_discrete (s := {p : ℕ × ℕ |
          tiltCost ρ β M (μ a) ξ * p.1 + tiltCost ρ β M r ξ * ((p.2 : ℝ) - p.1) ≤ (1 - ε) * L ∧
          ζ * L ≤ ρ.expFamilyDiv id (μ a) ξ * p.1 + ρ.expFamilyDiv id r ξ * ((p.2 : ℝ) - p.1) ∧
          ρ.expFamilyDiv id (μ a) ξ * p.1 + ρ.expFamilyDiv id r ξ * ((p.2 : ℝ) - p.1) <
            (ζ + η) * L})))
      (((measurable_comap_pullCount_of_le a _ h12).prodMk
        (measurable_comap_pullCount_of_le a _ le_rfl)) (.of_discrete (s := {p : ℕ × ℕ |
          T ^ (ζ + 4 * η) < (p.2 : ℝ) - p.1})))
  have h0 : ∀ t ω, (0 : ℝ) ≤ pullCount (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) a t ω :=
    fun _ _ ↦ Nat.cast_nonneg _
  -- the change of measure to the instance where `a` has the mean `ξ`
  have hmQ : ∀ n, IsMarkovKernel (meanBandit ρ (Function.update μ a
      (if n < g.t ℓ then μ a else if n < g.t (ℓ + 1) then r else M))) := fun n ↦
    (inferInstance : IsMarkovKernel (meanBandit ρ (batchTiltedMeans g μ a r ℓ n)))
  have key := hpath alg μ a
    (fun n ↦ if n < g.t ℓ then μ a else if n < g.t (ℓ + 1) then r else M) (fun _ ↦ ξ)
    (fun n ↦ by split_ifs <;> solve_by_elim) (fun _ ↦ hξJ) h12
    (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn) hspos (min_le_left _ _) hWXm (G := (ζ + 2 * η) * L)
    (fun ω hω ↦ by
      have h1 : (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ pullCount IT.action a (g.t (ℓ + 1)) ω :=
        Nat.cast_le.2 (pullCount_mono a h01 ω)
      have h2 : m₀ * (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ L :=
        (counts_of_cheap hβ hε hL0 (h0 _ ω) h1 hω.1.1 hω.1.2.1).1
      refine (sum_range_ite_path IT.action a h01 le_rfl
        (fun u ↦ ρ.expFamilyDiv id u ξ + C * s * (u - ξ) ^ 2) (μ a) r M ω).trans_le ?_
      have h3 := hω.1.2.2
      linarith [mul_le_mul_of_nonneg_right (hquad _ (hμ a)) (h0 (g.t ℓ) ω),
        mul_le_mul_of_nonneg_right (hquad r hrJ) (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left h2 hη.le]) (η * L)
  refine key.trans ?_
  rw [← mul_assoc, ← neg_mul, ← add_mul, hexp, hexp]
  refine add_le_add le_rfl ?_
  -- Markov's inequality
  have h5 := mul_meas_ge_le_integral_of_nonneg
    (μ := trajMeasure alg (Environment.bandit (meanBandit ρ (Function.update μ a ξ))))
    (ae_of_all _ fun ω ↦ Nat.cast_nonneg (α := ℝ) (pullCount IT.action a (g.t (ℓ + 2)) ω))
    (integrable_pullCount IT.measurable_action a (g.t (ℓ + 2))) (T ^ (ζ + 4 * η))
  have h6 : W ∩ X ⊆ {ω | T ^ (ζ + 4 * η) ≤ (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)} :=
    fun ω hω ↦ by
      have h7 : T ^ (ζ + 4 * η) < (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) -
        pullCount IT.action a (g.t (ℓ + 1)) ω := hω.2
      exact (h7.trans_le (by linarith [h0 (g.t (ℓ + 1)) ω])).le
  rw [← le_div_iff₀' (by positivity)] at h5
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono h6 (measure_ne_top _ _)).trans h5)
    (by positivity)).trans ?_
  rw [mul_div_left_comm, ← Real.rpow_sub hT0,
    show ζ + 2 * η + η - (ζ + 4 * η) = -η by ring, Real.rpow_neg hT0.le, ← div_eq_mul_inv]
  gcongr
  exact g.t_le_t (by omega)

end Slice

/-- [INC-P015, Lemma `lem:middle`] Few pulls in the middle batch. The hypotheses on the grid and on
the number of arms are not used (frozen type). -/
@[nolint unusedArguments]
theorem middle_batch {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (_hx : 1 < x) (g : Grid (Fintype.card α)) (_hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) {β : ℝ} (hβ : 0 < β)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c))
    [∀ ℓ n, IsMarkovKernel (meanBandit ρ (batchTiltedMeans g μ a r ℓ n))]
    {p η : ℝ} (hp : p ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ ∃ ℓ₀ : ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ℓ, ℓ₀ ≤ ℓ →
      p ≤ (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real
        {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3))} →
      ∃ ζ ∈ Set.Icc 0 (1 / β), ∃ E : Set (ℕ → Round Unit α ℝ),
        MeasurableSet[MeasurableSpace.comap
          (batchObs IT.action IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] E ∧
        p₁ ≤ (trajMeasure alg (Environment.banditSeq fun n ↦
          meanBandit ρ (batchTiltedMeans g μ a r ℓ n))).real E ∧
        ∀ ω ∈ E,
          (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ Real.log (g.t (ℓ + 3)) /
            min (tiltCost ρ β (⨆ c, μ c) (μ a) ξ) (tiltCost ρ β (⨆ c, μ c) r ξ) ∧
          pullCount IT.action a (g.t ℓ) ω * ρ.expFamilyDiv id (μ a) (⨆ c, μ c) +
              ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
                ρ.expFamilyDiv id r (⨆ c, μ c) ≤
            (1 - ε - β * ζ) * Real.log (g.t (ℓ + 3)) ∧
          (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) - pullCount IT.action a (g.t (ℓ + 1)) ω ≤
            (g.t (ℓ + 3) : ℝ) ^ (ζ + 4 * η) := by
  have hp0 := hp.1
  have hη0 := hη.1
  have hμa := hJ (hμ a)
  have hMJ := hJ ⟨(hμ a).1.trans ha.le, hM.le⟩
  have hrJ := hJ ⟨(hμ a).1.trans hr.1, hr.2.trans hM.le⟩
  have hξJ := hJ ⟨(hμ a).1.trans hξ.1, hξ.2.le.trans hM.le⟩
  set N := ⌊1 / (β * η)⌋₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  choose v hv hbound using fun k : ℕ ↦
    exists_middle_bound (ζ := k * η) hj hJ g hβ alg hb hc hμ hM ha hr hξ hη0
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((Filter.eventually_all_finset (Finset.range N)).2
    fun k _ ↦ (hv k).eventually_le_const (show 0 < p / (2 * N) by positivity))
  refine ⟨p / (2 * N), by positivity, ℓ₀, fun ε hε ℓ hℓ hpP ↦ ?_⟩
  have h01 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (by omega)
  have h12 : g.t (ℓ + 1) ≤ g.t (ℓ + 2) := g.strictMono.monotone (by omega)
  have hL0 : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
  -- one slice has a probability of at least `p / N`
  have hcov := hpP.trans (measureReal_cheap_le_sum hβ g _ hμa hMJ hrJ hξJ hε.1 hη0 ℓ)
  obtain ⟨k, hk, hkp⟩ := Finset.exists_le_of_sum_le (s := Finset.range N)
    (f := fun _ ↦ p / N) ⟨0, by simp [hN]⟩ (by
      refine le_trans (le_of_eq ?_) hcov
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp)
  have hkb := (hbound k ℓ ε hε.1).trans (hℓ₀ ℓ hℓ k hk)
  set W := {ω : ℕ → Round Unit α ℝ | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ _ ∧ _}
  set X := {ω : ℕ → Round Unit α ℝ | (g.t (ℓ + 3) : ℝ) ^ (k * η + 4 * η) <
    (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) - pullCount IT.action a (g.t (ℓ + 1)) ω}
  have hWm : ∀ (R : ℕ) {N : ℕ}, g.t (ℓ + 1) ≤ N → MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback R N) inferInstance] W := fun R N hN ↦
    ((measurable_comap_pullCount_of_le a R (h01.trans hN)).prodMk
      (measurable_comap_pullCount_of_le a R hN)) (.of_discrete (s := {p : ℕ × ℕ |
        tiltCost ρ β (⨆ c, μ c) (μ a) ξ * p.1 + tiltCost ρ β (⨆ c, μ c) r ξ * ((p.2 : ℝ) - p.1) ≤
          (1 - ε) * Real.log (g.t (ℓ + 3)) ∧
        k * η * Real.log (g.t (ℓ + 3)) ≤
          ρ.expFamilyDiv id (μ a) ξ * p.1 + ρ.expFamilyDiv id r ξ * ((p.2 : ℝ) - p.1) ∧
        ρ.expFamilyDiv id (μ a) ξ * p.1 + ρ.expFamilyDiv id r ξ * ((p.2 : ℝ) - p.1) <
          (k * η + η) * Real.log (g.t (ℓ + 3))}))
  have hXm : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t (ℓ + 1)) (g.t (ℓ + 2))) inferInstance] X :=
    ((measurable_comap_pullCount_of_le a _ h12).prodMk
      (measurable_comap_pullCount_of_le a _ le_rfl)) (.of_discrete (s := {p : ℕ × ℕ |
        (g.t (ℓ + 3) : ℝ) ^ (k * η + 4 * η) < (p.2 : ℝ) - p.1}))
  have hO : ∀ R N, Measurable
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback R N) := fun R N ↦ by
    unfold batchObs
    fun_prop
  -- the slice has the same probability under `Q_ℓ`
  set Q := trajMeasure alg (Environment.banditSeq fun n ↦
    meanBandit ρ (batchTiltedMeans g μ a r ℓ n))
  have hPQ : (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real W = Q.real W := by
    obtain ⟨W', hW', hWW⟩ := hWm (g.t ℓ) le_rfl
    have h := map_batchObs_eq alg (env := Environment.bandit (meanBandit ρ μ))
      (env' := Environment.banditSeq fun n ↦ meanBandit ρ (batchTiltedMeans g μ a r ℓ n)) h01
      (fun n hn ↦ by simp [batchTiltedMeans_of_lt g μ a r ℓ hn])
      (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn)
    rw [← hWW, ← map_measureReal_apply (hO _ _) hW', h, map_measureReal_apply (hO _ _) hW']
  refine ⟨k * η, ⟨by positivity, ?_⟩, W ∩ Xᶜ, (hWm _ h12).inter hXm.compl, ?_, fun ω hω ↦ ?_⟩
  · have h1 : (k : ℝ) ≤ 1 / (β * η) := (Nat.cast_le.2 (Finset.mem_range_succ_iff.1 hk)).trans
      (Nat.floor_le (by positivity))
    calc (k : ℝ) * η ≤ 1 / (β * η) * η := by gcongr
      _ = 1 / β := by field_simp
  · have h1 : Q.real W = Q.real (W ∩ X) + Q.real (W \ X) :=
      (measureReal_inter_add_sdiff ((hO _ _).comap_le _ hXm)).symm
    have h2 : p / N = p / (2 * N) + p / (2 * N) := by field_simp; ring
    have h3 : p / N ≤ Q.real W := hkp.trans_eq hPQ
    rw [← Set.sdiff_eq]
    linarith
  · obtain ⟨h1, h2⟩ := counts_of_cheap hβ hε.1 hL0 (Nat.cast_nonneg _)
      (Nat.cast_le.2 (pullCount_mono a h01 ω)) hω.1.1 hω.1.2.1
    refine ⟨(le_div_iff₀' (lt_min (tiltCost_pos hβ hMJ hμa hξJ hξ.2.ne)
      (tiltCost_pos hβ hMJ hrJ hξJ hξ.2.ne))).2 h1, h2, not_lt.1 hω.2⟩

end Incognita.P015
