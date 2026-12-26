/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.P015.PathMeasure

/-! # P015, `thm:lower`(i): two consecutive counts pay for a horizon three batches ahead

Proof of the frozen statement `Incognita.Statements.P015.path_cost_lower`
[INC-P015, Theorem `thm:lower`(i), with Lemma `lem:middle` and Proposition `prop:key`].

Write `V` for the cost of the path, `Γ` for the part of `V / β` that is paid against the mean `ξ`,
and `T = t_{ℓ+3}`. The event `V ≤ (1 - ε) log T` is cut into the slices
`ζ log T ≤ Γ < (ζ + η) log T`, for finitely many `ζ`. The probability of one slice is bounded by the
expected numbers of pulls, at `T`, of arms of gap at least `σ = T^{-(ζ+4η)/2}`, in the two instances
where `a` has the mean `μ⋆ ∓ σ` (`exists_slice_bound`). For a uniform learner it tends to `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits Incognita.P012

open scoped Topology

namespace Incognita.P015

section Slice

variable {α : Type*} [DecidableEq α]

/-- The sum over the pulls of `a` of a function of the mean of `a`, for a path of three stages. -/
lemma sum_range_ite_path {Ω : Type*} (A : ℕ → Ω → α) (a : α) {t₀ t₁ t₂ : ℕ} (h₀ : t₀ ≤ t₁)
    (h₁ : t₁ ≤ t₂) (f : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) (ω : Ω) :
    ∑ n ∈ Finset.range t₂,
        (if A n ω = a then f (if n < t₀ then u₀ else if n < t₁ then u₁ else u₂) else 0) =
      f u₀ * pullCount A a t₀ ω + f u₁ * ((pullCount A a t₁ ω : ℝ) - pullCount A a t₀ ω) +
        f u₂ * ((pullCount A a t₂ ω : ℝ) - pullCount A a t₁ ω) := by
  have h := sum_Ico_ite_action A a (Nat.zero_le t₀) (f u₀) ω
  rw [pullCount_zero_apply, Nat.cast_zero, sub_zero] at h
  rw [← Finset.sum_range_add_sum_Ico _ h₁, ← Finset.sum_range_add_sum_Ico _ h₀,
    ← sum_Ico_ite_action A a h₀, ← sum_Ico_ite_action A a h₁, ← h, Finset.range_eq_Ico]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Ico.1 hn).2]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        simp [(Finset.mem_Ico.1 hn).1.not_gt, (Finset.mem_Ico.1 hn).2]
  · exact Finset.sum_congr rfl fun n hn ↦ by
      simp [(Finset.mem_Ico.1 hn).1.not_gt, (h₀.trans (Finset.mem_Ico.1 hn).1).not_gt]

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The probability of a slice** [INC-P015, Lemma `lem:middle` and Proposition `prop:key`]. For a
consistent learner, the probability that the path costs at most `(1 - ε) log T`, `T = t_{ℓ+3}`, with
a part against `ξ` in `[ζ, ζ + η) log T`, is at most a null sequence plus
`2 T^{-(ε + β ζ - 4 η)}` times the expected number of pulls at `T` of the sub-optimal arms, in the
instances where `a` has the mean `μ⋆ - σ`, respectively `μ⋆ + σ`, for `σ = T^{-(ζ + 4 η)/2}`. -/
lemma exists_slice_bound {ρ : Measure ℝ} {j₀ j₁ : ℝ} (hj : j₀ < j₁)
    (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) (g : Grid (Fintype.card α)) {β : ℝ} (hβ : 0 < β)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) {r ξ : ℝ}
    (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c)) {ζ η : ℝ}
    (hζ : 0 ≤ ζ) (hη : 0 < η) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ᶠ ℓ in atTop,
      ∀ σ, σ = (g.t (ℓ + 3) : ℝ) ^ (-((ζ + 4 * η) / 2)) →
      (∀ c, Function.update μ a ((⨆ c, μ c) - σ) c ∈ Set.Icc j₀ j₁) ∧
      (∀ c, Function.update μ a ((⨆ c, μ c) + σ) c ∈ Set.Icc j₀ j₁) ∧
      ∃ (_ : IsMarkovKernel (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ))))
        (_ : IsMarkovKernel (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))), ∀ ε > 0,
      (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real {ω |
        pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3)) ∧
        ζ * Real.log (g.t (ℓ + 3)) ≤ ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω +
          ρ.expFamilyDiv id r ξ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
            pullCount IT.action a (g.t ℓ) ω) ∧
        ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω +
          ρ.expFamilyDiv id r ξ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
            pullCount IT.action a (g.t ℓ) ω) < (ζ + η) * Real.log (g.t (ℓ + 3))} ≤
      v ℓ + 2 * (g.t (ℓ + 3) : ℝ) ^ (-(ε + β * ζ - 4 * η)) *
        (∫ ω, (pullCount IT.action a (g.t (ℓ + 3)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit
            (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ))))) +
          ∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c (g.t (ℓ + 3)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit
              (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))))) := by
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
  obtain ⟨C, hC, s₀, hs₀, hkl, hpath⟩ := exists_measureReal_le_exp_add (α := α) hj hJ
  -- the two costs, and the parameter `s` of Chernoff's inequality
  set A := tiltCost ρ β M (μ a) ξ with hA
  set B := tiltCost ρ β M r ξ with hB
  set m₀ := min A B with hm₀
  have hm₀pos : 0 < m₀ := lt_min (tiltCost_pos hβ (hJ hMJ) (hJ (hμ a)) (hJ hξJ) hξ.2.ne)
    (tiltCost_pos hβ (hJ hMJ) (hJ hrJ) (hJ hξJ) hξ.2.ne)
  have hD : 0 < j₁ - j₀ := sub_pos.2 hj
  set s := min s₀ (η * m₀ / (C * (j₁ - j₀) ^ 2)) with hs
  have hspos : 0 < s := by positivity
  have hquad : ∀ u ∈ Set.Icc j₀ j₁, ∀ w ∈ Set.Icc j₀ j₁, C * s * (u - w) ^ 2 ≤ η * m₀ :=
    fun u hu w hw ↦ by
      have h1 : (u - w) ^ 2 ≤ (j₁ - j₀) ^ 2 := sq_le_sq'
        (by linarith [hu.1, hw.2]) (by linarith [hu.2, hw.1])
      calc C * s * (u - w) ^ 2 ≤ C * (η * m₀ / (C * (j₁ - j₀) ^ 2)) * (j₁ - j₀) ^ 2 := by
            gcongr
            exact min_le_right _ _
        _ = η * m₀ := by field_simp
  -- the limits
  have hTt : ∀ i, Tendsto (fun ℓ ↦ (g.t (ℓ + i) : ℝ)) atTop atTop := fun i ↦
    tendsto_natCast_atTop_atTop.comp
      (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat i))
  have he : 0 < (ζ + 4 * η) / 2 := by positivity
  have hσ0 : Tendsto (fun ℓ ↦ (g.t (ℓ + 3) : ℝ) ^ (-((ζ + 4 * η) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp (hTt 3)
  have hgapξ : 0 < gap (meanBandit ρ (Function.update μ a ξ)) a := by
    rw [gap_meanBandit fun c ↦ hJ (hup ξ hξJ c), Function.update_self, sub_pos]
    obtain ⟨b, hba, hbM⟩ := exists_ne_eq_iSup ha
    refine lt_of_lt_of_le ?_ (le_ciSup (Set.finite_range _).bddAbove b)
    rw [Function.update_of_ne hba, hbM]
    exact hξ.2
  refine ⟨fun ℓ ↦ 3 * (g.t (ℓ + 3) : ℝ) ^ (-(s * η)) +
    (∫ ω, (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit
      (meanBandit ρ (Function.update μ a ξ))))) / (g.t (ℓ + 2) : ℝ) ^ η, ?_, ?_⟩
  · simpa using (((tendsto_rpow_neg_atTop (by positivity : 0 < s * η)).comp (hTt 3)).const_mul
      3).add ((hc _ (meanBandit_mem_meanClass (hup ξ hξJ)) a hgapξ η hη).comp
        (tendsto_add_atTop_nat 2))
  filter_upwards [hσ0.eventually_le_const (show 0 < M - j₀ by linarith [(hμ a).1]),
    hσ0.eventually_le_const (sub_pos.2 hM),
    (hσ0.const_mul C).eventually_le_const (show C * 0 < η * m₀ by rw [mul_zero]; positivity),
    (Real.tendsto_log_atTop.comp (hTt 3)).eventually_ge_atTop (C * (1 + s) / η)]
    with ℓ h1 h2 h3 h4 σ hσ
  rw [← hσ] at h1 h2 h3
  have h01 : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (by omega)
  have h12 : g.t (ℓ + 1) ≤ g.t (ℓ + 2) := g.strictMono.monotone (by omega)
  have h23 : g.t (ℓ + 2) ≤ g.t (ℓ + 3) := g.strictMono.monotone (by omega)
  have ht2 : (0 : ℝ) < g.t (ℓ + 2) := g.t_pos (by omega)
  have hT0 : (0 : ℝ) < g.t (ℓ + 3) := g.t_pos (by omega)
  have hL0 : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
  have hT0' : 0 < g.t (ℓ + 3) := by exact_mod_cast hT0
  have hσpos : 0 < σ := by rw [hσ]; positivity
  have hmJ : M - σ ∈ Set.Icc j₀ j₁ := ⟨by linarith, by linarith⟩
  have hpJ : M + σ ∈ Set.Icc j₀ j₁ := ⟨by linarith [hMJ.1], by linarith⟩
  have hkm := hmk _ hmJ
  have hkp := hmk _ hpJ
  refine ⟨hup _ hmJ, hup _ hpJ, hkm, hkp, fun ε hε ↦ ?_⟩
  set T := (g.t (ℓ + 3) : ℝ) with hT
  set L := Real.log T with hL
  have hexp : ∀ u, Real.exp (u * L) = T ^ u := fun u ↦ by rw [Real.rpow_def_of_pos hT0, mul_comm]
  -- the path and its law
  set rr : ℕ → ℝ := fun n ↦ if n < g.t ℓ then μ a else if n < g.t (ℓ + 1) then r else M with hrr
  have hrrJ : ∀ n, rr n ∈ Set.Icc j₀ j₁ := fun n ↦ by simp only [hrr]; split_ifs <;> solve_by_elim
  have := fun n ↦ hmk _ (hrrJ n)
  set Q := trajMeasure alg (Environment.banditSeq fun n ↦
    meanBandit ρ (Function.update μ a (rr n))) with hQ
  set W := {ω : ℕ → Round Unit α ℝ | _} with hW
  let 𝓕 : ℕ → ℕ → MeasurableSpace (ℕ → Round Unit α ℝ) := fun R N ↦
    MeasurableSpace.comap (batchObs IT.action IT.feedback R N) inferInstance
  have hmeas : ∀ (R : ℕ) {N t t' : ℕ}, t ≤ N → t' ≤ N → ∀ S : Set (ℕ × ℕ), MeasurableSet[𝓕 R N]
      {ω | (pullCount IT.action a t ω, pullCount IT.action a t' ω) ∈ S} := fun R N t t' h h' S ↦
    ((measurable_comap_pullCount_of_le a R h).prodMk (measurable_comap_pullCount_of_le a R h'))
      (.of_discrete (s := S))
  have hWm : ∀ (R : ℕ) {N : ℕ}, g.t (ℓ + 1) ≤ N → MeasurableSet[𝓕 R N] W :=
    fun R N hN ↦ hmeas R (h01.trans hN) hN {p | A * p.1 + B * ((p.2 : ℝ) - p.1) ≤ (1 - ε) * L ∧
      ζ * L ≤ ρ.expFamilyDiv id (μ a) ξ * p.1 + ρ.expFamilyDiv id r ξ * ((p.2 : ℝ) - p.1) ∧
      ρ.expFamilyDiv id (μ a) ξ * p.1 + ρ.expFamilyDiv id r ξ * ((p.2 : ℝ) - p.1) < (ζ + η) * L}
  -- the slice has the same probability under the law of the path
  have hPQ : (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real W = Q.real W := by
    obtain ⟨W', hW', hWW⟩ := hWm (g.t ℓ) le_rfl
    have h := map_batchObs_eq alg (env := Environment.bandit (meanBandit ρ μ))
      (env' := Environment.banditSeq fun n ↦ meanBandit ρ (Function.update μ a (rr n))) h01
      (fun n hn ↦ by simp [hrr, hn]) (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn)
    have hO : Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback
        (g.t ℓ) (g.t (ℓ + 1))) := by
      unfold batchObs
      fun_prop
    rw [← hWW, ← map_measureReal_apply hO hW', h, map_measureReal_apply hO hW']
  -- the counts on the slice
  have h0 : ∀ t ω, (0 : ℝ) ≤ pullCount (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) a t ω :=
    fun _ _ ↦ Nat.cast_nonneg _
  have hN : ∀ ω : ℕ → Round Unit α ℝ, (0 : ℝ) ≤ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
      pullCount IT.action a (g.t ℓ) ω := fun ω ↦
    sub_nonneg.2 (Nat.cast_le.2 (pullCount_mono a h01 ω))
  have hW12 : ∀ ω ∈ W, m₀ * pullCount IT.action a (g.t (ℓ + 1)) ω ≤ L ∧
      ρ.expFamilyDiv id (μ a) M * pullCount IT.action a (g.t ℓ) ω +
        ρ.expFamilyDiv id r M * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
          pullCount IT.action a (g.t ℓ) ω) ≤ (1 - ε - β * ζ) * L := fun ω hω ↦ by
    have h6 : A * pullCount IT.action a (g.t ℓ) ω +
        B * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) ≤
        (1 - ε) * L := hω.1
    constructor
    · nlinarith [mul_pos hε hL0, mul_le_mul_of_nonneg_right (min_le_left A B) (h0 (g.t ℓ) ω),
        mul_le_mul_of_nonneg_right (min_le_right A B) (hN ω)]
    · rw [hA, hB, tiltCost, tiltCost] at h6
      linarith [mul_le_mul_of_nonneg_left hω.2.1 hβ.le]
  -- the cost of the path against a constant mean `w`
  have hcost : ∀ w ∈ Set.Icc j₀ j₁, ∀ ω ∈ W, ∀ t₂ ≥ g.t (ℓ + 1), ∑ n ∈ Finset.range t₂,
      (if IT.action n ω = a then ρ.expFamilyDiv id (rr n) w + C * s * (rr n - w) ^ 2 else 0) ≤
      ρ.expFamilyDiv id (μ a) w * pullCount IT.action a (g.t ℓ) ω +
        ρ.expFamilyDiv id r w * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
          pullCount IT.action a (g.t ℓ) ω) + η * L +
        C * (1 + s) * (M - w) ^ 2 * ((pullCount IT.action a t₂ ω : ℝ) -
          pullCount IT.action a (g.t (ℓ + 1)) ω) := fun w hw ω hω t₂ ht₂ ↦ by
    refine (sum_range_ite_path IT.action a h01 ht₂
      (fun u ↦ ρ.expFamilyDiv id u w + C * s * (u - w) ^ 2) (μ a) r M ω).trans_le ?_
    have h6 : (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ pullCount IT.action a t₂ ω :=
      Nat.cast_le.2 (pullCount_mono a ht₂ ω)
    linarith [mul_le_mul_of_nonneg_right (hquad _ (hμ a) w hw) (h0 (g.t ℓ) ω),
      mul_le_mul_of_nonneg_right (hquad r hrJ w hw) (hN ω),
      mul_le_mul_of_nonneg_right (hkl M hMJ w hw w hw).2 (sub_nonneg.2 h6),
      mul_le_mul_of_nonneg_left (hW12 ω hω).1 hη.le]
  -- few pulls in the middle batch
  set X := {ω : ℕ → Round Unit α ℝ | T ^ (ζ + 4 * η) <
    (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) - pullCount IT.action a (g.t (ℓ + 1)) ω} with hX
  have hXm : ∀ (R : ℕ) {N : ℕ}, g.t (ℓ + 2) ≤ N → MeasurableSet[𝓕 R N] X :=
    fun R N hN ↦ hmeas R (h12.trans hN) hN {p | T ^ (ζ + 4 * η) < (p.2 : ℝ) - p.1}
  have hQ1 : Q.real (W ∩ X) ≤ T ^ (-(s * η)) + (∫ ω, (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (meanBandit ρ (Function.update μ a ξ))))) /
        (g.t (ℓ + 2) : ℝ) ^ η := by
    have key := hpath alg μ a rr (fun _ ↦ ξ) hrrJ (fun _ ↦ hξJ) h12
      (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn) hspos (min_le_left _ _)
      ((hWm _ h12).inter (hXm _ le_rfl)) (G := (ζ + 2 * η) * L) (fun ω hω ↦ by
        have h5 := hcost ξ hξJ ω hω.1 _ le_rfl
        have h6 := hω.1.2.2
        rw [sub_self, mul_zero] at h5
        linarith) (η * L)
    refine key.trans ?_
    rw [← mul_assoc, ← neg_mul, ← add_mul, hexp, hexp]
    gcongr _ + ?_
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
    exact Nat.cast_le.2 h23
  -- the change of measure to the instances with the means `μ⋆ ∓ σ`
  have hσ2 : σ ^ 2 * T ^ (ζ + 4 * η) = 1 := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    convert Real.rpow_zero T using 2
    push_cast
    ring
  have hQ2 : ∀ w ∈ Set.Icc j₀ j₁, ∀ [IsMarkovKernel (meanBandit ρ (Function.update μ a w))],
      |w - M| = σ → ∀ {F}, MeasurableSet[𝓕 (g.t (ℓ + 2)) (g.t (ℓ + 3))] F →
      Q.real (W ∩ Xᶜ ∩ F) ≤ T ^ (-(s * η)) + T ^ (1 - ε - β * ζ + 4 * η) *
        (trajMeasure alg (Environment.bandit (meanBandit ρ (Function.update μ a w)))).real F := by
    intro w hw _ hwσ F hF
    have key := hpath alg μ a rr (fun _ ↦ w) hrrJ (fun _ ↦ hw) h23
      (fun n hn ↦ hb.seesRewardsUpTo_of_lt hn) hspos (min_le_left _ _)
      (((hWm _ (h12.trans h23)).inter (hXm _ h23).compl).inter hF)
      (G := (1 - ε - β * ζ + 3 * η) * L) (fun ω hω ↦ by
        refine (hcost w hw ω hω.1.1 _ h12).trans ?_
        have h6 : (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) -
          pullCount IT.action a (g.t (ℓ + 1)) ω ≤ T ^ (ζ + 4 * η) := not_lt.1 hω.1.2
        have h7 := (hkl _ (hμ a) w hw M hMJ).1
        have h8 := (hkl r hrJ w hw M hMJ).1
        rw [hwσ] at h7 h8
        -- the shift of the mean costs at most `η L`
        have h11 : C * σ * pullCount IT.action a (g.t (ℓ + 1)) ω ≤ η * L :=
          calc _ ≤ η * m₀ * pullCount IT.action a (g.t (ℓ + 1)) ω := by gcongr
            _ = η * (m₀ * pullCount IT.action a (g.t (ℓ + 1)) ω) := by ring
            _ ≤ η * L := by gcongr; exact (hW12 ω hω.1.1).1
        -- and so do the pulls of the middle batch
        have h12 : C * (1 + s) * (M - w) ^ 2 * ((pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ) -
            pullCount IT.action a (g.t (ℓ + 1)) ω) ≤ η * L := by
          rw [show (M - w) ^ 2 = σ ^ 2 by rw [← hwσ, sq_abs]; ring]
          calc _ ≤ C * (1 + s) * σ ^ 2 * T ^ (ζ + 4 * η) := by gcongr
            _ = C * (1 + s) := by rw [mul_assoc, hσ2, mul_one]
            _ ≤ η * L := (div_le_iff₀' hη).1 h4
        linarith [(hW12 ω hω.1.1).2, mul_le_mul_of_nonneg_right h7 (h0 (g.t ℓ) ω),
          mul_le_mul_of_nonneg_right h8 (hN ω)]) (η * L)
    refine key.trans ?_
    rw [← mul_assoc, ← neg_mul, ← add_mul, hexp, hexp,
      show 1 - ε - β * ζ + 3 * η + η = 1 - ε - β * ζ + 4 * η by ring]
    gcongr _ + _ * ?_
    exact measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
  -- `a` is pulled in at least half of the rounds before `T`, or not
  set D := {ω : ℕ → Round Unit α ℝ | T ≤ 2 * (pullCount IT.action a (g.t (ℓ + 3)) ω : ℝ)} with hDdef
  have hDm : MeasurableSet[𝓕 (g.t (ℓ + 2)) (g.t (ℓ + 3))] D :=
    hmeas _ le_rfl le_rfl {p | T ≤ 2 * (p.1 : ℝ)}
  have hQm := hQ2 _ hmJ (by simp [abs_of_pos hσpos]) hDm
  have hQp := hQ2 _ hpJ (by simp [abs_of_pos hσpos]) hDm.compl
  have h5 := measureReal_le_two_mul_integral_pullCount_div alg
    (Environment.bandit (meanBandit ρ (Function.update μ a (M - σ)))) a hT0'
  have h6 := measureReal_compl_le_two_mul_sub_integral_pullCount_div alg
    (Environment.bandit (meanBandit ρ (Function.update μ a (M + σ)))) a hT0'
  rw [← sum_erase_integral_pullCount] at h6
  have h7 : T ^ (1 - ε - β * ζ + 4 * η) = T ^ (-(ε + β * ζ - 4 * η)) * T := by
    rw [← Real.rpow_add_one hT0.ne']
    congr 1
    ring
  have h8 : ∀ y : ℝ, T ^ (1 - ε - β * ζ + 4 * η) * (2 * y / T) =
      2 * T ^ (-(ε + β * ζ - 4 * η)) * y := fun y ↦ by
    rw [h7]
    field_simp
  have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ T ^ (1 - ε - β * ζ + 4 * η))
  have h10 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ T ^ (1 - ε - β * ζ + 4 * η))
  rw [h8] at h9 h10
  have h11 : Q.real W ≤ Q.real (W ∩ X) + (Q.real (W ∩ Xᶜ ∩ D) + Q.real (W ∩ Xᶜ ∩ Dᶜ)) := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hPQ]
  linarith

end Slice

/-- [INC-P015, Theorem `thm:lower`(i)] For a `β`-uniform batched learner on a grid with `x_ℓ → x`,
the expected cost of a path is asymptotically at least `log t_{ℓ+3}`. The hypotheses on the grid and
on the number of arms are not used (frozen type). -/
@[nolint unusedArguments]
theorem path_cost_lower {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (_hx : 1 < x) (g : Grid (Fintype.card α)) (_hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass ρ (Set.Icc j₀ j₁)) β)
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c)) :
    ∀ c < (1 : ℝ), ∀ᶠ ℓ in atTop,
      c < (∫ ω, pathCost ρ β g μ IT.action a r ξ ℓ ω
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ)))) / Real.log (g.t (ℓ + 3)) := by
  intro c hc
  set P := trajMeasure alg (Environment.bandit (meanBandit ρ μ)) with hP
  obtain ⟨ε, hε, hε1, hεc⟩ : ∃ ε > 0, ε ≤ 1 ∧ c < 1 - ε :=
    ⟨min ((1 - c) / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      by linarith [min_le_left ((1 - c) / 2) 1]⟩
  set η := ε / (2 * (5 + 4 * β)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C, hC⟩ := hu η hη0
  have hTt : Tendsto (fun ℓ ↦ (g.t (ℓ + 3) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 3))
  let Γ : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun ℓ ω ↦
    ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω + ρ.expFamilyDiv id r ξ *
      ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω)
  have hMJ := hJ ⟨(hμ a).1.trans ha.le, hM.le⟩
  have hrJ := hJ ⟨(hμ a).1.trans hr.1, hr.2.trans hM.le⟩
  have hξJ := hJ ⟨(hμ a).1.trans hξ.1, hξ.2.le.trans hM.le⟩
  have hcost : ∀ ℓ ω, 0 ≤ Γ ℓ ω ∧ β * Γ ℓ ω ≤ pathCost ρ β g μ IT.action a r ξ ℓ ω := fun ℓ ω ↦ by
    have h : (0 : ℝ) ≤ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
        pullCount IT.action a (g.t ℓ) ω :=
      sub_nonneg.2 (Nat.cast_le.2 (pullCount_mono a (g.strictMono.monotone ℓ.le_succ) ω))
    have h1 := mul_nonneg (Measure.expFamilyDiv_nonneg (hJ (hμ a)) hMJ)
      (Nat.cast_nonneg (α := ℝ) (pullCount IT.action a (g.t ℓ) ω))
    have h2 := mul_nonneg (Measure.expFamilyDiv_nonneg hrJ hMJ) h
    refine ⟨add_nonneg (mul_nonneg (Measure.expFamilyDiv_nonneg (hJ (hμ a)) hξJ)
      (Nat.cast_nonneg _)) (mul_nonneg (Measure.expFamilyDiv_nonneg hrJ hξJ) h), ?_⟩
    simp only [Γ, pathCost, tiltCost]
    linarith
  -- the probability of a slice tends to `0`
  have hslice : ∀ ζ ≥ (0 : ℝ), Tendsto (fun ℓ ↦ P.real {ω |
      pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3)) ∧
      ζ * Real.log (g.t (ℓ + 3)) ≤ Γ ℓ ω ∧ Γ ℓ ω < (ζ + η) * Real.log (g.t (ℓ + 3))})
      atTop (𝓝 0) := fun ζ hζ ↦ by
    obtain ⟨v, hv, hev⟩ := exists_slice_bound hj hJ g hβ alg hb hu.isConsistentAtBatchEnds hμ hM ha
      hr hξ hζ hη0
    have hlim := hv.add (((tendsto_rpow_neg_atTop (half_pos hε)).comp hTt).const_mul
      (2 * (1 + Fintype.card α) * |C|))
    rw [mul_zero, add_zero] at hlim
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
    filter_upwards [hev] with ℓ hℓ
    obtain ⟨hm, hp, _, _, hle⟩ := hℓ _ rfl
    refine (hle ε hε).trans (add_le_add_right ?_ _)
    have hT0 : (0 : ℝ) < g.t (ℓ + 3) := g.t_pos (by omega)
    simp only [Function.comp_apply]
    set T := (g.t (ℓ + 3) : ℝ) with hT
    set σ := T ^ (-((ζ + 4 * η) / 2)) with hσ
    have hσpos : 0 < σ := by positivity
    have hE : ∀ w, (∀ c, Function.update μ a w c ∈ Set.Icc j₀ j₁) →
        ∀ [IsMarkovKernel (meanBandit ρ (Function.update μ a w))], ∀ c b,
        σ ≤ Function.update μ a w b - Function.update μ a w c →
        ∫ ω, (pullCount IT.action c (g.t (ℓ + 3)) ω : ℝ) ∂(trajMeasure alg (Environment.bandit
          (meanBandit ρ (Function.update μ a w)))) ≤ |C| * T ^ η * σ ^ (-2 * β) := by
      intro w hw _ c b hcb
      have hgap : σ ≤ gap (meanBandit ρ (Function.update μ a w)) c := by
        rw [gap_meanBandit fun c ↦ hJ (hw c)]
        exact hcb.trans (sub_le_sub_right (le_ciSup (Set.finite_range _).bddAbove b) _)
      have h := hC _ (meanBandit_mem_meanClass hw) c (hσpos.trans_le hgap) (ℓ + 3) (by omega)
      exact h.trans <| mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        (Real.rpow_le_rpow_of_nonpos hσpos hgap (by linarith))
        (Real.rpow_nonneg (hσpos.le.trans hgap) _) (by positivity)
    obtain ⟨b, hba, hbM⟩ := exists_ne_eq_iSup ha
    have h1 := hE _ hm a b (by simp [hba, hbM])
    have h2 := Finset.sum_le_card_nsmul (Finset.univ.erase a) _ _ fun c hc ↦ hE _ hp c a (by
      have := le_ciSup (Set.finite_range μ).bddAbove c
      simp only [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      linarith)
    rw [nsmul_eq_mul] at h2
    have h3 : ((Finset.univ.erase a).card : ℝ) * (|C| * T ^ η * σ ^ (-2 * β)) ≤
        Fintype.card α * (|C| * T ^ η * σ ^ (-2 * β)) := by
      gcongr
      exact Finset.card_le_univ _
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 (h2.trans h3)) (by positivity)).trans_eq ?_
    have h4 : T ^ (-(ε / 2)) = T ^ (-(ε + β * ζ - 4 * η)) * (T ^ η * σ ^ (-2 * β)) := by
      rw [hσ, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
      congr 1
      rw [hη]
      field_simp
      ring
    rw [h4]
    ring
  -- finitely many slices cover the event that the path is cheap
  have hcheap : Tendsto (fun ℓ ↦ P.real {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤
      (1 - ε) * Real.log (g.t (ℓ + 3))}) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range (⌊1 / (β * η)⌋₊ + 1)) fun k _ ↦
      hslice (k * η) (by positivity)
    rw [Finset.sum_const_zero] at hsum
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun ℓ ↦ ?_) hsum
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)
    have hL : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
    obtain ⟨hΓ0, hΓ⟩ := hcost ℓ ω
    have h1 : Γ ℓ ω / (η * Real.log (g.t (ℓ + 3))) ≤ 1 / (β * η) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : β * Γ ℓ ω ≤ Real.log (g.t (ℓ + 3)) := by
        nlinarith [hΓ.trans hω, mul_pos hε hL]
      nlinarith [mul_le_mul_of_nonneg_left h2 hη0.le]
    have h3 := Nat.floor_le (div_nonneg hΓ0 (by positivity : 0 ≤ η * Real.log (g.t (ℓ + 3))))
    have h4 := Nat.lt_floor_add_one (Γ ℓ ω / (η * Real.log (g.t (ℓ + 3))))
    rw [le_div_iff₀ (by positivity)] at h3
    rw [div_lt_iff₀ (by positivity)] at h4
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Nat.floor_mono h1)))
      ⟨hω, by linarith, by linarith⟩
  -- Markov's inequality
  have hlim := (hcheap.const_sub 1).const_mul (1 - ε)
  rw [sub_zero, mul_one] at hlim
  filter_upwards [hlim.eventually_const_lt hεc] with ℓ hℓ
  have hL : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
  have hint := fun t ↦ integrable_pullCount (P := P) IT.measurable_action a t
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω ↦
    (mul_nonneg hβ.le (hcost ℓ ω).1).trans (hcost ℓ ω).2) (((hint (g.t ℓ)).const_mul _).add
      (((hint (g.t (ℓ + 1))).sub (hint (g.t ℓ))).const_mul _)) ((1 - ε) * Real.log (g.t (ℓ + 3)))
  have h2 : 1 ≤ P.real {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) *
      Real.log (g.t (ℓ + 3))} + P.real {ω | (1 - ε) * Real.log (g.t (ℓ + 3)) ≤
        pathCost ρ β g μ IT.action a r ξ ℓ ω} := by
    rw [← probReal_univ (μ := P)]
    refine (measureReal_mono (fun ω _ ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    exact le_total (pathCost ρ β g μ IT.action a r ξ ℓ ω) _
  rw [lt_div_iff₀ hL]
  refine lt_of_lt_of_le ((mul_lt_mul_of_pos_right hℓ hL).trans_le ?_) h1
  rw [mul_right_comm]
  gcongr
  linarith

end Incognita.P015
