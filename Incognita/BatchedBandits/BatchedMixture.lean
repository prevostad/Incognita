/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Batched
public import Incognita.ForLML.SequentialLearning.AlgorithmMixture

/-! # Mixtures of batched learners are batched

In the papers a learner has an internal randomisation `U`, drawn before the first round: it is a
family of learners `alg u`. `Learning.Algorithm.mixture` makes it one LML algorithm, with the same
law of the histories in every environment (Kuhn's theorem, `Learning.lintegral_hist_mixture`). This
file proves that the mixture keeps the constraints on the information: if the learners `alg u` are
all batched on a grid, so is their mixture, and the same holds for the information models `𝓜_k`.
So the randomised learners of [INC-P019, Definitions `def:learner` and `def:infomodel`] are covered
by `IsBatched` and `InfoModel`.

## Main statements

* `density_uniform_congr_of_seesRewardsUpTo`, `density_uniform_congr_of_policy_eq`: the density of a
  history depends on the policies of the earlier rounds only.
* `isBatched_mixture`: a mixture of batched learners is batched.
* `infoModel_mixture`: a mixture of families of `𝓜_k` is in `𝓜_k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.BatchedBandits

variable {𝓐 𝓨 R : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓨] [MeasurableSpace R] {K : ℕ}
  [Finite 𝓐] [Nonempty 𝓐] [MeasurableSingletonClass 𝓐]

/-- If the policies of the rounds `m < n` see the rewards up to `r`, two histories of `n` rounds
with the same actions and the same rewards before `r` have the same density. -/
lemma density_uniform_congr_of_seesRewardsUpTo {alg : Algorithm Unit 𝓐 𝓨} {r n : ℕ}
    (hs : ∀ m < n, SeesRewardsUpTo alg m r) {h h' : Hist Unit 𝓐 𝓨 n}
    (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < r → (h i).feedback = (h' i).feedback) :
    alg.density Algorithm.uniform n h = alg.density Algorithm.uniform n h' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := hs n n.lt_succ_self (fun i ↦ h i.castSucc) (fun i ↦ h' i.castSucc)
      (fun i ↦ ha i.castSucc) fun i hi ↦ hy i.castSucc hi
    have h2 := ih (fun m hm ↦ hs m (by omega)) (h := fun i ↦ h i.castSucc)
      (h' := fun i ↦ h' i.castSucc) (fun i ↦ ha i.castSucc) fun i hi ↦ hy i.castSucc hi
    simp only [Algorithm.density_uniform_succ, MeasurableEquiv.finSuccProd_apply, ha (Fin.last n),
      h1, h2]

/-- Two learners with the same policies at the rounds `m < n` give the same density to the histories
of `n` rounds. -/
lemma density_uniform_congr_of_policy_eq {alg alg' : Algorithm Unit 𝓐 𝓨} {n : ℕ}
    (hp : ∀ m < n, alg.policy m = alg'.policy m) (h : Hist Unit 𝓐 𝓨 n) :
    alg.density Algorithm.uniform n h = alg'.density Algorithm.uniform n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Algorithm.density_uniform_succ, Algorithm.density_uniform_succ, hp n n.lt_succ_self,
      ih fun m hm ↦ hp m (by omega)]

/-- Two grids with the same ends `t 1, …, t ℓ`, for which the round `n` is in batch `ℓ + 1`, have
the same batches up to the round `n`. -/
lemma Grid.exists_batchOf_eq {g g' : Grid K} {ℓ n m : ℕ} (hg : g.batchOf n = ℓ + 1)
    (hg' : g'.batchOf n = ℓ + 1) (ht : ∀ j, 1 ≤ j → j ≤ ℓ → g.t j = g'.t j) (hm : m ≤ n) :
    ∃ ℓ' ≤ ℓ, g.batchOf m = ℓ' + 1 ∧ g'.batchOf m = ℓ' + 1 := by
  have ht' (j : ℕ) (hj : j ≤ ℓ) : g.t j = g'.t j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · exact ht j h hj
  obtain ⟨-, h2⟩ := g.batchOf_eq_iff.mp hg
  obtain ⟨-, h2'⟩ := g'.batchOf_eq_iff.mp hg'
  have hb : g.batchOf m = (g.batchOf m - 1) + 1 := by have := g.one_le_batchOf m; omega
  obtain ⟨h3, h4⟩ := g.batchOf_eq_iff.mp hb
  have hle : g.batchOf m - 1 ≤ ℓ := by
    by_contra hlt
    have := g.strictMono.monotone (show ℓ + 1 ≤ g.batchOf m - 1 by omega)
    omega
  refine ⟨g.batchOf m - 1, hle, hb, g'.batchOf_eq_iff.mpr ⟨by rw [← ht' _ hle]; exact h3, ?_⟩⟩
  rcases hle.lt_or_eq with h | h
  · rw [← ht' _ (by omega)]
    exact h4
  · rw [h]
    omega

variable (P : Measure R) [IsProbabilityMeasure P]

/-- **A mixture of batched learners is batched**: if every learner `alg u` is batched on `g`, so is
the learner that draws `u ∼ P` before the first round and plays `alg u`. -/
lemma isBatched_mixture {alg : R → Algorithm Unit 𝓐 𝓨} {g : Grid K}
    (hm : ∀ n a, Measurable fun x : R × (Hist Unit 𝓐 𝓨 n × Unit) ↦ (alg x.1).policy n x.2 {a})
    (hb : ∀ u, IsBatched (alg u) g) : IsBatched (Algorithm.mixture P alg hm) g := by
  intro n h h' ha hy
  refine Algorithm.policy_mixture_congr P alg hm hm (fun u ↦ ?_) fun u ↦ hb u n h h' ha hy
  refine density_uniform_congr_of_seesRewardsUpTo (fun m hmn ↦ (hb u m).mono ?_) ha hy
  -- the last end before the round `m < n` is not after the last end before `n`
  by_contra hlt
  have h1 := g.t_batchOf_sub_one_le m
  have h2 := g.lt_t_batchOf n
  have h3 := g.strictMono.lt_iff_lt.mp (not_le.mp hlt)
  have h4 := g.strictMono.monotone (show g.batchOf n ≤ g.batchOf m - 1 by omega)
  omega

/-- **A mixture of families of the information model `𝓜_k` is in `𝓜_k`**: the internal
randomisation `u ∼ P` has the same law on all the grids. -/
lemma infoModel_mixture {k : ℕ∞} {alg : R → Grid K → Algorithm Unit 𝓐 𝓨}
    (hm : ∀ g n a, Measurable fun x : R × (Hist Unit 𝓐 𝓨 n × Unit) ↦
      (alg x.1 g).policy n x.2 {a}) (hk : ∀ u, InfoModel k (alg u)) :
    InfoModel k fun g ↦ Algorithm.mixture P (alg · g) (hm g) where
  isBatched g := isBatched_mixture P (hm g) fun u ↦ (hk u).isBatched g
  policy_eq g g' ℓ n hg hg' ht := by
    have ht1 (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ ℓ) : g.t j = g'.t j :=
      ht j h1 ((Nat.cast_le.mpr h2).trans le_self_add)
    have hp (u : R) (m : ℕ) (hmn : m ≤ n) : (alg u g).policy m = (alg u g').policy m := by
      obtain ⟨ℓ', hℓ', h1, h2⟩ := Grid.exists_batchOf_eq hg hg' ht1 hmn
      exact (hk u).policy_eq g g' ℓ' m h1 h2 fun j hj hj' ↦
        ht j hj (hj'.trans (by gcongr))
    ext1 p
    refine Algorithm.policy_mixture_congr P _ (hm g) (hm g') (fun u ↦ ?_) fun u ↦ by
      rw [hp u n le_rfl]
    exact density_uniform_congr_of_policy_eq (fun m hmn ↦ hp u m hmn.le) p.1

end Incognita.BatchedBandits
