/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.BatchedBandits.WaterLevel
public import Incognita.P014.BenchmarkBounds
public import Incognita.P014.PrepareRun

/-! # P014, `lem:sharing`: one batch of a grid without hurried end

* `sum_mul_le_of_greedy`: a vector that serves the largest weights first maximises a linear
  function under a constraint on the sum.
* `Prepare.score_le_of_action_eq`: in the last rounds of a batch the arms are pulled by decreasing
  empirical mean.
* `Prepare.sum_gap_mul_pullCount_le`: Lemma `lem:sharing` on a run that follows the rules.
* `prepare_sharing`: Lemma `lem:sharing`, the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- [INC-P014, proof of Lemma `lem:sharing`] The greedy vector `p ≥ 0` maximises
`∑ w_c q_c` over the vectors `0 ≤ q ≤ P`: if some arm `c` is not served completely, then only arms
of weight at least `w_c` are served, and the sum of `p` is at least that of `q`. -/
lemma sum_mul_le_of_greedy {α : Type*} {S : Finset α} {w p q P : α → ℝ}
    (hw : ∀ c ∈ S, 0 ≤ w c) (hp : ∀ c ∈ S, 0 ≤ p c) (hq : ∀ c ∈ S, 0 ≤ q c)
    (hqP : ∀ c ∈ S, q c ≤ P c)
    (h : ∀ c ∈ S, p c < P c → (∀ b ∈ S, 0 < p b → w c ≤ w b) ∧ ∑ b ∈ S, q b ≤ ∑ b ∈ S, p b) :
    ∑ c ∈ S, w c * q c ≤ ∑ c ∈ S, w c * p c := by
  classical
  rcases (S.filter fun c ↦ p c < P c).eq_empty_or_nonempty with hT | hT
  · refine Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left ?_ (hw c hc)
    exact (hqP c hc).trans (not_lt.1 (Finset.filter_eq_empty_iff.1 hT hc))
  -- the largest weight `w_{c₀}` of an arm that is not served completely is a threshold
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image _ w hT
  obtain ⟨hS, hlt⟩ := Finset.mem_filter.1 hc₀
  obtain ⟨hserved, hsum⟩ := h c₀ hS hlt
  have h1 : ∑ c ∈ S, (w c - w c₀) * (q c - p c) ≤ 0 := Finset.sum_nonpos fun c hc ↦ by
    rcases lt_or_ge (p c) (P c) with h2 | h2
    · have h3 := hmax c (Finset.mem_filter.2 ⟨hc, h2⟩)
      rcases (hp c hc).eq_or_lt with h4 | h4
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hq c hc])
      · simp [le_antisymm h3 (hserved c hc h4)]
    · have h3 := hqP c hc
      rcases (hp c hc).eq_or_lt with h4 | h4
      · have h5 := hq c hc
        simp [show q c - p c = 0 by linarith]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hserved c hc h4)) (by linarith)
  have h2 : ∑ c ∈ S, (w c - w c₀) * (q c - p c) = ∑ c ∈ S, w c * q c - ∑ c ∈ S, w c * p c -
      w c₀ * (∑ c ∈ S, q c - ∑ c ∈ S, p c) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have h3 := mul_nonneg (hw c₀ hS) (sub_nonneg.2 hsum)
  linarith

namespace Prepare

variable {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] {P : Prepare.Input} {e : Fin K ≃ α}
  {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ}

/-- [INC-P014, Definition `def:prepare`, (d)] Once an arm `c ≠ d_ℓ` has been pulled in batch
`ℓ + 1`, the arms pulled later in the batch are not `d_ℓ`, and their empirical means at `t_ℓ` are at
most that of `c`. -/
lemma score_le_of_action_eq (hω : P.Follows e ω) (hℓ : P.k₀ ≤ ℓ) {n n' : ℕ} (h1 : P.t ℓ ≤ n)
    (h2 : n < n') (h3 : n' < P.t (ℓ + 1))
    (hc : IT.action n ω ≠ P.played e ℓ (IT.hist (P.t ℓ) ω)) :
    IT.action n' ω ≠ P.played e ℓ (IT.hist (P.t ℓ) ω) ∧
      HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ) (IT.action n' ω) ≤
        HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ) (IT.action n ω) := by
  have hturn := (action_eq_iff_isTurn hω hℓ h1 (h2.trans h3) hc).1 rfl
  obtain ⟨b, hb⟩ := LastRounds.exists_isTurn_iff.2 ⟨show 1 ≤ P.t (ℓ + 1) - n' by omega,
    (show P.t (ℓ + 1) - n' ≤ P.t (ℓ + 1) - n by omega).trans
      (LastRounds.exists_isTurn_iff.1 ⟨_, hturn⟩).2⟩
  have hbd : b ≠ P.played e ℓ (IT.hist (P.t ℓ) ω) := fun h ↦ by
    have h4 : P.missing e ℓ (IT.hist (P.t ℓ) ω) b = 0 := by
      rw [Prepare.Input.missing, ite_eq_left h]
    have := hb.1
    have := hb.2
    omega
  rw [(action_eq_iff_isTurn hω hℓ (h1.trans h2.le) h3 hbd).2 hb]
  refine ⟨hbd, ?_⟩
  by_cases hbc : b = IT.action n ω
  · rw [hbc]
  rcases LastRounds.isBefore_or_isBefore (e := e)
    (f := HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ)) hbc with h | h
  · have := hb.lt_of_isBefore hturn h
    omega
  · exact h.elim le_of_lt fun h ↦ h.1.le

/-- [INC-P014, Lemma `lem:sharing`] The claim on a run that follows the rules. The factor of `η` can
be `1`: two vectors between `0` and `P` differ by at most `P`. -/
lemma sum_gap_mul_pullCount_le [Fintype α] [MeasurableSpace α] {ν : Kernel α ℝ}
    (hω : P.Follows e ω) (hℓ : P.k₀ ≤ ℓ) {t : ℕ} (ht : P.t ℓ ≤ t) (ht' : t < P.t (ℓ + 1)) {η : ℝ}
    (hη : ∀ c, |HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ) c - ∫ y, id y ∂(ν c)| ≤ η)
    (hd : gap ν (P.played e ℓ (IT.hist (P.t ℓ) ω)) = 0) (hη' : η < minGap ν / 2) :
    ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c * (pullCount IT.action c t ω : ℝ) ≤
      sharingValue (Finset.univ.filter fun c ↦ 0 < gap ν c) (gap ν)
        (fun c ↦ (pullCount IT.action c (P.t ℓ) ω : ℝ))
        (fun (_ : Unit) c ↦ (pullCount IT.action c (P.t (ℓ + 1)) ω : ℝ))
        (fun _ ↦ (P.t (ℓ + 1) : ℝ) - t) +
      η * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
        (pullCount IT.action c (P.t (ℓ + 1)) ω : ℝ) := by
  set S := Finset.univ.filter fun c ↦ 0 < gap ν c
  have hS {c : α} (hc : c ∈ S) : 0 < gap ν c := (Finset.mem_filter.1 hc).2
  set f := HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ)
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  have hgap (c : α) : gap ν c = ms - ∫ y, id y ∂(ν c) := rfl
  set N : ℕ → α → ℝ := fun u c ↦ (pullCount IT.action c u ω : ℝ)
  have hN {u v : ℕ} (h : u ≤ v) (c : α) : N u c ≤ N v c := Nat.cast_le.2 (pullCount_mono _ h ω)
  have hN0 (u : ℕ) (c : α) : 0 ≤ N u c := Nat.cast_nonneg _
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη (P.played e ℓ (IT.hist (P.t ℓ) ω)))
  -- the estimated gaps are close to the gaps, hence positive
  have hest (c : α) : gap ν c - η ≤ ms - f c ∧ ms - f c ≤ gap ν c + η := by
    have := abs_le.1 (hη c)
    rw [hgap]
    exact ⟨by linarith, by linarith⟩
  have hSd {c : α} (hc : c ∈ S) : c ≠ P.played e ℓ (IT.hist (P.t ℓ) ω) := fun h ↦ by
    have := hS hc
    rw [h, hd] at this
    exact this.false
  -- the minimum is attained at some `κ`
  obtain ⟨κ, ⟨hκ, hκ'⟩, hval⟩ := (isLeast_sharingValue (S := S) (w := gap ν) (lo := N (P.t ℓ))
    (m := fun (_ : Unit) ↦ N (P.t (ℓ + 1))) (D := fun _ ↦ (P.t (ℓ + 1) : ℝ) - t)
    (fun c hc ↦ hS hc) (fun c _ ↦ hN0 _ c)
    ⟨N (P.t (ℓ + 1)), fun c _ ↦ hN (ht.trans ht'.le) c, fun _ ↦ by simpa using ht'.le⟩).1
  -- the pulls `p` of the last rounds are greedy, compared with `q = max(m - κ, 0)`
  have hgreedy := sum_mul_le_of_greedy (S := S) (w := fun c ↦ ms - f c)
    (p := fun c ↦ N (P.t (ℓ + 1)) c - N t c) (q := fun c ↦ max (N (P.t (ℓ + 1)) c - κ c) 0)
    (P := fun c ↦ N (P.t (ℓ + 1)) c - N (P.t ℓ) c)
    (fun c hc ↦ by linarith [(hest c).1, minGap_le (hS hc)])
    (fun c _ ↦ sub_nonneg.2 (hN ht'.le c)) (fun _ _ ↦ le_max_right _ _)
    (fun c hc ↦ max_le (sub_le_sub_left (hκ c hc) _) (sub_nonneg.2 (hN (ht.trans ht'.le) c)))
    fun c hc hlt ↦ by
      -- `c` is pulled before the round `t`, so only arms after `c` are pulled from `t` on
      obtain ⟨n, h1, h2, h3⟩ := exists_action_eq_of_pullCount_lt (A := IT.action) (c := c)
        (Nat.cast_lt.1 (sub_lt_sub_iff_left _ |>.1 hlt))
      have hafter (n' : ℕ) (h4 : t ≤ n') (h5 : n' < P.t (ℓ + 1)) : f (IT.action n' ω) ≤ f c :=
        h3 ▸ (score_le_of_action_eq hω hℓ h1 (h2.trans_le h4) h5 (h3.symm ▸ hSd hc)).2
      refine ⟨fun b _ hb ↦ ?_, (hκ' ()).trans_eq ?_⟩
      · obtain ⟨n', h4, h5, rfl⟩ := exists_action_eq_of_pullCount_lt (A := IT.action) (c := b)
          (Nat.cast_lt.1 (sub_pos.1 hb))
        exact sub_le_sub_left (hafter n' h4 h5) _
      · have h6 := card_filter_mem_eq_sum (A := IT.action) (ω := ω) S ht'.le
        rw [Finset.filter_true_of_mem fun n' hn' ↦ ?_, Nat.card_Ico] at h6
        · rw [← Nat.cast_sub ht'.le, h6, Nat.cast_sum]
          exact Finset.sum_congr rfl fun b _ ↦ Nat.cast_sub (pullCount_mono _ ht'.le ω)
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have h7 := hafter n' (Finset.mem_Ico.1 hn').1 (Finset.mem_Ico.1 hn').2
          linarith [(hest c).1, (hest (IT.action n' ω)).2, minGap_le (hS hc)]
  rw [← hval, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- arm by arm, up to the difference of the two sides of `hgreedy`
  have hterm (c : α) (hc : c ∈ S) : gap ν c * N t c ≤ gap ν c * κ c + η * N (P.t (ℓ + 1)) c +
      ((ms - f c) * max (N (P.t (ℓ + 1)) c - κ c) 0 -
        (ms - f c) * (N (P.t (ℓ + 1)) c - N t c)) := by
    set m := N (P.t (ℓ + 1)) c
    set q := max (m - κ c) 0
    have h1 : m - q ≤ κ c := by linarith [le_max_left (m - κ c) 0]
    have h2 : 0 ≤ q := le_max_right _ _
    have h3 : q ≤ m := max_le (by linarith [hκ c hc, hN0 (P.t ℓ) c]) (hN0 _ c)
    have h4 : |q - (m - N t c)| ≤ m := abs_le.2
      ⟨by linarith [hN0 t c], by linarith [hN ht'.le c]⟩
    have h5 : |gap ν c - (ms - f c)| ≤ η := abs_le.2
      ⟨by linarith [(hest c).2], by linarith [(hest c).1]⟩
    have h6 : (gap ν c - (ms - f c)) * (q - (m - N t c)) ≤ η * m :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul h5 h4 (abs_nonneg _) hη0))
    have h7 := mul_le_mul_of_nonneg_left h1 (hS hc).le
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  linarith

end Prepare

/-- **One batch of a grid without hurried end** [INC-P014, Lemma `lem:sharing`]: the paper's proof,
on almost every run (`ae_follows_prepare`). That no end is hurried, that `ν ∈ 𝒫` and that the plan
satisfies `IsPlan` are not used, and the bound holds with `η` in the place of `2 η`. -/
@[nolint unusedArguments]
theorem prepare_sharing {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (_hplan : IsPlan ψ γ) (_hcalm : ∀ ℓ, 1 ≤ ℓ → ¬ g.IsHurried ψ ℓ)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ 1)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (_hν : ν ∈ unitBandits α)
    (_hsub : ∃ a : α, 0 < gap ν a) :
    ∀ᵐ ω ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν)),
      ∀ k, 1 ≤ k → ∀ t, g.t k ≤ t → t < g.t (k + 1) →
        ∀ η : ℝ, η = ⨆ c, |HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) c - ∫ y, id y ∂(ν c)| →
          gap ν (P.played e k (IT.hist (g.t k) ω)) = 0 → η < minGap ν / 2 →
          ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
              gap ν c * (pullCount IT.action c t ω : ℝ) ≤
            sharingValue (Finset.univ.filter fun c ↦ 0 < gap ν c) (gap ν)
              (fun c ↦ (pullCount IT.action c (g.t k) ω : ℝ))
              (fun (_ : Unit) c ↦ (pullCount IT.action c (g.t (k + 1)) ω : ℝ))
              (fun _ ↦ (g.t (k + 1) : ℝ) - t) +
            2 * η * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
              (pullCount IT.action c (g.t (k + 1)) ω : ℝ) := by
  subst hP
  filter_upwards [ae_follows_prepare e g ψ γ ν] with ω hω k hk t ht ht' η hη hd hη'
  have hle (c : α) : |HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) c - ∫ y, id y ∂(ν c)| ≤ η :=
    hη ▸ le_ciSup (f := fun c ↦ |HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) c -
      ∫ y, id y ∂(ν c)|) (Set.finite_range _).bddAbove c
  refine (Prepare.sum_gap_mul_pullCount_le hω hk ht ht' hle hd hη').trans
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) _)
  linarith [(abs_nonneg _).trans (hle (Classical.arbitrary α))]

end Incognita.P014
