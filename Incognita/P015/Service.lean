/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.P015.Noise
public import Incognita.P015.RankConstants
public import LMLExplore.Data.Nat.Log

/-! # P015, `lem:service`: the targets are served

Proof of the frozen statement `Incognita.Statements.P015.targets_served` [INC-P015, Lemma
`lem:service`]. A run of `NAP` is an element `ω` of the canonical space whose actions follow the
rule `NAP.next`; almost every run is one.

* `target_mono`: the targets are non-decreasing in the round `s`.
* `target_hist`, `batch_rule`: during batch `ℓ + 1` the targets are those computed at `t_ℓ`, and a
  round either pulls an arm below its target, or pulls the leader when no arm is below its target.
* `eventually_mul_add_lt`: the targets at `2 t_{ℓ+1}` and `t_ℓ` are small compared with `t_{ℓ+1}`.
* `exists_served`: the lemma along one run, with a rank that depends on the pair used at `t_ℓ` only.

For the lower bound the paper follows the rounds up to a power of `2`. Here the other arms have
fewer than `t_{ℓ+1} / 2` pulls in all, so the leader is pulled at a round of the second half of
`[0, t_{ℓ+1})`, and at that round every target is reached.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

section Lemmas

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}

/-! ### Signs and monotonicity -/

lemma dispersion_le_evidence (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    NAP.dispersion g ℓ h ≤ NAP.evidence g ℓ h a :=
  le_add_of_nonneg_right (Real.iSup_nonneg fun c ↦
    mul_nonneg (mul_nonneg (by norm_num) (NAP.effSize_nonneg g ℓ h a c)) (sq_nonneg _))

lemma evidence_nonneg (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    0 ≤ NAP.evidence g ℓ h a :=
  (dispersion_nonneg g ℓ h).trans (dispersion_le_evidence g ℓ h a)

lemma net_mono (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) {s s' r lam : ℝ} (hs : 0 < s)
    (hss : s ≤ s') (hr : 0 < r) (hlam : 0 ≤ lam) :
    NAP.net g ℓ h a s r lam ≤ NAP.net g ℓ h a s' r lam := by
  have := Real.log_le_log hs hss
  unfold NAP.net
  gcongr

omit [Fintype α] in
lemma planCap_mono (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) {s s' : ℝ} (hs : 0 < s)
    (hss : s ≤ s') : NAP.planCap g ℓ h a s ≤ NAP.planCap g ℓ h a s' := by
  have := Real.log_le_log hs hss
  unfold NAP.planCap
  gcongr

section Plan

variable [Nonempty α] (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α)

lemma planNum_nonneg {s r lam : ℝ} (hr : 0 ≤ r) : 0 ≤ NAP.planNum e g ℓ h a s r lam :=
  mul_nonneg (mul_nonneg hr (NAP.effSize_nonneg g ℓ h _ _)) (le_max_right _ _)

lemma planDen_nonneg {s r lam : ℝ} : 0 ≤ NAP.planDen e g ℓ h a s r lam := le_max_right _ _

lemma plan_le_planCap (s r lam : ℝ) : NAP.plan e g ℓ h a s r lam ≤ NAP.planCap g ℓ h a s := by
  unfold NAP.plan
  split_ifs
  · unfold NAP.planCap
    positivity
  · exact le_rfl
  · exact min_le_right _ _

/-- A plan is non-decreasing in the round: its numerator and its second term increase, and its
denominator decreases. -/
lemma plan_mono {s s' r lam : ℝ} (hs : 0 < s) (hss : s ≤ s') (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    NAP.plan e g ℓ h a s r lam ≤ NAP.plan e g ℓ h a s' r lam := by
  have hB : NAP.budget g ℓ h s r lam ≤ NAP.budget g ℓ h s' r lam := by
    have := Real.log_le_log hs hss
    have := g.one_le_ratio ℓ
    unfold NAP.budget
    gcongr
  have hnum : NAP.planNum e g ℓ h a s r lam ≤ NAP.planNum e g ℓ h a s' r lam := by
    have := NAP.effSize_nonneg g ℓ h a (NAP.leader e g ℓ h)
    unfold NAP.planNum
    gcongr
  have hden : NAP.planDen e g ℓ h a s' r lam ≤ NAP.planDen e g ℓ h a s r lam := by
    unfold NAP.planDen
    gcongr
  have hcap := planCap_mono g ℓ h a hs hss
  have h0 := planNum_nonneg e g ℓ h a (s := s) (lam := lam) hr
  have hd0 := planDen_nonneg e g ℓ h a (s := s') (r := r) (lam := lam)
  have hc0 : 0 ≤ NAP.planCap g ℓ h a s' := by unfold NAP.planCap; positivity
  by_cases h1 : NAP.planNum e g ℓ h a s r lam = 0
  · rw [NAP.plan, ite_eq_left h1, NAP.plan]
    split_ifs
    · exact le_rfl
    · exact hc0
    · exact le_min (div_nonneg (h0.trans hnum) hd0) hc0
  have h1' : NAP.planNum e g ℓ h a s' r lam ≠ 0 := ((h0.lt_of_ne' h1).trans_le hnum).ne'
  by_cases h2 : NAP.planDen e g ℓ h a s' r lam = 0
  · rw [NAP.plan.eq_def e g ℓ h a s', ite_eq_right h1', ite_eq_left h2]
    exact (plan_le_planCap e g ℓ h a s r lam).trans hcap
  have h2' : 0 < NAP.planDen e g ℓ h a s' r lam := hd0.lt_of_ne' h2
  rw [NAP.plan, NAP.plan, ite_eq_right h1, ite_eq_right h1', ite_eq_right h2,
    ite_eq_right (h2'.trans_le hden).ne']
  exact min_le_min (div_le_div₀ (h0.trans hnum) hnum h2' hden) hcap

/-- [INC-P015, proof of Lemma `lem:service`, Step 1] The targets are non-decreasing in the round. -/
lemma target_mono {b w s s' : ℝ} (hb : 0 < b) (hw : w ∈ Set.Ioc 0 1) (hs : 0 < s) (hss : s ≤ s') :
    NAP.target e g b w ℓ h a s ≤ NAP.target e g b w ℓ h a s' := by
  obtain ⟨hw0, hw1⟩ := hw
  have hx := g.one_le_ratio ℓ
  exact max_le_max (max_le_max (net_mono g ℓ h a hs hss hb (by positivity))
      (plan_mono e g ℓ h a hs hss hb.le (by positivity)))
    (max_le_max (net_mono g ℓ h a hs hss (by norm_num) (by linarith))
      (plan_mono e g ℓ h a hs hss (by norm_num) (by norm_num)))

/-- [INC-P015, proof of Lemma `lem:service`, Step 1] The size of a target at a round `s ≥ 1`. -/
lemma target_le {b w s : ℝ} (hb : 0 < b) (hw : w ∈ Set.Ioc 0 1) (hs : 1 ≤ s) :
    NAP.target e g b w ℓ h a s ≤ Real.exp ((1 + w / 4) * g.ratio ℓ / b * Real.log s) +
      Real.exp ((1 - w / 4) * Real.log s) + NAP.planCap g ℓ h a s := by
  obtain ⟨hw0, hw1⟩ := hw
  have hx := g.one_le_ratio ℓ
  have hlog := Real.log_nonneg hs
  have hI := evidence_nonneg g ℓ h a
  have hcap : 0 ≤ NAP.planCap g ℓ h a s := by unfold NAP.planCap; positivity
  have hnet : ∀ r lam : ℝ, 0 < r → 0 ≤ lam →
      NAP.net g ℓ h a s r lam ≤ Real.exp (lam / r * Real.log s) := fun r lam hr hlam ↦ by
    rw [NAP.net, one_div, div_mul_eq_mul_div, div_eq_inv_mul]
    gcongr
    exact max_le (by linarith) (by positivity)
  have h1 := hnet b ((1 + w / 4) * g.ratio ℓ) hb (by positivity)
  have h2 := hnet (1 / 2) (1 / 2 - w / 8) (by norm_num) (by linarith)
  rw [show (1 / 2 - w / 8) / (1 / 2) = 1 - w / 4 by ring] at h2
  have h3 := Real.exp_pos ((1 + w / 4) * g.ratio ℓ / b * Real.log s)
  have h4 := Real.exp_pos ((1 - w / 4) * Real.log s)
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · linarith
  · linarith [plan_le_planCap e g ℓ h a s b ((1 + w) * g.ratio ℓ)]
  · linarith
  · linarith [plan_le_planCap e g ℓ h a s (1 / 2) (1 / 2)]

lemma target_pos (b w s : ℝ) : 0 < NAP.target e g b w ℓ h a s :=
  (Real.exp_pos _).trans_le ((le_max_left _ _).trans (le_max_left _ _))

end Plan

/-! ### The rule during a batch -/

section Run

variable [Nonempty α] {e : Fin K ≃ α} {g : Grid K} {ℓ : ℕ} {ω : ℕ → Round Unit α ℝ}

omit [Fintype α] in
lemma leader_hist (hn : g.t ℓ ≤ n) :
    NAP.leader e g ℓ (IT.hist n ω) = NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) :=
  congrArg (firstArgmax e) (funext fun c ↦
    HY.pseudoMean_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hn 0 c)

/-- During batch `ℓ + 1` the targets are those computed at `t_ℓ`. -/
lemma target_hist (hn : g.t ℓ ≤ n) (b w : ℝ) (a : α) (s : ℝ) :
    NAP.target e g b w ℓ (IT.hist n ω) a s = NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω) a s := by
  have hm : HY.pseudoMean 0 (IT.hist n ω) (g.t ℓ) =
      HY.pseudoMean 0 (IT.hist (g.t ℓ) ω) (g.t ℓ) := funext fun c ↦
    HY.pseudoMean_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hn 0 c
  have hc : HY.count (IT.hist n ω) (g.t ℓ) = HY.count (IT.hist (g.t ℓ) ω) (g.t ℓ) :=
    funext fun c ↦
      HY.count_history_eq (O := IT.obs) (A := IT.action) (Y := IT.feedback) hn c
  have hd : NAP.dispersion g ℓ (IT.hist n ω) = NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω) := by
    rw [NAP.dispersion, NAP.dispersion, hm]
    exact information_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) hn _
  have hnet : ∀ r lam, NAP.net g ℓ (IT.hist n ω) a s r lam =
      NAP.net g ℓ (IT.hist (g.t ℓ) ω) a s r lam := fun r lam ↦ by
    simp only [NAP.net, NAP.evidence, NAP.effSize, hm, hc, hd]
  have hplan : ∀ r lam, NAP.plan e g ℓ (IT.hist n ω) a s r lam =
      NAP.plan e g ℓ (IT.hist (g.t ℓ) ω) a s r lam := fun r lam ↦ by
    have h1 : NAP.planNum e g ℓ (IT.hist n ω) a s r lam =
        NAP.planNum e g ℓ (IT.hist (g.t ℓ) ω) a s r lam := by
      simp only [NAP.planNum, NAP.budget, NAP.effSize, leader_hist hn, hc, hd]
    have h2 : NAP.planDen e g ℓ (IT.hist n ω) a s r lam =
        NAP.planDen e g ℓ (IT.hist (g.t ℓ) ω) a s r lam := by
      simp only [NAP.planDen, NAP.separation, NAP.budget, NAP.effSize, leader_hist hn, hm, hc, hd]
    have h3 : NAP.planCap g ℓ (IT.hist n ω) a s = NAP.planCap g ℓ (IT.hist (g.t ℓ) ω) a s := by
      rw [NAP.planCap, NAP.planCap, hc]
    rw [NAP.plan, NAP.plan, h1, h2, h3]
  simp only [NAP.target, hnet, hplan]

/-- **The rule at a round of batch `ℓ + 1`** [INC-P015, Algorithm `alg:nap`]: either the pulled arm
is not the leader and is below its target, or the leader is pulled and no other arm is below its
target. -/
lemma batch_rule {β w : ℕ → ℝ} (hrun : ∀ n, IT.action n ω = NAP.next e g β w n (IT.hist n ω))
    (hℓ : 1 ≤ ℓ) (h1 : g.t ℓ ≤ n) (h2 : n < g.t (ℓ + 1)) :
    (IT.action n ω ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) ∧
        (pullCount IT.action (IT.action n ω) n ω : ℝ) <
          NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) (IT.action n ω) (NAP.roundPow n)) ∨
      (IT.action n ω = NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) ∧
        ∀ c, c ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) →
          min (NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) c (NAP.roundPow n))
            (NAP.roundPow n / (4 * K)) ≤ (pullCount IT.action c n ω : ℝ)) := by
  have hb : g.batchOf n = ℓ + 1 := g.batchOf_eq_iff.2 ⟨h1, h2⟩
  have hiff (c : α) : NAP.IsBelowTarget e g (β ℓ) (w ℓ) ℓ (IT.hist n ω) c ↔
      c ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) ∧ (pullCount IT.action c n ω : ℝ) <
        min (NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) c (NAP.roundPow n))
          (NAP.roundPow n / (4 * K)) := by
    have hp : pullCount' n (IT.hist n ω) c = pullCount IT.action c n ω := by
      rw [← IT.history_obs_action_feedback, ← pullCount_eq_pullCount']
    rw [NAP.IsBelowTarget, leader_hist h1, target_hist h1, hp]
  by_cases hex : ∃ c, NAP.IsBelowTarget e g (β ℓ) (w ℓ) ℓ (IT.hist n ω) c
  · have h := (NAP.next_of_exists e g β w hℓ hb _ hex).1
    rw [← hrun n, hiff] at h
    exact Or.inl ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
  · have h := NAP.next_of_forall_not e g β w hℓ hb _ (not_exists.1 hex)
    rw [← hrun n, leader_hist h1] at h
    refine Or.inr ⟨h, fun c hc ↦ not_lt.1 fun hlt ↦ hex ⟨c, (hiff c).2 ⟨hc, hlt⟩⟩⟩

end Run

/-! ### The targets are small -/

/-- [INC-P015, proof of Lemma `lem:service`, Step 1] The bound of `target_le` at `s = 2 t_{ℓ+1}` and
`t_ℓ` are small compared with `t_{ℓ+1}`. -/
lemma eventually_mul_add_lt {x : ℝ} (hx : 1 < x) {g : Grid K} (hg : Tendsto g.ratio atTop (𝓝 x))
    {b w : ℝ} (hw : w ∈ Set.Ioc 0 1) (hb : (1 + w) * x ≤ b) :
    ∀ᶠ ℓ in atTop, 8 * K * ((g.t ℓ : ℝ) +
      (Real.exp ((1 + w / 4) * g.ratio ℓ / b * Real.log (2 * g.t (ℓ + 1))) +
        Real.exp ((1 - w / 4) * Real.log (2 * g.t (ℓ + 1))) +
        g.t ℓ * max (Real.log (2 * g.t (ℓ + 1))) 1 ^ 2) + 1) < g.t (ℓ + 1) := by
  obtain ⟨hw0, hw1⟩ := hw
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hlt : max (max ((1 + w / 4) * x / b) (1 - w / 4)) x⁻¹ < 1 := by
    refine max_lt (max_lt ?_ (by linarith)) (inv_lt_one_of_one_lt₀ hx)
    rw [div_lt_one hb0]
    nlinarith
  obtain ⟨θ, hθ, hθ1⟩ := exists_between hlt
  obtain ⟨hθ, hθ3⟩ := max_lt_iff.1 hθ
  obtain ⟨hθa, hθ2⟩ := max_lt_iff.1 hθ
  have hS := tendsto_log_mul_t_succ_div_log_t hg two_pos
  have hy : Tendsto (fun ℓ ↦ Real.log (2 * g.t (ℓ + 1))) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_iff_nat 1).2 g.strictMono.tendsto_atTop)).const_mul_atTop two_pos)
  have hdecay : Tendsto (fun y : ℝ ↦ 80 * K * (y ^ 2 * Real.exp (-((1 - θ) * y)))) atTop
      (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hθ1))
    have h2 := h1.const_mul (80 * K / (1 - θ) ^ 2)
    rw [mul_zero] at h2
    refine h2.congr fun y ↦ ?_
    have : (1 - θ) ≠ 0 := (sub_pos.2 hθ1).ne'
    simp only [Function.comp_apply, id_eq]
    field_simp
  filter_upwards [((hg.const_mul (1 + w / 4)).div_const b).eventually_lt_const hθa,
    (hS.inv₀ hx0.ne').eventually_lt_const hθ3, hy.eventually_ge_atTop 1,
    (hdecay.comp hy).eventually_lt_const one_pos, eventually_ge_atTop 1] with ℓ h1 h3 h4 h5 hℓ
  have hT : (0 : ℝ) < g.t (ℓ + 1) := g.t_pos (by omega)
  have hexp : Real.exp (Real.log (2 * g.t (ℓ + 1))) = 2 * g.t (ℓ + 1) :=
    Real.exp_log (by positivity)
  simp only [Function.comp_apply] at h5
  set y := Real.log (2 * g.t (ℓ + 1))
  have hy0 : 0 < y := by linarith
  have ht : (g.t ℓ : ℝ) ≤ Real.exp (θ * y) := by
    rw [← g.exp_logEnd hℓ, Real.exp_le_exp]
    rw [inv_div, div_lt_iff₀ hy0] at h3
    exact h3.le
  have hE1 : Real.exp ((1 + w / 4) * g.ratio ℓ / b * y) ≤ Real.exp (θ * y) := by gcongr
  have hE2 : Real.exp ((1 - w / 4) * y) ≤ Real.exp (θ * y) := by gcongr
  have hE0 : 1 ≤ Real.exp (θ * y) :=
    Real.one_le_exp (mul_nonneg ((inv_pos.2 hx0).trans hθ3).le hy0.le)
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ h4
  have ht2 : (g.t ℓ : ℝ) * y ^ 2 ≤ Real.exp (θ * y) * y ^ 2 := by gcongr
  have hEy : Real.exp (θ * y) ≤ Real.exp (θ * y) * y ^ 2 := le_mul_of_one_le_right (by linarith) hy2
  rw [max_eq_left h4]
  have hsplit : Real.exp (-((1 - θ) * y)) * Real.exp y = Real.exp (θ * y) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 := mul_lt_mul_of_pos_right h5 (Real.exp_pos y)
  rw [one_mul, show 80 * (K : ℝ) * (y ^ 2 * Real.exp (-((1 - θ) * y))) * Real.exp y =
    80 * K * (y ^ 2 * (Real.exp (-((1 - θ) * y)) * Real.exp y)) by ring, hsplit, hexp] at h6
  calc _ ≤ 8 * (K : ℝ) * (5 * (Real.exp (θ * y) * y ^ 2)) := by
        gcongr
        linarith
    _ < g.t (ℓ + 1) := by linarith

/-! ### The targets are served -/

/-- [INC-P015, Lemma `lem:service`] along one run, when the targets are at most `M`, and `M` and
`t_ℓ` are small compared with `t_{ℓ+1}`. -/
lemma served_of_le [Nonempty α] {e : Fin (Fintype.card α) ≃ α} {g : Grid (Fintype.card α)} {ℓ : ℕ}
    {ω : ℕ → Round Unit α ℝ} {β w : ℕ → ℝ}
    (hrun : ∀ n, IT.action n ω = NAP.next e g β w n (IT.hist n ω)) (hℓ : 1 ≤ ℓ) (hb : 0 < β ℓ)
    (hw : w ℓ ∈ Set.Ioc 0 1) {M : ℝ}
    (hM : ∀ a, NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) a (2 * g.t (ℓ + 1)) ≤ M)
    (hbig : 8 * Fintype.card α * ((g.t ℓ : ℝ) + M + 1) < g.t (ℓ + 1)) :
    (∀ a, a ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) →
      NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) a (g.t (ℓ + 1) / 2) ≤
        pullCount IT.action a (g.t (ℓ + 1)) ω ∧
      (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ≤ max (pullCount IT.action a (g.t ℓ) ω : ℝ)
        (NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) a (2 * g.t (ℓ + 1))) + 1) ∧
    (g.t (ℓ + 1) : ℝ) / 2 ≤
      pullCount IT.action (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω)) (g.t (ℓ + 1)) ω := by
  set T := g.t (ℓ + 1) with hTdef
  set L := NAP.leader e g ℓ (IT.hist (g.t ℓ) ω) with hL
  set tgt := NAP.target e g (β ℓ) (w ℓ) ℓ (IT.hist (g.t ℓ) ω) with htgt
  have htT : g.t ℓ ≤ T := g.strictMono.monotone ℓ.le_succ
  have hT : (0 : ℝ) < T := g.t_pos (by omega)
  have hK : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have ht0 : (0 : ℝ) ≤ g.t ℓ := Nat.cast_nonneg _
  have hM0 : 0 < M := (target_pos e g ℓ _ L _ _ _).trans_le (hM L)
  have hsmall : 8 * ((g.t ℓ : ℝ) + M + 1) < T := by nlinarith
  have hmono : ∀ a {s s' : ℝ}, 0 < s → s ≤ s' → tgt a s ≤ tgt a s' := fun a _ _ hs hss ↦
    target_mono e g ℓ _ a hb hw hs hss
  have hpow : ∀ n < T, (NAP.roundPow n : ℝ) ≤ 2 * T ∧ (n : ℝ) + 1 ≤ NAP.roundPow n := fun n hn ↦ by
    have h1 : n + 1 ≤ NAP.roundPow n := Nat.le_pow_clog one_lt_two _
    have h2 : NAP.roundPow n ≤ 2 * (n + 1) := Nat.pow_clog_le_mul two_ne_zero n.succ_ne_zero
    exact ⟨by exact_mod_cast h2.trans (by omega), by exact_mod_cast h1⟩
  -- the upper bound: at each pull the count is below the target
  have hup : ∀ a, a ≠ L → (pullCount IT.action a T ω : ℝ) ≤
      max (pullCount IT.action a (g.t ℓ) ω : ℝ) (tgt a (2 * T)) + 1 := fun a ha ↦ by
    have h := (pullCount_le_max_of_forall_add_one (A := IT.action) (c := a) (ω := ω)
      (g := fun _ ↦ tgt a (2 * T) + 1) monotone_const htT fun k hk1 hk2 hA ↦ ?_).1
    · refine h.trans (max_le ?_ ?_)
      · linarith [le_max_left (pullCount IT.action a (g.t ℓ) ω : ℝ) (tgt a (2 * T))]
      · linarith [le_max_right (pullCount IT.action a (g.t ℓ) ω : ℝ) (tgt a (2 * T))]
    · have h1 := (batch_rule hrun hℓ hk1 hk2).resolve_right fun h ↦ ha (hA ▸ h.1)
      rw [hA] at h1
      have h2 := hmono a (by linarith [(hpow k hk2).2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (hpow k hk2).1
      linarith [h1.2]
  have hupM : ∀ a, a ≠ L → (pullCount IT.action a T ω : ℝ) ≤ g.t ℓ + M + 1 := fun a ha ↦ by
    have h1 : (pullCount IT.action a (g.t ℓ) ω : ℝ) ≤ g.t ℓ := by exact_mod_cast pullCount_le a _ ω
    have h0 : (0 : ℝ) ≤ pullCount IT.action a (g.t ℓ) ω := Nat.cast_nonneg _
    have h2 := max_le_add_of_nonneg h0
      (target_pos e g ℓ (IT.hist (g.t ℓ) ω) a (β ℓ) (w ℓ) (2 * T)).le
    linarith [hup a ha, hM a]
  -- the leader has more than half of the pulls
  have hlead : (T : ℝ) / 2 < pullCount IT.action L T ω := by
    have h1 : ∑ a, (pullCount IT.action a T ω : ℝ) = T := by
      exact_mod_cast sum_pullCount (A := IT.action) (ω := ω) (t := T)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L)] at h1
    have h2 : ∑ a ∈ Finset.univ.erase L, (pullCount IT.action a T ω : ℝ) ≤
        Fintype.card α * (g.t ℓ + M + 1) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun a ha ↦
        hupM a (Finset.ne_of_mem_erase ha)).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ _
    linarith
  refine ⟨fun a ha ↦ ⟨?_, hup a ha⟩, hlead.le⟩
  -- a round `k` of the second half where the leader is pulled
  have hhalf : ((T / 2 : ℕ) : ℝ) ≤ T / 2 := Nat.cast_div_le
  have hcount : pullCount IT.action L (T / 2) ω < pullCount IT.action L T ω := by
    have h1 : (pullCount IT.action L (T / 2) ω : ℝ) ≤ (T / 2 : ℕ) := by
      exact_mod_cast pullCount_le L _ ω
    exact_mod_cast (h1.trans hhalf).trans_lt hlead
  obtain ⟨k, hk1, hk2, hA⟩ := exists_action_eq_of_pullCount_lt hcount
  have htk : g.t ℓ ≤ k := by
    have h1 : 8 * g.t ℓ < T := by
      have : (8 : ℝ) * g.t ℓ < T := by linarith
      exact_mod_cast this
    omega
  have h1 := ((batch_rule hrun hℓ htk hk2).resolve_left fun h ↦ h.1 hA).2 a ha
  obtain ⟨hp1, hp2⟩ := hpow k hk2
  have hkT : (T : ℝ) / 2 ≤ NAP.roundPow k := by
    have h2 : (T : ℝ) ≤ 2 * (k + 1) := by exact_mod_cast (by omega : T ≤ 2 * (k + 1))
    linarith
  have h3 : tgt a (NAP.roundPow k) ≤ NAP.roundPow k / (4 * Fintype.card α) := by
    refine ((hmono a (by linarith) hp1).trans (hM a)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [min_eq_left h3] at h1
  exact (hmono a (by linarith) hkT).trans (h1.trans (by exact_mod_cast pullCount_mono a hk2.le ω))

/-- [INC-P015, Lemma `lem:service`] along every run of `NAP`. The rank depends on the pair used at
`t_ℓ` only. -/
lemma exists_served [Nonempty α] {x : ℝ} (hx : 1 < x) {g : Grid (Fintype.card α)}
    (hg : Tendsto g.ratio atTop (𝓝 x)) (b w : ℝ) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ, ℓ₀ ≤ ℓ → ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → ∀ ω' : ℕ → Round Unit α ℝ,
      (∀ n, IT.action n ω' = NAP.next e g β ω n (IT.hist n ω')) →
      (∀ a, a ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω') →
        NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω') a (g.t (ℓ + 1) / 2) ≤
          pullCount IT.action a (g.t (ℓ + 1)) ω' ∧
        (pullCount IT.action a (g.t (ℓ + 1)) ω' : ℝ) ≤ max (pullCount IT.action a (g.t ℓ) ω' : ℝ)
          (NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω') a (2 * g.t (ℓ + 1))) + 1) ∧
      (g.t (ℓ + 1) : ℝ) / 2 ≤
        pullCount IT.action (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) (g.t (ℓ + 1)) ω' := by
  by_cases hbw : w ∈ Set.Ioc 0 1 ∧ (1 + w) * x ≤ b
  swap
  · refine ⟨1, le_rfl, fun ℓ hℓ e β ω hs hβ hω ↦ (hbw ?_).elim⟩
    rw [← hβ, ← hω]
    exact ⟨⟨hs.margin_pos ℓ hℓ, hs.margin_le_one ℓ hℓ⟩, hs.mul_le (by linarith) hℓ⟩
  obtain ⟨hw, hb⟩ := hbw
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (eventually_mul_add_lt hx hg hw hb)
  refine ⟨max ℓ₀ 1, le_max_right _ _, fun ℓ hℓ e β ω hs hβ hω ω' hrun ↦ ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos (by linarith [hw.1]) (by linarith)) hb
  have hT : (1 : ℝ) ≤ g.t (ℓ + 1) := by exact_mod_cast (g.two_le_t (by omega)).trans' one_le_two
  subst hβ hω
  refine served_of_le hrun (le_of_max_le_right hℓ) hb0 hw (fun a ↦ ?_)
    (hℓ₀ ℓ (le_of_max_le_left hℓ))
  refine (target_le e g ℓ _ a hb0 hw (by linarith)).trans ?_
  rw [NAP.planCap, count_hist]
  gcongr
  exact pullCount_le a _ ω'

end Lemmas

/-- [INC-P015, Lemma `lem:service`] The targets are served, and the leader has at least half of the
pulls. -/
theorem targets_served {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ → ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (∀ a, a ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω') →
          NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω') a (g.t (ℓ + 1) / 2) ≤
            pullCount IT.action a (g.t (ℓ + 1)) ω' ∧
          (pullCount IT.action a (g.t (ℓ + 1)) ω' : ℝ) ≤
            max (pullCount IT.action a (g.t ℓ) ω' : ℝ)
              (NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω') a (2 * g.t (ℓ + 1))) + 1) ∧
        (g.t (ℓ + 1) : ℝ) / 2 ≤
          pullCount IT.action (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) (g.t (ℓ + 1)) ω' := by
  obtain ⟨ℓ₀, -, h⟩ := exists_served (α := α) hx hg b w
  refine ⟨ℓ₀, fun ℓ hℓ e β ω hs hβ hω _ _ μ _ ↦ ?_⟩
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
    (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic]
    with ω' hrun
  exact h ℓ hℓ e β ω hs hβ hω ω' hrun

end Incognita.P015
