/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Projection
public import Incognita.P013.Rounding

/-! # P013: when the source data help

[INC-P013, Proposition `prop:gain`]. The source data improve the constant `D_a(c)`, `c > 0`, exactly
when `d(Q⋆_a, ν'_a) > L_a`; with many source samples the constant tends to `1/𝒦^∞_a`; and each of
the four distances is at least the mean gap.

Both strict inequalities come from one compactness argument (`exists_one_le_unitProgramme`): if the
weights `x_n`, `c_n` are nondecreasing and every alternative pair has a cost more than `1` at some
`n`, then a single `n` gives `J_a(x_n, c_n) ≥ 1`, because the sets of the pairs of cost more than
`1` are open and the set of the alternative pairs is compact. It replaces the minimising pairs, the
subsequence and Pinsker's inequality of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {𝓕 : Set (ℝ → ℝ)} {l μ : ℝ} {P P' : ProbabilityMeasure ℝ}

/-- [INC-P013, proof of Proposition `prop:gain`, (F2)] The set of the alternative pairs is weakly
compact. -/
lemma isCompact_unitAltPairs (h𝓕 : 𝓕 ∈ unitDistanceClasses) (l μ : ℝ) :
    IsCompact (unitAltPairs 𝓕 l μ) := by
  refine (isCompact_unitIntervalLaws.prod isCompact_unitIntervalLaws).of_isClosed_subset
    (isClosed_of_closure_subset fun p hp ↦ ?_) fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hne : (𝓝[unitAltPairs 𝓕 l μ] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  have hS : ∀ᶠ q in 𝓝[unitAltPairs 𝓕 l μ] p, q ∈ unitAltPairs 𝓕 l μ := self_mem_nhdsWithin
  have ht : Tendsto (fun q : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦ q)
      (𝓝[unitAltPairs 𝓕 l μ] p) (𝓝 p) := nhdsWithin_le_nhds
  have hS1 := hS.mono fun q h ↦ h.1
  have hS2 := hS.mono fun q h ↦ h.2.1
  have h1 := isCompact_unitIntervalLaws.isClosed.mem_of_tendsto ht.fst_nhds hS1
  have h2 := isCompact_unitIntervalLaws.isClosed.mem_of_tendsto ht.snd_nhds hS2
  refine ⟨h1, h2, ge_of_tendsto (tendsto_integral_of_continuousOn hS1 h1 ht.fst_nhds (f := id)
    continuousOn_id) (hS.mono fun q h ↦ h.2.2.1), ?_⟩
  by_contra! h
  obtain ⟨q, hq, hq'⟩ :=
    (hS.and (eventually_lt_unitIpm h𝓕 hS1 hS2 h1 h2 ht.fst_nhds ht.snd_nhds h)).exists
  exact hq.2.2.2.not_gt hq'

/-- The programme is nondecreasing in both weights. -/
lemma unitProgramme_mono (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) (μ : ℝ) {x y c c' : ℝ}
    (hx : x ≤ y) (hc : c ≤ c') : unitProgramme 𝓕 l P P' μ x c ≤ unitProgramme 𝓕 l P P' μ y c' :=
  iInf₂_mono fun _ _ ↦ by gcongr

/-- `D_a(c) ≤ x` as soon as `J_a(x, c) ≥ 1`. -/
lemma unitDriftConstant_le {P P' : Measure ℝ} {x c : ℝ} (hx : 0 < x)
    (h : 1 ≤ unitProgramme 𝓕 l P P' μ x c) : unitDriftConstant 𝓕 l P P' μ c ≤ x :=
  csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hx, h⟩

/-- [INC-P013, proof of Proposition `prop:gain`] Compactness: if every alternative pair has a cost
more than `1` at some term of a nondecreasing sequence of weights, then the programme is at least
`1` at some term. -/
lemma exists_one_le_unitProgramme (h𝓕 : 𝓕 ∈ unitDistanceClasses) (P P' : ProbabilityMeasure ℝ)
    {x c : ℕ → ℝ} (hx : Monotone x) (hc : Monotone c)
    (h : ∀ p ∈ unitAltPairs 𝓕 l μ, ∃ n, 1 < ENNReal.ofReal (x n) * klDiv (P : Measure ℝ) p.1 +
      ENNReal.ofReal (c n) * klDiv (P' : Measure ℝ) p.2) :
    ∃ n, 1 ≤ unitProgramme 𝓕 l P P' μ (x n) (c n) := by
  obtain ⟨n, hn⟩ := (isCompact_unitAltPairs h𝓕 l μ).elim_directed_cover
    (fun n ↦ {p | 1 < ENNReal.ofReal (x n) * klDiv (P : Measure ℝ) p.1 +
      ENNReal.ofReal (c n) * klDiv (P' : Measure ℝ) p.2})
    (fun n ↦ LowerSemicontinuous.isOpen_preimage (fun p ↦ LowerSemicontinuousAt.add
      (fun _ h' ↦ eventually_lt_ofReal_mul_klDiv tendsto_const_nhds tendsto_const_nhds
        continuousAt_fst h')
      (fun _ h' ↦ eventually_lt_ofReal_mul_klDiv tendsto_const_nhds tendsto_const_nhds
        continuousAt_snd h')) 1)
    (fun p hp ↦ Set.mem_iUnion.2 (h p hp))
    (directed_of_isDirected_le fun m n hmn p hp ↦ lt_of_lt_of_le (Set.mem_ofPred.1 hp) (add_le_add
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hx hmn)) _)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hc hmn)) _)))
  exact ⟨n, le_iInf₂ fun p hp ↦ (hn hp).le⟩

/-- [INC-P013, proofs of Propositions `prop:dirac` and `prop:splitting`(b)] If
`J_a(x, c) = x K + b` for every `x > 0`, with `b ≥ 0`, then `D_a(c) = (1 - b)_+ / K`. -/
lemma unitDriftConstant_eq_max_div {P P' : Measure ℝ} {b c : ℝ} (hb : 0 ≤ b) {K : ℝ≥0∞}
    (hK0 : K ≠ 0) (hK : K ≠ ∞) (h : ∀ x : ℝ, 0 < x →
      unitProgramme 𝓕 l P P' μ x c = ENNReal.ofReal x * K + ENNReal.ofReal b) :
    unitDriftConstant 𝓕 l P P' μ c = max (1 - b) 0 / K.toReal := by
  have hk : 0 < K.toReal := ENNReal.toReal_pos hK0 hK
  have hiff : ∀ {x : ℝ}, 0 < x →
      (1 ≤ unitProgramme 𝓕 l P P' μ x c ↔ (1 - b) / K.toReal ≤ x) := fun {x} hx ↦ by
    rw [h x hx, ← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hx.le,
      ← ENNReal.ofReal_add (by positivity) hb, ENNReal.one_le_ofReal,
      ENNReal.toReal_ofReal hk.le, div_le_iff₀ hk, sub_le_iff_le_add]
  rcases lt_or_ge b 1 with hb1 | hb1
  · have hset : {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c} =
        Set.Ici ((1 - b) / K.toReal) := Set.ext fun x ↦ ⟨fun hx ↦ (hiff hx.1).1 hx.2, fun hx ↦
      have hx0 : 0 < x := (div_pos (sub_pos.2 hb1) hk).trans_le hx
      ⟨hx0, (hiff hx0).2 hx⟩⟩
    rw [unitDriftConstant, hset, csInf_Ici, max_eq_left (sub_pos.2 hb1).le]
  · have hset : {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c} = Set.Ioi 0 :=
      Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (hiff hx).2
        ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hb1) hk.le).trans (Set.mem_Ioi.1 hx).le)⟩⟩
    rw [unitDriftConstant, hset, csInf_Ioi, max_eq_right (sub_nonpos.2 hb1), zero_div]

/-- [INC-P013, proof of Proposition `prop:gain`(a)] If `J_a(x, c) = x K` for every `x > 0`, then
`D_a(c) = 1/K`. -/
lemma unitDriftConstant_eq_one_div {P P' : Measure ℝ} {c : ℝ} {K : ℝ≥0∞} (hK0 : K ≠ 0)
    (hK : K ≠ ∞) (h : ∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c = ENNReal.ofReal x * K) :
    unitDriftConstant 𝓕 l P P' μ c = 1 / K.toReal := by
  simpa using unitDriftConstant_eq_max_div le_rfl hK0 hK fun x hx ↦ by simpa using h x hx

/-- [INC-P013, Proposition `prop:gain`(a)] The source data improve the constant exactly when
`d(Q⋆_a, ν'_a) > L_a`. -/
theorem gain_criterion {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) :
    (∀ c : ℝ, 0 < c → (unitDriftConstant 𝓕 l P P' μ c < 1 / K.toReal ↔ l < unitIpm 𝓕 Q P')) ∧
    (unitIpm 𝓕 Q P' ≤ l → ∀ c : ℝ, 0 ≤ c → unitDriftConstant 𝓕 l P P' μ c = 1 / K.toReal) ∧
    unitDriftConstant 𝓕 l P P' μ 0 = 1 / K.toReal := by
  have hpos : 0 < K := hK ▸ kInfUpper_unitIntervalLaws_pos hP hμ hμ1.le
  have htop : K < ∞ := hK ▸ kInfUpper_unitIntervalLaws_lt_top hP hμ1
  have hk : 0 < K.toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  -- no gain: the pair `(Q⋆, ν'_a)` is an alternative pair
  have hno : unitIpm 𝓕 Q P' ≤ l → ∀ c : ℝ,
      unitDriftConstant 𝓕 l P P' μ c = 1 / K.toReal := fun hd c ↦
    unitDriftConstant_eq_one_div hpos.ne' htop.ne fun x hx ↦ by
      refine le_antisymm ((iInf₂_le (Q, P') ⟨hQ, hP', hQμ, hd⟩).trans_eq ?_) ?_
      · dsimp only
        rw [klDiv_self, mul_zero, add_zero, hQK]
      · have h := unitProgramme_add_le 𝓕 l P P' μ c le_rfl hx.le
        rw [sub_zero, ← hK] at h
        exact le_add_self.trans h
  refine ⟨fun c hc ↦ ⟨fun h ↦ ?_, fun hd ↦ ?_⟩, fun hd c _ ↦ hno hd c,
    unitDriftConstant_eq_one_div hpos.ne' htop.ne fun x hx ↦ by
      rw [unitProgramme_zero_right 𝓕 hl.le hx, ← hK]⟩
  · by_contra! hd
    exact h.ne (hno hd c)
  -- gain: at `x₀ = 1/K`, every alternative pair costs more than `1`
  set x₀ : ℝ := 1 / K.toReal with hx₀
  have hx₀pos : 0 < x₀ := one_div_pos.2 hk
  have hx₀K : ENNReal.ofReal x₀ * K = 1 := by
    rw [← ENNReal.ofReal_toReal htop.ne, ← ENNReal.ofReal_mul hx₀pos.le,
      hx₀, one_div_mul_cancel hk.ne', ENNReal.ofReal_one]
  have hcost : ∀ p ∈ unitAltPairs 𝓕 l μ, 1 < ENNReal.ofReal x₀ * klDiv (P : Measure ℝ) p.1 +
      ENNReal.ofReal c * klDiv (P' : Measure ℝ) p.2 := by
    intro p hp
    have hle : K ≤ klDiv (P : Measure ℝ) p.1 := hK ▸ kInfUpper_le hp.1 hp.2.2.1
    rcases hle.eq_or_lt with heq | hlt
    · have hpQ : p.1 = Q := eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hp.1 hp.2.2.1 (heq.symm.trans hK)
        hQ hQμ (hQK.trans hK)
      have hp2 : klDiv (P' : Measure ℝ) p.2 ≠ 0 := fun h0 ↦ by
        have h := klDiv_eq_zero_iff.1 h0
        have := hp.2.2.2
        rw [hpQ, ← h] at this
        exact this.not_gt hd
      rw [← heq, hx₀K]
      exact ENNReal.lt_add_right ENNReal.one_ne_top
        (mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' hp2)
    · refine lt_of_lt_of_le ?_ le_self_add
      rw [← hx₀K]
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hx₀pos).ne' ENNReal.ofReal_ne_top hlt
  -- hence also at some `x < x₀`, by compactness
  set x : ℕ → ℝ := fun n ↦ x₀ * (1 - 1 / ((n : ℝ) + 1)) with hxdef
  have hxmono : Monotone x := fun m n hmn ↦ by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [hxdef]
    gcongr
  have hxlim : Tendsto x atTop (𝓝 x₀) := by
    simpa [hxdef] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul x₀
  obtain ⟨n, hn⟩ := exists_one_le_unitProgramme h𝓕 P P' hxmono (monotone_const (c := c))
    fun p hp ↦ (((ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hxlim)
      (.inl (ENNReal.ofReal_pos.2 hx₀pos).ne')).add tendsto_const_nhds).eventually_const_lt
        (hcost p hp)).exists
  have hn1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn0 : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
  refine (unitDriftConstant_le (x := x (n + 1)) (mul_pos hx₀pos (by linarith))
    (hn.trans (unitProgramme_mono 𝓕 l P P' μ (hxmono n.le_succ) le_rfl))).trans_lt ?_
  exact mul_lt_of_lt_one_right hx₀pos (by linarith)

/-- [INC-P013, Proposition `prop:gain`(b)] `D_a(c)` is at least `1/𝒦^∞_a`, and tends to it as
`c → ∞`. -/
theorem gain_many_samples {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (_hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {Kinfty : ℝ≥0∞}
    (hK : Kinfty = kInfUpper ProbabilityMeasure.toMeasure
      {Q ∈ unitIntervalLaws | unitIpm 𝓕 Q P' ≤ l} (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    (∀ c : ℝ, 0 ≤ c → Kinfty⁻¹ ≤ ENNReal.ofReal (unitDriftConstant 𝓕 l P P' μ c)) ∧
    Tendsto (fun c : ℝ ↦ ENNReal.ofReal (unitDriftConstant 𝓕 l P P' μ c)) atTop (𝓝 Kinfty⁻¹) := by
  have hpos : Kinfty ≠ 0 := by
    refine ((kInfUpper_unitIntervalLaws_pos hP hμ hμ1.le).trans_le ?_).ne'
    rw [hK, le_kInfUpper_iff]
    exact fun Q hQ hQμ ↦ kInfUpper_le hQ.1 hQμ
  have hlow : ∀ c : ℝ, Kinfty⁻¹ ≤ ENNReal.ofReal (unitDriftConstant 𝓕 l P P' μ c) := fun c ↦ by
    have hinv : Kinfty⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpos
    rw [← ENNReal.ofReal_toReal hinv]
    refine ENNReal.ofReal_le_ofReal (le_csInf
      (nonempty_setOf_one_le_unitProgramme 𝓕 l P' hP hμ hμ1.le c) fun x hx ↦ ?_)
    refine ENNReal.toReal_le_of_le_ofReal hx.1.le ?_
    have h : 1 ≤ ENNReal.ofReal x * Kinfty := by
      rw [hK, kInfUpper_def, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hx.1).ne'
        ENNReal.ofReal_ne_top]
      refine le_iInf fun Q ↦ ?_
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hx.1).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun hQ ↦ hx.2.trans
        ((iInf₂_le (Q, P') ⟨hQ.1.1, hP', hQ.2, hQ.1.2⟩).trans_eq ?_)
      dsimp only
      rw [klDiv_self, mul_zero, add_zero]
    exact (ENNReal.inv_le_iff_le_mul (fun _ ↦ hpos)
      fun _ ↦ (ENNReal.ofReal_pos.2 hx.1).ne').2 (by rwa [mul_comm] at h)
  refine ⟨fun c _ ↦ hlow c, tendsto_order.2 ⟨fun b hb ↦ .of_forall fun c ↦ hb.trans_le (hlow c),
    fun b hb ↦ ?_⟩⟩
  obtain ⟨x, hx0, hKx, hxb⟩ := ENNReal.lt_iff_exists_real_btwn.1 hb
  have hxpos : 0 < x := ENNReal.ofReal_pos.1 (bot_le.trans_lt hKx)
  have hxK : 1 < ENNReal.ofReal x * Kinfty := by
    rwa [ENNReal.inv_lt_iff_inv_lt, ← one_div, ENNReal.div_lt_iff
      (.inl (ENNReal.ofReal_pos.2 hxpos).ne') (.inl ENNReal.ofReal_ne_top), mul_comm] at hKx
  have hcost : ∀ p ∈ unitAltPairs 𝓕 l μ, ∃ n : ℕ, 1 < ENNReal.ofReal x *
      klDiv (P : Measure ℝ) p.1 + ENNReal.ofReal n * klDiv (P' : Measure ℝ) p.2 := by
    intro p hp
    by_cases h0 : klDiv (P' : Measure ℝ) p.2 = 0
    · have h := klDiv_eq_zero_iff.1 h0
      refine ⟨0, (hxK.trans_le ?_).trans_le le_self_add⟩
      gcongr
      rw [hK]
      exact kInfUpper_le ⟨hp.1, by rw [h]; exact hp.2.2.2⟩ hp.2.2.1
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 ENNReal.one_ne_top
      exact ⟨n, (hn.trans_eq (by rw [ENNReal.ofReal_natCast])).trans_le le_add_self⟩
  obtain ⟨n, hn⟩ := exists_one_le_unitProgramme h𝓕 P P' (monotone_const (c := x))
    (Nat.mono_cast (α := ℝ)) hcost
  filter_upwards [eventually_ge_atTop (n : ℝ)] with c hc
  exact (ENNReal.ofReal_le_ofReal (unitDriftConstant_le hxpos
    (hn.trans (unitProgramme_mono 𝓕 l P P' μ le_rfl hc)))).trans_lt hxb

/-- [INC-P013, sec:setting] Each of the four distances is at least the mean gap. For the Kolmogorov
distance, round on the grid `{0, 1}`: this keeps the means and does not increase the distance, and
on `{0, 1}` the mean gap is the gap between the masses of `(-∞, 0]`. -/
lemma abs_integral_id_sub_le_unitIpm (h𝓕 : 𝓕 ∈ unitDistanceClasses) {P Q : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) (hQ : Q ∈ unitIntervalLaws) :
    |(P : Measure ℝ)[id] - (Q : Measure ℝ)[id]| ≤ unitIpm 𝓕 P Q := by
  have hle := fun {f : ℝ → ℝ} (hf : f ∈ 𝓕) ↦
    abs_integral_sub_le_unitIpm (subset_unitTvClass h𝓕) hP hQ hf
  have h𝓕' := h𝓕
  rcases h𝓕 with rfl | rfl | rfl | rfl
  · exact hle id_mem_unitTvClass
  · refine le_trans ?_ (unitIpm_roundLaw_le le_rfl h𝓕' hP hQ)
    have hR : ∀ R : ProbabilityMeasure ℝ, R ∈ unitIntervalLaws → (R : Measure ℝ)[id] =
        1 - ∫ x, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x ∂(roundLaw 1 (R : Measure ℝ)) := by
      intro R hR
      have := isProbabilityMeasure_roundLaw 1 (R : Measure ℝ)
      have hi : Integrable ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) (roundLaw 1 (R : Measure ℝ)) :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      have h1 : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂(roundLaw 1 (R : Measure ℝ)) := by simp
      rw [← integral_id_roundLaw le_rfl hR, h1, ← integral_sub (integrable_const _) hi]
      have hae : ∀ᵐ x ∂(roundLaw 1 (R : Measure ℝ)), x ∈ (↑(unitGrid 1) : Set ℝ) := by
        rw [ae_iff]
        exact roundLaw_compl_unitGrid 1 (R : Measure ℝ)
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have hi' : i = 0 ∨ i = 1 := by
        have := Finset.mem_range.1 hi
        omega
      rcases hi' with rfl | rfl <;> simp
    rw [hR P hP, hR Q hQ, sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_integral_sub_le_unitIpm (subset_unitTvClass h𝓕')
      (roundLaw_mem_unitIntervalLaws 1 P) (roundLaw_mem_unitIntervalLaws 1 Q)
      ⟨⟨0, by simp⟩, rfl⟩
  · exact hle id_mem_unitW1Class
  · exact hle rfl

/-- [INC-P013, Proposition `prop:gain`(c)] `d(Q⋆_a, ν'_a) ≥ |μ⋆ - μ'_a|`, with equality for the mean
gap: source data that help for the mean gap help for the four distances. -/
theorem gain_mean_comparison {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) :
    (∀ 𝓕 ∈ unitDistanceClasses, |μ - (P' : Measure ℝ)[id]| ≤ unitIpm 𝓕 Q P') ∧
    unitIpm unitMeanClass Q P' = |μ - (P' : Measure ℝ)[id]| ∧
    (l < |μ - (P' : Measure ℝ)[id]| → ∀ 𝓕 ∈ unitDistanceClasses, ∀ c : ℝ, 0 < c →
      unitDriftConstant 𝓕 l P P' μ c < 1 / K.toReal) := by
  have hmean := integral_id_eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hQ hQμ (hQK.trans hK)
  have hle : ∀ 𝓕 ∈ unitDistanceClasses, |μ - (P' : Measure ℝ)[id]| ≤ unitIpm 𝓕 Q P' :=
    fun 𝓕 h𝓕 ↦ hmean ▸ abs_integral_id_sub_le_unitIpm h𝓕 hQ hP'
  exact ⟨hle, by rw [unitIpm_unitMeanClass, hmean], fun h 𝓕 h𝓕 c hc ↦
    ((gain_criterion h𝓕 hl hP hP' hμ hμ1 hK hQ hQμ hQK).1 c hc).2 (h.trans_le (hle 𝓕 h𝓕))⟩

end Incognita.P013
