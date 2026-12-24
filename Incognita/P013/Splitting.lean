/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ConstantContinuity
public import Incognita.P013.TvMaxMean

/-! # P013: when the constant of total variation splits

[INC-P013, Proposition `prop:splitting`(b), (c)]. Let `Λ` be the infimum of `KL(ν'_a, Q')` over the
alternative pairs `(Q, Q')`, so that `x 𝒦_inf(ν_a, μ⋆) + c Λ ≤ J_a(x, c)`
(`add_le_unitProgramme`).

* (b) Equality holds exactly when some `Q'` with `KL(ν'_a, Q') = Λ` is within `L_a` of the
  projection `Q⋆_a`, a condition free of `(x, c)`: the programme is attained
  (`exists_unitProgramme_eq`) and the projection is unique.
* (c) If `TV(Q⋆_a, ν'_a) > L_a` and `m^TV ≥ μ⋆`, then `Λ = 0` by Lemma `lem:tv-max-mean`, and
  `0 < D_a(c) < 1/𝒦_inf(ν_a, μ⋆)`: the upper bound is Proposition `prop:gain`(a), the lower bound
  follows from `J_a(x, c) → c Λ` as `x ↓ 0` (`eventually_unitProgramme_lt`).

The lemmas that do not need total variation are stated for the other distances of the paper too.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P013

variable {𝓕 : Set (ℝ → ℝ)} {l μ : ℝ} {P P' : ProbabilityMeasure ℝ}

/-- [INC-P013, sec:tv-dual, the bound before Proposition `prop:splitting`] The programme is at least
the sum of a target term and a source term. -/
lemma add_le_unitProgramme (𝓕 : Set (ℝ → ℝ)) (l μ : ℝ) (P P' : ProbabilityMeasure ℝ) (x c : ℝ) :
    ENNReal.ofReal x * kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ +
      ENNReal.ofReal c * ⨅ p ∈ unitAltPairs 𝓕 l μ, klDiv (P' : Measure ℝ) p.2 ≤
        unitProgramme 𝓕 l P P' μ x c :=
  le_iInf₂ fun p hp ↦ add_le_add (by gcongr; exact kInfUpper_le hp.1 hp.2.2.1)
    (by gcongr; exact iInf₂_le p hp)

/-- [INC-P013, proof of Proposition `prop:gain`, (F2)] The programme is attained. -/
lemma exists_unitProgramme_eq (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hl : 0 ≤ l) (hμ1 : μ ≤ 1)
    (P P' : ProbabilityMeasure ℝ) (x c : ℝ) :
    ∃ p ∈ unitAltPairs 𝓕 l μ, unitProgramme 𝓕 l P P' μ x c =
      ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 +
        ENNReal.ofReal c * klDiv (P' : Measure ℝ) p.2 := by
  obtain ⟨p, hp, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (f := fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 + ENNReal.ofReal c * klDiv (P' : Measure ℝ) p.2)
    ⟨_, diracProba_one_mem_unitAltPairs 𝓕 hl hμ1⟩ (isCompact_unitAltPairs h𝓕 l μ)
    (LowerSemicontinuous.lowerSemicontinuousOn (fun p ↦ LowerSemicontinuousAt.add
      (fun _ h ↦ eventually_lt_ofReal_mul_klDiv tendsto_const_nhds tendsto_const_nhds
        continuousAt_fst h)
      (fun _ h ↦ eventually_lt_ofReal_mul_klDiv tendsto_const_nhds tendsto_const_nhds
        continuousAt_snd h)) _)
  exact ⟨p, hp, le_antisymm (iInf₂_le p hp) (le_iInf₂ fun q hq ↦ hmin hq)⟩

/-- `Λ` is finite for `μ⋆ < 1`: a law `R` with `m(R) ≥ μ⋆` and `KL(ν'_a, R) < ∞` gives the
alternative pair `(R, R)`. -/
lemma iInf_klDiv_unitAltPairs_lt_top (hl : 0 ≤ l) (hP' : P' ∈ unitIntervalLaws) (hμ1 : μ < 1) :
    ⨅ p ∈ unitAltPairs 𝓕 l μ, klDiv (P' : Measure ℝ) p.2 < ∞ := by
  obtain ⟨R, hR, hRμ, hRK⟩ := exists_klDiv_eq_kInfUpper P' hμ1.le
  exact (iInf₂_le (R, R) ⟨hR, hR, hRμ, (unitIpm_self 𝓕 R).trans_le hl⟩).trans_lt
    (hRK.trans_lt (kInfUpper_unitIntervalLaws_lt_top hP' hμ1))

/-- Mixing two laws with the same law, with the same weights, does not increase their total
variation (LMLExplore's `tvDist_add_smul_add_smul`). -/
lemma unitIpm_unitTvClass_mix_le {Q Q' R S S' : ProbabilityMeasure ℝ}
    (hQ : Q ∈ unitIntervalLaws) (hQ' : Q' ∈ unitIntervalLaws) (hS : S ∈ unitIntervalLaws)
    (hS' : S' ∈ unitIntervalLaws) {a b : ℝ≥0} (ha : a ≤ 1)
    (hSeq : (S : Measure ℝ) = a • (Q : Measure ℝ) + b • (R : Measure ℝ))
    (hSeq' : (S' : Measure ℝ) = a • (Q' : Measure ℝ) + b • (R : Measure ℝ)) :
    unitIpm unitTvClass S S' ≤ unitIpm unitTvClass Q Q' := by
  rw [unitIpm_unitTvClass_eq_tvDist_div_two (mem_unitIntervalLaws_iff.1 hS)
      (mem_unitIntervalLaws_iff.1 hS'),
    unitIpm_unitTvClass_eq_tvDist_div_two (mem_unitIntervalLaws_iff.1 hQ)
      (mem_unitIntervalLaws_iff.1 hQ'),
    hSeq, hSeq', add_comm (a • (Q : Measure ℝ)), add_comm (a • (Q' : Measure ℝ)),
    tvDist_add_smul_add_smul]
  gcongr
  exact mul_le_of_le_one_left tvDist_nonneg (by exact_mod_cast ha)

/-- [INC-P013, proof of Proposition `prop:splitting`, Step 1] `J_a(x, c) → c Λ` as `x ↓ 0`, the
upper bound: every level above `c Λ` is above `J_a(x, c)` for small `x > 0`. Mixing both laws of a
pair with a law `R` with `m(R) ≥ μ⋆` and `KL(ν_a, R) < ∞` makes the target divergence finite. -/
lemma eventually_unitProgramme_lt (hP : P ∈ unitIntervalLaws) (hμ1 : μ < 1) {c : ℝ} (hc : 0 < c)
    {b : ℝ≥0∞} (hb : ENNReal.ofReal c *
      ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 < b) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), unitProgramme unitTvClass l P P' μ x c < b := by
  -- a pair whose source term is less than `b`
  obtain ⟨p, hp, hpb⟩ : ∃ p ∈ unitAltPairs unitTvClass l μ,
      ENNReal.ofReal c * klDiv (P' : Measure ℝ) p.2 < b := by
    by_contra! h
    refine hb.not_ge ?_
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    exact le_iInf₂ h
  obtain ⟨R, hR, hRμ, hRK⟩ := exists_klDiv_eq_kInfUpper P hμ1.le
  have hRtop : klDiv (P : Measure ℝ) R ≠ ∞ :=
    (hRK.trans_lt (kInfUpper_unitIntervalLaws_lt_top hP hμ1)).ne
  -- a small weight `u` of `R` in the mixtures keeps the source term less than `b`
  have hlim : Tendsto (fun u : ℝ≥0 ↦ ENNReal.ofReal c * (klDiv (P' : Measure ℝ) p.2 +
      ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal c * (klDiv (P' : Measure ℝ) p.2 + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
      (tendsto_ofReal_neg_log_one_sub.mono_left nhdsWithin_le_nhds)) (.inr ENNReal.ofReal_ne_top)
  rw [add_zero] at hlim
  obtain ⟨u, hu, hu0, hu1⟩ := ((hlim.eventually_lt_const hpb).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ≥0)))).exists
  have h1 : (1 - u) + u = 1 := tsub_add_cancel_of_le hu1.le
  have h1' : ((1 - u : ℝ≥0) : ℝ) + u = 1 := by exact_mod_cast h1
  obtain ⟨S, hS, hSeq, hSm⟩ := exists_mem_unitIntervalLaws_mix hp.1 hR h1
  obtain ⟨S', hS', hSeq', -⟩ := exists_mem_unitIntervalLaws_mix hp.2.1 hR h1
  have hpair : (S, S') ∈ unitAltPairs unitTvClass l μ := by
    refine ⟨hS, hS', ?_, (unitIpm_unitTvClass_mix_le hp.1 hp.2.1 hS hS' tsub_le_self
      hSeq hSeq').trans hp.2.2.2⟩
    change μ ≤ (S : Measure ℝ)[id]
    rw [hSm]
    nlinarith [(1 - u : ℝ≥0).coe_nonneg, u.coe_nonneg, hp.2.2.1]
  have hSfin : klDiv (P : Measure ℝ) S ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hRtop, ENNReal.ofReal_ne_top⟩)
      (klDiv_le_add_ofReal_neg_log_of_smul_le (c := u) hu0 ?_)
    rw [hSeq]
    exact Measure.le_add_left le_rfl
  have hSb : ENNReal.ofReal c * klDiv (P' : Measure ℝ) S' < b := by
    refine lt_of_le_of_lt ?_ hu
    rw [hSeq']
    gcongr
    exact klDiv_smul_add_smul_le_add (R : Measure ℝ) hu1
  have hx : Tendsto (fun x : ℝ ↦ ENNReal.ofReal x * klDiv (P : Measure ℝ) S +
      ENNReal.ofReal c * klDiv (P' : Measure ℝ) S') (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal 0 * klDiv (P : Measure ℝ) S +
        ENNReal.ofReal c * klDiv (P' : Measure ℝ) S')) :=
    (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds))
      (.inr hSfin)).add tendsto_const_nhds
  rw [ENNReal.ofReal_zero, zero_mul, zero_add] at hx
  exact (hx.eventually_lt_const hSb).mono fun x h ↦ (iInf₂_le (S, S') hpair).trans_lt h

/-- [INC-P013, Proposition `prop:splitting`(a), one direction of the last claim] If `c Λ < 1` then
`D_a(c) > 0`. -/
lemma unitDriftConstant_pos (hP : P ∈ unitIntervalLaws) (hμ : (P : Measure ℝ)[id] < μ)
    (hμ1 : μ < 1) {c : ℝ} (hc : 0 < c) (h : ENNReal.ofReal c *
      ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2 < 1) :
    0 < unitDriftConstant unitTvClass l P P' μ c := by
  obtain ⟨x, hx, hx0⟩ := ((eventually_unitProgramme_lt hP hμ1 hc h).and
    self_mem_nhdsWithin).exists
  refine (Set.mem_Ioi.1 hx0).trans_le (le_csInf
    (nonempty_setOf_one_le_unitProgramme _ l P' hP hμ hμ1.le c) fun y hy ↦ ?_)
  by_contra! hyx
  exact (hy.2.trans (unitProgramme_mono _ l P P' μ hyx.le le_rfl)).not_gt hx

/-- [INC-P013, proof of Proposition `prop:splitting`, Step 5] If `J_a(x, c) > 1` then `D_a(c) < x`:
the programme is concave and nonnegative on `[0, x]`, so it is at least `t J_a(x, c)` at `t x`. -/
lemma unitDriftConstant_lt {x c : ℝ} (hx : 0 < x) (h : 1 < unitProgramme 𝓕 l P P' μ x c) :
    unitDriftConstant 𝓕 l P P' μ c < x := by
  have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t * unitProgramme 𝓕 l P P' μ x c) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal 1 * unitProgramme 𝓕 l P P' μ x c)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (.inl (by simp))
  rw [ENNReal.ofReal_one, one_mul] at hlim
  obtain ⟨t, ht, ht0, ht1⟩ := ((hlim.eventually_const_lt h).and
    (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  have hle := le_unitProgramme_add 𝓕 l P P' μ c ht0.le (sub_nonneg.2 ht1.le)
    (add_sub_cancel t 1) hx.le le_rfl
  rw [mul_zero, add_zero] at hle
  exact (unitDriftConstant_le (mul_pos ht0 hx) (ht.le.trans (le_self_add.trans hle))).trans_lt
    (mul_lt_of_lt_one_left hx ht1)

/-- [INC-P013, Proposition `prop:splitting`(b)] The programme splits into a target term and a source
term exactly when some source law attaining `Λ_TV` is within `L_a` of `Q⋆_a`; the constant `D_a`
then splits, and is strictly smaller otherwise. -/
theorem splitting_criterion {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) {Lam : ℝ≥0∞}
    (hLam : Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2) :
    (∀ x c : ℝ, 0 < x → 0 < c →
      (unitProgramme unitTvClass l P P' μ x c = ENNReal.ofReal x * K + ENNReal.ofReal c * Lam ↔
        ∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧
          unitIpm unitTvClass Q Q' ≤ l)) ∧
    ((∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧ unitIpm unitTvClass Q Q' ≤ l) →
      ∀ c : ℝ, 0 ≤ c →
        unitDriftConstant unitTvClass l P P' μ c = max (1 - c * Lam.toReal) 0 / K.toReal) ∧
    ((¬∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧
        unitIpm unitTvClass Q Q' ≤ l) →
      ∀ c : ℝ, 0 < c → c * Lam.toReal < 1 →
        unitDriftConstant unitTvClass l P P' μ c < max (1 - c * Lam.toReal) 0 / K.toReal) := by
  have h𝓕 : unitTvClass ∈ unitDistanceClasses := .inl rfl
  have hpos : 0 < K := hK ▸ kInfUpper_unitIntervalLaws_pos hP hμ hμ1.le
  have htop : K < ∞ := hK ▸ kInfUpper_unitIntervalLaws_lt_top hP hμ1
  have hk : 0 < K.toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  have hLtop : Lam < ∞ := hLam ▸ iInf_klDiv_unitAltPairs_lt_top hl.1.le hP' hμ1
  have hlow : ∀ x c : ℝ, ENNReal.ofReal x * K + ENNReal.ofReal c * Lam ≤
      unitProgramme unitTvClass l P P' μ x c := fun x c ↦ by
    rw [hK, hLam]
    exact add_le_unitProgramme unitTvClass l μ P P' x c
  -- the pair `(Q⋆, Q')` splits the programme
  have hsplit : (∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧
      unitIpm unitTvClass Q Q' ≤ l) → ∀ x c : ℝ,
      unitProgramme unitTvClass l P P' μ x c = ENNReal.ofReal x * K + ENNReal.ofReal c * Lam := by
    rintro ⟨Q', hQ', hQ'L, hd⟩ x c
    refine le_antisymm ((iInf₂_le (Q, Q') ⟨hQ, hQ', hQμ, hd⟩).trans_eq ?_) (hlow x c)
    dsimp only
    rw [hQK, hQ'L]
  have hiff : ∀ x c : ℝ, 0 < x → 0 < c →
      (unitProgramme unitTvClass l P P' μ x c = ENNReal.ofReal x * K + ENNReal.ofReal c * Lam ↔
        ∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧
          unitIpm unitTvClass Q Q' ≤ l) := by
    refine fun x c hx hc ↦ ⟨fun h ↦ ?_, fun h ↦ hsplit h x c⟩
    obtain ⟨p, hp, hpeq⟩ := exists_unitProgramme_eq h𝓕 hl.1.le hμ1.le P P' x c
    have h1 : K ≤ klDiv (P : Measure ℝ) p.1 := hK ▸ kInfUpper_le hp.1 hp.2.2.1
    have h2 : Lam ≤ klDiv (P' : Measure ℝ) p.2 := hLam ▸ iInf₂_le p hp
    have hxK : ENNReal.ofReal x * K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop.ne
    have hcL : ENNReal.ofReal c * Lam ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop.ne
    have hsum := (h.symm.trans hpeq).symm.le
    -- neither term can be larger than its lower bound
    have e1 : klDiv (P : Measure ℝ) p.1 = K := by
      refine le_antisymm ?_ h1
      by_contra! hlt
      exact hsum.not_gt (ENNReal.add_lt_add_of_lt_of_le hcL (ENNReal.mul_lt_mul_right
        (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top hlt) (by gcongr))
    have e2 : klDiv (P' : Measure ℝ) p.2 = Lam := by
      refine le_antisymm ?_ h2
      by_contra! hlt
      exact hsum.not_gt (ENNReal.add_lt_add_of_le_of_lt hxK (by gcongr) (ENNReal.mul_lt_mul_right
        (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hlt))
    have hpQ : p.1 = Q := eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hp.1 hp.2.2.1 (e1.trans hK)
      hQ hQμ (hQK.trans hK)
    exact ⟨p.2, hp.2.1, e2, hpQ ▸ hp.2.2.2⟩
  refine ⟨hiff, fun h c hc ↦ ?_, fun h c hc hcL ↦ ?_⟩
  · refine unitDriftConstant_eq_max_div (mul_nonneg hc ENNReal.toReal_nonneg) hpos.ne' htop.ne
      fun x _ ↦ ?_
    rw [hsplit h x c, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hLtop.ne]
  · have hx : 0 < (1 - c * Lam.toReal) / K.toReal := div_pos (sub_pos.2 hcL) hk
    rw [max_eq_left (sub_pos.2 hcL).le]
    refine unitDriftConstant_lt hx (lt_of_le_of_ne ?_ fun h1 ↦ h ((hiff _ c hx hc).1 ?_))
    all_goals
      have hone : ENNReal.ofReal ((1 - c * Lam.toReal) / K.toReal) * K +
          ENNReal.ofReal c * Lam = 1 := by
        rw [← ENNReal.ofReal_toReal htop.ne, ← ENNReal.ofReal_toReal hLtop.ne,
          ENNReal.toReal_ofReal hk.le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul hc.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity), div_mul_cancel₀ _ hk.ne',
          sub_add_cancel, ENNReal.ofReal_one]
    · exact hone.symm.trans_le (hlow _ c)
    · exact h1.symm.trans hone.symm

/-- [INC-P013, Proposition `prop:splitting`(c)] When the source law alone cannot rule out the arm
but is further than `L_a` from `Q⋆_a`, the source data strictly improve the constant for every
`c > 0`, without making it vanish. -/
theorem splitting_strict_coupling {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) {Lam : ℝ≥0∞}
    (hLam : Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2) {mTV : ℝ}
    (hmTV : mTV = ⨅ t : Set.Icc (0 : ℝ) 1,
      ((1 - (t : ℝ)) * l + ∫ y, max y (t : ℝ) ∂(P' : Measure ℝ)))
    (hfar : l < unitIpm unitTvClass Q P') (hmean : μ ≤ mTV) :
    Lam = 0 ∧ ∀ c : ℝ, 0 < c →
      0 < unitDriftConstant unitTvClass l P P' μ c ∧
      unitDriftConstant unitTvClass l P P' μ c < 1 / K.toReal ∧
      1 / K.toReal = max (1 - c * Lam.toReal) 0 / K.toReal := by
  have h𝓕 : unitTvClass ∈ unitDistanceClasses := .inl rfl
  -- a law of mean `m^TV` within `L_a` of `ν'_a` makes `(R, ν'_a)` an alternative pair
  have hL0 : Lam = 0 := by
    obtain ⟨R, ⟨hR, hRd⟩, hRm⟩ := (tv_max_mean hP' ⟨hl.1.le, hl.2.le⟩).1
    rw [← hmTV] at hRm
    rw [hLam, ← nonpos_iff_eq_zero]
    exact (iInf₂_le (R, P') ⟨hR, hP', hmean.trans_eq hRm.symm, hRd⟩).trans_eq (klDiv_self _)
  refine ⟨hL0, fun c hc ↦ ⟨unitDriftConstant_pos hP hμ hμ1 hc ?_,
    ((gain_criterion h𝓕 hl.1 hP hP' hμ hμ1 hK hQ hQμ hQK).1 c hc).2 hfar, by simp [hL0]⟩⟩
  rw [← hLam, hL0, mul_zero]
  exact zero_lt_one

end Incognita.P013
