/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.TwoAheadLeader

/-! # P014, `lem:tail`: the causes of a wrong estimate of TwoAhead

* `abs_toReal_pseudoKinf_sub_le`: the empirical divergence is Lipschitz in the level.
* `empKinf_le_ofReal_kappaBar`: it is at most `κ̄` at the levels up to `(1 + m⋆) / 2`.
* `empKinf_ne_top_and_abs_sub_le`: the empirical divergence at an accurate level is accurate.
* `TwoAhead.wrong_estimate_cases`: the pathwise part of [INC-P014, Lemma `lem:tail`]. If `K̂_e(a)`
  is wrong, then the leader at `t_e` is sub-optimal, or some statistic at an exact count `n`, with
  `n` at least a multiple of `h_e`, is inaccurate. -/

@[expose] public section

open Learning Finset Incognita.BatchedBandits Incognita.BatchedBandits.TwoAhead

open scoped ENNReal

namespace Incognita.P014

/-- [INC-P000, Lemma `lem:kinf`(ii)–(iii)] For rewards in `[0, 1]`, levels `0 ≤ u ≤ v < 1` and an
arm with a pull, `|𝒦_inf(ν̂_c, v) - 𝒦_inf(ν̂_c, u)| ≤ (v - u) / (1 - v)`, and both divergences are
finite. -/
lemma abs_toReal_pseudoKinf_sub_le {α : Type*} [DecidableEq α] {n r : ℕ} {h : Hist Unit α ℝ n}
    {c : α} (hy : ∀ i, (h i).feedback ∈ Set.Icc (0 : ℝ) 1) (hc : 1 ≤ HY.count h r c) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    HY.pseudoKinf 0 h r c u ≠ ⊤ ∧ HY.pseudoKinf 0 h r c v ≠ ⊤ ∧
      |(HY.pseudoKinf 0 h r c v).toReal - (HY.pseudoKinf 0 h r c u).toReal| ≤
        (v - u) / (1 - v) := by
  have hpos : 0 < (HY.count h r c : ℝ) + 0 := by rw [add_zero]; exact_mod_cast hc
  have hv0 := hu.trans huv
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (HY.pseudoKinf_le_ofReal_log le_rfl hv hv0 hy hpos)
  have hmono := HY.pseudoKinf_mono (h := h) (r := r) (c := c) le_rfl hu huv hv hy
  have hfin' := ne_top_of_le_ne_top hfin hmono
  refine ⟨hfin', hfin, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hfin hmono))]
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  have hd : 0 ≤ (v - u) / (1 - v) := div_nonneg (by linarith) (by linarith)
  have h1 := HY.pseudoKinf_le_pseudoKinf_sub_add (h := h) (r := r) (c := c) le_rfl
    (sub_pos.mpr hlt) (by linarith) hv hy hpos
  rw [sub_sub_cancel] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin', ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hfin' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd] at h2
  linarith

/-- [INC-P000, Lemma `lem:kinf`(i)-(iii)] For rewards in `[0, 1]`, an arm with a pull and a level
`0 ≤ μ ≤ (1 + ms) / 2`, `ms < 1`, the empirical divergence is at most `κ̄ = log (2 / (1 - ms))`. -/
lemma empKinf_le_ofReal_kappaBar {α : Type*} [DecidableEq α] {n r : ℕ} {h : Hist Unit α ℝ n}
    {c : α} (hy : ∀ i, (h i).feedback ∈ Set.Icc (0 : ℝ) 1) (hc : 1 ≤ HY.count h r c) {μ ms : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ (1 + ms) / 2) (hms : ms < 1) :
    empKinf h r c μ ≤ ENNReal.ofReal (kappaBar ms) := by
  have hpos : 0 < (HY.count h r c : ℝ) + 0 := by rw [add_zero]; exact_mod_cast hc
  rw [empKinf, ite_eq_left (by linarith)]
  refine (HY.pseudoKinf_mono le_rfl hμ0 hμ (by linarith) hy).trans
    ((HY.pseudoKinf_le_ofReal_log le_rfl (by linarith) (by linarith) hy hpos).trans_eq ?_)
  rw [kappaBar, show 1 / (1 - (1 + ms) / 2) = 2 / (1 - ms) by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring]

/-- [INC-P014, end of the proof of Lemma `lem:tail`] If the level `μ` is within `ρ̄ w` of `ms`, and
the empirical divergence at the level `ms` is within `ζ w / 8` of `k`, with `0 ≤ w ≤ 1`, then the
empirical divergence at the level `μ` is finite, and `k` up to the factors `1 ± w / 4`. -/
lemma empKinf_ne_top_and_abs_sub_le {α : Type*} [DecidableEq α] {n r : ℕ} {h : Hist Unit α ℝ n}
    {c : α} (hy : ∀ i, (h i).feedback ∈ Set.Icc (0 : ℝ) 1) (hc : 1 ≤ HY.count h r c)
    {μ ms k w : ℝ} (hμ0 : 0 ≤ μ) (hms0 : 0 ≤ ms) (hms : ms < 1) (hk : 0 < k) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (h2 : |μ - ms| ≤ rhoBar ms k * w)
    (h3 : |(HY.pseudoKinf 0 h r c ms).toReal - k| ≤ zetaBar k / 8 * w) :
    empKinf h r c μ ≠ ⊤ ∧ |(empKinf h r c μ).toReal - k| ≤ w / 4 * k := by
  have hζ : 0 < zetaBar k := lt_min hk one_pos
  have hζw : zetaBar k * w ≤ 1 :=
    (mul_le_of_le_one_left hw0 (min_le_right _ _)).trans hw1
  have hζw0 : 0 ≤ zetaBar k * w := mul_nonneg hζ.le hw0
  have hρ : rhoBar ms k * w = (1 - ms) / 16 * (zetaBar k * w) := by unfold rhoBar; ring
  rw [hρ] at h2
  obtain ⟨h5, h6⟩ := abs_le.mp h2
  have h7 : (1 - ms) / 16 * (zetaBar k * w) ≤ (1 - ms) / 16 :=
    mul_le_of_le_one_right (by linarith) hζw
  have hμ1 : μ < 1 := by linarith
  -- the level of the estimate is close to `ms`
  have h8 : HY.pseudoKinf 0 h r c μ ≠ ⊤ ∧
      |(HY.pseudoKinf 0 h r c μ).toReal - (HY.pseudoKinf 0 h r c ms).toReal| ≤
          zetaBar k * w / 8 := by
    rcases le_total μ ms with hle | hle
    · obtain ⟨h9, -, h10⟩ := abs_toReal_pseudoKinf_sub_le hy hc hμ0 hle hms
      refine ⟨h9, (abs_sub_comm _ _).trans_le (h10.trans ?_)⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · obtain ⟨-, h9, h10⟩ := abs_toReal_pseudoKinf_sub_le hy hc hms0 hle hμ1
      refine ⟨h9, h10.trans ?_⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  rw [empKinf, ite_eq_left hμ1]
  refine ⟨h8.1, (abs_sub_le _ _ _).trans ((add_le_add h8.2 h3).trans ?_)⟩
  have : zetaBar k * w ≤ k * w := by gcongr; exact min_le_left _ _
  linarith

namespace TwoAhead

variable {α : Type*} [Finite α] [DecidableEq α] [Nonempty α] {Ω : Type*} {K : ℕ} {e : Fin K ≃ α}
  {g : Grid K} {lev : ℕ → ℝ} {U : ℕ → ℕ} {Δ X : ℝ} {i₀ : ℕ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- [INC-P014, proof of Lemma `lem:tail`, Step 3] If the empirical mean of the leader at `t_{ℓ+1}`,
`ℓ + 1 ≥ i₀`, is at most `(1 + ms) / 2`, then every arm has at least `h_{ℓ+2} / κ̄` pulls at
`t_{ℓ+2}`. -/
private lemma level_le_mul_pullCount (hrun : ∀ n, A n ω = next e g lev U n (history O A Y n ω))
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) (hin : IsInput g lev U)
    (hfit : LevelFits g lev U Δ X i₀) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) {ms : ℝ} (hms0 : 0 ≤ ms)
    (hms : ms < 1) {ℓ : ℕ} (hi : i₀ ≤ ℓ + 1)
    (hmean : HY.pseudoMean 0 (history O A Y (g.t (ℓ + 1)) ω) (g.t (ℓ + 1))
      (leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω)) ≤ (1 + ms) / 2) (a : α) :
    lev (g.t (ℓ + 2)) ≤ kappaBar ms * pullCount A a (g.t (ℓ + 2)) ω := by
  have ht1 : g.t 1 ≤ g.t (ℓ + 1) := g.strictMono.monotone (by omega)
  have hl := hin.one_le_level _ ht1
  have hl' := hin.level_mono _ (g.t (ℓ + 2)) ht1 (g.strictMono.monotone (by omega))
  have hκ2 : 1 / 7 ≤ kappaBar ms := le_trans (by norm_num) (half_le_kappaBar hms0 hms)
  have hnet : U (ℓ + 2) ≤ pullCount A a (g.t (ℓ + 2)) ω →
      lev (g.t (ℓ + 2)) ≤ kappaBar ms * pullCount A a (g.t (ℓ + 2)) ω := fun h ↦ by
    have h1 : 7 * lev (g.t (ℓ + 2)) ≤ pullCount A a (g.t (ℓ + 2)) ω := by
      refine le_trans ?_ ((hfit.le_net (ℓ + 1) hi).trans (Nat.cast_le.mpr h))
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ hΔ.le hΔ1)
    calc lev (g.t (ℓ + 2)) = 1 / 7 * (7 * lev (g.t (ℓ + 2))) := by ring
      _ ≤ _ := mul_le_mul hκ2 h1 (by linarith) (by linarith)
  by_cases ha : a = leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω)
  · exact hnet (ha ▸ net_le_pullCount_leader hrun hfit (by omega) hi)
  rcases net_or_le_pullCount hrun hfit hin (by omega) hi ha with h | ⟨hrej, h⟩
  · exact hnet h
  have hκpos := kinfHat_pos_of_isRejected e g lev U (by linarith) hrej
  have hY' : ∀ i, (history O A Y (g.t (ℓ + 1)) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hle : kinfHat e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) a ≤
      ENNReal.ofReal (kappaBar ms) := by
    refine empKinf_le_ofReal_kappaBar hY' (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      (HY.pseudoMean_nonneg le_rfl hY' _) hmean hms
    have := hrej.2
    rw [h0, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  set κ := kinfHat e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) a
  have hκ0 : 0 < κ.toReal :=
    ENNReal.toReal_pos hκpos.ne' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  have hκle : κ.toReal ≤ kappaBar ms := ENNReal.toReal_le_of_le_ofReal (by linarith) hle
  have hω : 0 ≤ margin g lev (ℓ + 1) := Real.rpow_nonneg (by linarith) _
  rw [div_le_iff₀ hκ0] at h
  calc lev (g.t (ℓ + 2)) ≤ (1 + margin g lev (ℓ + 1)) * lev (g.t (ℓ + 2)) :=
        le_mul_of_one_le_left (by linarith) (by linarith)
    _ ≤ pullCount A a (g.t (ℓ + 2)) ω * κ.toReal := h
    _ ≤ pullCount A a (g.t (ℓ + 2)) ω * kappaBar ms := by gcongr
    _ = _ := mul_comm _ _

/-- [INC-P014, proof of Lemma `lem:tail`] Let `m` be means with maximum `ms ∈ [0, 1)`, `k > 0`, and
`h = h_{ℓ+2}`, `ℓ ≥ i₀`. If `a` does not lead at `t_{ℓ+2}` and its estimate there is wrong
(infinite, or not `k` up to the factors `1 ± ω / 4`), then one of the following holds, for some
count `1 ≤ n ≤ t_{ℓ+2}` reached at some cutoff:
(1) the leader at `t_{ℓ+2}` is sub-optimal;
(2) `n ≥ h` and an empirical mean over `n` rewards is wrong by more than `ρ̄ n^(-1/3)`;
(3) `κ̄ n ≥ h` and the empirical divergence of `a` over `n` rewards, at the level `ms`, is wrong by
more than `ζ (κ̄ n)^(-1/3) / 8`;
(4) `X n ≥ h` and an empirical mean over `n` rewards is too large by more than `(1 - ms) / 2`. -/
lemma wrong_estimate_cases (hrun : ∀ n, A n ω = next e g lev U n (history O A Y n ω))
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) (hin : IsInput g lev U)
    (hfit : LevelFits g lev U Δ X i₀) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hX : 1 ≤ X) {m : α → ℝ} {ms : ℝ}
    (hms0 : 0 ≤ ms) (hms : ms < 1) (hm : ∀ c, m c ≤ ms) {k : ℝ} (hk : 0 < k) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hi : i₀ ≤ ℓ) {a : α}
    (hG : ¬ (kinfHat e g U (ℓ + 2) (history O A Y (g.t (ℓ + 2)) ω) a ≠ ⊤ ∧
      |(kinfHat e g U (ℓ + 2) (history O A Y (g.t (ℓ + 2)) ω) a).toReal - k| ≤
        margin g lev (ℓ + 2) / 4 * k)) :
    m (leader e g U (ℓ + 2) (history O A Y (g.t (ℓ + 2)) ω)) < ms ∨
    ∃ n ∈ Finset.Icc 1 (g.t (ℓ + 2)),
      (∃ c, lev (g.t (ℓ + 2)) ≤ n ∧ ∃ s, pullCount A c s ω = n ∧
        rhoBar ms k * (n : ℝ) ^ (-(1 / 3 : ℝ)) <
          |HY.pseudoMean 0 (history O A Y s ω) s c - m c|) ∨
      (lev (g.t (ℓ + 2)) ≤ kappaBar ms * n ∧ ∃ s, pullCount A a s ω = n ∧
        zetaBar k / 8 * (kappaBar ms * n) ^ (-(1 / 3 : ℝ)) <
          |(HY.pseudoKinf 0 (history O A Y s ω) s a ms).toReal - k|) ∨
      ∃ c, lev (g.t (ℓ + 2)) ≤ X * n ∧ ∃ s, pullCount A c s ω = n ∧
        m c + (1 - ms) / 2 < HY.pseudoMean 0 (history O A Y s ω) s c := by
  have ht1 : g.t 1 ≤ g.t (ℓ + 1) := g.strictMono.monotone (by omega)
  have ht2 : g.t (ℓ + 1) ≤ g.t (ℓ + 2) := g.strictMono.monotone (by omega)
  have hl := hin.one_le_level _ ht1
  have hl' := hin.level_mono _ _ ht1 ht2
  have hκ := kappaBar_pos hms0 hms
  have hζ : 0 < zetaBar k := lt_min hk one_pos
  -- a candidate at `t_{i+1}` has at least `h_{i+1}` pulls
  have hbig {i n : ℕ} (hi' : i₀ ≤ i) (h1 : 1 ≤ i) (h : U (i + 1) ≤ n) : lev (g.t (i + 1)) ≤ n := by
    have h0 := hin.one_le_level (g.t (i + 1)) (g.strictMono.monotone (by omega))
    refine le_trans ?_ ((hfit.le_net i hi').trans (Nat.cast_le.mpr h))
    rw [le_div_iff₀ (by positivity)]
    have : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
    nlinarith
  obtain ⟨hs1, -⟩ := leader_spec hrun hfit hℓ hi
  obtain ⟨hs2, -⟩ := leader_spec hrun hfit (ℓ := ℓ + 1) (by omega) (by omega)
  have hn1 := hbig hi hℓ hs1
  have hn2 := hbig (i := ℓ + 1) (by omega) (by omega) hs2
  have hmem {c : α} {i : ℕ} (hi : g.t i ≤ g.t (ℓ + 2)) (h : 0 < (pullCount A c (g.t i) ω : ℝ)) :
      pullCount A c (g.t i) ω ∈ Finset.Icc 1 (g.t (ℓ + 2)) :=
    mem_Icc.mpr ⟨by exact_mod_cast h, (pullCount_le _ _ _).trans hi⟩
  by_contra! hcon
  obtain ⟨hL, hdev⟩ := hcon
  -- (4) fails: the previous leader is not overestimated
  have h4 := (hdev _ (hmem ht2 (by linarith))).2.2 _ ((hfit.level_succ_le (ℓ + 1) (by omega)).trans
    (by gcongr)) _ rfl
  have hNa := level_le_mul_pullCount hrun hY hin hfit hΔ hΔ1 hms0 hms (ℓ := ℓ) (by omega)
    (by linarith [hm (leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω))]) a
  have hNa0 : 0 < (pullCount A a (g.t (ℓ + 2)) ω : ℝ) :=
    pos_of_mul_pos_right ((by linarith : 0 < lev (g.t (ℓ + 2))).trans_le hNa) hκ.le
  -- (2) and (3) fail
  have h2 := (hdev _ (hmem le_rfl (by linarith))).1 _ hn2 _ rfl
  have h3 := (hdev _ (hmem le_rfl hNa0)).2.1 hNa _ rfl
  set h := lev (g.t (ℓ + 2))
  have hh : 0 < h := by linarith
  have hw : margin g lev (ℓ + 2) = h ^ (-(1 / 3 : ℝ)) := rfl
  set w := h ^ (-(1 / 3 : ℝ))
  have hw0 : 0 < w := Real.rpow_pos_of_pos hh _
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hanti {x : ℝ} (hx : h ≤ x) : x ^ (-(1 / 3 : ℝ)) ≤ w :=
    Real.rpow_le_rpow_of_nonpos hh hx (by norm_num)
  rw [le_antisymm (hm _) hL] at h2
  replace h2 := h2.trans (mul_le_mul_of_nonneg_left (hanti hn2)
    (by unfold rhoBar; exact div_nonneg (mul_nonneg (by linarith) hζ.le) (by norm_num)))
  replace h3 := h3.trans (mul_le_mul_of_nonneg_left (hanti hNa) (by positivity))
  set μ := HY.pseudoMean 0 (history O A Y (g.t (ℓ + 2)) ω) (g.t (ℓ + 2))
    (leader e g U (ℓ + 2) (history O A Y (g.t (ℓ + 2)) ω)) with hμ
  have hY' : ∀ i, (history O A Y (g.t (ℓ + 2)) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hμ0 : 0 ≤ μ := HY.pseudoMean_nonneg le_rfl hY' _
  have hcount : 1 ≤ HY.count (history O A Y (g.t (ℓ + 2)) ω) (g.t (ℓ + 2)) a := by
    rw [HY.count_history le_rfl]; exact_mod_cast hNa0
  exact hG (hw ▸ empKinf_ne_top_and_abs_sub_le hY' hcount hμ0 hms0 hms hk hw0.le hw1 h2 h3)

end TwoAhead

end Incognita.P014
