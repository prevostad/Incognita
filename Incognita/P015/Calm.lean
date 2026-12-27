/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Nets
public import Incognita.P015.Recursion

/-! # P015, `lem:path`: one batch on a calm path

Steps of the proof of `Incognita.Statements.P015.calm_batch` [INC-P015, Lemma `lem:path`].
Write `T = log t_{ℓ+1}` and `D = Δ_c² / 2`. A plan of the arm `c` is `T / (D y)`, where `y` is close
to the value of the limiting recursion.

* `sq_le_count_of_net_le_one`: a closed net gives `x² log t_ℓ ≤ D N_c(t_ℓ)` (Step 2). The proof uses
  Lemma `lem:noise`(iii) in place of the paper's direct computation.
* `exp_le_count_leader`: the leader has at least a power of `t_ℓ` pulls (Step 3).
* `abs_sq_div_sub_one_le`: the empirical gap (Step 4).
* `exists_plan_eq`: a plan and its limit (Steps 4 and 5), used for the two degrees.
* `calm_step`: the normalised inverse count at the next rank (Step 6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

section Algebra

/-! ### Real numbers -/

/-- [INC-P015, proof of Lemma `lem:path`, Step 4] The inverse of a budget `v - (1 + r) W`, when
`v / T` is close to `P` and the dispersion `W` is small. -/
lemma abs_div_budget_sub_le {T v W P r b η : ℝ} (hT : 0 < T) (hv : |v / T - P| ≤ η) (hW0 : 0 ≤ W)
    (hW : W ≤ η * T) (hP : 1 / 2 ≤ P) (hr : 0 ≤ r) (hrb : r ≤ b) (hbη : (2 + b) * η ≤ 1 / 4) :
    0 < v - (1 + r) * W ∧ |T / (v - (1 + r) * W) - 1 / P| ≤ 8 * (2 + b) * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans hv
  have h1 : |(v - (1 + r) * W) / T - P| ≤ (2 + b) * η := by
    have h2 : W / T ≤ η := (div_le_iff₀ hT).2 hW
    have h3 : 0 ≤ W / T := div_nonneg hW0 hT.le
    have h4 : (1 + r) * (W / T) ≤ (1 + b) * η := mul_le_mul (by linarith) h2 h3 (by linarith)
    have h5 : 0 ≤ (1 + r) * (W / T) := by positivity
    rw [sub_div, mul_div_assoc]
    rw [abs_le] at hv ⊢
    constructor <;> linarith
  set B := (v - (1 + r) * W) / T
  have h2 : 1 / 4 ≤ B := by linarith [(abs_le.1 h1).1]
  have hB : v - (1 + r) * W = B * T := (div_mul_cancel₀ _ hT.ne').symm
  refine ⟨by rw [hB]; positivity, ?_⟩
  have h3 : T / (v - (1 + r) * W) - 1 / P = (P - B) / (B * P) := by
    rw [hB]
    field_simp
  rw [h3, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < B * P),
    div_le_iff₀ (by positivity)]
  have h4 : 1 / 8 ≤ B * P := by nlinarith
  have h5 : 0 ≤ (2 + b) * η := by linarith [abs_nonneg (B - P)]
  nlinarith [mul_le_mul_of_nonneg_left h4 h5]

/-- [INC-P015, proof of Lemma `lem:path`, Step 5] The normalised inverse of the first term of a
plan of degree `r`, compared with its value without noise. -/
lemma abs_inv_plan_sub_le {r A B H D T p X ε : ℝ} (hr : 1 / 2 ≤ r) (hB : 0 < B) (hH : 0 < H)
    (hD : 0 < D) (h1 : |A / D - 1| ≤ ε) (h2 : |T / B - p| ≤ ε) (h3 : |T / (D * H) - X| ≤ ε)
    (hp0 : 0 ≤ p) (hp : p ≤ 2) (hε : ε ≤ 1) :
    |((1 + r) * A - B / H) * T / (D * r * B) - 1 / r * ((1 + r) * p - X)| ≤ 14 * ε := by
  have hr0 : 0 < r := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h1
  have h4 : ((1 + r) * A - B / H) * T / (D * r * B) - 1 / r * ((1 + r) * p - X) =
      1 / r * ((1 + r) * ((A / D - 1) * (T / B) + (T / B - p)) - (T / (D * H) - X)) := by
    field_simp
    ring
  have h5 : |T / B| ≤ 3 := by
    rw [abs_le] at h2 ⊢
    constructor <;> linarith
  have h6 : |(A / D - 1) * (T / B) + (T / B - p)| ≤ 4 * ε := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul h1 h5 (abs_nonneg _) hε0]
  rw [h4, abs_mul, abs_of_pos (by positivity : 0 < 1 / r), one_div, inv_mul_le_iff₀ hr0]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + r)]
  nlinarith [mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 1 + r),
    mul_le_mul_of_nonneg_right hr hε0]

/-- [INC-P015, proof of Lemma `lem:path`, Step 6] The normalised inverse count `T / (D N')` at the
next rank, when the new count `N'` is between a plan and the maximum of the count `n` and a plan. -/
lemma calm_step {D L T n N' y₁ y₂ F x η ε ϱ : ℝ} (hx : 1 < x) (hD : 0 < D) (hL : 0 < L)
    (hT : 0 < T) (hn : 0 < n) (hN : 0 < N') (hz : L / (D * n) ≤ 1 / x ^ 2)
    (hq : |T / L - x| ≤ η / 2) (hη : η ≤ 1 / 2) (hDT : D / T ≤ η) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h1 : T / (D * y₁) ≤ N') (h2 : N' ≤ max n (T / (D * y₂)) + 1) (hF1 : y₁ ≤ F + ε)
    (hF2 : F - ε ≤ y₂) (hϱ : ε + 4 * η ≤ ϱ) (hε : 0 ≤ ε) :
    min ((1 - ϱ) * x * (L / (D * n))) (F - ϱ) ≤ T / (D * N') ∧ T / (D * N') ≤ F + ϱ := by
  have hη0 : 0 ≤ η := by linarith [abs_nonneg (T / L - x)]
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  set z := L / (D * n)
  have hz0 : 0 < z := by positivity
  have hzq : T / (D * n) = T / L * z := by simp only [z]; field_simp
  constructor
  · -- the lower bound
    have hm : ∀ m, 0 < m → m ≤ 2 → N' ≤ T / (D * m) + 1 → m - 2 * η * m ≤ T / (D * N') := by
      intro m hm0 hm2 h
      have h3 : D * N' ≤ T / m * (1 + D / T * m) := by
        refine (mul_le_mul_of_nonneg_left h hD.le).trans_eq ?_
        field_simp
      have h5 : D / T * m ≤ 2 * η := by nlinarith [div_pos hD hT]
      have h6 : 0 ≤ D / T * m := by positivity
      rw [le_div_iff₀ (by positivity)]
      rcases le_total (m - 2 * η * m) 0 with h7 | h7
      · exact (mul_nonpos_of_nonpos_of_nonneg h7 (by positivity)).trans hT.le
      · refine (mul_le_mul_of_nonneg_left h3 h7).trans ?_
        have h8 : (m - 2 * η * m) * (T / m * (1 + D / T * m)) =
            T * ((1 - 2 * η) * (1 + D / T * m)) := by
          field_simp
        rw [h8]
        refine mul_le_of_le_one_right hT.le ?_
        nlinarith
    have hzx : z * x ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ x ^ 2)
      rw [one_div_mul_cancel (by positivity)] at h3
      nlinarith
    have hz1 : z ≤ 1 := by nlinarith
    have hqz : T / L * z ≤ 2 := by nlinarith
    rcases le_total (T / (D * n)) y₂ with h | h
    · refine (min_le_left _ _).trans ((hm (T / (D * n)) (by positivity) (hzq ▸ hqz) ?_).trans' ?_)
      · refine h2.trans (add_le_add_left (max_le ?_ ?_) 1)
        · exact (by field_simp : n = T / (D * (T / (D * n)))).le
        · gcongr
      · rw [hzq]
        have h3 : (x - η / 2) * z ≤ T / L * z := by gcongr; linarith
        have h4 : (1 - ϱ) * x ≤ (x - η / 2) * (1 - 2 * η) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 - 2 * η),
          mul_le_mul_of_nonneg_right h4 hz0.le]
    · refine (min_le_right _ _).trans ((hm y₂ hy₂ (h.trans (hzq ▸ hqz)) ?_).trans' ?_)
      · refine h2.trans (add_le_add_left (max_le ?_ le_rfl) 1)
        rw [le_div_iff₀ (by positivity)] at h ⊢
        linarith
      · nlinarith [h.trans (hzq ▸ hqz)]
  · -- the upper bound
    have h3 : T / (D * N') ≤ y₁ := by
      rw [div_le_iff₀ (by positivity)] at h1 ⊢
      linarith
    linarith

/-- [INC-P015, proof of Lemma `lem:path`, Step 4] The square of an empirical gap `p - q`, when `p`
and `q` are at a distance of at most `s` from `m` and `m - Δ`. -/
lemma abs_sq_div_sub_one_le {p q m Δ g₀ s : ℝ} (hg₀ : 0 < g₀) (hΔ : g₀ ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hs1 : s ≤ 1) (hp : |p - m| ≤ s) (hq : |q - (m - Δ)| ≤ s) :
    |(p - q) ^ 2 / 2 / (Δ ^ 2 / 2) - 1| ≤ 8 / g₀ ^ 2 * s := by
  have hΔ0 : 0 < Δ := hg₀.trans_le hΔ
  have hs0 := (abs_nonneg _).trans hp
  have h1 : |p - q - Δ| ≤ 2 * s := by
    rw [abs_le] at hp hq ⊢
    constructor <;> linarith
  have h2 : |p - q + Δ| ≤ 4 := by
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have h3 : (p - q) ^ 2 / 2 / (Δ ^ 2 / 2) - 1 = (p - q - Δ) * (p - q + Δ) / Δ ^ 2 := by
    field_simp
    ring
  rw [h3, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Δ ^ 2), div_mul_eq_mul_div]
  have h4 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  exact div_le_div₀ (by positivity) (by linarith) (by positivity)
    (pow_le_pow_left₀ hg₀.le hΔ 2)

end Algebra

section Run

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}

/-! ### One history -/

/-- [INC-P015, (`eq:accuracy`)] An empirical mean is at a distance of at most `√η` when its count
is at least `2 L` and the noise at most `η L`. -/
lemma abs_pseudoMean_sub_le (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {μ : α → ℝ} {i : α} {η L : ℝ} (hL : 0 < L) (hZ : NAP.information g ℓ h μ ≤ η * L)
    (hi : 2 * L ≤ HY.count h (g.t ℓ) i) : |HY.pseudoMean 0 h (g.t ℓ) i - μ i| ≤ √η := by
  refine Real.abs_le_sqrt ?_
  have h1 := Finset.single_le_sum (f := fun i ↦ (HY.count h (g.t ℓ) i : ℝ) *
    (HY.pseudoMean 0 h (g.t ℓ) i - μ i) ^ 2) (fun i _ ↦ by positivity) (Finset.mem_univ i)
  have h2 := mul_le_mul_of_nonneg_right hi (sq_nonneg (HY.pseudoMean 0 h (g.t ℓ) i - μ i))
  rw [information_eq g h hℓ] at hZ
  exact le_of_mul_le_mul_left (by linarith [dispersion_nonneg g ℓ h]) (by linarith : 0 < 2 * L)

/-- [INC-P015, proof of Lemma `lem:path`, Step 2] A closed net of a sub-optimal arm on a calm path:
the arm has at least `2 x² L / Δ²` pulls. -/
lemma sq_le_count_of_net_le_one (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {μ : α → ℝ} {c : α} {x b w η L : ℝ} (hx : 1 < x) (hb : 0 < b) (hw : 0 < w) (hL : 0 < L)
    (hnet : NAP.net g ℓ h c (2 * g.t (ℓ + 1)) b ((1 + w / 4) * g.ratio ℓ) ≤ 1)
    (hR : ((1 + w / 4) * x ^ 2 - w / 16) * L ≤ NAP.ceiling g w ℓ)
    (hZ : NAP.information g ℓ h μ ≤ η * L) (hη : (1 + 8 / w) * η ≤ w / 16) :
    x ^ 2 * L ≤ ((⨆ i, μ i) - μ c) ^ 2 / 2 * HY.count h (g.t ℓ) c := by
  have h1 : NAP.ceiling g w ℓ ≤ NAP.evidence g ℓ h c := by
    rw [NAP.net_two_mul_t_succ, Real.exp_le_one_iff] at hnet
    by_contra! h2
    rw [max_eq_left (by linarith)] at hnet
    linarith [mul_pos (one_div_pos.2 hb) (sub_pos.2 h2)]
  have h2 := evidence_le_mul_information_add g h hℓ μ c (by positivity : 0 < 8 / w)
  rw [one_div_div] at h2
  have h3 := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 1 + 8 / w)
  have h4 := mul_le_mul_of_nonneg_right hη hL.le
  set S := ((⨆ i, μ i) - μ c) ^ 2 / 2 * HY.count h (g.t ℓ) c
  have h5 : 1 / 2 * (1 + w / 8) * HY.count h (g.t ℓ) c * ((⨆ i, μ i) - μ c) ^ 2 =
      (1 + w / 8) * S := by ring
  rw [h5] at h2
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + w / 8)
  have h6 : w / 8 * L ≤ w / 8 * x ^ 2 * L := by
    have : w / 8 * 1 ≤ w / 8 * x ^ 2 := by gcongr; nlinarith
    nlinarith
  linarith

variable [Nonempty α]

/-- [INC-P015, proof of Lemma `lem:path`, Steps 4 and 5] A plan of degree `r` is the minimum of its
cap and of `T / (D y)`, where `y` is close to `(1/r) ((1 + r) / P - X)`. Here `P` is the limit of
the budget divided by `T`, and `X` that of `T / (D H)`, `H` being the effective size. -/
lemma exists_plan_eq (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (c : α)
    {s r lam P X D T b η ε : ℝ} (hT : 0 < T) (hD : 0 < D) (hr : 1 / 2 ≤ r) (hrb : r ≤ b)
    (hH : 0 < NAP.effSize g ℓ h c (NAP.leader e g ℓ h)) (hP : 1 / 2 ≤ P)
    (hv : |lam * g.ratio ℓ * Real.log s / T - P| ≤ η) (hW : NAP.dispersion g ℓ h ≤ η * T)
    (hbη : (2 + b) * η ≤ 1 / 4) (hbε : 8 * (2 + b) * η ≤ ε) (hε : ε ≤ 1)
    (hA : |(HY.pseudoMean 0 h (g.t ℓ) (NAP.leader e g ℓ h) - HY.pseudoMean 0 h (g.t ℓ) c) ^ 2 / 2 /
      D - 1| ≤ ε)
    (hX : |T / (D * NAP.effSize g ℓ h c (NAP.leader e g ℓ h)) - X| ≤ ε) :
    ∃ y, |y - 1 / r * ((1 + r) * (1 / P) - X)| ≤ 14 * ε ∧
      (0 < y → NAP.plan e g ℓ h c s r lam = min (T / (D * y)) (NAP.planCap g ℓ h c s)) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hB, hB'⟩ := abs_div_budget_sub_le hT hv (dispersion_nonneg g ℓ h) hW hP hr0.le hrb hbη
  have hP2 : 1 / P ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  change 0 < NAP.budget g ℓ h s r lam at hB
  change |T / NAP.budget g ℓ h s r lam - _| ≤ _ at hB'
  refine ⟨_, abs_inv_plan_sub_le hr hB hH hD hA (hB'.trans hbε) hX
    (by positivity) hP2 hε, fun hy ↦ ?_⟩
  set H := NAP.effSize g ℓ h c (NAP.leader e g ℓ h)
  set B := NAP.budget g ℓ h s r lam
  set d := HY.pseudoMean 0 h (g.t ℓ) (NAP.leader e g ℓ h) - HY.pseudoMean 0 h (g.t ℓ) c
  have hnum : NAP.planNum e g ℓ h c s r lam = r * H * B := by
    rw [NAP.planNum, max_eq_left hB.le]
  have hpos : 0 < (1 + r) * (d ^ 2 / 2) - B / H := by
    by_contra! h1
    have h2 : ((1 + r) * (d ^ 2 / 2) - B / H) * T / (D * r * B) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hT.le) (by positivity)
    linarith
  have hden : NAP.planDen e g ℓ h c s r lam = H * ((1 + r) * (d ^ 2 / 2) - B / H) := by
    have h1 : (1 + r) * NAP.separation e g ℓ h c - B = H * ((1 + r) * (d ^ 2 / 2) - B / H) := by
      rw [NAP.separation, mul_sub, mul_div_cancel₀ _ hH.ne']
      ring
    rw [NAP.planDen, h1, max_eq_left (by positivity)]
  rw [NAP.plan, ite_eq_right (by rw [hnum]; positivity), ite_eq_right (by rw [hden]; positivity),
    hnum, hden]
  congr 1
  field_simp

/-- [INC-P015, proof of Lemma `lem:path`, Step 3] The leader at `t_{k+1}` has at least a power of
`t_{k+1}` pulls, when the targets of the previous batch are served and the noise is small. -/
lemma exp_le_count_leader (e : Fin K ≃ α) {g : Grid K} {k : ℕ} (hk : 1 ≤ k)
    {ω : ℕ → Round Unit α ℝ} {μ : α → ℝ} {b w η : ℝ} (hb : 1 ≤ b) (hw : 0 < w) (hη : η ≤ 1 / 4)
    (hL : 2 * Real.log 2 ≤ Real.log (g.t (k + 1)))
    (hZ : NAP.information g (k + 1) (IT.hist (g.t (k + 1)) ω) μ ≤ η * Real.log (g.t (k + 1)))
    (hserve : (∀ a, a ≠ NAP.leader e g k (IT.hist (g.t k) ω) →
        NAP.target e g b w k (IT.hist (g.t k) ω) a (g.t (k + 1) / 2) ≤
          pullCount IT.action a (g.t (k + 1)) ω) ∧
      (g.t (k + 1) : ℝ) / 2 ≤
        pullCount IT.action (NAP.leader e g k (IT.hist (g.t k) ω)) (g.t (k + 1)) ω) :
    Real.exp (Real.log (g.t (k + 1)) / (4 * b)) ≤
      pullCount IT.action (NAP.leader e g (k + 1) (IT.hist (g.t (k + 1)) ω)) (g.t (k + 1)) ω := by
  have ht : (0 : ℝ) < g.t (k + 1) := g.t_pos (by omega)
  have hl2 := Real.log_pos one_lt_two
  have hlog : Real.log (g.t (k + 1) / 2) = Real.log (g.t (k + 1)) - Real.log 2 :=
    Real.log_div ht.ne' two_ne_zero
  set L := Real.log (g.t (k + 1))
  have hL0 : 0 < L := by linarith
  have hL4 : L / (4 * b) ≤ L / 4 := by gcongr; linarith
  set i := NAP.leader e g (k + 1) (IT.hist (g.t (k + 1)) ω) with hi
  by_cases h : i = NAP.leader e g k (IT.hist (g.t k) ω)
  · rw [h]
    refine le_trans ?_ hserve.2
    rw [← Real.le_log_iff_exp_le (by positivity), hlog]
    linarith
  · refine le_trans ?_ (((le_max_left _ _).trans (le_max_left _ _)).trans (hserve.1 i h))
    rw [NAP.net, Real.exp_le_exp, hlog, one_div, inv_mul_eq_div, div_mul_eq_div_div]
    have h1 := ((evidence_leader_le_dispersion (O := IT.obs) (A := IT.action) (Y := IT.feedback)
      (ω := ω) (g := g) e hk k.le_succ).trans (dispersion_le_information g _ (by omega) μ)).trans hZ
    change NAP.evidence g k (IT.hist (g.t k) ω) i ≤ _ at h1
    have h2 : 1 ≤ (1 + w / 4) * g.ratio k :=
      one_le_mul_of_one_le_of_one_le (by linarith) (g.one_le_ratio k)
    gcongr
    refine le_max_of_le_left ?_
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ L - Real.log 2)]

end Run

end Incognita.P015
