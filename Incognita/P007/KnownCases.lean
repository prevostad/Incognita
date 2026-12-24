/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.Constant
public import Incognita.P007.Gaussian
public import Incognita.P007.GravesLai
public import Incognita.P007.KInf
public import Incognita.P007.Tails
public import Incognita.P007.UCB
public import Incognita.P007.Uniform
public import Incognita.P007.Witnesses

/-! # P007: the verified statements on known cases

Checks of [INC-P007] on cases with a known answer: the frozen statements of the paper, used through
their proofs `Incognita.P007.<name>` (whose types are exactly those of
`Incognita.Statements.P007.<name>`), are instantiated on cases whose answer is known independently.
The file also proves parts of `lem:constant` and of `prop:ucb-tails` whose frozen statements came
later.

**The Graves–Lai constant** ([INC-P007, Theorem `thm:main`]), for a unique optimal arm.
* `gravesLai_gaussianBandit`: on the Gaussian bandits of known variance `σ²` the constant is
  `∑_{Δ_a > 0} 2 σ² / Δ_a`, the Lai–Robbins constant [LS, Table 16.1], which is the limit of
  `E[R_n] / log n` for LMLExplore's `ucbF` (`tendsto_ucbF_regret_div_gravesLai`).
* `gravesLai_bernoulli_two`: on two Bernoulli arms of means `q < p < 1` the constant is
  `(p - q) / kl(q, p)`, on the Bernoulli model and on the model of all laws on `[0, 1]`.
* `gravesLai_bernoulli_one`: if the best mean is `1`, the constant is `0` on both models.
* `gravesLai_finiteMean`: on the model of all laws with a finite mean the constant is `∞`.
* `gravesLai_gaussianLaws_example`: for `(𝒩(1, 1), 𝒩(0, 1))` with unknown variances the constant is
  `2 / log 2`, above the value `2` for known variances.

**The learners `Cons^b` and `π^u`** ([INC-P007, Lemma `lem:constant`]).
* `integral_regret_const`, `not_isAlphaConsistent_const`: the regret of `Cons^b` is `Δ_b T`, and
  `Cons^b` is not `γ`-consistent for any `γ < 1`.
* `integral_pullCount_uniform_eq`, `integral_regret_uniform`, `isSmarterThanUniform_uniform`,
  `not_isAlphaConsistent_uniform`: the same for the uniform learner, with `E[N_a(T)] = T / K`.

**Upper tails of UCB** ([INC-P007, Proposition `prop:ucb-tails`], its last sentence).
* `ucb_hasUpperTailedPullCount`, `ucb_hasUpperTailedRegret`: `UCB` has `(log n)²`-upper tailed
  counts and pseudo-regret on `𝒫[0, 1]^K`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits LMLExplore.Bandits
open Incognita.StochasticBandits Incognita.BatchedBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P007.KnownCases

/-! ### The Graves–Lai constant -/

section GravesLai

variable {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Known case** of [INC-P007, Theorem `thm:main`]: on the Gaussian bandits of known variance
`σ² ≠ 0`, at an instance with a unique optimal arm, the constant is the Lai–Robbins constant
`∑_{Δ_a > 0} 2 σ² / Δ_a` [LS, Table 16.1]. -/
lemma gravesLai_gaussianBandit {σ2 : ℝ≥0} (hσ2 : σ2 ≠ 0) {μ : α → ℝ} {aStar : α}
    (haStar : ∀ a ≠ aStar, 0 < gap (gaussianBandit μ σ2) a) :
    gravesLai (productClass fun _ : α ↦ Set.range fun x ↦ gaussianReal x σ2)
        (gaussianBandit μ σ2) =
      ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap (gaussianBandit μ σ2) a),
        2 * σ2 / gap (gaussianBandit μ σ2) a) := by
  have hD : ∀ Q ∈ Set.range fun x ↦ gaussianReal x σ2,
      IsProbabilityMeasure Q ∧ Integrable id Q := by
    rintro _ ⟨x, rfl⟩
    exact ⟨inferInstance, integrable_id_of_mem_gaussianLaws
      (gaussianReal_mem_gaussianLaws x (pos_iff_ne_zero.2 hσ2))⟩
  rw [P007.gravesLai_productClass (fun _ ↦ hD) (fun a ↦ ⟨μ a, by simp⟩) haStar,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (by positivity) gap_nonneg]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hpos : 0 < gap (gaussianBandit μ σ2) a := (Finset.mem_filter.1 ha).2
  have hgap : gap (gaussianBandit μ σ2) a =
      (⨆ b, ∫ x, id x ∂(gaussianBandit μ σ2 b)) - μ a := by
    rw [gap, integral_id_gaussianBandit]
  have hσ : (0 : ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.2 hσ2
  rw [gaussianBandit_apply, dInf_range_gaussianReal hσ2 (by linarith), ← hgap,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- **Lower against upper bound**: the constant of `gravesLai_gaussianBandit` is the limit of
`E[R_n] / log n` for the asymptotically optimal UCB of LMLExplore
(`LMLExplore.Bandits.tendsto_ucbF_regret_div_log_gaussianBandit`, proved independently), as
[INC-P007, Corollary `cor:lower`] requires of it. -/
lemma tendsto_ucbF_regret_div_gravesLai [DecidableEq α] {σ2 : ℝ≥0} (hσ2 : σ2 ≠ 0) {μ : α → ℝ}
    {aStar : α} (haStar : ∀ a ≠ aStar, 0 < gap (gaussianBandit μ σ2) a) :
    Tendsto (fun n : ℕ ↦ (∫ ω, regret (gaussianBandit μ σ2) IT.action n ω
        ∂(trajMeasure (ucbF σ2) (Environment.bandit (gaussianBandit μ σ2)))) / Real.log n) atTop
      (𝓝 (gravesLai (productClass fun _ : α ↦ Set.range fun x ↦ gaussianReal x σ2)
        (gaussianBandit μ σ2)).toReal) := by
  rw [gravesLai_gaussianBandit hσ2 haStar, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun a _ ↦ div_nonneg (by positivity) gap_nonneg)]
  exact tendsto_ucbF_regret_div_log_gaussianBandit hσ2 (IT.isAlgEnvSeq_trajMeasure _ _)

/-- **Known case**: on the unstructured model of all laws with a finite mean, the constant is `∞`
at every instance with a unique optimal arm, since `𝒦_inf = 0` [INC-P007, Lemma `lem:kinf-p1`]: no
consistent learner has a logarithmic regret on this model. -/
lemma gravesLai_finiteMean {ν : Kernel α ℝ}
    (hν : ∀ a, IsProbabilityMeasure (ν a) ∧ Integrable id (ν a)) {aStar : α}
    (haStar : ∀ a ≠ aStar, 0 < gap ν a) :
    gravesLai (productClass fun _ : α ↦
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Integrable id Q}) ν = ⊤ := by
  obtain ⟨a, ha⟩ := exists_ne aStar
  rw [P007.gravesLai_productClass (D := fun _ ↦ {Q | IsProbabilityMeasure Q ∧ Integrable id Q})
    (fun _ _ hQ ↦ hQ) hν haStar, ENNReal.sum_eq_top]
  refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, haStar a ha⟩, ?_⟩
  have := (hν a).1
  rw [P007.kinf_finiteMean (hν a).2, ENNReal.div_zero (ENNReal.ofReal_pos.2 (haStar a ha)).ne']

end GravesLai

/-- The constant of an unstructured class on two arms, `true` being the only optimal arm. -/
lemma gravesLai_bool {D : Set (Measure ℝ)}
    (hD : ∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) {ν : Kernel Bool ℝ}
    (hν : ν ∈ productClass fun _ : Bool ↦ D) (hgap : 0 < gap ν false) :
    gravesLai (productClass fun _ : Bool ↦ D) ν =
      ENNReal.ofReal (gap ν false) / dInf D (ν false) (∫ x, id x ∂(ν true)) := by
  have haStar : ∀ a ≠ true, 0 < gap ν a := by
    intro a ha
    rwa [Bool.eq_false_of_not_eq_true ha]
  have hfilter : Finset.univ.filter (fun a ↦ 0 < gap ν a) = {false} := by
    ext a
    cases a <;> simp [hgap, gap_eq_zero_of_unique haStar]
  rw [P007.gravesLai_productClass (fun _ ↦ hD) hν haStar, hfilter, Finset.sum_singleton,
    iSup_integral_eq_of_unique haStar]

/-- The Bernoulli instance with means `p` (arm `true`) and `q` (arm `false`), `q < p`: its gap, and
its constant on the Bernoulli model and on the model of all laws on `[0, 1]`, as `𝒦_inf`. -/
lemma gravesLai_bernoulli_eq_div_dInf {p q : I} (hqp : (q : ℝ) < p) {D : Set (Measure ℝ)}
    (hD : D = unitLaws ∨ D = Set.range fun r : I ↦ bernoulliMeasure (1 : ℝ) 0 r) :
    gravesLai (productClass fun _ : Bool ↦ D) (bernoulliBandit fun b : Bool ↦ if b then p else q) =
      ENNReal.ofReal (p - q) / dInf D (bernoulliMeasure (1 : ℝ) 0 q) p := by
  set ν : Kernel Bool ℝ := bernoulliBandit fun b : Bool ↦ if b then p else q
  have hg : gap ν false = p - q := by
    rw [gap_bernoulliBandit_bool]
    simp [max_eq_left hqp.le]
  have hsub : D ⊆ unitLaws := by
    rcases hD with rfl | rfl
    · exact subset_rfl
    · exact Set.range_subset_iff.2 bernoulliMeasure_mem_unitLaws
  have hmem : ν ∈ productClass fun _ : Bool ↦ D := by
    rcases hD with rfl | rfl
    · exact bernoulliBandit_mem_productClass _
    · exact fun a ↦ ⟨if a then p else q, by simp [ν]⟩
  rw [gravesLai_bool (fun Q hQ ↦ unitLaws_subset_finiteMean Q (hsub hQ)) hmem
    (by rw [hg]; linarith), hg]
  simp only [ν, integral_id_bernoulliBandit]
  simp

/-- **Known case** of [INC-P007, Theorem `thm:main`]: on two Bernoulli arms of means `q < p < 1`,
the constant is the Lai–Robbins constant `(p - q) / kl(q, p)`, on the Bernoulli model and on the
model of all laws on `[0, 1]`. -/
lemma gravesLai_bernoulli_two {p q : I} (hqp : (q : ℝ) < p) (hp : (p : ℝ) < 1) :
    gravesLai (productClass fun _ : Bool ↦ unitLaws)
        (bernoulliBandit fun b : Bool ↦ if b then p else q) =
        ENNReal.ofReal (p - q) / LMLExplore.klBer q p ∧
      gravesLai (productClass fun _ : Bool ↦ Set.range fun r : I ↦ bernoulliMeasure (1 : ℝ) 0 r)
        (bernoulliBandit fun b : Bool ↦ if b then p else q) =
        ENNReal.ofReal (p - q) / LMLExplore.klBer q p := by
  rw [gravesLai_bernoulli_eq_div_dInf hqp (.inl rfl),
    gravesLai_bernoulli_eq_div_dInf hqp (.inr rfl), (P007.kinf_bernoulli hqp.le hp).1,
    (P007.kinf_bernoulli hqp.le hp).2]
  exact ⟨rfl, rfl⟩

/-- **Known case**: if the best mean is `1`, no law of the model has a larger mean, `𝒦_inf = ∞`
[INC-P007, Lemma `lem:kinf-basic`], and the constant is `0` on both models. -/
lemma gravesLai_bernoulli_one {q : I} (hq : (q : ℝ) < 1) {D : Set (Measure ℝ)}
    (hD : D = unitLaws ∨ D = Set.range fun r : I ↦ bernoulliMeasure (1 : ℝ) 0 r) :
    gravesLai (productClass fun _ : Bool ↦ D)
      (bernoulliBandit fun b : Bool ↦ if b then 1 else q) = 0 := by
  have hsub : D ⊆ unitLaws := by
    rcases hD with rfl | rfl
    · exact subset_rfl
    · exact Set.range_subset_iff.2 bernoulliMeasure_mem_unitLaws
  rw [gravesLai_bernoulli_eq_div_dInf (p := 1) (by simpa using hq) hD,
    P007.kinf_eq_top (fun Q hQ ↦ unitLaws_subset_finiteMean Q (hsub hQ))
      fun Q hQ ↦ by simpa using (integral_id_mem_Icc_of_mem_unitLaws (hsub hQ)).2,
    ENNReal.div_top]

/-- **Known case** with unknown variances: at `(𝒩(1, 1), 𝒩(0, 1))`, on the Gaussian model with free
mean and variance, `𝒦_inf = (1 / 2) log 2` [INC-P007, Lemma `lem:kinf-gauss`] and the constant is
`2 / log 2` [BK96]. -/
lemma gravesLai_gaussianLaws_example :
    gravesLai (productClass fun _ : Bool ↦ gaussianLaws) gaussianExampleInst =
      ENNReal.ofReal (2 / Real.log 2) := by
  have hD : ∀ Q ∈ gaussianLaws, IsProbabilityMeasure Q ∧ Integrable id Q := by
    rintro _ ⟨x, v, hv, rfl⟩
    exact ⟨inferInstance, integrable_id_of_mem_gaussianLaws (gaussianReal_mem_gaussianLaws x hv)⟩
  have hmem : gaussianExampleInst ∈ productClass fun _ : Bool ↦ gaussianLaws := fun a ↦ by
    rw [gaussianBandit_apply]
    exact gaussianReal_mem_gaussianLaws _ one_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [gravesLai_bool hD hmem (by rw [gap_gaussianExampleInst_false]; exact one_pos),
    gap_gaussianExampleInst_false, integral_id_gaussianBandit, gaussianBandit_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [P007.kinf_gaussian one_pos zero_le_one, ← ENNReal.ofReal_div_of_pos (by norm_num; exact hlog)]
  congr 1
  norm_num
  field_simp

/-! ### The learners `Cons^b` and `π^u` -/

section Learners

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- A learner whose expected regret on some instance of `E` is `c T` with `c > 0` is not
`γ`-consistent on `E`, for any `γ < 1`. -/
lemma not_isAlphaConsistent_of_integral_regret_eq {alg : Algorithm Unit α ℝ} {E : Set (Kernel α ℝ)}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ E) {c : ℝ} (hc : 0 < c)
    (h : ∀ T : ℕ, ∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν)) = c * T)
    {γ : ℝ} (hγ : γ < 1) : ¬ IsAlphaConsistent γ alg E := by
  intro hcons
  have hlim := hcons ν hν 1 hγ
  simp_rw [h, Real.rpow_one] at hlim
  have h1 : Tendsto (fun T : ℕ ↦ c * T / T) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : T ≠ 0))])
  exact hc.ne' (tendsto_nhds_unique h1 hlim)

/-- [INC-P007, Lemma `lem:constant`] The expected regret of `Cons^b` is `Δ_b T`. -/
lemma integral_regret_const [Finite α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (b : α) (T : ℕ) :
    ∫ ω, regret ν IT.action T ω
        ∂(trajMeasure (Algorithm.const (Measure.dirac b)) (Environment.bandit ν)) =
      gap ν b * T := by
  classical
  have := Fintype.ofFinite α
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount
    (IT.isAlgEnvSeq_trajMeasure (Algorithm.const (Measure.dirac b))
      (Environment.bandit ν)).measurable_action,
    Finset.sum_eq_single b (fun a _ hab ↦ by rw [integral_pullCount_const_of_ne hab, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ b) h), integral_pullCount_const_self]

/-- [INC-P007, Lemma `lem:constant`] On a class that contains an instance where `b` is suboptimal,
`Cons^b` is not `γ`-consistent for any `γ < 1`. -/
lemma not_isAlphaConsistent_const [Finite α] {E : Set (Kernel α ℝ)} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hν : ν ∈ E) {b : α} (hb : 0 < gap ν b) {γ : ℝ} (hγ : γ < 1) :
    ¬ IsAlphaConsistent γ (Algorithm.const (Measure.dirac b)) E :=
  not_isAlphaConsistent_of_integral_regret_eq hν hb (integral_regret_const ν b) hγ

variable [Fintype α] [Nonempty α]

/-- [INC-P007, Lemma `lem:constant`] The uniform learner has `E[N_a(T)] = T / K` for every arm. -/
lemma integral_pullCount_uniform_eq [DecidableEq α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α)
    (T : ℕ) :
    ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ) (Environment.bandit ν)) =
      T / Fintype.card α := by
  have h := IT.isAlgEnvSeq_trajMeasure (Algorithm.const (uniformOn (Set.univ : Set α)) :
    Algorithm Unit α ℝ) (Environment.bandit ν)
  change ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure
    (Algorithm.const (uniformOn (Set.univ : Set α))) (Environment.bandit ν)) = _
  set P := trajMeasure (Algorithm.const (uniformOn (Set.univ : Set α)) : Algorithm Unit α ℝ)
    (Environment.bandit ν)
  have hset : ∀ n, MeasurableSet {ω | IT.action (𝓞 := Unit) (𝓨 := ℝ) n ω = a} := fun n ↦
    h.measurable_action n (measurableSet_singleton a)
  have hterm : ∀ n : ℕ, ∫ ω, (if IT.action n ω = a then (1 : ℝ) else 0) ∂P =
      1 / Fintype.card α := by
    intro n
    have hind : (fun ω ↦ if IT.action (𝓞 := Unit) (𝓨 := ℝ) n ω = a then (1 : ℝ) else 0) =
        {ω | IT.action (𝓞 := Unit) (𝓨 := ℝ) n ω = a}.indicator 1 := by
      ext ω
      simp [Set.indicator_apply]
    have hlaw : P {ω | IT.action n ω = a} = uniformOn (Set.univ : Set α) {a} := by
      rw [← (h.hasLaw_action_const n).map_eq, Measure.map_apply (h.measurable_action n)
        (measurableSet_singleton a)]
      rfl
    rw [hind, integral_indicator_one (hset n), measureReal_def, hlaw, uniformOn_univ,
      Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  simp_rw [pullCount_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [integral_finsetSum _ fun n _ ↦ (integrable_const (1 : ℝ)).mono'
    (Measurable.ite (hset n) measurable_const measurable_const).aestronglyMeasurable
    (.of_forall fun ω ↦ by split_ifs <;> simp)]
  simp_rw [hterm]
  simp [div_eq_mul_inv]

/-- [INC-P007, Lemma `lem:constant`] The expected regret of the uniform learner is
`(∑_a Δ_a / K) T`. -/
lemma integral_regret_uniform (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    ∫ ω, regret ν IT.action T ω
        ∂(trajMeasure (Algorithm.uniform : Algorithm Unit α ℝ) (Environment.bandit ν)) =
      (∑ a, gap ν a) / Fintype.card α * T := by
  classical
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount
    (IT.isAlgEnvSeq_trajMeasure Algorithm.uniform (Environment.bandit ν)).measurable_action]
  simp_rw [integral_pullCount_uniform_eq]
  rw [← Finset.sum_mul]
  ring

/-- [INC-P007, Lemma `lem:constant`] The uniform learner is smarter than the uniform learner on
every class: the inequality of the definition is an equality. -/
lemma isSmarterThanUniform_uniform [DecidableEq α] (E : Set (Kernel α ℝ)) :
    IsSmarterThanUniform (Algorithm.uniform : Algorithm Unit α ℝ) E :=
  fun ν _ _ a _ T _ ↦ (integral_pullCount_uniform_eq ν a T).ge

omit [Fintype α] in
/-- [INC-P007, Lemma `lem:constant`] On a class that contains an instance with a suboptimal arm, the
uniform learner is not `γ`-consistent for any `γ < 1`. -/
lemma not_isAlphaConsistent_uniform [Finite α] {E : Set (Kernel α ℝ)} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (hν : ν ∈ E) {b : α} (hb : 0 < gap ν b) {γ : ℝ} (hγ : γ < 1) :
    ¬ IsAlphaConsistent γ (Algorithm.uniform : Algorithm Unit α ℝ) E := by
  have := Fintype.ofFinite α
  have hsum : 0 < ∑ a, gap ν a :=
    Finset.sum_pos' (fun _ _ ↦ gap_nonneg) ⟨b, Finset.mem_univ b, hb⟩
  exact not_isAlphaConsistent_of_integral_regret_eq hν
    (div_pos hsum (Nat.cast_pos.2 Fintype.card_pos)) (integral_regret_uniform ν) hγ

end Learners

/-! ### Upper tails of UCB -/

section Tails

variable {α : Type*} [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {alg : Algorithm Unit α ℝ}

/-- [INC-P007, Proposition `prop:ucb-tails`, last sentence] `UCB` has `(log n)²`-upper tailed counts
on `𝒫[0, 1]^K`, with the constants `10` and `1`. -/
lemma ucb_hasUpperTailedPullCount [Finite α] (halg : IsHoeffdingUCB alg) :
    HasUpperTailedPullCount (fun n ↦ Real.log n ^ 2) alg
      (productClass fun _ : α ↦ unitLaws) :=
  ⟨10, by norm_num, 1, one_pos, fun _ hν _ _ _ ha _ hn ↦ P007.ucb_tail_pullCount halg hν ha hn⟩

/-- [INC-P007, Proposition `prop:ucb-tails`, last sentence] `UCB` has `(log n)²`-upper tailed
pseudo-regret on `𝒫[0, 1]^K`, with the constants `10 (K - 1)` and `K - 1`. -/
lemma ucb_hasUpperTailedRegret [Finite α] (halg : IsHoeffdingUCB alg) :
    HasUpperTailedRegret (fun n ↦ Real.log n ^ 2) alg (productClass fun _ : α ↦ unitLaws) := by
  have := Fintype.ofFinite α
  have hK : (0 : ℝ) < Fintype.card α - 1 := by
    rw [sub_pos]
    exact_mod_cast Fintype.one_lt_card
  have h := P007.upperTailedRegret_of_pullCount (α := α) (E := productClass fun _ : α ↦ unitLaws)
    (f := fun n ↦ Real.log n ^ 2) (π := alg) (C := 10) (C' := 1)
    (fun n hn ↦ pow_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) 2)
    (by norm_num) one_pos fun _ hν _ _ _ ha _ hn ↦ P007.ucb_tail_pullCount halg hν ha hn
  exact ⟨(Fintype.card α - 1) * 10, by positivity, (Fintype.card α - 1) * 1, by positivity, h⟩

end Tails

end Incognita.P007.KnownCases
