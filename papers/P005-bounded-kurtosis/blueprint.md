# Blueprint of P005-bounded-kurtosis

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the paper has 28
results to freeze (4 with six, four, four and three items), about 60 frozen statements, far beyond
one pull request. The first statements pull request added the definitions with their checks and
catalogue entries, and no frozen statement. The second froze the information function, the index
and the escape lemma: `prop:dual`, `prop:kinfty`, `prop:regularity`, `cor:largegap`, `lem:index`,
`lem:escape` (20 statements). The third (this one) freezes the concentration and the appendix
lemmas: `thm:deviation`, `cor:confseq`, `lem:G`, `lem:repr`, `lem:strict`, `lem:lsc`,
`lem:lambda`, `lem:weak`, `lem:finite`, `lem:alllaws`, `lem:mixkl`, `lem:atom`, `lem:mixture`,
`lem:expansion`, `lem:tail`, `lem:mixbound` (21 statements). The fourth froze the regret:
`thm:main`, `cor:exact`, `lem:decomp`, `lem:termA`, `lem:termB`, `lem:termC` (11 statements; see
Open problems for the reason of the order). Every result of the paper now has its frozen
statements. The fifth froze the last sentence of `thm:deviation`, "the events are measurable"
(statement correction SC1, 1 statement). The sixth froze the claims of the paragraph "Why $\kappa$
must be known" of Section `sec:upper`, a consequence of `cor:exact` (statement correction SC2, 1
statement). The seventh froze two paragraphs of Section `sec:lower`, "Failure at Dirac masses" after
`prop:regularity` (SC3) and "Structure of the optimal alternatives" after `prop:dual` (SC4), 2
statements; the errata E1 and E2, revised in version 3 of the paper, change no frozen statement.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | InformationTheory.klDiv, MeasureTheory.integral, ProbabilityTheory.variance, Incognita.StochasticBandits.kurtosis | reused: a law is a `Measure ℝ` with `[IsProbabilityMeasure P]`; $m(P)$ is `P[id]` (`∫ x, x ∂P`), $\sigma^2(P)$ is `variance id P`, $\sigma(P)$ is `√(variance id P)`, $\mathrm{kurt}(P)$ is `kurtosis P` (P007); $\mathrm{KL}$ is Mathlib's `klDiv`, in `ℝ≥0∞` ($+\infty$ without absolute continuity) |
| def:bandit | definition | Learning.Algorithm, Learning.trajMeasure, Learning.Environment.bandit, Learning.pullCount, Bandits.regret, LMLExplore.Bandits.IsConsistent | reused (LML, LMLExplore), as in P004 and P007; the stack $X_{a,j}$ is LML's array model (`rewardByCount`), $\hat P_{a,s}$ LMLExplore's `empiricalKernel s ω a`; consistency over $\mathcal D^\alpha$ is `IsConsistent alg (productClass fun _ ↦ D)` |
| def:kinfD | definition | LMLExplore.Bandits.dInf | reused: $\mathcal K_{\inf}(P,\mu;\mathcal D)$ = `dInf D P μ` (strict inequality, `inf ∅ = ∞`, in `ℝ≥0∞`) |
| def:class | definition | Incognita.StochasticBandits.kurtosisLaws | reused (P007): $\mathcal H_\kappa$ = `kurtosisLaws κ`; $\mathcal H^<_\kappa$ is written `{P ∈ kurtosisLaws κ | kurtosis P < κ}` where it is used |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused: $\mathcal K(P,\mu)$ = `dInf (kurtosisLaws κ) P μ`; $\mathcal K^{\ge}(P,\mu)$ is written `⨅ Q ∈ {Q ∈ kurtosisLaws κ | μ ≤ Q[id]}, klDiv P Q` where it is used, as P004's `kinf_eq_inf_ge` |
| def:normalised | definition | Incognita.StochasticBandits.kurtQuartic, Incognita.StochasticBandits.normalisedKurtosisLaws, Incognita.StochasticBandits.normalisedKinf | new (`Incognita/StochasticBandits/KurtosisDual.lean`); $\tau_{c,s}P$ is written `P.map (fun x ↦ (x - c) / s)` where it is used |
| def:dualset | definition | Incognita.StochasticBandits.kurtDualIntegrand, Incognita.StochasticBandits.kurtDualSet, Incognita.StochasticBandits.kurtDualHalfWidth | new (same file); $\lambda\in\mathbb R^2$ is a pair `lam : ℝ × ℝ` |
| def:kinfty | definition | Incognita.StochasticBandits.kurtLargestAtom, Incognita.StochasticBandits.kurtKinfInfty | new (same file), real-valued; compared with $\mathcal K$ through `ENNReal.ofReal` |
| def:algorithm | definition | Incognita.StochasticBandits.IsKLUCBKurt, Incognita.StochasticBandits.klucbKurtIndex, Incognita.StochasticBandits.klucbKurtThreshold | new (`Incognita/StochasticBandits/KLUCBKurt.lean`); "KL-UCB-Kurt with any order of the first pulls and any tie rule" is `IsKLUCBKurt κ alg` |
| (prop:dual(iv)) | definition | Incognita.StochasticBandits.kurtDualObjective | new (`KurtosisDual.lean`): $\mathbb E_R\log h_\lambda(Y)\in[-\infty,\infty)$, in `EReal`; it is the paper's notation, not a node |
| cite:LS-16.2 | cited | (not frozen) | LMLExplore has the consistent form (`eventually_mul_log_le_integral_pullCount_of_isConsistent`, `eventually_mul_log_le_integral_regret_of_isConsistent`) |
| prop:dual | frozen | Incognita.Statements.P005.kinf_eq_normalised | (i), the formulas: $\mathcal K=\mathcal K^{\ge}$ and the two infima over $(c,s)$; proof `Incognita.P005.kinf_eq_normalised` (`Incognita/P005/Strict.lean`), from `lem:strict`(a) and `lem:repr` |
| prop:dual | frozen | Incognita.Statements.P005.kinf_mono_rightContinuous | (i), non-decreasing and right-continuous in $\mu$; proof `Incognita.P005.kinf_mono_rightContinuous` (`Incognita/P005/Strict.lean`), from `lem:strict`(a) |
| prop:dual | frozen | Incognita.Statements.P005.normalised_class | (ii); proof `Incognita.P005.normalised_class` (`Incognita/P005/NormalisedCompact.lean`), from `lem:G`(a), (c) and `lem:lsc` |
| prop:dual | frozen | Incognita.Statements.P005.dual_set | (iii); proof `Incognita.P005.dual_set` (`Incognita/P005/DualSet.lean`), items (a)–(b) of `lem:lambda` |
| prop:dual | frozen | Incognita.Statements.P005.normalisedKinf_dual | (iv), both cases; proof `Incognita.P005.normalisedKinf_dual` (`Incognita/P005/AllLaws.lean`), `lem:alllaws` without the upper semicontinuity |
| prop:dual | frozen | Incognita.Statements.P005.kinf_dual | (v), (`eq:dual`); proof `Incognita.P005.kinf_dual` (`Incognita/P005/AllLaws.lean`), (i) then (iv) for each $\tau_{c,s}P$, as in the paper |
| prop:dual | frozen | Incognita.Statements.P005.normalisedKinf_finite_support | (vi); proof `Incognita.P005.normalisedKinf_finite_support` (`Incognita/P005/FiniteSupport.lean`), `lem:finite` applied to the atoms of `R` (`finite_duality_finset`) |
| prop:dual, lem:finite | frozen | Incognita.Statements.P005.optimal_law_weights | the paragraph "Structure of the optimal alternatives" after `prop:dual`, and the weights $p_i/h_{\lambda^\star}(y_i)$ in the text after `lem:finite` (SC4, decision 19); proof `Incognita.P005.optimal_law_weights` (`Incognita/P005/OptimalWeights.lean`), the equality case of `lem:weak`: $\mathrm{KL}(R,Q)=\Phi(\lambda^\star)$ gives $R=h_{\lambda^\star}\cdot Q$ (`eq_withDensity_kurtDualIntegrand`, from the equality case of TauCeti's variational formula instead of the equality case of Jensen's inequality in the hand proof of SC4) |
| prop:kinfty | frozen | Incognita.Statements.P005.largest_atom | (i); proof `Incognita.P005.largest_atom` (`Incognita/P005/LargestAtom.lean`) |
| prop:kinfty | frozen | Incognita.Statements.P005.kinf_le_kinfInfty | (ii); proof `Incognita.P005.kinf_le_kinfInfty` (`Incognita/P005/Mixture.lean`) |
| prop:kinfty | frozen | Incognita.Statements.P005.kinf_dirac | (iii); proof `Incognita.P005.kinf_dirac` (`Incognita/P005/ValueAtInfinity.lean`), directly on the class: lower bound by data processing on the atom, upper bound attained by the two-point law (no `lem:G`, `lem:repr`, `lem:mixture`) |
| prop:kinfty | frozen | Incognita.Statements.P005.kinfInfty_bounds | (iv); proof `Incognita.P005.kinfInfty_bounds` (`Incognita/P005/KinfInftyBounds.lean`), with the explicit constant `|1/𝒦_∞(κ) - κ - 3/2| ≤ 10/κ` for `κ > 1` |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_lowerSemicontinuous | (i); proof `Incognita.P005.kinf_lowerSemicontinuous` (`Incognita/P005/Regularity.lean`), by contradiction along a subsequence with `𝒦(P_n, μ_n) < b`, through `exists_subseq_of_kinf_lt` (`lem:repr`, `lem:strict`(a), `lem:escape`) |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_continuous_level | (ii); proof `Incognita.P005.kinf_continuous_level` (`Incognita/P005/Regularity.lean`); left-continuity from (i) with `P_n = P` (`kinf_continuousWithinAt_Iic`), the limit from `exists_subseq_of_kinf_lt` at the levels `μ_n = n` |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_pos | (iii); proof `Incognita.P005.kinf_pos` (`Incognita/P005/Regularity.lean`), `exists_subseq_of_kinf_lt` with `b_n = 1/(n+1)`; the hypothesis `∫ x⁴ dP < ∞` is not used |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_lsc_fails_dirac | the paragraph "Failure at Dirac masses" after the proposition (SC3); proof `Incognita.P005.kinf_lsc_fails_dirac` (`Incognita/P005/DiracFailure.lean`), from `Incognita.StochasticBandits.Relations.liminf_dInf_kurtosisLaws_lt_dirac` (`Incognita/StochasticBandits/RelationsKurtosis.lean`, index $n+1$), and `kinf_eq_kinf_ge` for $\mathcal K^{\ge}$ (decision 18) |
| cor:largegap | frozen | Incognita.Statements.P005.kinf_large_gap | proof `Incognita.P005.kinf_large_gap` (`Incognita/P005/Regularity.lean`), as in the paper |
| lem:index | frozen | Incognita.Statements.P005.kinf_empirical_usc | (i), the empirical $\mathcal K$ is upper semicontinuous, hence Borel; proof `Incognita.P005.kinf_empirical_usc` (`Incognita/P005/FiniteSupport.lean`), Steps 1 and 3 of the paper: $\mathcal K_{\mathcal G}(\hat P_x)=\max_\Lambda F(x,\cdot)$ by `lem:finite` with equal points grouped (`isGreatest_empirical`), upper semicontinuity by the tube lemma on the compact $\Lambda$ instead of a subsequence, and no countable reduction (an infimum of upper semicontinuous functions is upper semicontinuous); Step 2 (lower semicontinuity) is not needed |
| lem:index | frozen | Incognita.Statements.P005.klucbKurt_wellDefined | (i), the index is Borel in the history, and some learner has `IsKLUCBKurt κ alg` (the paper's "a well-defined algorithm"); proof `Incognita.P005.klucbKurt_wellDefined` (`Incognita/P005/WellDefined.lean`), Step 4 of the paper (`measurable_klucbKurtIndex`, the supremum over $\mu\in\mathbb Q$); the learner pulls LML's measurable `argmax` of the indicator of the unpulled arms, then of the indices |
| lem:index | frozen | Incognita.Statements.P005.klucbKurtIndex_eq_top | (ii); proof `Incognita.P005.klucbKurtIndex_eq_top` (`Incognita/P005/Index.lean`), from `kinf_le_kinfInfty` (the empirical law has a finite fourth moment) |
| lem:index | frozen | Incognita.Statements.P005.klucbKurtIndex_const_rewards | (iii); proof `Incognita.P005.klucbKurtIndex_const_rewards` (`Incognita/P005/Index.lean`), the empirical law is `δ_y` and `kinf_dirac` |
| thm:main | frozen | Incognita.Statements.P005.klucbKurt_pullCount_le | (i), the constant chosen before the arms, the instance, the learner and `T` (decision 15); "$k_\varepsilon\in(0,1)$" is not a conjunct ($k_\varepsilon<1$ by `kinf_le_kinfInfty` and `kinfInfty_bounds`); proof `Incognita.P005.klucbKurt_pullCount_le` (`Incognita/P005/Main.lean`), as in the paper, `C = 2J/(e^{2η²} - 1)` from `kinf_lower_deviation`; the optimal arm of `lem:decomp` and `lem:termA` is LML's `bestArm ν`; the term `C` of `lem:termB` is measurable (`measurable_encard_dInf_add_le`), which the integration of the sum needs |
| thm:main | frozen | Incognita.Statements.P005.klucbKurt_limsup | (ii), both `limsup`, in eventual form; proof `Incognita.P005.klucbKurt_limsup` (`Incognita/P005/Main.lean`), as in the paper: the first claim is `eventually_integral_pullCount_le_mul_log` (one `ε` for each `c > 1/𝒦_a` instead of `ε → 0`), the second sums the first with the constants `1/𝒦_b + θ` (LML's `integral_regret_le_of_forall_integral_pullCount_le`) |
| cor:exact | frozen | Incognita.Statements.P005.cstar_lower_bound | (i); proof `Incognita.P005.cstar_lower_bound` (`Incognita/P005/Exact.lean`): every term of $C^\star(\nu)$ is positive and finite (`kinf_best_mean_pos_lt_top`, from `prop:regularity`(iii) and `prop:kinfty`(ii)), and the lower bound is LMLExplore's `eventually_mul_log_le_integral_regret_of_isConsistent` |
| cor:exact | frozen | Incognita.Statements.P005.klucbKurt_tendsto_regret | (ii); proof `Incognita.P005.klucbKurt_tendsto_regret` (`Incognita/P005/ExactUpper.lean`), as in the paper; consistency through Incognita's `IsUniformlyFastConvergent` (`isUniformlyFastConvergent_klucbKurt`, `E N_a(T) = O(log T)` by `thm:main`(ii)) and its `isConsistent` |
| cor:exact | frozen | Incognita.Statements.P005.cstar_term_ge | (iii); proof `Incognita.P005.cstar_term_ge` (`Incognita/P005/Exact.lean`), from `prop:kinfty`(ii) and (iv) |
| cor:exact | frozen | Incognita.Statements.P005.strict_class_lower_bound | (iv), the identity and item (i) for $\mathcal H^<_\kappa$; proof `Incognita.P005.strict_class_lower_bound` (`Incognita/P005/Exact.lean`): the identity is `lem:strict`(b), then as (i) |
| cor:exact | frozen | Incognita.Statements.P005.klucbKurt_strict_class | (iv), item (ii) for $\mathcal H^<_\kappa$; proof `Incognita.P005.klucbKurt_strict_class` (`Incognita/P005/ExactUpper.lean`), as in the paper: `(𝓗_κ^<)^α ⊆ 𝓗_κ^α`, and the constant by the identity of `strict_class_lower_bound` |
| cor:exact | frozen | Incognita.Statements.P005.unknown_kurtosis_regret | consequence of (i) and (iii), the paragraph "Why $\kappa$ must be known" of `sec:upper` (SC2); proof `Incognita.P005.unknown_kurtosis_regret` (`Incognita/P005/UnknownKurtosis.lean`), as in the paper, from `Incognita.StochasticBandits.Relations.eventually_mul_sum_gap_mul_log_le_regret` and `Incognita.StochasticBandits.Relations.tendsto_regret_div_log_atTop_of_forall_isConsistent` (`Incognita/StochasticBandits/RelationsKurtosis.lean`) |
| (witness of SC2) | definition | Incognita.StochasticBandits.truncatedMeanLearner, Incognita.StochasticBandits.truncatedMeanIndex, Incognita.StochasticBandits.truncatedDeviation | new (`Incognita/StochasticBandits/TruncatedMean.lean`), not in the paper: a learner consistent over $\mathcal H_\kappa^\alpha$ for every $\kappa$ (decision 17) |
| thm:deviation | frozen | Incognita.Statements.P005.kinf_upper_deviation | (i), with its consequence at a fixed $n$; proof `Incognita.P005.kinf_upper_deviation` (`Incognita/P005/UpperDeviation.lean`), Steps 1 and 2 of the paper: the bets $h_\lambda(Y_i)$ are e-variables (`isEVar_dualBet`; the constant $1$ for $\lambda\notin\Lambda$), their products and their mixture over $\pi$ are test supermartingales on the canonical space (LMLExplore's `IsEVar.isTestSupermartingale_prod_piLT`, `isTestSupermartingale_lintegral`), Ville's inequality; Step 2 is `ofReal_exp_le_lintegral_dualBet`, through `kinf_le_normalisedKinf` (`lem:repr`, `lem:strict`(a)), `isGreatest_empirical` (`lem:finite`) and `mixture_dual_set` |
| thm:deviation | frozen | Incognita.Statements.P005.kinf_lower_deviation | (ii); proof `Incognita.P005.kinf_lower_deviation` (`Incognita/P005/LowerDeviation.lean`), Steps 3 and 4 of the paper: the neighbourhood from `prop:regularity`(i) (`kinf_gt_mem_nhds`, first countability), the basic weak neighbourhood with test functions in $[0,1]$ (`Incognita.ProbabilityMeasure.exists_finset_of_mem_nhds`), Hoeffding and a union bound; the events are bounded in outer measure, so `lem:index`(i) is not used |
| thm:deviation | frozen | Incognita.Statements.P005.deviation_measurableSet | the last sentence, "the events are measurable" (SC1): the two events of (i) and the event of (ii), for measurable `X n`; proof `Incognita.P005.deviation_measurableSet` (`Incognita/P005/DeviationMeasurable.lean`), as in the paper, from `lem:index`(i) (`kinf_empirical_usc`, through `measurable_dInf_empirical_range`, `Incognita/P005/TermC.lean`) and, for the first event, a countable union; the hypotheses on the law and the independence of the samples are not used |
| cor:confseq | frozen | Incognita.Statements.P005.confidence_sequence | proof `Incognita.P005.confidence_sequence` (`Incognita/P005/ConfidenceSequence.lean`), as in the paper: the law of $-X_1$ is in $\mathcal H_\kappa$ (P007's `map_affine_mem_kurtosisLaws`), a union bound on the events of `kinf_upper_deviation` for $X$ and $-X$ |
| lem:escape | frozen | Incognita.Statements.P005.escape | proof `Incognita.P005.escape` (`Incognita/P005/Escape.lean`); the subsequence makes `1/s_n`, `-c_n/s_n` and `c_n` converge in `EReal` (instead of `c_n`, `s_n`, `c_n/s_n`), so that the cases are exhaustive by construction; the weak limits by the affine case of Slutsky's lemma (`tendsto_map_affine`, through `P_n ⊗ δ_(a_n, b_n)`), and the mass on a fixed interval by the portmanteau theorem instead of tightness |
| cite:L17-thm2 | cited | (not frozen) | compared with, not used |
| cite:L17-thm9 | cited | (not frozen) | compared with, not used |
| cite:AJK21-cor2 | cited | (not frozen) | compared with, not used |
| cite:PA26-thm3.1 | cited | (not frozen) | compared with, not used |
| lem:G | frozen | Incognita.Statements.P005.normalised_moments | (a); proof `Incognita.P005.normalised_moments` (`Incognita/P005/NormalisedClass.lean`), Jensen's step by P007's `kurtosis_ge_one` |
| lem:G | frozen | Incognita.Statements.P005.kurtosisLaws_iff_normalised | (b); proof `Incognita.P005.kurtosisLaws_iff_normalised` (`Incognita/P005/NormalisedClass.lean`) |
| lem:G | frozen | Incognita.Statements.P005.normalised_convex_compact | (c); proof `Incognita.P005.normalised_convex_compact` (`Incognita/P005/NormalisedCompact.lean`), Prokhorov's theorem (Mathlib's `isCompact_closure_of_isTightMeasureSet`); closedness through the bounded continuous truncations `min (φ_κ + κ(κ - 1)) n` (monotone convergence) and the clippings `max (-N) (min y N)` (`|y - clip_N y| ≤ y⁴/N³`) instead of the uniform integrability of `y` |
| lem:G | frozen | Incognita.Statements.P005.kinf_affine | (d); proof `Incognita.P005.kinf_affine` (`Incognita/P005/NormalisedClass.lean`), from P007's `kurtosis_affine` |
| lem:repr | frozen | Incognita.Statements.P005.kinf_repr | proof `Incognita.P005.kinf_repr` (`Incognita/P005/NormalisedClass.lean`); both identities from `iInf_klDiv_mean_mem_eq` (a set `C` of admissible means) |
| lem:strict | frozen | Incognita.Statements.P005.kinf_eq_kinf_ge | (a); proof `Incognita.P005.kinf_eq_kinf_ge` (`Incognita/P005/Strict.lean`); Steps 1 and 3 are `exists_kurtosis_lt` and `exists_mean_gt` (each at a cost $\varepsilon$ in KL), the limits $\eta,\eta'\to0$ are `ENNReal.le_of_forall_pos_le_add` |
| lem:strict | frozen | Incognita.Statements.P005.kinf_strict_class | (b); proof `Incognita.P005.kinf_strict_class` (`Incognita/P005/Strict.lean`) |
| lem:lsc | frozen | Incognita.Statements.P005.normalisedKinf_lsc | proof `Incognita.P005.normalisedKinf_lsc` (`Incognita/P005/NormalisedCompact.lean`), TauCeti's `lowerSemicontinuous_klDiv_probabilityMeasure` (Donsker–Varadhan) and the tube lemma over the compact `𝒢` instead of subsequences; the attainment holds for every law (`exists_klDiv_eq_normalisedKinf`, no use of `𝒦_𝒢(R) < ∞`) |
| lem:lambda | frozen | Incognita.Statements.P005.dual_set_structure | (a)–(d), one conjunct each; proof `Incognita.P005.dual_set_structure` (`Incognita/P005/DualSet.lean`); the positivity of `L` and the interior from the explicit bound `min ((1 - λ₂ b)/(2κ + 1)) (λ₂/4) ≤ L(λ₂)` (`min_le_kurtDualHalfWidth`), (c) from `(1 + δ) λ ∈ Λ` |
| lem:weak | frozen | Incognita.Statements.P005.weak_duality | proof `Incognita.P005.weak_duality` (`Incognita/P005/WeakDuality.lean`), by TauCeti's variational formula of `klDiv` (truncations of `(log h_λ)⁺` and monotone convergence for the positive part) instead of `dR/dQ` and Jensen |
| lem:finite | frozen | Incognita.Statements.P005.finite_duality | proof `Incognita.P005.finite_duality` (`Incognita/P005/FiniteDuality.lean`), the paper's first-order argument; the zeros of `h_{λ⋆}` all have the same square (`exists_zeros_subset`: `h_{λ⋆} = h_{λ⋆}' = 0` gives `λ⋆₂ (3u⁴ - 2κu² - κ) = 1`) instead of even multiplicities; the separation from the cone `γ(A)` is Farkas' lemma for at most two plane vectors, by hand (`exists_nonneg_sum_eq_neg`); `KL(R, Q⋆) ≤ Φ(λ⋆)` from `R.withDensity (1/h_{λ⋆}) ≤ Q⋆`, so the distinctness of the `y_i` is not used |
| lem:alllaws | frozen | Incognita.Statements.P005.duality_all_laws | proof `Incognita.P005.duality_all_laws` (`Incognita/P005/AllLaws.lean`); Step 1 as in the paper, at any interior point (`exists_mul_le_kurtDualIntegrand`: $h_\lambda(y)\ge\delta(1+|y|)$); Step 2 through $\mathbb E_R\log h_\lambda=\mathbb E_RG-\int^-D_\lambda\,dR$ with $G=\log C_\Lambda+4\log(1+|y|)$ and $D_\lambda=G-\log h_\lambda\in[0,\infty]$ jointly lower semicontinuous in $(\lambda,y)$ (`kurtDualObjective_eq_sub`, `lowerSemicontinuous_ofReal_sub_log`); Step 3 with the deterministic quantisations $R_n=R\circ q_n^{-1}$ ($q_n$ with finitely many values, $q_n(y)\to y$, $|q_n(y)|\le|y|+1$: `exists_quantizer`) instead of the empirical laws, Varadarajan and Skorokhod: the coupling is $(q_n(Y),Y)$ on the space of $R$; Step 4 as in the paper |
| lem:mixkl | frozen | Incognita.Statements.P005.klDiv_mixture_le | proof `Incognita.P005.klDiv_mixture_le` (`Incognita/P005/NormalisedClass.lean`), from `Incognita.klDiv_le_add_ofReal_neg_log_of_smul_le` |
| lem:atom | frozen | Incognita.Statements.P005.atom_le | proof `Incognita.P005.atom_le` (`Incognita/P005/LargestAtom.lean`), from `measure_singleton_le_kurtLargestAtom` and `twoPoint_kurtLargestAtom` |
| lem:mixture | frozen | Incognita.Statements.P005.kinf_le_far_atom | same claim as `prop:kinfty`(ii); proof `Incognita.P005.kinf_le_far_atom` (`Incognita/P005/Mixture.lean`) |
| lem:expansion | frozen | Incognita.Statements.P005.kinfInfty_expansion | same claims as `prop:kinfty`(iv); proof `Incognita.P005.kinfInfty_expansion` (`Incognita/P005/KinfInftyBounds.lean`) |
| lem:tail | frozen | Incognita.Statements.P005.normalisedKinf_tail | proof `Incognita.P005.normalisedKinf_tail` (`Incognita/P005/Tail.lean`), the bound on `kl` by P008's `kl_ber_lower_bound` |
| lem:decomp | frozen | Incognita.Statements.P005.klucbKurt_decomp | LML's array model, almost surely (decision 16); proof `Incognita.P005.klucbKurt_decomp` (`Incognita/P005/Decomp.lean`), as in the paper: the run follows `IsKLUCBKurt` almost surely (`ae_isKLUCBKurt_action`), the empirical law of the history is that of the row of the array (`empiricalLaw_hist_eq`), the monotonicity in the level is `Incognita.BatchedBandits.dInf_mono` (no use of `lem:strict`(a)) |
| lem:termA | frozen | Incognita.Statements.P005.klucbKurt_termA | proof `Incognita.P005.klucbKurt_termA` (`Incognita/P005/TermA.lean`), as in the paper: `U_{a⋆}(t) < m⋆` puts the row `a⋆` in the event of `thm:deviation`(i) at the level `x_t` directly (`lt_mul_dInf_of_klucbKurtIndex_lt`: `m⋆` is not in the set defining the index, no intermediate level and no use of `lem:strict`(a)); the sum `∑ e^{-x_t} ≤ 2/(3 log² 3) + 1/log 3` by the telescoping bound `1/(t log² t) ≤ 1/log (t - 1) - 1/log t` (`one_div_mul_log_sq_le_sub`) instead of the integral |
| lem:termB | frozen | Incognita.Statements.P005.klucbKurt_termB | for every `ω` of the array model; the boundedness of the set defining $n_T(\varepsilon)$ is a conjunct; proof `Incognita.P005.klucbKurt_termB` (`Incognita/P005/TermB.lean`), as in the paper (`le_of_mul_le_add_two_log`, the tangent bound; `eventually_nT_bound_le`, `log u = o(u)`); the paper's $k_\varepsilon<1$ is used as $k_\varepsilon\le4$ |
| lem:termC | frozen | Incognita.Statements.P005.klucbKurt_termC | $(\delta,J,\eta)$: every triple satisfying the conclusion of `kinf_lower_deviation` (decision 16); proof `Incognita.P005.klucbKurt_termC` (`Incognita/P005/TermC.lean`), as in the paper, the events measurable by `lem:index`(i) (`measurable_dInf_empirical_range`), the geometric sum `tsum_two_mul_exp_le` |
| lem:mixbound | frozen | Incognita.Statements.P005.mixture_dual_set | proof `Incognita.P005.mixture_dual_set` (`Incognita/P005/MixtureDualSet.lean`), as in the paper; the measure of the homothetic copy is Mathlib's `Measure.addHaar_image_homothety` |

## Modelling decisions

1. **Laws, moments and the class.** A law is a `Measure ℝ` with `[IsProbabilityMeasure P]`; the
   mean is the Bochner integral `P[id]`, as in LMLExplore's `dInf` and LML's `gap`. The class
   $\mathcal H_\kappa$ and the kurtosis are P007's `kurtosisLaws κ` and `kurtosis` (roadmap
   StochasticBandits, planned name `kurtosisLaws κ`), reused, not redefined: the finite fourth moment
   is `Integrable (fun x ↦ x ^ 4) P`, the variance Mathlib's `variance id P`. The strict class
   $\mathcal H^<_\kappa$, used by two nodes only (`lem:strict`(b), `cor:exact`(iv)), is written
   inline, `{P ∈ kurtosisLaws κ | kurtosis P < κ}`.
2. **$\mathcal K$ and $\mathcal K^{\ge}$.** $\mathcal K(P,\mu)$ is LMLExplore's
   `dInf (kurtosisLaws κ) P μ` (strict inequality on the mean, `inf ∅ = ∞`, in `ℝ≥0∞`), as the
   roadmap asks; no new definition. The non-strict $\mathcal K^{\ge}$ appears in three nodes
   (`prop:dual`(i), `lem:repr`, `lem:strict`(a)) and is written inline,
   `⨅ Q ∈ {Q ∈ kurtosisLaws κ | μ ≤ Q[id]}, klDiv P Q`, as P004's frozen `kinf_eq_inf_ge`. The value
   at infinity is real (`kurtKinfInfty κ`); a comparison with $\mathcal K$ is written with
   `ENNReal.ofReal (kurtKinfInfty κ)`. A real subtraction such as
   $\mathcal K(\hat P_n,\mu-\delta)\le\mathcal K(P,\mu)-\varepsilon$ will be written
   `dInf … + ENNReal.ofReal ε ≤ dInf …` (never with the truncated subtraction of `ℝ≥0∞`).
3. **The normalised class and its information function.** `normalisedKurtosisLaws κ` is $\mathcal G$
   with the fourth moment as in `kurtosisLaws` (`Integrable (fun y ↦ y ^ 4) Q`) and the mean and
   $\int\varphi_\kappa\,dQ$ as Bochner integrals: under the integrability of $y^4$ these are the
   paper's integrals. `normalisedKinf κ R` is $\mathcal K_{\mathcal G}(R)$, an infimum in `ℝ≥0∞`
   of `klDiv R Q` over $Q\in\mathcal G$, the shape of `dInf`; since every law of $\mathcal G$ has
   mean $0$, it is `dInf (normalisedKurtosisLaws κ) R m` for every `m < 0`
   (`normalisedKinf_eq_dInf`), and it is kept as a definition because the paper names it. For
   $\kappa>0$, $\mathcal G\subseteq\mathcal H_\kappa$ (`normalisedKurtosisLaws_subset_kurtosisLaws`,
   the inclusion part of `prop:dual`(ii), which the frozen statement can use). The image law
   $\tau_{c,s}P$ is `P.map (fun x ↦ (x - c) / s)`, not a definition.
4. **The dual set.** $\lambda=(\lambda_1,\lambda_2)$ is a pair `lam : ℝ × ℝ` (`lam.1`, `lam.2`), so
   that `kurtDualSet κ : Set (ℝ × ℝ)` carries Mathlib's topology and Lebesgue measure (`volume`) for
   `int Λ`, its compactness, and the uniform law on $\Lambda$ of `lem:mixbound` (to be written
   `(volume (kurtDualSet κ))⁻¹ • volume.restrict (kurtDualSet κ)`). The half-width
   `kurtDualHalfWidth κ λ₂` is a real infimum over the subtype `Set.Ioi 0`; the function is bounded
   below for $\lambda_2\ge0$ (the paper's range: it tends to $+\infty$ at $0^+$ and at $\infty$ when
   $\lambda_2>0$, and it is positive when $\lambda_2=0$), so the real infimum is the paper's.
5. **The dual objective** $\mathbb E_R\log h_\lambda(Y)$ (`kurtDualObjective κ R lam`) is in `EReal`,
   as P004's `dualObjective`, which is its special case $\lambda_2=0$
   (`kurtDualObjective_snd_eq_zero`: `kurtDualObjective κ R (λ₁, 0) = dualObjective R 0 (-λ₁)`):
   the lower integral of the positive part of $\log h_\lambda$ minus the
   lower integral of its negative part, the logarithm of a nonpositive number counting as $-\infty$
   (the paper's $\log0=-\infty$). The paper uses it where it is well defined: when
   $\mathbb E_R\log(1+|Y|)<\infty$ and $\lambda\in\Lambda$ the positive part is integrable
   ($h_\lambda\le C_\Lambda(1+y^4)$, `lem:lambda`(d)), and for $\lambda\in\mathrm{int}\,\Lambda$ the
   negative part is ($\inf h_\lambda>0$, `lem:lambda`(c)), so that the value is $+\infty$ exactly when
   $\mathbb E_R\log(1+|Y|)=\infty$, as `prop:dual`(iv) says. `EReal`'s convention $\top-\top=\bot$ is
   reached only when both parts are infinite, a case the paper does not use. The finitely supported
   $\Phi(\lambda)=\sum_ip_i\log h_\lambda(y_i)$ of `lem:finite` is this objective at
   $R=\sum_ip_i\delta_{y_i}$.
6. **Instances and learners**, as in P004 and P007: arms a `Fintype α` with `[Nontrivial α]` for
   $K\ge2$, `[DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]`; an instance is
   `ν : Kernel α ℝ` with `[IsMarkovKernel ν]` and `∀ a, ν a ∈ kurtosisLaws κ`; a learner is an LML
   `Algorithm Unit α ℝ`, run by `trajMeasure alg (Environment.bandit ν)`. The paper numbers rounds
   from 1 and $N_a(T)$ counts the pulls of the rounds $1,\dots,T$: this is LML's
   `pullCount IT.action a T` (rounds $0,\dots,T-1$), the same number. The paper's arm of round $t+1$
   is chosen at the end of round $t$: it is the policy of the Lean round $n=t$, which sees the
   history of $t$ rounds; so the paper's $g(t,N_a(t))$ is `klucbKurtThreshold n (pullCount' n h a)`.
7. **KL-UCB-Kurt and its order and tie rules.** The paper's "the order of the first $K$ pulls and the
   tie rule are arbitrary (measurable); the results hold for all of them" is "every `alg` with
   `IsKLUCBKurt κ alg`": after every history in which some arm has not been pulled, the policy gives
   mass 1 to the arms not yet pulled (rounds $1,\dots,K$ of Algorithm `alg:kucb`, in any order, which
   may depend on the history and randomise); after every history in which every arm has been pulled,
   it gives mass 1 to the arms of maximal `klucbKurtIndex κ n h` (rounds $t+1$, $t\ge K$, ties
   broken by the policy). On the histories a learner produces, "some arm not yet pulled" is $n<K$,
   as in the paper. The condition "every arm pulled" is used instead of $n\ge K$ so that both sets
   are nonempty after every history (a learner with the property can exist, see Open problems); a
   plain argmax of an index equal to $+\infty$ for the unpulled arms would not do, because by
   `lem:index`(ii) an arm pulled once also has the index $+\infty$ (forced exploration:
   $\mathcal K_\infty(\kappa)<\log2<g$), so it would allow a second pull of an arm before the first
   pull of another, unlike Algorithm `alg:kucb`.
8. **The index** is written with the primal $\mathcal K$ of the empirical law, exactly as
   (`eq:index`): `sSup` in `EReal` of the image of
   $\{\mu\in\mathbb R:N_a\mathcal K(\hat P_a,\mu)\le g\}$ (`sup ∅ = ⊥`, the paper's
   $\sup\emptyset:=-\infty$), with $N_a\mathcal K$ in `ℝ≥0∞` ($N\cdot\infty=\infty$ for $N\ge1$) and
   $\hat P_a$ LMLExplore's `empiricalLaw` of the rewards of $a$ in the history. Unlike P004's
   `imedKinf` (decision 5 of P004), no dual formula replaces $\mathcal K$ in the index: the dual
   formula of this paper (`eq:dual`) is an infimum over $(c,s)$ of a supremum over $\lambda$, and
   its countable reduction is not a statement of the paper; the primal form is the paper's own, and
   its measurability is the paper's `lem:index`(i) (upper semicontinuity of the empirical $\mathcal K$),
   which will be frozen with the existence of a learner `IsKLUCBKurt κ alg`. The value `⊤` for an arm
   not yet pulled is not used by `IsKLUCBKurt`.
9. **The threshold** `klucbKurtThreshold t n` is (`eq:threshold`) for natural numbers, with
   `max t 3` cast to `ℝ`; it is at least 1 (`klucbKurtThreshold_ge_one`).
10. **Weak topology.** Statements about weak convergence and weak compactness (`prop:dual`(ii),
    `prop:regularity`(i), `lem:escape`, and later `lem:lsc`) use Mathlib's `ProbabilityMeasure ℝ`
    with its topology of weak convergence, which is the paper's (convergence of $\int f\,dP$ for
    bounded continuous $f$); a sequence is indexed by `ℕ`, and its convergence is `Tendsto … atTop`.
    The statements about a single law use `P : Measure ℝ` with `[IsProbabilityMeasure P]`.
11. **Items split into several statements.** An item whose claims are of different kinds is
    frozen as several statements, each citing the item and its part: `prop:dual`(i) (the formulas;
    the monotonicity and right-continuity in $\mu$) and `lem:index`(i) (the empirical $\mathcal K$ on
    $\mathbb R^n$; the index and the existence of the learner). Every other item is one statement,
    its claims joined by `∧`.
12. **Small forms.** "Not a Dirac mass" is `∀ x, P ≠ Measure.dirac x`; "finitely supported" is
    `∃ S : Finset ℝ, R (↑S)ᶜ = 0`, and the support of such a law is the set of its atoms (its
    complement is `{y | R {y} = 0}`); "a subsequence" is a strictly increasing `φ : ℕ → ℕ`; a
    `liminf` of values of $\mathcal K$ or $\mathcal K_{\mathcal G}$ is `Filter.liminf` in the complete
    lattice `ℝ≥0∞`, where it is never a junk value; $\kappa^{-1/2}$ is `(√κ)⁻¹`; the asymptotic
    expansion of `prop:kinfty`(iv) is `Asymptotics.IsBigO` along `atTop`; the maximum of the dual
    objective is `IsGreatest` of the image of $\Lambda$; a supremum over $\mathrm{int}\,\Lambda$ is
    `⨆ lam ∈ interior (kurtDualSet κ), …` in `EReal`.
13. **The samples (`thm:deviation`, `cor:confseq`).** As P004's
    `kinf_time_uniform` and `kinf_lower_deviation`: the sample is `X : ℕ → Ω → ℝ` with
    `∀ i, HasLaw (X i) P ℙ` and `iIndepFun X ℙ`, $\hat P_n$ is
    `(n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)`, and `n 𝒦` is the product in
    `ℝ≥0∞`, compared with `ENNReal.ofReal` of the real level. In `thm:deviation`(ii) the constants
    $\delta,J,\eta$ "depend only on $P,\mu,\varepsilon,\kappa$": they are chosen before the probability
    space (`∃ δ J η, ∀ (Ω : Type u) …`, with an explicit universe `u`), and the event
    $\mathcal K(\hat P_n,\mu-\delta)\le\mathcal K(P,\mu)-\varepsilon$ is
    `dInf … (μ - δ) + ENNReal.ofReal ε ≤ dInf … P μ` (decision 2). In `cor:confseq` the suprema
    $U^\pm_n$ are `sSup` in `EReal` of the images of the sets of reals, as `klucbKurtIndex`.
    `HasLaw` gives only the almost everywhere measurability of `X i`, enough for the bounds on the
    (outer) measure of the events but not for their measurability: `deviation_measurableSet` has the
    additional hypothesis `∀ i, Measurable (X i)`, which the paper's random variables satisfy. It
    keeps the hypotheses on the law and the independence, those of the theorem, although the claim
    does not depend on them, and states the event of (ii) for every $\delta>0$, hence for the
    existential one of `kinf_lower_deviation`.
14. **The appendix lemmas.** Each lemma is frozen as the paper states it, even when a proposition
    already frozen contains it (`lem:mixture` is `prop:kinfty`(ii), `lem:expansion` is
    `prop:kinfty`(iv), `lem:alllaws` is `prop:dual`(iv) with the upper semicontinuity in
    $\lambda$, `lem:lsc` is part of `prop:dual`(ii)): the proof of one is then one line from the
    other, never a second copy. A function that the lemma names ($\Phi$ of `lem:finite`, $M$ of
    `lem:mixbound`) is a binder with its definition as a hypothesis, as P004's `C`; $\Phi$ is written
    with the paper's formula $\sum_ip_i\log h_\lambda(y_i)$ in `EReal` (`log` of a nonpositive number
    is `⊥`), not through `kurtDualObjective`. The finitely supported law of `lem:finite` is given by
    an injective `y : Fin k → ℝ` and weights `p i > 0` of sum `1`. The uniform law $\pi$ on
    $\Lambda$ is `(volume Λ)⁻¹ • volume.restrict Λ` (decision 4). The four items of `lem:lambda`
    share their hypothesis `κ > 1` and are one statement, one conjunct per item, citing each item;
    the items of `lem:G` and `lem:strict` have different shapes and are one statement each.
15. **The constant of `thm:main`(i).** "There is a constant $C_a(\varepsilon)\in[0,\infty)$,
    depending only on $\nu_a$, $m^\star$, $\varepsilon$ and $\kappa$, such that for every $T\ge3$
    the algorithm satisfies …" is written by the order of the quantifiers, as the constants of
    `thm:deviation`(ii) (decision 13): the law $P=\nu_a$, the best mean $m=m^\star$ (with
    $m(P)<m$: the arm is suboptimal) and $\varepsilon$ are arguments, then `∃ C, 0 ≤ C ∧`, and only
    then `∀` the arms (`α : Type u`, an explicit universe), the instance, the arm `a` with
    `ν a = P` and `⨆ b, ∫ x, id x ∂(ν b) = m`, the learner and $T$. So $C$ depends on none of these.
    $n_T(\varepsilon)$ is the `sSup` in `ℕ` of the set it maximises (which contains $0$); that this
    set is bounded, the paper's "max", is a conjunct of `lem:termB`.
16. **The regret statements.** As P004's: the expectations of `thm:main` and `cor:exact` are
    integrals under LML's `trajMeasure alg (Environment.bandit ν)`, $R_T$ is the expectation of
    LML's `regret ν IT.action T` ($=\sum_a\Delta_a\mathbb E N_a(T)$), consistency is LMLExplore's
    `IsConsistent alg (productClass fun _ ↦ D)`, and every `limsup`/`liminf` is in eventual form
    (for every real `c` beyond the constant, eventually …). $C^\star(\nu)$ (`eq:cstar`) is
    `∑ a ∈ univ.filter (0 < gap ν ·), ofReal (gap ν a) / dInf D (ν a) m⋆` in `ℝ≥0∞`, the constant
    of LMLExplore's Lai–Robbins bound (`eventually_mul_log_le_integral_regret_of_isConsistent`), so
    that "$0<C^\star(\nu)<\infty$" is a statement in `ℝ≥0∞` and an upper bound by $C^\star=\infty$
    says nothing (no junk `toReal`); it is used through `toReal` only in the limits of
    `cor:exact`(ii) and (iv), where (i) proves it finite. $\mathcal K_a$ is used through `toReal`
    where the paper subtracts from it ($\varepsilon<\mathcal K_a$, $k_\varepsilon$, $n_T$); it is at most
    $\mathcal K_\infty(\kappa)<\infty$ (`kinf_le_kinfInfty`). The lemmas of the proof
    (`lem:decomp`–`lem:termC`) need the stack $X_{a,j}$: they are stated in LML's array model
    `Bandits.ArrayModel.arrayMeasure ν` (entry `ω.2 j a` = the $(j+1)$-th reward of $a$, arm of
    the Lean round $t$ = `action alg t ω`, the paper's $A_{t+1}$; history `hist alg ω t`), as P004's
    `imed_decomp`–`imed_termC`; "every run" of a learner is "almost surely" (the drawn arm is in the
    set of mass $1$ prescribed by `IsKLUCBKurt` only almost surely), and the claims that do not
    involve the learner (`lem:termB`) hold for every `ω`. $\hat P_{a,s}$ is
    `(s : ℝ≥0∞)⁻¹ • ∑_{l < s} δ_{ω.2 l a}` (decision 13); $A$ and $B$ are numbers of elements of
    filters of `Finset.Ico K T` and `Finset.Icc 1 T`, $C$ the `Set.encard` of a set of `s ≥ 1`;
    $\mathbb E[A]$, $\mathbb E[C]$ are lower integrals in `ℝ≥0∞`. The condition
    $\mathcal K(\hat P_{a,s},m^\star-\delta)\le\mathcal K_a-\varepsilon$ is written with an addition
    (decision 2). In `lem:termC`, "$(\delta,J,\eta)$ given by `thm:deviation`(ii)" is every triple
    satisfying the conclusion of `kinf_lower_deviation` at $(\nu_a,m^\star,\varepsilon)$, a hypothesis
    of the statement, with the arms in the universe of its probability spaces (so that the array
    model is one of them); `prove` obtains such a triple from `kinf_lower_deviation`. The standing
    hypotheses of the appendix that a lemma's claim does not involve are not arguments of its
    statement ($\varepsilon$ in `lem:decomp`; $a$, $\varepsilon$, $\delta$ in `lem:termA`; the learner
    and $T$ in `lem:termC`).
17. **The unknown $\kappa$ (SC2).** The paragraph "Why $\kappa$ must be known" is outside every node; its
    two claims are one statement, attached to `cor:exact`, whose items (i) and (iii) give them.
    "Consistent whatever the bound on the kurtosis" is `∀ κ' > 1, IsConsistent alg 𝓗_{κ'}^α`, a
    hypothesis on the learner. The bound $\liminf_TR_T/\log T\ge\kappa'\sum_a\Delta_a$ is in eventual form
    at the constant itself, as SC2 asks: the inequality of (iii) is strict, so (i) applies at the real
    number $\kappa'\sum_a\Delta_a<C^\star(\nu)$. The hypothesis would make the statement empty if no learner
    satisfied it, so the witness gives one: `truncatedMeanLearner` pulls the arms pulled at most
    $\ell^4$ times, $\ell=\lfloor\log_2n\rfloor$, then the arm with the largest mean of the rewards
    truncated to $(-\ell,\ell]$ (Mathlib's `truncation`). By Hoeffding's inequality it pulls a
    suboptimal arm at most $\ell(T)^4+C$ times in expectation on every bandit whose rewards have a
    mean ($C$ depends on the bandit), hence it is consistent over $\mathcal H_\kappa^\alpha$ for every
    $\kappa$.
18. **Failure at Dirac masses (SC3).** The laws $\mathcal N(0,n^{-2})$, $n\ge1$, are a sequence
    `P : ℕ → ProbabilityMeasure ℝ` constrained for $n\ge1$ only: at $n=0$ the variance `(0 ^ 2)⁻¹` would be
    the junk value $0$, so `P 0` is left free. $\mathcal K^{\ge}$ is written inline (decision 2). The value
    $\mathcal K^{\ge}(\delta_0,0)$ and the strict inequality with the `liminf`, which the paper leaves to the
    reader, are conjuncts, as SC3 asks.
19. **Weights of the optimal laws (SC4).** The data ($y$, $p$, $R$, $\Phi$) are those of `finite_duality`
    (decision 14), and $\lambda^\star$ is any maximiser, a hypothesis. The density $1/h_{\lambda^\star}$ with
    respect to $R$ is written on the atoms of $R$, $Q(\{y_i\})=p_i/h_{\lambda^\star}(y_i)$. The claim is about
    every optimal law, which is why it is not a part of `finite_duality` (one optimal law, carried by
    $\{y_i\}\cup A$). The statement is attached to both results after which the paper says it.

## Back-translations

Each frozen statement read from the Lean alone, then its differences with the paper's node. Every
statement assumes `1 < κ`; "a law" is a probability measure on `ℝ`, $\mathcal K(P,\mu)$ is
`dInf (kurtosisLaws κ) P μ` in $[0,\infty]$, $\mathcal K_{\mathcal G}$ is `normalisedKinf κ`, and
$\tau_{c,s}P$ is the image of $P$ by $x\mapsto(x-c)/s$.

**`kinf_eq_normalised`** (`prop:dual`(i), formulas). For every law $P$ and real $\mu$:
$\mathcal K(P,\mu)$ equals the infimum of $\mathrm{KL}(P,Q)$ over the laws $Q$ of `kurtosisLaws κ`
with $\int x\,dQ\ge\mu$, equals $\inf_{c>\mu}\inf_{s>0}\mathcal K_{\mathcal G}(\tau_{c,s}P)$, and equals
the same with $c\ge\mu$. Differences: none in content.

**`kinf_mono_rightContinuous`** (`prop:dual`(i), in the level). For every law $P$, the map
$\mu\mapsto\mathcal K(P,\mu)\in[0,\infty]$ is monotone, and continuous within $[\mu,\infty)$ at every
$\mu$. Differences: none.

**`normalised_class`** (`prop:dual`(ii)). Every mixture $tQ_1+(1-t)Q_2$, $t\in[0,1]$, of two laws of
$\mathcal G$ is in $\mathcal G$; the set of probability measures whose measure is in $\mathcal G$ is
compact for the weak topology; $\mathcal G\subseteq$ `kurtosisLaws κ`; $R\mapsto\mathcal K_{\mathcal G}(R)$
is lower semicontinuous on `ProbabilityMeasure ℝ`; and for every law $R$ with
$\mathcal K_{\mathcal G}(R)<\infty$ some $Q\in\mathcal G$ has $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$.
Differences: none in content (convexity written out).

**`dual_set`** (`prop:dual`(iii)). `kurtDualSet κ` $\subseteq\mathbb R\times\mathbb R$ is compact, convex,
contained in $[-1/\sqrt\kappa,1/\sqrt\kappa]\times[0,1/(\kappa(\kappa-1))]$, has a non-empty interior, and
equals $\{\lambda:0\le\lambda_2\le1/(\kappa(\kappa-1)),\ |\lambda_1|\le$ `kurtDualHalfWidth κ λ₂`$\}$.
Differences: none.

**`normalisedKinf_dual`** (`prop:dual`(iv)). For every law $R$: if
$\int^-\log(1+|y|)\,dR=\infty$, then $\mathcal K_{\mathcal G}(R)=\infty$ and the supremum over the
interior of $\Lambda$ of `kurtDualObjective κ R λ` is $+\infty$; if it is finite, then for every
$\lambda\in\Lambda$ the lower integral of $(\log h_\lambda)^+$ is finite, $\mathcal K_{\mathcal G}(R)$ (in
`EReal`) is the greatest value of the objective on $\Lambda$ and its supremum on the interior, and
$\mathcal K_{\mathcal G}(R)<\infty$. Differences: "well defined with values in $[-\infty,\infty)$" is read as
the integrability of the positive part, the convention of `kurtDualObjective` (decision 5).

**`kinf_dual`** (`prop:dual`(v)). For every law $P$ and real $\mu$, $\mathcal K(P,\mu)$ (in `EReal`) is
$\inf_{c>\mu}\inf_{s>0}\sup_{\lambda\in\mathrm{int}\,\Lambda}$ of `kurtDualObjective κ (τ_{c,s} P) λ`.
Differences: the paper's $\mathbb E_P\log h_\lambda((X-c)/s)$ is written as the objective of the image law
$\tau_{c,s}P$ (a change of variables).

**`normalisedKinf_finite_support`** (`prop:dual`(vi)). For every law $R$ carried by a finite set, some
$Q\in\mathcal G$ has $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$, and a set $A$ of at most two points
carries all the mass that $Q$ gives to the non-atoms of $R$. Differences: "at most two atoms outside
the support of $R$" is read as in `lem:finite`: outside the support of $R$, $Q$ is carried by at most
two points.

**`optimal_law_weights`** (`prop:dual`, "Structure of the optimal alternatives"; `lem:finite`, the
weights). For an injective $y:\mathrm{Fin}\,k\to\mathbb R$, weights $p_i>0$ of sum $1$,
$R=\sum_ip_i\delta_{y_i}$, $\Phi(\lambda)=\sum_ip_i\log h_\lambda(y_i)\in[-\infty,\infty)$ and a point
$\lambda^\star\in\Lambda$ that maximises $\Phi$ on $\Lambda$: $h_{\lambda^\star}(y_i)>0$ for every $i$; and every
$Q\in\mathcal G$ with $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$ has $Q\{y_i\}=p_i/h_{\lambda^\star}(y_i)$ for
every $i$ and gives no mass to the points that are neither a $y_i$ nor a zero of $h_{\lambda^\star}$.
Differences: the density with respect to $R$ is written on the atoms of $R$; "the optimal dual function"
is $h_{\lambda^\star}$ for any maximiser; the positivity, implicit in the paper's quotient, is a conjunct.

**`largest_atom`** (`prop:kinfty`(i)). Every $Q\in$ `kurtosisLaws κ` has $Q\{y\}\le q_\kappa$ for every
$y$; for $y'\ne y$, the law $q_\kappa\delta_y+(1-q_\kappa)\delta_{y'}$ is in `kurtosisLaws κ`, gives the
mass $q_\kappa$ to $y$, and has kurtosis $\kappa$. Differences: none (masses in `ℝ≥0∞`).

**`kinf_le_kinfInfty`** (`prop:kinfty`(ii)). For every law $P$ with $x^4$ integrable and every $\mu$,
$\mathcal K(P,\mu)\le\mathcal K_\infty(\kappa)$. Differences: none.

**`kinf_dirac`** (`prop:kinfty`(iii)). For all reals $y,\mu$, $\mathcal K(\delta_y,\mu)=\mathcal K_\infty(\kappa)$.
Differences: none.

**`kinfInfty_bounds`** (`prop:kinfty`(iv)). For every $\kappa>1$,
$\kappa<1/\mathcal K_\infty(\kappa)<\kappa+2$, and $1/\mathcal K_\infty(\kappa)-\kappa-3/2=O(1/\kappa)$ as
$\kappa\to\infty$. Differences: none.

**`kinf_lowerSemicontinuous`** (`prop:regularity`(i)). For a probability measure $P$ with $x^4$
integrable and not a Dirac mass, a real $\mu$, a sequence $P_n\to P$ in `ProbabilityMeasure ℝ` and reals
$\mu_n\to\mu$: $\mathcal K(P,\mu)\le\liminf_n\mathcal K(P_n,\mu_n)$. Differences: none.

**`kinf_continuous_level`** (`prop:regularity`(ii)). For such a law $P$, $\mu'\mapsto\mathcal K(P,\mu')$
is continuous from $\mathbb R$ to $[0,\infty]$ and tends to $\mathcal K_\infty(\kappa)$ as
$\mu'\to\infty$. Differences: the unused standing $\mu$ of the proposition is omitted.

**`kinf_pos`** (`prop:regularity`(iii)). For such a law $P$ and $\mu>\int x\,dP$,
$\mathcal K(P,\mu)>0$. Differences: none.

**`kinf_lsc_fails_dirac`** (`prop:regularity`, "Failure at Dirac masses"). For $\kappa\ge3$ and probability
measures $P_0,P_1,\dots$ with $P_n=\mathcal N(0,1/n^2)$ for $n\ge1$: for every $n\ge1$, $P_n\in$
`kurtosisLaws κ`, $\int x\,dP_n=0$, $\mathcal K(P_n,0)=0$, and the infimum of $\mathrm{KL}(P_n,Q)$ over
$Q\in$ `kurtosisLaws κ` with $\int x\,dQ\ge0$ is $0$; $P_n\to\delta_0$ in `ProbabilityMeasure ℝ`;
$\mathcal K(\delta_0,0)$ and the same infimum at $\delta_0$ equal $\mathcal K_\infty(\kappa)$, which is positive;
and $\liminf_n\mathcal K(P_n,0)<\mathcal K(\delta_0,0)$. Differences: the value of the non-strict infimum at
$\delta_0$, the positivity and the strict inequality are written out (decision 18).

**`kinf_large_gap`** (`cor:largegap`). For $P\in$ `kurtosisLaws κ` with $m=\int x\,dP$ and
$\sigma=\sqrt{\mathrm{Var}P}$: $\mathcal K(P,m+\Delta)=\mathcal K(\tau_{m,\sigma}P,\Delta/\sigma)$ for every
$\Delta$, and $\Delta\mapsto\mathcal K(P,m+\Delta)$ is continuous, monotone, $0$ for $\Delta\le0$, positive
for $\Delta>0$, and tends to $\mathcal K_\infty(\kappa)$. Differences: none.

**`kinf_empirical_usc`** (`lem:index`(i), first claim). For $n\ge1$ and real $\mu$, the map
$x\in\mathbb R^n\mapsto\mathcal K(\frac1n\sum_i\delta_{x_i},\mu)$ is upper semicontinuous and measurable.
Differences: none.

**`klucbKurt_wellDefined`** (`lem:index`(i), second claim). For a finite type of arms with at least two
elements, measurable singletons: for every $n$ and arm $a$, `klucbKurtIndex κ n h a` is a measurable
function of the history $h$; and some LML learner satisfies `IsKLUCBKurt κ`. Differences: "the index is
a Borel function of the rewards observed up to round $t$" is measurability in the whole history (the
arms pulled and the rewards); "a well-defined algorithm" is the existence of a learner (decision 7).

**`klucbKurtIndex_eq_top`** (`lem:index`(ii)). For every history $h$ of $n$ rounds and arm $a$ pulled at
least once in it, with $N_a\mathcal K_\infty(\kappa)\le g(n,N_a)$: the index is $+\infty$. Differences: the
hypothesis $N_a\ge1$ is the lemma's $n\ge1$ (the paper's index is defined at the rounds $t\ge K$).

**`klucbKurtIndex_const_rewards`** (`lem:index`(iii)). Same history and arm, all the rewards of $a$ in
$h$ equal: the index is $+\infty$ when $N_a\mathcal K_\infty(\kappa)\le g(n,N_a)$, and $-\infty$ when
$g(n,N_a)<N_a\mathcal K_\infty(\kappa)$. Differences: as for (ii).

**`escape`** (`lem:escape`). For $P$ in `ProbabilityMeasure ℝ` not a Dirac mass, $P_n\to P$, reals $c_n$
bounded below and $s_n>0$: there is a strictly increasing $\varphi$ such that either
$(c_{\varphi n},s_{\varphi n})\to(c_0,s_0)$ with $s_0>0$ and
$\mathcal K_{\mathcal G}(\tau_{c_0,s_0}P)\le\liminf_n\mathcal K_{\mathcal G}(\tau_{c_{\varphi n},s_{\varphi n}}P_{\varphi n})$,
or $\mathcal K_\infty(\kappa)\le$ that $\liminf$. Differences: none.

**`normalised_moments`** (`lem:G`(a)). $\mathcal G\subseteq$ `kurtosisLaws κ`, and every $Q\in\mathcal G$
has, with $v_2=\int y^2\,dQ$ (Bochner), $\kappa-\sqrt{\kappa^2-\kappa}\le v_2\le\kappa+\sqrt{\kappa^2-\kappa}$,
$\int y^4\,dQ\le2\kappa v_2-\kappa$, $2\kappa v_2-\kappa<4\kappa^2$, `kurtosis Q ≤ κ` and $\int y\,dQ=0$.
Differences: none in content.

**`kurtosisLaws_iff_normalised`** (`lem:G`(b)). For every law $Q$ and real $c$: ($Q\in$ `kurtosisLaws κ`
and $\int x\,dQ=c$) iff some $s>0$ has $\tau_{c,s}Q\in\mathcal G$; and if $Q\in$ `kurtosisLaws κ` has
mean $c$, then $\tau_{c,\sigma}Q\in\mathcal G$ with $\sigma=\sqrt{\mathrm{Var}\,Q}$. Differences: none.

**`normalised_convex_compact`** (`lem:G`(c)). Every mixture $tQ_1+(1-t)Q_2$, $t\in[0,1]$, of two laws
of $\mathcal G$ is in $\mathcal G$, and the set of probability measures whose measure is in
$\mathcal G$ is compact in `ProbabilityMeasure ℝ`. Differences: none in content.

**`kinf_affine`** (`lem:G`(d)). For every law $P$, reals $c$, $s>0$ and $\mu$, $\mathcal K$ of the image of
$P$ by $x\mapsto c+sx$ at the level $c+s\mu$ equals $\mathcal K(P,\mu)$. Differences: none.

**`kinf_repr`** (`lem:repr`). For every law $P$ and real $\mu$: the infimum of $\mathrm{KL}(P,Q)$ over
$Q\in$ `kurtosisLaws κ` with $\int x\,dQ\ge\mu$ equals $\inf_{c\ge\mu}\inf_{s>0}\mathcal K_{\mathcal G}(\tau_{c,s}P)$,
and $\mathcal K(P,\mu)=\inf_{c>\mu}\inf_{s>0}\mathcal K_{\mathcal G}(\tau_{c,s}P)$. Differences: none.

**`kinf_eq_kinf_ge`** (`lem:strict`(a)). For every law $P$: for every $\mu$, $\mathcal K(P,\mu)$ equals the
infimum of $\mathrm{KL}(P,Q)$ over $Q\in$ `kurtosisLaws κ` with $\int x\,dQ\ge\mu$; $\mu\mapsto\mathcal K(P,\mu)$
is monotone and continuous within $[\mu,\infty)$ at every $\mu$. Differences: none.

**`kinf_strict_class`** (`lem:strict`(b)). For every law $P$ and real $\mu$, `dInf` over the laws of
`kurtosisLaws κ` with kurtosis $<\kappa$ equals $\mathcal K(P,\mu)$. Differences: none.

**`normalisedKinf_lsc`** (`lem:lsc`). $R\mapsto\mathcal K_{\mathcal G}(R)$ is lower semicontinuous on
`ProbabilityMeasure ℝ`, and for every law $R$ with $\mathcal K_{\mathcal G}(R)<\infty$ some $Q\in\mathcal G$
has $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$. Differences: none.

**`dual_set_structure`** (`lem:lambda`). (a) $\Lambda$ is closed, convex, contained in
$[-1/\sqrt\kappa,1/\sqrt\kappa]\times[0,1/(\kappa(\kappa-1))]$, and compact; (b) $\Lambda$ is the set of
$\lambda$ with $0\le\lambda_2\le1/(\kappa(\kappa-1))$ and $|\lambda_1|\le L(\lambda_2)$, $L$ is concave on
$(0,1/(\kappa(\kappa-1)))$ and positive there, and $\mathrm{int}\,\Lambda\ne\emptyset$; (c) every
$\lambda\in\mathrm{int}\,\Lambda$ has $\lambda_2>0$ and $h_\lambda\ge\varepsilon$ on $\mathbb R$ for some
$\varepsilon>0$; (d) some real $C$ bounds $h_\lambda(y)/(1+y^4)$ for all $\lambda\in\Lambda$ and $y$.
Differences: $\inf h_\lambda>0$ and $C_\Lambda<\infty$ are written with an explicit positive lower
bound and an explicit real upper bound (equivalent).

**`weak_duality`** (`lem:weak`). For a law $R$, $Q\in\mathcal G$ with $\mathrm{KL}(R,Q)<\infty$ and
$\lambda\in\Lambda$: $\int^-(\log h_\lambda)^+\,dR<\infty$ and `kurtDualObjective κ R λ` $\le\mathrm{KL}(R,Q)$
in `EReal`. Differences: $\mathbb E_R\log h_\lambda(Y)$ is the objective of decision 5.

**`finite_duality`** (`lem:finite`). For an injective $y:\mathrm{Fin}\,k\to\mathbb R$, weights $p_i>0$
of sum $1$, $R=\sum_ip_i\delta_{y_i}$ and $\Phi(\lambda)=\sum_ip_i\log h_\lambda(y_i)\in[-\infty,\infty)$:
$\mathcal K_{\mathcal G}(R)$ is the greatest value of $\Phi$ on $\Lambda$; and for every maximiser
$\lambda^\star\in\Lambda$ of $\Phi$ on $\Lambda$, the set $A$ of zeros of $h_{\lambda^\star}$ has at most
two points, and some $Q\in\mathcal G$ with $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$ is carried by
$\{y_i\}\cup A$. Differences: "a law of the form $\sum_iw_i\delta_{y_i}+\sum_{u\in A}\beta_u\delta_u$" is
"a law carried by $\{y_i\}\cup A$" (the same laws); "for any maximiser" is read as "for every
maximiser", which is what the proof gives (Step 1: "let $\lambda^\star$ be any maximiser").

**`duality_all_laws`** (`lem:alllaws`). The statement `normalisedKinf_dual` (`prop:dual`(iv)), with,
in the case $\int^-\log(1+|y|)\,dR<\infty$, the upper semicontinuity of $\lambda\mapsto$
`kurtDualObjective κ R λ` on $\Lambda$ (`UpperSemicontinuousOn`, `EReal`). Differences: those of
`normalisedKinf_dual`.

**`klDiv_mixture_le`** (`lem:mixkl`). For probability measures $P,Q,Q'$ on $\mathbb R$ and
$\theta\in(0,1]$ with $\theta Q\le Q'$: $\mathrm{KL}(P,Q')\le\mathrm{KL}(P,Q)+\log(1/\theta)$ in $[0,\infty]$.
Differences: none.

**`atom_le`** (`lem:atom`). Every $Q\in$ `kurtosisLaws κ` has $Q\{y\}\le q_\kappa$; for $y'\ne y$, the
law $q_\kappa\delta_y+(1-q_\kappa)\delta_{y'}$ has kurtosis $\kappa$. Differences: none.

**`kinf_le_far_atom`** (`lem:mixture`). As `kinf_le_kinfInfty`. Differences: none.

**`kinfInfty_expansion`** (`lem:expansion`). As `kinfInfty_bounds`. Differences: "with an absolute
constant" is the constant of `IsBigO`, a number, since nothing but $\kappa$ varies.

**`normalisedKinf_tail`** (`lem:tail`). For every law $R$ and measurable $A$, in `EReal`,
$R(A)\cdot(-\log s)-\log2\le\mathcal K_{\mathcal G}(R)$ with $s=\sup_{Q\in\mathcal G}Q(A)$ and `ENNReal.log`
($-\log0=+\infty$, $0\cdot\infty=0$); and $\sup_{Q\in\mathcal G}Q([-M,M]^c)\le4\kappa^2/M^4$ for $M>0$.
Differences: $\log(1/s)$ is $-\log s$, with the conventions of `EReal` at $s=0$.

**`mixture_dual_set`** (`lem:mixbound`). For $n\ge1$, $y:\mathrm{Fin}\,n\to\mathbb R$ and
$M(\lambda)=\prod_ih_\lambda(y_i)$: some $\lambda^\star\in\Lambda$ maximises $M$ on $\Lambda$, and
$M(\lambda^\star)/(e(n+1)^2)\le\int M\,d\pi$ with $\pi=(\mathrm{vol}\,\Lambda)^{-1}\mathrm{vol}|_\Lambda$.
Differences: none in content.

**`kinf_upper_deviation`** (`thm:deviation`(i)). For $P\in$ `kurtosisLaws κ` and an independent
sequence $X_0,X_1,\dots$ of law $P$ on a probability space: for every $x\ge0$, the probability that
some $n\ge1$ has $x+1+2\log(n+1)\le n\,\mathcal K(\hat P_n,m(P))$ is at most $e^{-x}$, with
$\hat P_n=\frac1n\sum_{l<n}\delta_{X_l}$; and for every $n\ge1$ and real $x$,
$\mathbb P(\max(x,0)\le n\,\mathcal K(\hat P_n,m(P)))\le e(n+1)^2e^{-x}$. Differences: indices from $0$;
`ofReal x` is $\max(x,0)$, the same event as $n\mathcal K\ge x$ since $n\mathcal K\ge0$.

**`kinf_lower_deviation`** (`thm:deviation`(ii)). For $P\in$ `kurtosisLaws κ`, $\mu$ and $\varepsilon>0$,
there are $\delta>0$, $J\in\mathbb N$ and $\eta>0$ such that for every probability space (in the
universe `u`) and independent sequence of law $P$ on it, and every $n\ge1$,
$\mathbb P(\mathcal K(\hat P_n,\mu-\delta)+\varepsilon\le\mathcal K(P,\mu))\le2Je^{-2n\eta^2}$.
Differences: the event is written with an addition in $[0,\infty]$ (decision 2); the constants come
before the probability space (decision 13).

**`deviation_measurableSet`** (`thm:deviation`, last sentence). For $P\in$ `kurtosisLaws κ` and an
independent sequence of measurable $X_0,X_1,\dots$ of law $P$ on a probability space, these subsets
of the space are measurable: for every $x\ge0$, the set where some $n\ge1$ has
$x+1+2\log(n+1)\le n\,\mathcal K(\hat P_n,m(P))$; for every $n\ge1$ and real $x$, the set where
$\max(x,0)\le n\,\mathcal K(\hat P_n,m(P))$; for all real $\mu$, $\varepsilon>0$, $\delta>0$ and
$n\ge1$, the set where $\mathcal K(\hat P_n,\mu-\delta)+\varepsilon\le\mathcal K(P,\mu)$. Differences:
the measurability of the $X_n$ is a hypothesis of its own, next to `HasLaw` (decision 13); $\delta$ is
any positive real, not only the one given by (ii); the events are those of `kinf_upper_deviation`
and `kinf_lower_deviation`.

**`confidence_sequence`** (`cor:confseq`). For $P\in$ `kurtosisLaws κ`, an independent sequence of
law $P$, and $x\ge0$: with $b_n=x+1+2\log(n+1)$, $U^+_n$ the supremum in $[-\infty,\infty]$ of the
$\mu$ with $n\,\mathcal K(\hat P_n,\mu)\le b_n$ and $U^-_n$ the same for the empirical law of the
$-X_l$, the probability that $-U^-_n\le m(P)\le U^+_n$ for every $n\ge1$ is at least
$1-2e^{-x}$ (truncated at $0$). Differences: none in content.

For the regret statements, the arms are a finite type `α` with at least two elements, an instance
is a Markov kernel `ν : Kernel α ℝ` all of whose laws are in a class ($\mathcal H_\kappa$ unless
said otherwise), $m^\star=\max_b\int x\,d\nu_b$, $\Delta_b=m^\star-\int x\,d\nu_b$,
$\mathcal K_a=\mathcal K(\nu_a,m^\star)$, "KL-UCB-Kurt" is any learner with `IsKLUCBKurt κ`, its
run is `trajMeasure alg (Environment.bandit ν)` (rounds from $0$), $N_a(T)$ counts the pulls of the
rounds $0,\dots,T-1$, $R_T$ is the expected regret, and
$C^\star(\nu)=\sum_{b:\Delta_b>0}\Delta_b/\mathcal K(\nu_b,m^\star)\in[0,\infty]$.

**`klucbKurt_pullCount_le`** (`thm:main`(i)). Given $\kappa>1$, $P\in\mathcal H_\kappa$, a real
$m>\int x\,dP$ and $0<\varepsilon<\mathcal K(P,m)$, there is a real $C\ge0$ such that for every type of
arms (in a fixed universe) with at least two elements, every instance $\nu\in\mathcal H_\kappa^\alpha$,
every arm $a$ with $\nu_a=P$ and $m^\star=m$, every KL-UCB-Kurt learner and every $T\ge3$:
$\mathbb E N_a(T)\le n_T+5/2+C\le(L_T+2\log(1+2(L_T+2\log(4/k))/k))/k+5/2+C$, with $k=\mathcal K(P,m)-\varepsilon$,
$L_T=\log T+2\log\log T+1$ and $n_T$ the supremum of the $n\in\mathbb N$ with $n k\le g(T,n)$.
Differences: "depending only on $\nu_a,m^\star,\varepsilon,\kappa$" is the order of the quantifiers
(decision 15); the suboptimal arm is $a$ with $\nu_a=P$, $m^\star=m>m(P)$; $n_T$ is a `sSup`
(the set is bounded by `lem:termB`); the paper's "$k_\varepsilon\in(0,1)$" is not a conjunct:
$k_\varepsilon>0$ is the hypothesis $\varepsilon<\mathcal K(P,m)$, and $k_\varepsilon<1$ follows from
$\mathcal K(P,m)\le\mathcal K_\infty(\kappa)$ (`kinf_le_kinfInfty`) and
$\mathcal K_\infty(\kappa)<1/\kappa<1$ (`kinfInfty_bounds`, `prop:kinfty`(iv)).

**`klucbKurt_limsup`** (`thm:main`(ii)). For $\nu\in\mathcal H_\kappa^\alpha$, a suboptimal arm $a$ and a
KL-UCB-Kurt learner: for every real $c$ with $1/\mathcal K_a<c$ (in $[0,\infty]$), eventually
$\mathbb E N_a(T)\le c\log T$; and for every real $c$ with $C^\star(\nu)<c$, eventually
$R_T\le c\log T$. Differences: the `limsup` in eventual form; $\varepsilon$ does not enter (ii).

**`cstar_lower_bound`** (`cor:exact`(i)). For $\nu\in\mathcal H_\kappa^\alpha$ with a suboptimal arm:
$0<C^\star(\nu)<\infty$, and for every learner consistent over $\mathcal H_\kappa^\alpha$ (LMLExplore's
`IsConsistent`) and every real $c$ with $c<C^\star(\nu)$, eventually $c\log T\le R_T$. Differences:
the `liminf` in eventual form.

**`klucbKurt_tendsto_regret`** (`cor:exact`(ii)). For such a $\nu$ and every KL-UCB-Kurt learner: the
learner is consistent over $\mathcal H_\kappa^\alpha$, and $R_T/\log T\to C^\star(\nu)$ (as a real
number, finite by (i)). Differences: none in content.

**`cstar_term_ge`** (`cor:exact`(iii)). For $\nu\in\mathcal H_\kappa^\alpha$ and a suboptimal arm $a$:
$\Delta_a/\mathcal K_\infty(\kappa)\le\Delta_a/\mathcal K_a$ (in $[0,\infty]$) and
$\kappa\Delta_a<\Delta_a/\mathcal K_\infty(\kappa)$. Differences: none.

**`unknown_kurtosis_regret`** (`cor:exact`, consequence: "Why $\kappa$ must be known"). For $\kappa>1$,
$\nu\in\mathcal H_\kappa^\alpha$ with a suboptimal arm, and a learner that is consistent over
$\mathcal H_{\kappa'}^\alpha$ for every real $\kappa'>1$: for every real $\kappa'\ge\kappa$, eventually
$\kappa'(\sum_a\Delta_a)\log T\le R_T$; and $R_T/\log T\to+\infty$. Differences: the `liminf` in eventual
form, at the constant itself, which implies the printed inequality (decision 17); "no logarithmic
regret" is the divergence of $R_T/\log T$, as at the end of the paragraph.

**`strict_class_lower_bound`** (`cor:exact`(iv), identity and (i)). With
$\mathcal H^<_\kappa=\{Q\in\mathcal H_\kappa:\mathrm{kurt}\,Q<\kappa\}$: $\mathcal K_{\inf}(P,\mu;\mathcal H^<_\kappa)=\mathcal K(P,\mu)$
for every law $P$ and $\mu$; and for $\nu\in(\mathcal H^<_\kappa)^\alpha$ with a suboptimal arm, the
statement `cstar_lower_bound` with $\mathcal H^<_\kappa$ in place of $\mathcal H_\kappa$ (in the class, in
$C^\star$ and in the consistency). Differences: none in content.

**`klucbKurt_strict_class`** (`cor:exact`(iv), (ii)). For $\nu\in(\mathcal H^<_\kappa)^\alpha$ with a
suboptimal arm and every KL-UCB-Kurt learner (the algorithm of $\mathcal H_\kappa$): it is consistent
over $(\mathcal H^<_\kappa)^\alpha$ and $R_T/\log T\to\sum_{b:\Delta_b>0}\Delta_b/\mathcal K_{\inf}(\nu_b,m^\star;\mathcal H^<_\kappa)$.
Differences: none in content.

**`klucbKurt_decomp`** (`lem:decomp`). For $\nu\in\mathcal H_\kappa^\alpha$, a suboptimal $a$, an
optimal $a^\star$, $\delta>0$, $T\ge3$ and a KL-UCB-Kurt learner, almost surely in LML's array
model: $N_a(T)\le1+\#\{t\in[K,T):U_{a^\star}(t)<m^\star\}+\#\{s\in[1,T]:s\,\mathcal K(\hat P_{a,s},m^\star-\delta)\le g(T,s)\}$,
where $U_{a^\star}(t)$ is the index after the history of the first $t$ rounds and $\hat P_{a,s}$ the
empirical law of the first $s$ entries of the row $a$ of the reward array. Differences: "every run"
is "almost surely"; $\varepsilon$ is not an argument (decision 16).

**`klucbKurt_termA`** (`lem:termA`). For $\nu\in\mathcal H_\kappa^\alpha$, an optimal $a^\star$,
$T\ge3$ and a KL-UCB-Kurt learner, the lower integral under the array measure of
$\#\{t\in[K,T):U_{a^\star}(t)<m^\star\}$ is at most $3/2$. Differences: $\mathbb E$ is the lower integral.

**`klucbKurt_termB`** (`lem:termB`). For $\nu\in\mathcal H_\kappa^\alpha$, a suboptimal $a$ and
$0<\varepsilon<\mathcal K_a$: for every $\delta>0$, $T\ge3$ and every point $\omega$ of the array model,
the $B$ of `klucbKurt_decomp` is at most $n_T+\#\{s\ge1:\mathcal K(\hat P_{a,s},m^\star-\delta)+\varepsilon\le\mathcal K_a\}$
(in $\mathbb N\cup\{\infty\}$); for $T\ge3$ the set defining $n_T$ is bounded and $n_T$ is at most the
explicit bound of `thm:main`(i); and for every $c>1/k_\varepsilon$, eventually $n_T\le c\log T$.
Differences: "every run" is every $\omega$ ($B$ and $C$ depend on the rewards only); the bounded set
is stated.

**`klucbKurt_termC`** (`lem:termC`). For $\nu\in\mathcal H_\kappa^\alpha$ (arms in the universe $u$), a
suboptimal $a$, $0<\varepsilon<\mathcal K_a$, and $\delta>0$, $J\in\mathbb N$, $\eta>0$ such that for
every probability space in the universe $u$, every i.i.d. sequence of law $\nu_a$ and every $n\ge1$,
$\mathbb P(\mathcal K(\hat P_n,m^\star-\delta)+\varepsilon\le\mathcal K_a)\le2Je^{-2n\eta^2}$: the lower
integral under the array measure of $\#\{s\ge1:\mathcal K(\hat P_{a,s},m^\star-\delta)+\varepsilon\le\mathcal K_a\}$ is
at most $2J/(e^{2\eta^2}-1)$. Differences: "given by `thm:deviation`(ii)" is every triple with the
property of its conclusion (decision 16).

## Open problems

- None of the nodes frozen so far seems false or ill-posed.
- **Non-vacuity of the statements about KL-UCB-Kurt.** The hypotheses of `thm:main`, `cor:exact`(ii),
  `lem:decomp` and `lem:termA`–`lem:termC` include a learner with `IsKLUCBKurt κ alg` and at least two
  arms. Such a learner needs a measurable index (an LML policy is a measurable kernel), which is the
  paper's `lem:index`(i), now frozen as `klucbKurt_wellDefined` (whose conclusion includes the
  existence of such a learner). The library has no such learner yet (with one arm, the constant
  learner is one: `isKLUCBKurt_const_of_subsingleton`). Hence the order above: the statements about
  the learner come last, so that `prove` can prove `klucbKurt_wellDefined` first and their witnesses
  are unconditional; otherwise they take the existence of the learner as a hypothesis, as P004's
  `ufc_lower_bound_satisfiable`. The same holds for `cor:exact`(i), whose hypothesis is a learner
  consistent over $\mathcal H_\kappa^\alpha$.
- When the fourth statements pull request was written, `klucbKurt_wellDefined` was still open: the
  witnesses of `klucbKurt_pullCount_le`, `klucbKurt_limsup`, `klucbKurt_tendsto_regret`,
  `klucbKurt_strict_class`, `klucbKurt_decomp` and `klucbKurt_termA` therefore assume a learner with
  `IsKLUCBKurt 4` on `Bool` (their hypothesis `h`); every other hypothesis is discharged
  (`gaussianExampleInst`, $\kappa=4$). In `cstar_lower_bound` and `strict_class_lower_bound` the
  consistent learners are quantified inside the conclusion (no consistent learner over
  $\mathcal H_\kappa^\alpha$ is in the library yet; `klucbKurt_tendsto_regret` gives one). The witness
  of `klucbKurt_termC` assumes the constants of `thm:deviation`(ii) (`kinf_lower_deviation`, open at the time; proved since).
  These hypotheses are exactly the conclusions of frozen statements of the paper; once they are
  proved, the witnesses become unconditional.
- The hypothesis of `unknown_kurtosis_regret` on the learner has an unconditional witness
  (`truncatedMeanLearner`, decision 17), which is also consistent over $\mathcal H_\kappa^\alpha$ for
  each $\kappa$.
