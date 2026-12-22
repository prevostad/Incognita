# Blueprint of P012-finite-classes-linear-factor

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 43 results (theorems, propositions, corollaries and lemmas, cited results excepted).
They are frozen over several statements pull requests (AGENTS.md §6.1, at most about 800 lines of
Lean each). The first one (this table's first version) adds the definitions of Sections 2–4 that do
not involve the learners, their checks, and the statements of Lemmas `lem:boundary` and `lem:path`.
The rows marked "not yet frozen" are frozen by the next ones; the learner `BSP` (Definition
`def:bsp`) and the definitions of the appendices come with them.
The second one adds the statements that need no new definition: Lemmas `lem:chernoff` and
`lem:twolevel`(i)–(iii), Proposition `prop:lower`, Theorems `thm:main`(i), `thm:boundary` (except
the first claim of (i)) and `thm:twolevel`. The third one adds the learner `FEML` (Definitions
`def:mle` and `def:feml`), Theorem `thm:upper`, the rest of `thm:main` and the lemmas of their proof
(`lem:decomp`, `lem:level`, `lem:tracking`, `lem:mle`, `lem:wrong`, `lem:sum`). The fourth one adds
what needs no new definition on the two-instance class `Θ_p`, on the Bernoulli class `Θ_B` and at the
boundary: Corollaries `cor:two`, `cor:contrast` and `cor:bernoulli`, the first claim of
`thm:boundary`(i), and Lemmas `lem:twolevel`(iv), `lem:twoahead` and `lem:kinf-ber`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.unitLaws, Incognita.BatchedBandits.unitBandits, Bandits.gap, Bandits.bestArm | reused from P006 and LML; $\mathcal M$ = `unitLaws`, $\mathcal P$ = `unitBandits α`, $\mu_b(\theta)$ = `(θ b)[id]`, $\Delta_b$ = `gap θ b`, $a^\star(\theta)$ = `bestArm θ` |
| def:kinf | definition | InformationTheory.klDiv, LMLExplore.klBer, LMLExplore.Bandits.dInf | reused (Mathlib, LMLExplore), as in P006; $\mathrm{Ber}(p)$ = `bernoulliMeasure 1 0 p` |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount | reused (LML), as in P006; $R_\theta(t)$ written `∑ b, gap θ b * ∫ ω, pullCount IT.action b t ω ∂(trajMeasure alg (Environment.bandit θ))` |
| ass:class | assumption | Incognita.BatchedBandits.IsStructuredClass | new |
| def:gl | definition | Incognita.BatchedBandits.confusing, Incognita.BatchedBandits.structuredConstant, Incognita.BatchedBandits.sameOptLaw | new names over P007's `Incognita.StochasticBandits.alt` and `Incognita.StochasticBandits.gravesLai` (reused) |
| def:boundary | definition | Incognita.BatchedBandits.boundaryAlternatives, Incognita.BatchedBandits.boundaryConstant | new |
| lem:boundary | frozen | Incognita.Statements.P012.boundary_le_structured | (i); proved by `Incognita.P012.boundary_le_structured` (`Incognita/P012/Boundary.lean`), with `Incognita.P012.mem_confusing_of` (the instance λ⁺ of def:boundary(b) is confusing) |
| lem:boundary | frozen | Incognita.Statements.P012.boundary_of_finite | (ii); proved by `Incognita.P012.boundary_of_finite` (one δ > 0 below every positive KL(λ⁰_b, ρ_b), ρ ∈ Θ, instead of the paper's extraction of a pair for infinitely many δ = 1/n) |
| lem:path | frozen | Incognita.Statements.P012.boundary_eq_structured_of_path | proved by `Incognita.P012.boundary_eq_structured_of_path` |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006; ratio limit $x$: `Tendsto g.ratio atTop (𝓝 x)` |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006; $\mathcal M_0$ = `InfoModel 0` |
| def:consistent | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006 (`gap θ b > 0` is `b ≠ a⋆(θ)` under ass:class) |
| def:kappa | definition | Incognita.BatchedBandits.batchEndConstant | new |
| def:chernoff | definition | Incognita.BatchedBandits.chernoffCoeff | new |
| def:covering | definition | Incognita.BatchedBandits.IsCovering, Incognita.BatchedBandits.allocationCost | new |
| lem:chernoff | frozen | Incognita.Statements.P012.chernoff_lintegral_eq_exp | (i); proved by `Incognita.P012.chernoff_lintegral_eq_exp` (`Incognita/P012/Chernoff.lean`), with `Incognita.P012.setLIntegral_rnDeriv_eq_exp_neg_chernoffCoeff` |
| lem:chernoff | frozen | Incognita.Statements.P012.chernoffCoeff_le_klDiv | (ii); proved by `Incognita.P012.chernoffCoeff_le_klDiv` (monotonicity of the Rényi divergence in its order instead of Jensen's inequality) |
| lem:chernoff | frozen | Incognita.Statements.P012.chernoffCoeff_half_pos | (iii); proved by `Incognita.P012.chernoffCoeff_half_pos` (Hellinger affinity) |
| lem:chernoff | frozen | Incognita.Statements.P012.exists_isCovering | (iv), existence; proved by `Incognita.P012.exists_isCovering` |
| lem:chernoff | frozen | Incognita.Statements.P012.structuredConstant_le_allocationCost | (iv), the bound; proved by `Incognita.P012.structuredConstant_le_allocationCost` |
| thm:main | frozen | Incognita.Statements.P012.regret_lower_finite | (i); proved by `Incognita.P012.regret_lower_finite` (`Incognita/P012/Lower.lean`) |
| thm:main | frozen | Incognita.Statements.P012.structuredConstant_le_allocationCost | (iii), first claim $C\le c_w<\infty$; proved by `Incognita.P012.structuredConstant_le_allocationCost` |
| thm:main | frozen | Incognita.Statements.P012.feml_infoModel_zero | (ii), "deterministic, in $\mathcal M_0$, does not depend on $x$"; proved by `Incognita.P012.feml_infoModel_zero` (`Incognita/P012/FEML/Run.lean`) |
| thm:main | frozen | Incognita.Statements.P012.feml_isConsistent | (ii), consistency; proved by `Incognita.P012.feml_isConsistent` |
| thm:main | frozen | Incognita.Statements.P012.feml_limsup_regret | (ii), the regret; proved by `Incognita.P012.feml_limsup_regret` |
| thm:main | frozen | Incognita.Statements.P012.feml_limsup_lt_sq | (iii), second claim (the factor $x^2$ fails); proved by `Incognita.P012.feml_limsup_lt_sq` |
| prop:lower | frozen | Incognita.Statements.P012.one_batch_ahead | (i); proved by `Incognita.P012.one_batch_ahead` (`Incognita/P012/Lower.lean`), with the change of measure `Incognita.P012.exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo`: Bretagnolle–Huber at the arm a⋆(λ) instead of the paper's binary relative entropy at a⋆(θ) |
| prop:lower | frozen | Incognita.Statements.P012.regret_one_batch_ahead | (ii), first claim; proved by `Incognita.P012.regret_one_batch_ahead`, with `Incognita.P012.mul_structuredConstant_le` |
| prop:lower | frozen | Incognita.Statements.P012.regret_lower_of_finite_confusing | (ii), second claim (ratio limit $x$); proved by `Incognita.P012.regret_lower_of_finite_confusing` |
| def:mle | definition | Incognita.BatchedBandits.FEML.armDensity, Incognita.BatchedBandits.FEML.likelihood, Incognita.BatchedBandits.FEML.mle, Incognita.BatchedBandits.Grid.explorationLevel | new (`Incognita/BatchedBandits/FEML.lean`); modelling decisions 17 and 18 |
| def:feml | definition | Incognita.BatchedBandits.feml, Incognita.BatchedBandits.FEML.next, Incognita.BatchedBandits.FEML.IsUnderexplored | new; batch 1 is P006's `roundRobinArm` |
| thm:upper | frozen | Incognita.Statements.P012.feml_infoModel_zero | first claim (with `thm:main`(ii)); proved by `Incognita.P012.feml_infoModel_zero` (`Incognita/P012/FEML/Run.lean`) |
| thm:upper | frozen | Incognita.Statements.P012.feml_count_le | (i); proved by `Incognita.P012.feml_count_le` (`Incognita/P012/FEML/Upper.lean`) |
| thm:upper | frozen | Incognita.Statements.P012.feml_isConsistent | (ii), consistency (with `thm:main`(ii)); proved by `Incognita.P012.feml_isConsistent` |
| thm:upper | frozen | Incognita.Statements.P012.feml_limsup_count | (ii), the counts; proved by `Incognita.P012.feml_limsup_count` |
| thm:upper | frozen | Incognita.Statements.P012.feml_limsup_regret | (ii), the regret (with `thm:main`(ii)); proved by `Incognita.P012.feml_limsup_regret` |
| def:two | definition | Incognita.BatchedBandits.twoArmInstance | new; $\Theta_p$ = `{twoArmInstance 0, twoArmInstance p}`, $k_p$ = `Real.log (1 / (1 - p))` inline |
| cor:two | frozen | Incognita.Statements.P012.twoInstance_constants | the class, $C(\theta^\circ)$, $C(\theta^p)$, $w^p$ and its cost; proved by `Incognita.P012.twoInstance_constants` (`Incognita/P012/TwoInstance.lean`); $w^p$ covers by `Incognita.P012.isCovering_twoInstance`, and the upper bounds of $C$ are `lem:chernoff`(iv) |
| cor:two | frozen | Incognita.Statements.P012.twoInstance_regret_lower | (i); proved by `Incognita.P012.twoInstance_regret_lower`, from `thm:main`(i) |
| cor:two | frozen | Incognita.Statements.P012.twoInstance_feml | (ii); proved by `Incognita.P012.twoInstance_feml`, from `thm:upper` |
| cor:two | frozen | Incognita.Statements.P012.twoInstance_feml_lt_sq | (iii); proved by `Incognita.P012.twoInstance_feml_lt_sq`, from (ii) |
| cor:contrast | frozen | Incognita.Statements.P012.contrast_count_lower | first claim (consistency on $\mathcal P$); proved by `Incognita.P012.contrast_count_lower` (`Incognita/P012/TwoInstance.lean`), from `Incognita.P000.lower_limsup` |
| cor:contrast | frozen | Incognita.Statements.P012.contrast_feml_count | second claim (`FEML`); proved by `Incognita.P012.contrast_feml_count`, from `thm:upper`(ii) |
| thm:boundary | frozen | Incognita.Statements.P012.boundary_alternative_liminf | (i), first claim; proved by `Incognita.P012.boundary_alternative_liminf` (`Incognita/P012/BoundaryInfo.lean`), from `Incognita.P012.two_batches_ahead` |
| thm:boundary | frozen | Incognita.Statements.P012.regret_liminf_boundary | (i), second claim; proved by `Incognita.P012.regret_liminf_boundary` (`Incognita/P012/BoundaryRegret.lean`), from `thm:twolevel`(i) and $x^2C_\partial(\theta)\le C_x(\theta)$ (`Incognita.P012.mul_boundaryConstant_le_twoLevelConstant`) |
| thm:boundary | frozen | Incognita.Statements.P012.regret_limsup_boundary | (ii); proved by `Incognita.P012.regret_limsup_boundary`, from `thm:twolevel`(ii) in the same way |
| def:bernoulli | definition | Incognita.BatchedBandits.bernoulliClass, Incognita.BatchedBandits.meanVec | new |
| cor:bernoulli | frozen | Incognita.Statements.P012.bernoulli_constants | the class $\Theta_{\mathrm B}$ and $C_\partial=C=\sum_{b\ne a}\Delta_b/\mathrm{kl}(m_b,m^\star)$; proved by `Incognita.P012.bernoulli_constants` (`Incognita/P012/Bernoulli.lean`), with `Incognita.P012.exists_klBer_le_klDiv_of_mem_confusing` (Step 2) and `Incognita.P012.update_mem_boundaryAlternatives` (Step 3) |
| cor:bernoulli | frozen | Incognita.Statements.P012.bernoulli_regret_lower | (i); proved by `Incognita.P012.bernoulli_regret_lower`, from `thm:boundary` |
| cor:bernoulli | frozen | Incognita.Statements.P012.bernoulli_regret_lower_one | (ii); proved by `Incognita.P012.bernoulli_regret_lower_one`, with `Incognita.P012.one_le_liminf_klBer_mul_count` (Step 6); it holds on every grid |
| cor:bernoulli | frozen | Incognita.Statements.P012.bernoulli_hy | (iii); proved by `Incognita.P012.bernoulli_hy`, from P000's `thm:main` |
| def:regular | definition | Incognita.BatchedBandits.IsRegularIn | new |
| def:bsp | definition | (next statements pull request) | |
| thm:struct-upper | theorem | (not yet frozen) | |
| def:linear | definition | Incognita.BatchedBandits.linearClass | new |
| cor:linear | corollary | (not yet frozen) | |
| def:unimodal | definition | Incognita.BatchedBandits.unimodalClass | new |
| cor:unimodal | corollary | (not yet frozen) | |
| def:lipschitz | definition | Incognita.BatchedBandits.lipschitzClass, Incognita.BatchedBandits.tent | new |
| cor:lipschitz | corollary | (not yet frozen) | |
| def:twolevel | definition | Incognita.BatchedBandits.twoLevelConstant | new |
| lem:twolevel | frozen | Incognita.Statements.P012.twoLevelConstant_bounds | (i); proved by `Incognita.P012.twoLevelConstant_bounds` (`Incognita/P012/TwoLevel.lean`), with `Incognita.P012.le_sum_mul_klDiv_of_mem_boundaryAlternatives` (from the confusing instances to the boundary) and `Incognita.P007.gravesLai_reduction` (finite weights) |
| lem:twolevel | frozen | Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_empty | (ii); proved by `Incognita.P012.twoLevelConstant_eq_of_boundary_empty` |
| lem:twolevel | frozen | Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_eq | (iii); proved by `Incognita.P012.twoLevelConstant_eq_of_boundary_eq` |
| lem:twolevel | frozen | Incognita.Statements.P012.boundaryConstant_pos | (iv); proved by `Incognita.P012.boundaryConstant_pos` (`Incognita/P012/BoundaryInfo.lean`), with $C_\partial(\theta)\ge1/\sum_{b\ne a}\mathrm{KL}(\theta_b,\lambda^0_b)/\Delta_b(\theta)$; the paper's step $k>0$ is not needed ($\inf\emptyset=\infty$) |
| thm:twolevel | frozen | Incognita.Statements.P012.regret_liminf_twoLevel | (i); proved by `Incognita.P012.regret_liminf_twoLevel` (`Incognita/P012/BoundaryRegret.lean`): the constraints of a limit of the normalised counts are `Incognita.P012.le_sum_mul_of_tendsto`; the case $x=1$ is not apart, since `Incognita.P012.two_batches_ahead` holds for every grid |
| thm:twolevel | frozen | Incognita.Statements.P012.regret_limsup_twoLevel | (ii); proved by `Incognita.P012.regret_limsup_twoLevel`, with `Incognita.BatchedBandits.frequently_lt_regret_div_log_t_of_not_isBigO` (counts that are not logarithmic) |
| def:cp | definition | Incognita.BatchedBandits.allLawsConstant | new |
| cor:order | corollary | (not yet frozen) | |
| thm:fluct | theorem | (not yet frozen) | |
| def:qr | definition | Incognita.BatchedBandits.twoArmInstance | $\Theta_{q,r}$ = `{twoArmInstance q, twoArmInstance r}`; $\mathrm{Bh}_{q,r}$ = `chernoffCoeff (1/2) (Ber q) (Ber r)` and $\mathrm{Ch}^\star_{q,r}$ = `⨆ s ∈ [0, 1], chernoffCoeff s …` inline |
| cor:twofull | corollary | (not yet frozen) | |
| cite:GMS19-Lemma1, cite:GMS19-kl, cite:CMP17-thm1, cite:CP14-thm41, cite:MCP14-thm1, cite:INC-P000-thm:lower, cite:INC-P000-thm:main, cite:INC-P000-lem:hoeffding | cited | (not frozen) | cited results are not frozen; the P000 nodes are P000's frozen statements |
| lem:censored | lemma | (not yet frozen) | the divergence of the first $r$ rounds is `Incognita.P012.klDiv_map_hist_eq_sum` (`Incognita/P012/Lower.lean`), without the actions of batch $\ell+1$, which `Incognita.P012.exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo` accounts for |
| lem:decomp | frozen | Incognita.Statements.P012.feml_count_decomposition | pathwise (modelling decision 19); proved by `Incognita.P012.feml_count_decomposition` (`Incognita/P012/FEML/Run.lean`), by induction on the rounds |
| lem:level | frozen | Incognita.Statements.P012.explorationLevel_t_eq | first claim; proved by `Incognita.P012.explorationLevel_t_eq` (`Incognita/P012/FEML/Level.lean`) |
| lem:level | frozen | Incognita.Statements.P012.explorationLevel_limsup_le | second claim (ratio limit $x$); proved by `Incognita.P012.explorationLevel_limsup_le`, from the limit `Incognita.P012.tendsto_explorationLevel_div` |
| lem:tracking | frozen | Incognita.Statements.P012.feml_tracking | pathwise (modelling decision 19); proved by `Incognita.P012.feml_tracking` (`Incognita/P012/FEML/Run.lean`); Step 4 is `Incognita.P012.explorationLevel_succ_le`; Steps 3 and 5 are one induction on the total deficit minus its rounding |
| lem:mle | frozen | Incognita.Statements.P012.likelihood_ratio_tail | proved by `Incognita.P012.likelihood_ratio_tail` (`Incognita/P012/FEML/Likelihood.lean`), with `Incognita.P000.lintegral_prod_map_hist_le_one` |
| lem:wrong | frozen | Incognita.Statements.P012.feml_wrong_decision | proved by `Incognita.P012.feml_wrong_decision` (`Incognita/P012/FEML/Upper.lean`) |
| lem:sum | frozen | Incognita.Statements.P012.summable_wrong_batches | proved by `Incognita.P012.summable_wrong_batches` (`Incognita/P012/FEML/Level.lean`), with P000's `Grid.sum_mul_rpow_le` |
| def:tilted | definition | (next statements pull requests) | |
| lem:tilted | lemma | (not yet frozen) | |
| lem:stackQ | lemma | (not yet frozen) | |
| lem:typical | lemma | (not yet frozen) | |
| lem:twoahead | frozen | Incognita.Statements.P012.two_batches_ahead_of_le_log | a stronger form is proved, at the index $\ell+1$ and without a ratio limit $x>1$, by `Incognita.P012.two_batches_ahead` (`Incognita/P012/TwoAhead.lean`), without the tilted measure of `def:tilted` nor `lem:tilted`, `lem:stackQ`, `lem:typical`: the instances $\lambda^\pm$ of `def:boundary`(b) have a common minorant $\kappa$, $\lambda^\pm_b\ge(1-\eta)\kappa_b$ with $\mathrm{KL}(\theta_b,\kappa_b)\le\mathrm{KL}(\theta_b,\lambda^0_b)+\eta$ (`Incognita.P012.exists_minorant_of_mem_boundaryAlternatives`, from `Incognita.exists_smul_le_and_klDiv_le_add`), and the change of measure of P000's `pow_mul_exp_neg_le_integral_pullCount_div_add` is applied to whole instances (`Incognita.P012.pow_mul_exp_neg_le_of_common_minorant`); proved by `Incognita.P012.two_batches_ahead_of_le_log` (`Incognita/P012/BoundaryInfo.lean`) |
| lem:kinf-ber | frozen | Incognita.Statements.P012.klBer_continuousOn_monotone | (i); proved by `Incognita.P012.klBer_continuousOn_monotone` (`Incognita/P012/Bernoulli.lean`), from LMLExplore's lemmas on `klBer` |
| lem:kinf-ber | frozen | Incognita.Statements.P012.kinf_bernoulli_eq_klBer | (ii); a case of P006's `Incognita.P006.kinf_bernoulli`; proved by `Incognita.P012.kinf_bernoulli_eq_klBer` (`Incognita/P012/Bernoulli.lean`) |
| def:bsp-feasible | definition | (next statements pull requests) | |
| lem:bsp-alloc | lemma | (not yet frozen) | |
| lem:bsp-continuity | lemma | (not yet frozen) | |
| def:empmean | definition | (next statements pull requests) | |
| lem:hoeffding-stack | lemma | (not yet frozen) | |
| lem:multi-kl | lemma | (not yet frozen) | |
| lem:bsp-service | lemma | (not yet frozen) | |
| lem:bsp-grid | lemma | (not yet frozen) | |
| lem:bsp-leader | lemma | (not yet frozen) | |
| lem:bsp-good | lemma | (not yet frozen) | |
| lem:bsp-decomp | lemma | (not yet frozen) | |
| lem:affine-regular | lemma | (not yet frozen) | |
| lem:fluct | lemma | (not yet frozen) | |
| lem:midpoint | lemma | (not yet frozen) | |

### Checks of the definitions (`Incognita/P012/Checks.lean`)

| Definition | Witness | Known case | Exclusion |
|---|---|---|---|
| `IsStructuredClass` | `isStructuredClass_twoInstance` ($\Theta_p$, $p\in(1/2,1)$) | | `not_isStructuredClass_twoArmInstance_half` (two optimal arms) |
| `confusing` | `twoArmInstance_mem_confusing` ($\theta^p\in\Lambda(\theta^\circ)$) | | `not_mem_confusing_self` |
| `structuredConstant` | `structuredConstant_eq_zero_of_confusing_eq_empty` | `div_klDiv_le_structuredConstant` (Lai–Robbins constraint) | `structuredConstant_twoInstance_ne_zero` |
| `boundaryAlternatives` | `twoArmInstance_half_mem_boundaryAlternatives` ($(\mathrm{Ber}(\frac12),\mathrm{Ber}(\frac12))$ at $(\mathrm{Ber}(\frac12),\mathrm{Ber}(\frac14))$ in $\Theta_{\mathrm B}$; `Witnesses.lean`) | | `boundaryAlternatives_singleton` (a single instance has none) |
| `boundaryConstant` | `boundaryConstant_eq_zero_of_eq_empty` | | |
| `twoLevelConstant` | `twoLevelConstant_eq_zero_of_eq_empty` | | |
| `allLawsConstant` | | `allLawsConstant_eq_zero_of_forall_gap_eq_zero` (no sub-optimal arm) | |
| `chernoffCoeff` | | `chernoffCoeff_self` ($\mathrm{Ch}_s(P,P)=0$); `chernoffCoeff_eq_mul_renyiDiv` ($\mathrm{Ch}_s(P,Q)=(1-s)R_s(Q,P)$, $s\in[0,1)$) and `chernoffCoeff_eq_mul_renyiDiv_one_sub` ($\mathrm{Ch}_s(P,Q)=s\,R_{1-s}(P,Q)$, $s\in(0,1]$), Statlib's Rényi divergence `renyiDiv`; `chernoffCoeff_half` ($\mathrm{Ch}_{1/2}=-\log$ of Tau Ceti's `hellingerAffinity`) | |
| `IsCovering` | `isCovering_singleton` | | `not_isCovering_zero_twoInstance` |
| `allocationCost` | | `allocationCost_twoArmInstance_zero` ($c_w(\theta^\circ)=w_2/2$) | |
| `batchEndConstant` | | `batchEndConstant_le` ($\kappa$ is at most the constant of each admissible learner) | |
| `bernoulliClass` | `twoArmInstance_mem_bernoulliClass` | | `twoArmInstance_zero_not_mem_bernoulliClass` ($\theta^\circ\notin\Theta_{\mathrm B}$) |
| `linearClass` | `twoArmInstance_mem_linearClass` (canonical features of $\mathbb R^2$) | | |
| `unimodalClass` | | `unimodalClass_top` (complete graph: $\Theta_{\mathrm U}=\Theta_{\mathrm B}$) | |
| `lipschitzClass` | | `lipschitzClass_discrete` ($d=1$ off the diagonal, $L=1$: $\Theta_{\mathrm{Lip}}=\Theta_{\mathrm B}$) | |
| `tent` | | `tent_self` ($\tau^c_c=m^\star$) | |
| `IsRegularIn` | `isRegularIn_of_forall_bestArm_eq` | | |
| `Grid.explorationLevel` | | `Grid.explorationLevel_of_le` ($0$ in batch 1) | |
| `FEML.armDensity` | | `FEML.armDensity_singleton` (one instance: density $1$) | |
| `FEML.likelihood` | | `FEML.likelihood_zero` (no observation: $1$); `likelihood_eq_histLikelihoodRatio` (LMLExplore's likelihood ratio of the history, with respect to the sum of the instances) | |
| `FEML.mle` | | `FEML.likelihood_le_mle` (it maximises the likelihood) | |
| `FEML.IsUnderexplored` | | | `FEML.not_isUnderexplored_zero` ($w=0$: never) |
| `FEML.next`, `feml` | `exists_feml_run` (a run on every grid) | `FEML.next_of_lt`, `FEML.next_of_exists`, `FEML.next_of_forall_not` (the three branches of Algorithm 1) | |

The checks of `FEML` are in `Incognita/BatchedBandits/FEML.lean`, except
`likelihood_eq_histLikelihoodRatio` (`Checks.lean`) and `exists_feml_run`
(`Incognita/P012/Witnesses.lean`).

Non-vacuity of the frozen statements: `Incognita/P012/Witnesses.lean` (`<name>_satisfiable`).

## Modelling decisions

1. **Arms, instances, means** (as in P006 and P000). Arms are a type `α` with `[Fintype α]`, the
   discrete σ-algebra (`[MeasurableSingletonClass α]` where kernels are built), and $K\ge2$ written
   `[Nontrivial α]` in the statements (it gives the `Nonempty α` that `bestArm` needs). An instance
   is a kernel `θ : Kernel α ℝ`; a family of laws indexed by the arms (an alternative at the
   boundary $\lambda^0$, which need not be in $\Theta$) is a kernel too. The mean of a law is
   `Q[id]`, $\Delta_b(\theta)$ is LML's `gap θ b`, $m^\star(\theta)$ is `⨆ a, (θ a)[id]`, the mean
   vector $\mu(\theta)$ is `meanVec θ`.
2. **Assumption `ass:class`** is `IsStructuredClass Θ`: `Θ ⊆ unitBandits α` and every instance of
   `Θ` has an arm `a` with `0 < gap θ b` for every `b ≠ a`. The optimal arm $a^\star(\theta)$ is
   LML's `bestArm θ`, which is that arm under the assumption (`bestArm_eq_of_forall_gap_pos`).
   Definitions that the paper states for $\theta\in\Theta$ under the assumption are total in Lean
   (they take any `θ`); the statements add `θ ∈ Θ` and `IsStructuredClass Θ`.
3. **Confusing instances and $C(\theta)$: reuse of P007.** P007 defines, for any class `E`, the
   alternatives `alt E ν` (instances of `E` in which no optimal arm of `ν` is optimal) and the
   Graves–Lai constant `gravesLai E ν`. P012's $\Lambda(\theta)$ adds the condition
   $\lambda_{a^\star(\theta)}=\theta_{a^\star(\theta)}$, so it is `alt (sameOptLaw Θ θ) θ` with
   `sameOptLaw Θ θ = {λ ∈ Θ | λ (bestArm θ) = θ (bestArm θ)}`, and $C(\theta)$ is
   `gravesLai (sameOptLaw Θ θ) θ`. Under `ass:class`, "no optimal arm of $\theta$ is optimal in
   $\lambda$" is $a^\star(\lambda)\ne a^\star(\theta)$. P007's weights range over $[0,\infty]$ and
   the paper's over $[0,\infty)$: the value is the same, since the weight of $a^\star(\theta)$
   meets no constraint ($\mathrm{KL}(\theta_a,\lambda_a)=0$ for every confusing $\lambda$) and an
   infinite weight on another arm costs $\infty$ ($\Delta_b>0$); P007's proved
   `Incognita.P007.gravesLai_reduction` is the finite-weight formula.
4. **The other linear programs** ($C_\partial$, $C_x$) are new, with finite weights `η : α → ℝ≥0`
   as in the paper, values in `ℝ≥0∞`, `0 · ∞ = 0` and `inf ∅ = ∞` (those of `ℝ≥0∞`, which are the
   paper's). Real right-hand sides ($x$, $x^2$, $\delta$) enter through `ENNReal.ofReal`.
   $C_{\mathcal P}$ is `∑` over the arms with `0 < gap θ b` of `ofReal (gap θ b) / dInf unitLaws
   (θ b) m⋆`, in `ℝ≥0∞`.
5. **Alternatives at the boundary.** `boundaryAlternatives Θ θ` is the set of kernels `λ⁰` with
   `λ⁰ b ∈ unitLaws` for every `b`, conditions (a) and (b) of Definition `def:boundary` written
   literally, `δ : ℝ` with `0 < δ`; "$a^\star(\lambda^-)=a$" is `bestArm λ⁻ = bestArm θ`.
6. **Chernoff coefficients.** `chernoffCoeff s P Q` uses Mathlib's `rnDeriv` with respect to
   `P + Q` (values in `ℝ≥0∞`) and the lower integral over `{p > 0, q > 0}`; `-log 0 = ∞` is the
   case `I = 0`, otherwise `ENNReal.ofReal (-log I)` (for probability measures `I ∈ (0, 1]`, so the
   clamping of `ofReal` never acts). Defined on any measurable space. It is not Statlib's Rényi
   divergence `renyiDiv` itself, which needs a case split at each endpoint of $[0,1]$: for
   probability measures $\mathrm{Ch}_s(P,Q)=(1-s)R_s(Q,P)$ on $[0,1)$ and $s\,R_{1-s}(P,Q)$ on
   $(0,1]$ (`chernoffCoeff_eq_mul_renyiDiv`, `chernoffCoeff_eq_mul_renyiDiv_one_sub`), and
   $\mathrm{Ch}_{1/2}$ is $-\log$ of Tau Ceti's `hellingerAffinity` (`chernoffCoeff_half`).
7. **Covering allocations.** `w : α → ℝ≥0`; the ordered pairs with
   $a^\star(\theta)\ne a^\star(\lambda)$ are written with `bestArm`; the sum is in `ℝ≥0∞`
   ($\mathrm{Ch}_s$ may be $\infty$; $0\cdot\infty=0$). The cost $c_w(\theta)$ is real.
8. **$\kappa(\theta)$.** `batchEndConstant Θ g θ` is the infimum over `alg : Algorithm Unit α ℝ`
   with `IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ` of the `limsup` in `ℝ≥0∞` of
   `ofReal (R_θ(t_ℓ) / log t_ℓ)`. Taking the ratio in `ℝ≥0∞` avoids the junk values of
   `Filter.limsup` in `ℝ` (AGENTS.md §6.5); the ratio is nonnegative for `ℓ ≥ 1`, and `ℓ = 0`
   (`t_0 = 0`) does not matter for a `limsup`. $R_\theta(t)=\sum_b\Delta_b\,\mathbb E[N_b(t)]$ is
   written with LML's `pullCount` as in P006's frozen `regret_eq_and_bounds`.
9. **Bernoulli classes.** An instance $(\mathrm{Ber}(m_b))_b$ is LMLExplore's `bernoulliBandit p`
   with `p : α → I`. $\Theta_{\mathrm B}$ is literal (means in $(0,1)$, unique maximiser). The
   linear, unimodal and Lipschitz classes are subsets of $\Theta_{\mathrm B}$ defined by their extra
   condition: for the linear class, a mean vector $(\langle\phi_b,\beta\rangle)_b$ with $\beta\in D$
   (`EuclideanSpace ℝ (Fin d)`, `inner ℝ`); the paper's conditions on $D$ (non-empty, open,
   convex, inner products in $(0,1)$) and on the distance (a metric, $L>0$) will be hypotheses of
   the statements, under which the sets are the paper's. The unimodal path is a
   `Relation.TransGen` chain of "adjacent in `G` and smaller mean" ending at `bestArm θ` (a
   `SimpleGraph` has no loops).
10. **Regularity.** Closures are taken in `α → ℝ` instead of $[0,1]^{\mathcal A}$; both sets lie in
    the closed set $[0,1]^{\mathcal A}$, so the closures coincide.
11. **The two-instance classes.** Arms `Bool`: arm 1 of the paper is `true`, arm 2 is `false`.
    `twoArmInstance q` is $(\mathrm{Ber}(1/2),\mathrm{Ber}(q))$, so
    $\Theta_p$ = `{twoArmInstance 0, twoArmInstance p}` and $\Theta_{q,r}$ =
    `{twoArmInstance q, twoArmInstance r}`.
12. **Ratio limit** (Definition `def:grid`): `Tendsto g.ratio atTop (𝓝 x)` with `1 ≤ x`, as in
    P000's frozen statements; grids are `Grid (Fintype.card α)`.
13. **Learners and regret in the statements** (as in P000 and P006). A learner is an LML
    `Algorithm Unit α ℝ`, batched on the grid (`IsBatched alg g`) and consistent at its batch ends
    on `Θ` (`IsConsistentAtBatchEnds alg g Θ`); rounds are numbered from `0`, and the quantities at
    the batch ends are unchanged: $\mathbb E_\theta[N_b(t_\ell)]$ is the integral of
    `pullCount IT.action b (g.t ℓ)` under `trajMeasure alg (Environment.bandit θ)` and
    $R_\theta(t_\ell)=\sum_b\Delta_b(\theta)\,\mathbb E_\theta[N_b(t_\ell)]$. The statements carry
    `[IsMarkovKernel θ]`, implied by `θ ∈ Θ ⊆ 𝒫`, and the arms carry the discrete σ-algebra.
14. **`liminf` and `limsup` in `ℝ≥0∞`.** The constants ($C$, $C_\partial$, $C_x$) are in `ℝ≥0∞`
    and may be infinite, so the bounds are stated with `Filter.liminf` and `Filter.limsup` in
    `ℝ≥0∞` of `ENNReal.ofReal (R_θ(t_ℓ) / log t_ℓ)` (the ratio is nonnegative), which exist without
    junk values (AGENTS.md §6.5); the factors $x$, $x^2$ are `ENNReal.ofReal x`,
    `ENNReal.ofReal (x ^ 2)`. The information sums $\sum_b\mathbb E_\theta[N_b]\,\mathrm{KL}(\theta_b,\cdot)$
    are in `ℝ≥0∞` with `0 · ∞ = 0`. "The counts are logarithmic" is `Asymptotics.IsBigO atTop` of
    $\mathbb E_\theta[N_b(t_\ell)]$ against $\log t_\ell$ for every $b\ne a^\star(\theta)$.
15. **Hypotheses an item does not use.** A statement keeps the hypotheses of the result's preamble
    that its item is stated under (for `thm:main`(i), the covering allocation $w$ and the margin
    $\varepsilon$); it omits the objects of the preamble that do not occur in the item (the laws
    $P, Q$ and the order $s$ in `lem:chernoff`(iv), the order $s$ in `lem:chernoff`(iii)). The
    first claim of `thm:main`(iii) is the bound of `lem:chernoff`(iv): one statement,
    `structuredConstant_le_allocationCost`, cites both.
16. **Densities in `lem:chernoff`(i).** "A σ-finite $\gamma$ dominating $P$ and $Q$ with densities
    $f_P$, $f_Q$" is `P = γ.withDensity fP`, `Q = γ.withDensity fQ` with measurable
    `fP fQ : ℝ → ℝ≥0∞`, so that every version of the densities is covered; $e^{-\mathrm{Ch}}$ is
    Mathlib's `EReal.exp (-Ch)` ($e^{-\infty}=0$).
17. **Orders and densities of `def:mle`.** "$\Theta$ finite and ordered" is an enumeration
    `eΘ : Fin M ≃ Θ` and the order of the arms an enumeration `e : Fin K ≃ α`; the statements hold
    for all of them. "The first element that maximises" is P006's `firstArgmax`. The densities
    $f_{\theta,b}$ with respect to $\sum_{\theta'\in\Theta}\theta'_b$ are Mathlib's `rnDeriv`, as real
    numbers: one fixed version of the paper's densities. LMLExplore's `histLikelihoodRatio` is the
    same product without the cutoff (`likelihood_eq_histLikelihoodRatio`).
    The likelihood is a function of the history and of a cutoff `r` (the paper's $t_\ell$).
    `lem:mle` needs no order: it assumes `Θ.Finite`.
18. **The exploration level** `g.explorationLevel t` takes the paper's round $t$ (numbered from 1):
    a real supremum over the finite set $t_1<u\le t$, with $b(u)$ = `g.batchOf (u - 1)`; it is $0$
    for $t\le t_1$, where the paper does not define it. In `FEML.next`, at the round `n = t - 1`,
    the level is `g.explorationLevel (n + 1)` and $N_b(t-1)$ is `pullCount' n h b`.
19. **"Pathwise, under every instance"** (`lem:decomp`, `lem:tracking`), as in P000: a trajectory
    `(O, A, Y)` at an outcome `ω` such that every action is `FEML.next` of the history, with
    arbitrary real rewards; no probability is involved.
20. **`FEML` as a learner for imposed grids** is the family `g ↦ feml eΘ e w ε g`; $\mathcal M_0$ is
    `InfoModel 0` of this family, "deterministic" is LML's `Algorithm.IsDeterministic` on every
    grid, and "does not depend on $x$" is visible: the family has no such parameter.
21. **Constants.** The constant of `thm:upper`(i) is chosen after $\Theta$, $w$, $\varepsilon$,
    $\theta$ and the grid, and before $b$ and $\ell$. The $r_0$ and $c_0$ of `lem:tracking` are the
    paper's explicit ones, $\bar x$ is `⨆ j, g.ratio j` with bounded ratios.
22. **The two-instance statements** (`cor:two`, `cor:contrast`) name $\Theta_p$, $k_p$ and $w^p$ by
    variables `Θ`, `k`, `w` with their defining equations as hypotheses (`hΘ`, `hk`, `hw`): each
    equation has exactly one solution, so nothing is assumed. `[Nonempty Θ]` follows from `hΘ`; it is
    an argument because `feml` needs it as an instance.
23. **Limits of ratios.** $\lim_\ell R_\theta(t_\ell)/\log t_\ell=x^2C(\theta)$ is a limit in `ℝ≥0∞`,
    since $C(\theta)$ is in `ℝ≥0∞`; a limit equal to $0$ is one of real numbers.
24. **The tilt of `lem:twoahead`** is the alternative at the boundary $\lambda^0\in\partial\Lambda(\theta)$,
    as the plan of the appendix says; the tilted measure of `def:tilted` does not occur in the statement.

## Back-translations

### `Incognita.Statements.P012.boundary_le_structured` (lem:boundary (i))

From the Lean alone: let `α` be a finite type with at least two elements and `Θ` a set of
kernels from `α` to `ℝ` all of whose members have laws on `[0, 1]` with largest mean `< 1` and
a unique arm of largest mean. For every `θ ∈ Θ`, the infimum of `∑_b η_b Δ_b(θ)` over finite
nonnegative weights `η` with `∑_b η_b KL(θ_b, λ⁰_b) ≥ 1` for every alternative at the boundary
`λ⁰` of `θ` is at most P007's Graves–Lai constant of `θ` in the class of the instances of `Θ` that
give the best arm of `θ` its law (alternatives: those in which the best arm of `θ` is not optimal).

Difference with the paper's node: none in content; the paper's $C(\theta)$ (finite weights) equals
`structuredConstant Θ θ` under the hypotheses (modelling decision 3).

### `Incognita.Statements.P012.boundary_of_finite` (lem:boundary (ii))

From the Lean alone: under the same hypotheses on `Θ`, if moreover `Θ` is a finite set, then for
every `θ ∈ Θ` the set `boundaryAlternatives Θ θ` is empty and `boundaryConstant Θ θ = 0`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.boundary_eq_structured_of_path` (lem:path)

From the Lean alone: under the same hypotheses on `Θ`, let `θ ∈ Θ`, and assume that for every
confusing instance `λ` of `θ` there is an alternative at the boundary `λ⁰` with
`KL(θ_b, λ⁰_b) ≤ KL(θ_b, λ_b)` for every arm `b`. Then `boundaryConstant Θ θ =
structuredConstant Θ θ`.

Difference with the paper's node: none (the paper's hypothesis, conclusion and quantifiers are
kept; $C$ as in modelling decision 3).

### `Incognita.Statements.P012.chernoff_lintegral_eq_exp` (lem:chernoff (i))

From the Lean alone: let `P`, `Q` be probability measures on `ℝ` carried by `[0, 1]`,
`s ∈ [0, 1]`, `γ` a σ-finite measure and `fP`, `fQ` measurable functions with
`P = γ.withDensity fP` and `Q = γ.withDensity fQ`. Then the lower integral over
`{fP > 0, fQ > 0}` of `fP^(1-s) fQ^s` with respect to `γ` equals `exp(-chernoffCoeff s P Q)`
(computed in `EReal`, so `0` when the coefficient is `∞`), and this value is at most `1`.

Difference with the paper's node: none in content (modelling decision 16).

### `Incognita.Statements.P012.chernoffCoeff_le_klDiv` (lem:chernoff (ii))

From the Lean alone: for `P`, `Q` probability measures carried by `[0, 1]` and `s ∈ [0, 1]`,
`chernoffCoeff s P Q ≤ klDiv P Q` in `ℝ≥0∞`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.chernoffCoeff_half_pos` (lem:chernoff (iii))

From the Lean alone: for two different probability measures `P ≠ Q` carried by `[0, 1]`,
`0 < chernoffCoeff (1/2) P Q`.

Difference with the paper's node: the order $s$ of the preamble, unused, is omitted.

### `Incognita.Statements.P012.exists_isCovering` (lem:chernoff (iv), existence)

From the Lean alone: for a finite class `Θ` satisfying `IsStructuredClass`, some
`w : α → ℝ≥0` covers `Θ`.

Difference with the paper's node: none (the unused $P, Q, s$ are omitted).

### `Incognita.Statements.P012.structuredConstant_le_allocationCost` (lem:chernoff (iv), bound; thm:main (iii), first claim)

From the Lean alone: for a finite class `Θ` satisfying `IsStructuredClass`, every allocation `w`
covering `Θ` and every `θ ∈ Θ`, `structuredConstant Θ θ ≤ ENNReal.ofReal (allocationCost w θ)`.

Difference with the paper's node: "$c_w(\theta)<\infty$" holds because the cost is real and is not
written; the hypotheses of `thm:main` that this claim does not use ($\varepsilon$, $x$, the grid)
are omitted.

### `Incognita.Statements.P012.one_batch_ahead` (prop:lower (i))

From the Lean alone: let `Θ` satisfy `IsStructuredClass`, `g` a grid, `alg` batched on `g` and
consistent at its batch ends on `Θ`, `θ ∈ Θ`, and `λ ∈ Θ` with another best arm. Then the
`liminf` in `ℝ≥0∞` of `(∑_b E_θ[N_b(t_ℓ)] · KL(θ_b, λ_b)) / log t_{ℓ+1}` is at least `1`.

Difference with the paper's node: none in content (modelling decisions 13 and 14).

### `Incognita.Statements.P012.regret_one_batch_ahead` (prop:lower (ii), first claim)

From the Lean alone: same setting; if `confusing Θ θ` is finite, then
`structuredConstant Θ θ ≤ liminf_ℓ ofReal (R_θ(t_ℓ) / log t_{ℓ+1})` in `ℝ≥0∞`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.regret_lower_of_finite_confusing` (prop:lower (ii), second claim)

From the Lean alone: same setting, with moreover `g.ratio → x`, `1 ≤ x`; if `confusing Θ θ` is
finite, then `ofReal x * structuredConstant Θ θ ≤ liminf_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none in content ($x\in[1,\infty)$ by Definition `def:grid`).

### `Incognita.Statements.P012.regret_lower_finite` (thm:main (i))

From the Lean alone: let `Θ` be finite and satisfy `IsStructuredClass`, `w` cover `Θ`, `ε > 0`,
`1 ≤ x`, `g.ratio → x`, `θ ∈ Θ`, and `alg` batched on `g` and consistent at its batch ends on
`Θ`. Then `ofReal x * structuredConstant Θ θ ≤ liminf_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none ($w$ and $\varepsilon$ are kept although unused).

### `Incognita.Statements.P012.regret_liminf_boundary` (thm:boundary (i), second claim)

From the Lean alone: let `Θ` satisfy `IsStructuredClass`, `1 < x`, `g.ratio → x`, `alg` batched
and consistent at the batch ends on `Θ`, `θ ∈ Θ`, and assume `E_θ[N_b(t_ℓ)] = O(log t_ℓ)` for every
`b ≠ bestArm θ`. Then `ofReal (x²) * boundaryConstant Θ θ ≤ liminf_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.regret_limsup_boundary` (thm:boundary (ii))

From the Lean alone: same setting without the logarithmic counts;
`ofReal (x²) * boundaryConstant Θ θ ≤ limsup_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.regret_liminf_twoLevel` (thm:twolevel (i))

From the Lean alone: as `regret_liminf_boundary` with `1 ≤ x` instead of `1 < x`; then
`twoLevelConstant Θ x θ ≤ liminf_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.regret_limsup_twoLevel` (thm:twolevel (ii))

From the Lean alone: as `regret_limsup_boundary` with `1 ≤ x`; then
`twoLevelConstant Θ x θ ≤ limsup_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.twoLevelConstant_bounds` (lem:twolevel (i))

From the Lean alone: for `Θ` satisfying `IsStructuredClass`, `θ ∈ Θ` and `1 ≤ x`,
`max (ofReal x * C(θ)) (ofReal (x²) * C_∂(θ)) ≤ C_x(θ) ≤ ofReal (x²) * C(θ)` in `ℝ≥0∞`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_empty` (lem:twolevel (ii))

From the Lean alone: same setting; if `boundaryAlternatives Θ θ = ∅` or `Θ` is finite, then
`C_x(θ) = ofReal x * C(θ)`.

Difference with the paper's node: none ("in particular if $\Theta$ is finite" is the second
disjunct).

### `Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_eq` (lem:twolevel (iii))

From the Lean alone: same setting; if `C_∂(θ) = C(θ)` then `C_x(θ) = ofReal (x²) * C(θ)`; and
`C_1(θ) = C(θ)`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.feml_infoModel_zero` (thm:upper, first claim; thm:main (ii), first claim)

From the Lean alone: let `Θ` satisfy `IsStructuredClass` and be enumerated by `eΘ : Fin M ≃ Θ`, let
`e` enumerate the arms, `w` cover `Θ` and `ε > 0`. On every grid the algorithm `feml eΘ e w ε g` is
deterministic, and the family `g ↦ feml eΘ e w ε g` belongs to the information model with `0`
batch ends known ahead.

Difference with the paper's node: none in content (modelling decision 20).

### `Incognita.Statements.P012.feml_count_le` (thm:upper (i))

From the Lean alone: same setting, `g` a grid with `g.ratio → x`, `1 ≤ x`, `θ ∈ Θ`. There is a real `c`
such that for every arm `b ≠ bestArm θ` and every `ℓ ≥ 2`, the expected number of pulls of `b` in the
rounds `< t_ℓ` under `feml` is at most `(1 + ε) w_b max_{2 ≤ i ≤ ℓ} (x_i log t_i) + c`.

Difference with the paper's node: none in content; one `c` serves all the arms `b` (modelling decision 21).

### `Incognita.Statements.P012.feml_limsup_count` (thm:upper (ii), the counts)

From the Lean alone: same setting; for every arm `b ≠ bestArm θ`, the `limsup` in `ℝ≥0∞` of
`ofReal (E_θ[N_b(t_ℓ)] / log t_ℓ)` is at most `ofReal ((1 + ε) x w_b)`.

Difference with the paper's node: none in content (modelling decision 14).

### `Incognita.Statements.P012.feml_limsup_regret` (thm:upper (ii), the regret; thm:main (ii))

From the Lean alone: same setting; the `limsup` in `ℝ≥0∞` of `ofReal (R_θ(t_ℓ) / log t_ℓ)` is at most
`ofReal ((1 + ε) x c_w(θ))`, with `c_w(θ) = allocationCost w θ`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.feml_isConsistent` (thm:upper (ii), consistency; thm:main (ii))

From the Lean alone: same setting without `θ`; `feml eΘ e w ε g` is consistent at the batch ends of `g`
on `Θ`.

Difference with the paper's node: none (the unused `θ` and `b` are omitted).

### `Incognita.Statements.P012.feml_limsup_lt_sq` (thm:main (iii), second claim)

From the Lean alone: same setting with `θ ∈ Θ`; if `0 < structuredConstant Θ θ` and
`ofReal ((1 + ε) c_w(θ)) / structuredConstant Θ θ < ofReal x`, then `feml` is consistent at the batch
ends on `Θ` and `limsup_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ) < ofReal (x²) * structuredConstant Θ θ`.

Difference with the paper's node: none in content: $0<C(\theta)\le c_w(\theta)<\infty$, so the quotient in `ℝ≥0∞`
is the paper's.

### `Incognita.Statements.P012.feml_count_decomposition` (lem:decomp)

From the Lean alone: same class, orders, `w` and `ε`, any grid; let the actions of a trajectory be those
of `FEML.next` on its history. For `ℓ ≥ 2`, `θ ∈ Θ` and `b ≠ bestArm θ`, the number of pulls of `b`
in the rounds `< t_ℓ` is at most `t_1 + 1 + (1 + ε) w_b lev(t_ℓ)` plus the sum over `1 ≤ j ≤ ℓ - 1` of
`t_{j+1} - t_j` for the indices `j` at which the best arm of `FEML.mle` at the cutoff `t_j` is not
`bestArm θ`.

Difference with the paper's node: none in content (modelling decision 19).

### `Incognita.Statements.P012.explorationLevel_t_eq` (lem:level, first claim)

From the Lean alone: for a grid and `ℓ ≥ 2`, `lev(t_ℓ)` equals the maximum of `x_i log t_i` over
`2 ≤ i ≤ ℓ`, and is at least `x_ℓ log t_ℓ`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.explorationLevel_limsup_le` (lem:level, second claim)

From the Lean alone: for a grid with `g.ratio → x`, `1 ≤ x`, the `limsup` in `ℝ≥0∞` of
`ofReal (lev(t_ℓ) / log t_ℓ)` is at most `ofReal x`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.feml_tracking` (lem:tracking)

From the Lean alone: setting of `feml_count_decomposition`, on a grid with bounded ratios. Let
`r₀ = max (t_1 + 1) ⌈4 (1 + ε) (∑_c w_c) sup_j x_j⌉` and `c₀ = (1 + ε) (∑_c w_c) lev(r₀) + 2K + 1`. For
every `t ≥ max (r₀ - 1) (t_1 + 1)` and every arm `c`, the number of pulls of `c` in the rounds `< t`
is at least `(1 + ε) w_c lev(t) - c₀`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.likelihood_ratio_tail` (lem:mle)

From the Lean alone: let `Θ` be finite and satisfy `IsStructuredClass`, `θ, λ ∈ Θ`, `s ∈ [0, 1]`,
`t ≥ 1`, `n : α → ℕ` and `alg` any algorithm. Under `θ`, the event that the likelihood of `λ` on the
rounds `< t` is at least that of `θ` and that every arm `c` is pulled at least `n_c` times in these
rounds has probability at most `exp(-∑_c n_c Ch_s(θ_c, λ_c))`, in `ℝ≥0∞`.

Difference with the paper's node: none in content (modelling decision 17).

### `Incognita.Statements.P012.feml_wrong_decision` (lem:wrong)

From the Lean alone: setting of `feml_infoModel_zero`, a grid with bounded ratios and `θ ∈ Θ`. There are
`ℓ₀ ≥ 2` and a real `c₁` such that for every `ℓ ≥ ℓ₀` the probability under `feml` and `θ` that the
best arm of the maximum-likelihood instance at `t_ℓ` is not `bestArm θ` is at most
`c₁ t_ℓ^(-(1 + ε) x_ℓ)`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.summable_wrong_batches` (lem:sum)

From the Lean alone: for a grid with `g.ratio → x`, `1 ≤ x`, and `ε > 0`, the series over `j ≥ 0` of
`(t_{j+2} - t_{j+1}) t_{j+1}^(-(1 + ε) x_{j+1})` is summable.

Difference with the paper's node: the index is shifted by one.

### `Incognita.Statements.P012.twoInstance_constants` (cor:two, the class and the constants)

From the Lean alone: let `1/2 < p < 1`, `Θ = {(Ber(1/2), Ber(0)), (Ber(1/2), Ber(p))}` on the arms
`true`, `false`, `k = log (1 / (1 - p))` and `w = (0, 1/k)`. Then `Θ` satisfies `IsStructuredClass`,
the structured constant is `1 / (2 k)` at the first instance and `0` at the second, `w` covers `Θ`, and
the cost of `w` equals the structured constant at both instances.

Difference with the paper's node: none in content (modelling decisions 11 and 22).

### `Incognita.Statements.P012.twoInstance_regret_lower` (cor:two (i))

From the Lean alone: same `p`, `Θ`, `k`; on a grid with `g.ratio → x`, `1 ≤ x`, for `alg` batched and
consistent at the batch ends on `Θ`, `ofReal (x / (2 k)) ≤ liminf_ℓ ofReal (R(t_ℓ) / log t_ℓ)`, `R` the
regret at `(Ber(1/2), Ber(0))`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.twoInstance_feml` (cor:two (ii))

From the Lean alone: same `p`, `Θ`, `k`, `w`, any enumerations of `Θ` and of the arms, `ε > 0`. The family
`g ↦ feml eΘ e w ε g` is in `InfoModel 0`; on every grid with `g.ratio → x`, `1 ≤ x`, it is consistent at
the batch ends on `Θ`, its regret at `(Ber(1/2), Ber(0))` over `log t_ℓ` has `limsup` at most
`(1 + ε) x / (2 k)` in `ℝ≥0∞`, and its regret at `(Ber(1/2), Ber(p))` over `log t_ℓ` tends to `0` in `ℝ`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.twoInstance_feml_lt_sq` (cor:two (iii))

From the Lean alone: same setting on a grid with `g.ratio → x`, `1 < x` and `0 < ε < x - 1`; the `limsup`
of the regret at `(Ber(1/2), Ber(0))` over `log t_ℓ` is `<` `ofReal (x²) * structuredConstant Θ θ°`.

Difference with the paper's node: none; `ε > 0` is that of item (ii).

### `Incognita.Statements.P012.contrast_count_lower` (cor:contrast, first claim)

From the Lean alone: two arms, a grid with `g.ratio → x`, `1 < x`, `alg` batched and consistent at the batch
ends on `unitBandits Bool`. Then `ofReal (x² / log 2)` is at most the `limsup` of
`ofReal (E[N_false(t_ℓ)] / log t_ℓ)` under `(Ber(1/2), Ber(0))`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.contrast_feml_count` (cor:contrast, second claim)

From the Lean alone: setting of `twoInstance_feml` on a grid with `g.ratio → x`, `1 < x`; `feml` is
consistent at the batch ends on `Θ` and the `limsup` of `ofReal (E[N_false(t_ℓ)] / log t_ℓ)` under
`(Ber(1/2), Ber(0))` is at most `ofReal ((1 + ε) x / k)`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.boundary_alternative_liminf` (thm:boundary (i), first claim)

From the Lean alone: setting of `regret_liminf_boundary` (`1 < x`, logarithmic counts); for every
alternative at the boundary `λ⁰` of `θ`,
`ofReal (x²) ≤ liminf_ℓ (∑_b E_θ[N_b(t_ℓ)] · KL(θ_b, λ⁰_b)) / log t_ℓ` in `ℝ≥0∞`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.boundaryConstant_pos` (lem:twolevel (iv))

From the Lean alone: for `Θ` satisfying `IsStructuredClass` and `θ ∈ Θ`, if `boundaryAlternatives Θ θ` is
nonempty then `0 < boundaryConstant Θ θ`.

Difference with the paper's node: the unused `x` is omitted.

### `Incognita.Statements.P012.two_batches_ahead_of_le_log` (lem:twoahead)

From the Lean alone: `Θ` satisfies `IsStructuredClass`, `g.ratio → x`, `1 < x`, `alg` is batched and
consistent at the batch ends on `Θ`, `θ ∈ Θ`, `λ⁰` is an alternative at the boundary of `θ`, and a real `c'`
bounds `E_θ[N_b(t_ℓ)]` by `c' log t_ℓ` for every `ℓ ≥ 1` and `b ≠ bestArm θ`. Then
`1 ≤ liminf_ℓ (∑_b E_θ[N_b(t_{ℓ-1})] · KL(θ_b, λ⁰_b)) / log t_{ℓ+1}`.

Difference with the paper's node: none in content (modelling decision 24).

### `Incognita.Statements.P012.klBer_continuousOn_monotone` (lem:kinf-ber (i))

From the Lean alone: for `0 < p' < 1`, `klBer p'` is continuous on `(0, 1)`, antitone on `(0, p']` and
monotone on `[p', 1)`, with values in `ℝ≥0∞`.

Difference with the paper's node: none in content (the values are finite there).

### `Incognita.Statements.P012.kinf_bernoulli_eq_klBer` (lem:kinf-ber (ii))

From the Lean alone: for `p` in the unit interval with `0 < p < m < 1`, the infimum of `KL(Ber(p), Q)` over
the laws `Q` on `[0, 1]` of mean `> m` is `klBer p m`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.bernoulli_constants` (cor:bernoulli, the class and the constants)

From the Lean alone: for a finite type of at least two arms, `bernoulliClass α` satisfies
`IsStructuredClass`, and for every `θ` in it `boundaryConstant = structuredConstant`, and
`structuredConstant` is the sum over `b ≠ bestArm θ` of `ofReal (gap θ b) / klBer (m_b(θ)) (max_c m_c(θ))`.

Difference with the paper's node: none ("included in $\mathcal P$" is part of `IsStructuredClass`).

### `Incognita.Statements.P012.bernoulli_regret_lower` (cor:bernoulli (i))

From the Lean alone: a grid with `g.ratio → x`, `1 < x`, `alg` batched and consistent at the batch ends on
`bernoulliClass α`, `θ` in this class. Then `ofReal (x²) * structuredConstant ≤ limsup_ℓ ofReal
(R_θ(t_ℓ) / log t_ℓ)`; and if `E_θ[N_b(t_ℓ)] = O(log t_ℓ)` for every `b ≠ bestArm θ`, the same with `liminf`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.bernoulli_regret_lower_one` (cor:bernoulli (ii))

From the Lean alone: same setting with `g.ratio → 1`; `structuredConstant ≤ liminf_ℓ ofReal
(R_θ(t_ℓ) / log t_ℓ)`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.bernoulli_hy` (cor:bernoulli (iii))

From the Lean alone: the family `g ↦ hy 1 2 g` is in `InfoModel 0`; on every grid with `g.ratio → x`,
`1 ≤ x`, it is consistent at the batch ends on `bernoulliClass α`, and for `θ` in this class
`ofReal (R_θ(t_ℓ) / log t_ℓ)` tends to `ofReal (x²) * structuredConstant` in `ℝ≥0∞`.

Difference with the paper's node: none in content (modelling decision 23).

## Open problems

None so far.
