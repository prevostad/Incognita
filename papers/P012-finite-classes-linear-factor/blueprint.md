# Blueprint of P012-finite-classes-linear-factor

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 43 results (theorems, propositions, corollaries and lemmas, cited results excepted).
They are frozen over several statements pull requests (AGENTS.md §6.1, at most about 800 lines of
Lean each). The first one (this table's first version) adds the definitions of Sections 2–4 that do
not involve the learners, their checks, and the statements of Lemmas `lem:boundary` and `lem:path`.
The learner `BSP` (Definition `def:bsp`) and the definitions of the appendices come with the next ones.
The second one adds the statements that need no new definition: Lemmas `lem:chernoff` and
`lem:twolevel`(i)–(iii), Proposition `prop:lower`, Theorems `thm:main`(i), `thm:boundary` (except
the first claim of (i)) and `thm:twolevel`. The third one adds the learner `FEML` (Definitions
`def:mle` and `def:feml`), Theorem `thm:upper`, the rest of `thm:main` and the lemmas of their proof
(`lem:decomp`, `lem:level`, `lem:tracking`, `lem:mle`, `lem:wrong`, `lem:sum`). The fourth one adds
what needs no new definition on the two-instance class `Θ_p`, on the Bernoulli class `Θ_B` and at the
boundary: Corollaries `cor:two`, `cor:contrast` and `cor:bernoulli`, the first claim of
`thm:boundary`(i), and Lemmas `lem:twolevel`(iv), `lem:twoahead` and `lem:kinf-ber`. The fifth one
adds the tilted measure (Definition `def:tilted`) and the results on the last batch before a decision:
Lemmas `lem:censored`, `lem:tilted`, `lem:stackQ`, `lem:typical`, `lem:fluct` and `lem:midpoint`,
Theorem `thm:fluct` and Corollary `cor:twofull`. The sixth one adds the
learner `BSP` (Definitions `def:bsp` and `def:bsp-feasible`) and the lemmas of the proof of Theorem
`thm:struct-upper`: `lem:bsp-alloc`, `lem:bsp-continuity`, `lem:hoeffding-stack`, `lem:multi-kl`,
`lem:bsp-service`, `lem:bsp-grid`, `lem:bsp-leader`, `lem:bsp-good` and `lem:bsp-decomp`. The seventh
one, which needs no new definition, adds Theorem `thm:struct-upper`, Lemma `lem:affine-regular` and
Corollaries `cor:linear` and `cor:unimodal`. The eighth one, the last, which needs no new definition
either, adds Corollaries `cor:lipschitz` and `cor:order`: every result of the paper is frozen. A ninth
one adds the claims made in the text that follows `cor:two`, `cor:linear`, `cor:unimodal` and
`cor:twofull` (entries SC1 to SC4 of `statement-corrections.md`), with no new definition. A tenth one
adds two more claims of the text, the limits after `cor:twofull` (SC5) and the paragraph "Two regimes"
after `thm:fluct` (SC6), with no new definition either. An eleventh one, for version 3 of the paper,
adds the finiteness of $C(\theta)$ after `prop:lower` (SC7), the claim of the abstract on two Bernoulli
instances (SC8) and the paragraph "Interpretation" after `thm:fluct` (SC9), with no new definition.
Version 3 changes no definition and no result.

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
| prop:lower | frozen | Incognita.Statements.P012.structuredConstant_lt_top_of_finite | the text after the proposition (SC7): $C(\theta)<\infty$ when $\Lambda(\theta)$ is finite; proved by `Incognita.P012.structuredConstant_lt_top_of_finite` (`Incognita/P012/OneConfusing.lean`), which is `Incognita.BatchedBandits.Relations.structuredConstant_lt_top_of_finite_confusing` |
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
| cor:two | frozen | Incognita.Statements.P012.twoInstance_batchEndConstant | the text after the corollary (SC3): $\kappa(\theta^\circ)=x\,C(\theta^\circ)=x/(2k_p)$, approached by learners of $\mathcal M_0$ that do not know $x$; proved by `Incognita.P012.twoInstance_batchEndConstant` (`Incognita/P012/BatchEndConstant.lean`), from (i), (ii) with $\varepsilon\to0$ and `twoInstance_constants` |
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
| def:bsp | definition | Incognita.BatchedBandits.bsp, Incognita.BatchedBandits.BSP.next, Incognita.BatchedBandits.BSP.IsBelowTarget, Incognita.BatchedBandits.BSP.target, Incognita.BatchedBandits.BSP.batchAllocation, Incognita.BatchedBandits.BSP.IsCertified, Incognita.BatchedBandits.BSP.testStat, Incognita.BatchedBandits.BSP.leader, Incognita.BatchedBandits.BSP.IsBinary, Incognita.BatchedBandits.BSP.threshold, Incognita.BatchedBandits.BSP.radius, Incognita.BatchedBandits.BSP.exponent | new (`Incognita/BatchedBandits/BSP.lean`); the net $U_j$, the well-sampled set and the empirical means at $t_\ell$ are P000's `Grid.netSize 2`, `HY.IsWellSampled` and `HY.pseudoMean 0`; modelling decisions 29 to 32 |
| thm:struct-upper | frozen | Incognita.Statements.P012.bsp_infoModel_zero | first claim: deterministic, in $\mathcal M_0$, does not depend on $x$; proved by `Incognita.P012.bsp_infoModel_zero` (`Incognita/P012/BSP/InfoModel.lean`), with `Incognita.P012.BSP.next_eq_of_t_eq` (the rule reads the grid through $t_1,\dots,t_\ell$ only) |
| thm:struct-upper | frozen | Incognita.Statements.P012.bsp_isConsistent | (i); proved by `Incognita.P012.bsp_isConsistent` (`Incognita/P012/BSP/Consistent.lean`): the pathwise bound of Step 2 is `Incognita.P012.BSP.pullCount_le_sum`, from the rank $1$; the number of batches is bounded by $O(\log t_L)$ (`Incognita.P012.Grid.exists_natCast_le_mul_logEnd`) instead of the paper's $O(\log\log t_L)$, which is enough |
| thm:struct-upper | frozen | Incognita.Statements.P012.bsp_limsup_regret | (ii); proved by `Incognita.P012.bsp_limsup_regret` (`Incognita/P012/BSP/Upper.lean`): the choice of $\delta_1$ (Step 3) is `Incognita.P012.BSP.exists_margin`, the expectation of `lem:bsp-decomp` (Step 4) is `Incognita.P012.BSP.exists_integral_pullCount_le` |
| thm:struct-upper | frozen | Incognita.Statements.P012.batchEndConstant_eq_of_regular | last claim, $\kappa(\theta)=x^2C(\theta)$ when $C_\partial(\theta)=C(\theta)$; proved by `Incognita.P012.batchEndConstant_eq_of_regular` (`Incognita/P012/BSP/Upper.lean`), from `thm:boundary`(ii) and the claims above |
| def:linear | definition | Incognita.BatchedBandits.linearClass | new |
| cor:linear | frozen | Incognita.Statements.P012.linear_constants | the class, and $C_\partial=C$; proved by `Incognita.P012.linear_constants` (`Incognita/P012/Linear.lean`), with `Incognita.P012.exists_boundary_klDiv_le` (Steps 2–4) and `Incognita.P012.mem_closure_confusing` (Step 4, the ties): one direction orthogonal to $\phi_a$ (`Incognita.P012.exists_separating_direction`) replaces the paper's finite union of closed sets; an alternative at the boundary is recognised on its means by `Incognita.P012.mem_boundaryAlternatives_of_mem_closure` (`Incognita/P012/BernoulliBoundary.lean`) |
| cor:linear | frozen | Incognita.Statements.P012.linear_regret_lower | (i); proved by `Incognita.P012.linear_regret_lower` (`Incognita/P012/Linear.lean`), from `thm:boundary` |
| cor:linear | frozen | Incognita.Statements.P012.linear_bsp | (ii); proved by `Incognita.P012.linear_bsp` (`Incognita/P012/Linear.lean`), from `thm:struct-upper` |
| cor:linear | frozen | Incognita.Statements.P012.linear_isRegularIn | (iii), the general condition and the case of an intercept on the maximal domain; proved by `Incognita.P012.linear_isRegularIn` (`Incognita/P012/Linear.lean`), with `Incognita.P012.isRegularIn_linearClass` (Step 6) and `Incognita.P012.isRegularIn_linearClass_of_intercept` (Step 7) |
| cor:linear | frozen | Incognita.Statements.P012.linear_irregular_allocation | the example after the corollary (SC1): the class, $\Lambda(\theta)=\emptyset$, $C(\theta)=0$, the irregularity, and the allocation $\eta_\sigma$, discontinuous at $\mu(\theta)$ with limit $1/\mathrm{kl}(0.4,0.5)$; proved by `Incognita.P012.linear_irregular_allocation` (`Incognita/P012/LinearIrregular.lean`), with `Incognita.P012.mem_interior_triangle_iff` (the triangle by three inequalities) and `Incognita.P012.tendsto_allocation_irregular` (the limit) |
| cor:linear | frozen | Incognita.Statements.P012.linear_irregular_bsp | the same example (SC1), the learner: almost surely the leader is eventually arm 1 and certified, with $\hat\eta_{\ell,2}\to1/\mathrm{kl}(0.4,0.5)$, and the upper bound of $\mathrm{BSP}(\varepsilon)$ fails at $\theta$; proved by `Incognita.P012.linear_irregular_bsp` (`Incognita/P012/LinearIrregularBSP.lean`), as in modelling decision 38 |
| def:unimodal | definition | Incognita.BatchedBandits.unimodalClass | new |
| cor:unimodal | frozen | Incognita.Statements.P012.unimodal_constants | the class, the regularity of every instance, and $C_\partial=C=\sum_{b\in N(a)}\Delta_b/\mathrm{kl}(m_b,m^\star)$; proved by `Incognita.P012.unimodal_constants` (`Incognita/P012/Unimodal.lean`), with `Incognita.P012.exists_adj_klBer_le_klDiv` (Step 2), `Incognita.P012.update_mem_unimodalClass` and `Incognita.P012.update_mem_boundaryAlternatives_unimodalClass` (Step 3), `Incognita.P012.isRegularIn_unimodalClass` (Step 4) |
| cor:unimodal | frozen | Incognita.Statements.P012.unimodal_regret_lower | (i); proved by `Incognita.P012.unimodal_regret_lower` (`Incognita/P012/Unimodal.lean`), from `thm:boundary` |
| cor:unimodal | frozen | Incognita.Statements.P012.unimodal_hy | (ii); proved by `Incognita.P012.unimodal_hy` (`Incognita/P012/Unimodal.lean`), from `Incognita.P012.bernoulli_hy` |
| cor:unimodal | frozen | Incognita.Statements.P012.unimodal_bsp | (iii); proved by `Incognita.P012.unimodal_bsp` (`Incognita/P012/Unimodal.lean`), from `thm:struct-upper` |
| cor:unimodal | frozen | Incognita.Statements.P012.unimodal_bsp_nonneighbour_count | the text after the corollary (SC4): $\mathbb E_\theta[N_b(t_\ell)]=o(\log t_\ell)$ at the non-neighbours $b$ of $a^\star(\theta)$; proved by `Incognita.P012.unimodal_bsp_nonneighbour_count` (`Incognita/P012/UnimodalCounts.lean`), from `Incognita.P012.BSP.exists_integral_pullCount_le` and $\eta^\star_b=0$ (`Incognita.P012.allocation_eq_zero_of_not_adj`) |
| def:lipschitz | definition | Incognita.BatchedBandits.lipschitzClass, Incognita.BatchedBandits.tent | new |
| cor:lipschitz | frozen | Incognita.Statements.P012.lipschitz_constants | the class, the regularity of every instance, and $C_\partial=C$ = the value of the linear program of the tents; proved by `Incognita.P012.lipschitz_constants` (`Incognita/P012/Lipschitz.lean`), with `Incognita.P012.exists_mem_lipschitzClass_max` (Step 2, the instances $\lambda^\pm$), `Incognita.P012.exists_boundary_tent` (Step 2), `Incognita.P012.klBer_tent_le_klDiv` (Step 3) and `Incognita.P012.isRegularIn_lipschitzClass` (Step 5) |
| cor:lipschitz | frozen | Incognita.Statements.P012.lipschitz_regret_lower | (i); proved by `Incognita.P012.lipschitz_regret_lower` (`Incognita/P012/Lipschitz.lean`), from `thm:boundary` |
| cor:lipschitz | frozen | Incognita.Statements.P012.lipschitz_hy | (ii); proved by `Incognita.P012.lipschitz_hy` (`Incognita/P012/Lipschitz.lean`), from `Incognita.P012.bernoulli_hy` |
| cor:lipschitz | frozen | Incognita.Statements.P012.lipschitz_bsp | (iii); proved by `Incognita.P012.lipschitz_bsp` (`Incognita/P012/Lipschitz.lean`), from `thm:struct-upper` |
| def:twolevel | definition | Incognita.BatchedBandits.twoLevelConstant | new |
| lem:twolevel | frozen | Incognita.Statements.P012.twoLevelConstant_bounds | (i); proved by `Incognita.P012.twoLevelConstant_bounds` (`Incognita/P012/TwoLevel.lean`), with `Incognita.P012.le_sum_mul_klDiv_of_mem_boundaryAlternatives` (from the confusing instances to the boundary) and `Incognita.P007.gravesLai_reduction` (finite weights) |
| lem:twolevel | frozen | Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_empty | (ii); proved by `Incognita.P012.twoLevelConstant_eq_of_boundary_empty` |
| lem:twolevel | frozen | Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_eq | (iii); proved by `Incognita.P012.twoLevelConstant_eq_of_boundary_eq` |
| lem:twolevel | frozen | Incognita.Statements.P012.boundaryConstant_pos | (iv); proved by `Incognita.P012.boundaryConstant_pos` (`Incognita/P012/BoundaryInfo.lean`), with $C_\partial(\theta)\ge1/\sum_{b\ne a}\mathrm{KL}(\theta_b,\lambda^0_b)/\Delta_b(\theta)$; the paper's step $k>0$ is not needed ($\inf\emptyset=\infty$) |
| thm:twolevel | frozen | Incognita.Statements.P012.regret_liminf_twoLevel | (i); proved by `Incognita.P012.regret_liminf_twoLevel` (`Incognita/P012/BoundaryRegret.lean`): the constraints of a limit of the normalised counts are `Incognita.P012.le_sum_mul_of_tendsto`; the case $x=1$ is not apart, since `Incognita.P012.two_batches_ahead` holds for every grid |
| thm:twolevel | frozen | Incognita.Statements.P012.regret_limsup_twoLevel | (ii); proved by `Incognita.P012.regret_limsup_twoLevel`, with `Incognita.BatchedBandits.frequently_lt_regret_div_log_t_of_not_isBigO` (counts that are not logarithmic) |
| def:cp | definition | Incognita.BatchedBandits.allLawsConstant | new |
| cor:order | frozen | Incognita.Statements.P012.order_hy | $0<C_{\mathcal P}(\theta)<\infty$, and the claims on HY; proved by `Incognita.P012.order_hy` (`Incognita/P012/Order.lean`), from [INC-P000, `thm:main`] |
| cor:order | frozen | Incognita.Statements.P012.order_batchEndConstant | the two displays: the bounds on $\kappa(\theta)$ and on $\kappa(\theta)/x^2$; proved by `Incognita.P012.order_batchEndConstant` (`Incognita/P012/Order.lean`), from `lem:twolevel`(i), `thm:twolevel`(ii) and `Incognita.P012.order_hy` |
| cor:order | frozen | Incognita.Statements.P012.order_classes | $C_\partial=C>0$ on the four Bernoulli classes; proved by `Incognita.P012.order_classes` (`Incognita/P012/Order.lean`): $C=C_\partial>0$ by `lem:twolevel`(iv), with the alternatives at the boundary of the four corollaries, instead of the paper's direct bound of $C$ from a confusing instance |
| thm:fluct | frozen | Incognita.Statements.P012.regret_limsup_bhattacharyya | the lower bound; proved by `Incognita.P012.regret_limsup_bhattacharyya` (`Incognita/P012/LastBatchRegret.lean`), from `lem:fluct` and `lem:midpoint`(i): the tilt is `Incognita.P012.exists_bhattacharyya_midpoint_tilt`, the shift of one and two indices `Incognita.P012.sq_le_mul_of_one_le_liminf` |
| thm:fluct | frozen | Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv | $b\ne a^\star(\theta)$, $2\mathrm{Ch}_{1/2}\le\mathrm{KL}$, the case of equality, the strict inequalities; proved by `Incognita.P012.two_mul_chernoffCoeff_half_le_klDiv` (`Incognita/P012/Midpoint.lean`), from `lem:midpoint`(ii) |
| thm:fluct | frozen | Incognita.Statements.P012.bhattacharyya_bound_regimes | the paragraph "Two regimes" after the theorem (SC6): (a) the bound is $x\Delta_b/\mathrm{KL}$ when $2\mathrm{Ch}_{1/2}=\mathrm{KL}$, (b) it is equivalent to $x\Delta_b/(2\mathrm{Ch}_{1/2})$ as $x\to\infty$; proved by `Incognita.P012.bhattacharyya_bound_regimes` (`Incognita/P012/BoundRegimes.lean`), (b) from the limit of the bound divided by $x$, `Incognita.P012.tendsto_sq_mul_div_div` |
| thm:fluct | frozen | Incognita.Statements.P012.twoInstance_bhattacharyya | the same paragraph, (a): $\Theta_p$ is in this case; proved by `Incognita.P012.twoInstance_bhattacharyya` (`Incognita/P012/BoundRegimes.lean`): $\mathrm{KL}=\mathrm{Ch}_1$ (`Incognita.P012.chernoffCoeff_one_dirac_bernoulliMeasure`), $\mathrm{Ch}_1\le2\mathrm{Ch}_{1/2}$ (`Incognita.P012.chernoffCoeff_le_two_mul_half`) and $2\mathrm{Ch}_{1/2}\le\mathrm{KL}$ (`Incognita.P012.two_mul_chernoffCoeff_half_le_klDiv`) |
| thm:fluct | frozen | Incognita.Statements.P012.single_confusing_bound | the paragraph "Interpretation" after the theorem (SC9): for $\lambda$ alone, the bound $x\Delta_b/\mathrm{KL}(\theta_b,\lambda_b)$ on the $\liminf$, equal to $x\,C(\theta)$ when $\Lambda(\theta)=\{\lambda\}$; proved by `Incognita.P012.single_confusing_bound` (`Incognita/P012/OneConfusing.lean`), from `prop:lower`(ii) on the class $\{\theta,\lambda\}$ and the value of $C(\theta)$ for one confusing instance, `Incognita.P012.structuredConstant_eq_div_klDiv` |
| def:qr | definition | Incognita.BatchedBandits.twoArmInstance | $\Theta_{q,r}$ = `{twoArmInstance q, twoArmInstance r}`; $\mathrm{Bh}_{q,r}$ = `chernoffCoeff (1/2) (Ber q) (Ber r)` and $\mathrm{Ch}^\star_{q,r}$ = `⨆ s ∈ [0, 1], chernoffCoeff s …` inline |
| cor:twofull | frozen | Incognita.Statements.P012.twoFull_constants | the class, $C(\theta^q)$, $0<2\mathrm{Bh}_{q,r}<\mathrm{kl}(q,r)$, and (iii); proved by `Incognita.P012.twoFull_constants` (`Incognita/P012/TwoFull.lean`); $\mathrm{Ch}^\star_{q,r}\le2\mathrm{Bh}_{q,r}$ by the monotonicity of the Rényi divergence in its order (`Incognita.P012.chernoffCoeff_le_two_mul_half`) instead of the concavity of $s\mapsto\mathrm{Ch}_s$ |
| cor:twofull | frozen | Incognita.Statements.P012.twoFull_regret_lower | (i); proved by `Incognita.P012.twoFull_regret_lower` (`Incognita/P012/LastBatchRegret.lean`), from `thm:fluct` |
| cor:twofull | frozen | Incognita.Statements.P012.twoFull_feml | (ii); proved by `Incognita.P012.twoFull_feml` (`Incognita/P012/TwoFull.lean`), from `thm:upper` |
| cor:twofull | frozen | Incognita.Statements.P012.twoFull_batchEndConstant | the text after the corollary (SC2): the bounds on $\kappa(\theta^q)$ and $\kappa(\theta^q)>x\,C(\theta^q)$; proved by `Incognita.P012.twoFull_batchEndConstant` (`Incognita/P012/BatchEndConstant.lean`), which is `Incognita.BatchedBandits.Relations.batchEndConstant_twoFull_bounds` |
| cor:twofull | frozen | Incognita.Statements.P012.twoFull_bounds_tendsto | the text after the corollary (SC5): the two bounds on $\kappa(\theta^q)$, divided by $x$, tend to $(\frac12-q)/(2\mathrm{Bh}_{q,r})$ and $(\frac12-q)/\mathrm{Ch}^\star_{q,r}$; proved by `Incognita.P012.twoFull_bounds_tendsto` (`Incognita/P012/BoundRegimes.lean`), from `Incognita.P012.tendsto_sq_mul_div_div` and `twoFull_constants` |
| cor:twofull | frozen | Incognita.Statements.P012.twoBernoulli_batchEndConstant | the sentence of the abstract (SC8): $\kappa(\theta)>x\,C(\theta)$ on every class of two Bernoulli instances with two arms and full support, where $C(\theta)>0$; proved by `Incognita.P012.twoBernoulli_batchEndConstant` (`Incognita/P012/OneConfusing.lean`), from `thm:fluct` and `Incognita.P012.structuredConstant_eq_div_klDiv` |
| cite:GMS19-Lemma1, cite:GMS19-kl, cite:CMP17-thm1, cite:CP14-thm41, cite:MCP14-thm1, cite:INC-P000-thm:lower, cite:INC-P000-thm:main, cite:INC-P000-lem:hoeffding | cited | (not frozen) | cited results are not frozen; the P000 nodes are P000's frozen statements |
| lem:censored | frozen | Incognita.Statements.P012.klDiv_batchObs | $O_\ell$ is `Incognita.BatchedBandits.batchObs`; the divergence of the first $r$ rounds is `Incognita.P012.klDiv_map_hist_eq_sum` (`Incognita/P012/Lower.lean`), without the actions of batch $\ell+1$, which `Incognita.P012.exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo` accounts for; proved by `Incognita.P012.klDiv_batchObs` (`Incognita/P012/BatchObs.lean`): both inequalities by data processing, one of them through the environment that follows $\lambda$ before $t_\ell$ and $\theta$ afterwards (`Incognita.P012.map_batchObs_eq`), instead of the chain rule on $O_\ell$ |
| lem:decomp | frozen | Incognita.Statements.P012.feml_count_decomposition | pathwise (modelling decision 19); proved by `Incognita.P012.feml_count_decomposition` (`Incognita/P012/FEML/Run.lean`), by induction on the rounds |
| lem:level | frozen | Incognita.Statements.P012.explorationLevel_t_eq | first claim; proved by `Incognita.P012.explorationLevel_t_eq` (`Incognita/P012/FEML/Level.lean`) |
| lem:level | frozen | Incognita.Statements.P012.explorationLevel_limsup_le | second claim (ratio limit $x$); proved by `Incognita.P012.explorationLevel_limsup_le`, from the limit `Incognita.P012.tendsto_explorationLevel_div` |
| lem:tracking | frozen | Incognita.Statements.P012.feml_tracking | pathwise (modelling decision 19); proved by `Incognita.P012.feml_tracking` (`Incognita/P012/FEML/Run.lean`); Step 4 is `Incognita.P012.explorationLevel_succ_le`; Steps 3 and 5 are one induction on the total deficit minus its rounding |
| lem:mle | frozen | Incognita.Statements.P012.likelihood_ratio_tail | proved by `Incognita.P012.likelihood_ratio_tail` (`Incognita/P012/FEML/Likelihood.lean`), with `Incognita.P000.lintegral_prod_map_hist_le_one` |
| lem:wrong | frozen | Incognita.Statements.P012.feml_wrong_decision | proved by `Incognita.P012.feml_wrong_decision` (`Incognita/P012/FEML/Upper.lean`) |
| lem:sum | frozen | Incognita.Statements.P012.summable_wrong_batches | proved by `Incognita.P012.summable_wrong_batches` (`Incognita/P012/FEML/Level.lean`), with P000's `Grid.sum_mul_rpow_le` |
| def:tilted | definition | Incognita.BatchedBandits.tiltedMeasure, Incognita.BatchedBandits.logLikelihoodRatio, Incognita.BatchedBandits.IsTiltComparable | new (`Incognita/BatchedBandits/TiltedMeasure.lean`); modelling decisions 25 and 26 |
| lem:tilted | frozen | Incognita.Statements.P012.tiltedMeasure_change_of_measure | (i) and (ii); proved by `Incognita.P012.tiltedMeasure_change_of_measure` (`Incognita/P012/Tilted.lean`): (i) is `Incognita.P012.map_batchObs_eq`; (ii) weights the histories by the inverse densities (`Incognita.P000.withDensity_map_hist_le_of_withDensity`) and compares $\mathbf Q_\ell$ with the environment that follows $\rho$ before $t_\ell$ and the tilt afterwards, which gives the inequality without the identity of the paper's proof; $S^\rho>-\infty$ comes from $F$ = the whole space |
| lem:stackQ | frozen | Incognita.Statements.P012.exists_stacks_tiltedMeasure | one existential realization, as in P000; proved by `Incognita.P012.exists_stacks_tiltedMeasure` (`Incognita/P012/StackQ.lean`): the two families of stacks are one family for the arms `α × Bool`, and P000's realization `Incognita.P000.isAlgEnvSeq_stackRun` is applied to the learner with marked actions (`Incognita.P012.exists_isAlgEnvSeq_markedStacks`) |
| lem:typical | frozen | Incognita.Statements.P012.tilted_typical_values | $p_T$ is chosen before the grid, the learner and $\ell$; proved by `Incognita.P012.tilted_typical_values` (`Incognita/P012/Typical.lean`), on the stacks of `lem:stackQ`, with the strong law in the form `Incognita.tendsto_infinitePi_exists_lt_sum_llr` (`Incognita/ForMathlib/Probability/StrongLawDeviation.lean`) |
| lem:twoahead | frozen | Incognita.Statements.P012.two_batches_ahead_of_le_log | a stronger form is proved, at the index $\ell+1$ and without a ratio limit $x>1$, by `Incognita.P012.two_batches_ahead` (`Incognita/P012/TwoAhead.lean`), without the tilted measure of `def:tilted` nor `lem:tilted`, `lem:stackQ`, `lem:typical`: the instances $\lambda^\pm$ of `def:boundary`(b) have a common minorant $\kappa$, $\lambda^\pm_b\ge(1-\eta)\kappa_b$ with $\mathrm{KL}(\theta_b,\kappa_b)\le\mathrm{KL}(\theta_b,\lambda^0_b)+\eta$ (`Incognita.P012.exists_minorant_of_mem_boundaryAlternatives`, from `Incognita.exists_smul_le_and_klDiv_le_add`), and the change of measure of P000's `pow_mul_exp_neg_le_integral_pullCount_div_add` is applied to whole instances (`Incognita.P012.pow_mul_exp_neg_le_of_common_minorant`); proved by `Incognita.P012.two_batches_ahead_of_le_log` (`Incognita/P012/BoundaryInfo.lean`) |
| lem:kinf-ber | frozen | Incognita.Statements.P012.klBer_continuousOn_monotone | (i); proved by `Incognita.P012.klBer_continuousOn_monotone` (`Incognita/P012/Bernoulli.lean`), from LMLExplore's lemmas on `klBer` |
| lem:kinf-ber | frozen | Incognita.Statements.P012.kinf_bernoulli_eq_klBer | (ii); a case of P006's `Incognita.P006.kinf_bernoulli`; proved by `Incognita.P012.kinf_bernoulli_eq_klBer` (`Incognita/P012/Bernoulli.lean`) |
| def:bsp-feasible | definition | Incognita.BatchedBandits.BSP.localAlternatives, Incognita.BatchedBandits.BSP.feasible, Incognita.BatchedBandits.BSP.objective | new; the minimiser $\eta_\sigma$ of `lem:bsp-alloc` is `Incognita.BatchedBandits.BSP.allocation` (modelling decision 29) |
| lem:bsp-alloc | frozen | Incognita.Statements.P012.bsp_allocation_unique | (i) and (ii); proved by `Incognita.P012.bsp_allocation_unique` (`Incognita/P012/BSP/Allocation.lean`), from `Incognita.P012.allocation_spec` and `Incognita.P012.allocation_eq_zero` |
| lem:bsp-alloc | frozen | Incognita.Statements.P012.bsp_allocation_cost | (iii); proved by `Incognita.P012.bsp_allocation_cost` (`Incognita/P012/BSP/Allocation.lean`): $C(\theta)$ is the infimum over $\mathcal F(\mu(\theta),a,0)$ (`Incognita.P012.structuredConstant_eq_iInf_feasible`, from P007's `gravesLai_reduction`); $C(\theta)>0$ is read on the cost bound ($C(\theta)=0$ would give $\eta^\star=0$, not feasible) instead of the paper's lower bound $\Delta_m/k$ |
| lem:bsp-continuity | frozen | Incognita.Statements.P012.bsp_allocation_continuity | (i)–(iii), with $\Delta>0$ and $d_0>0$; proved by `Incognita.P012.bsp_allocation_continuity` (`Incognita/P012/BSP/Continuity.lean`), by the paper's compactness argument written with filters instead of subsequences: `Incognita.P012.eventually_forall_localAlternatives`, the lower semicontinuity of $\mathrm{kl}$ for (ii) (`Incognita.P012.eventually_lt_sum_localAlternatives`) and the convergence `Incognita.P012.tendsto_allocation` for (iii) |
| def:empmean | definition | Learning.empMean | reused (LML); inside `BSP`, at the batch ends, it is P000's `HY.pseudoMean 0` of the history |
| lem:hoeffding-stack | frozen | Incognita.Statements.P012.empMean_deviation | proved by `Incognita.P012.empMean_deviation` (`Incognita/P012/BSP/Hoeffding.lean`), by the paper's route, from `Incognita.measure_exists_ge_abs_div_sub_gt_le` on LML's reward stack of the arm: that bound has a strict inequality, so it is applied at every $\omega'<\omega$ and $\omega'\to\omega$ |
| lem:multi-kl | frozen | Incognita.Statements.P012.multi_arm_klBer_tail | proved by `Incognita.P012.multi_arm_klBer_tail` (`Incognita/P012/BSP/MultiKL.lean`): Step 1 is the paper's discretisation of the levels (`Incognita.P012.exists_levels`); Steps 2 and 3 use, instead of the product of one-arm tilts along the run, LMLExplore's independent reward sequences of the arms (`measure_exists_pullCount_sumRewards_pi_le`), where one arm is LMLExplore's two-sided bound on each slice of counts (`Incognita.P012.streamMeasure_exists_le_mul_rateFunction_le`) and a vector of levels is a product over the arms |
| lem:bsp-service | frozen | Incognita.Statements.P012.bsp_batch_bounds | (i)–(iv), pathwise (modelling decision 31); proved by `Incognita.P012.bsp_batch_bounds` (`Incognita/P012/BSP/Batch.lean`), by the paper's route: the rounds with a demand are counted by the pull they add (`Incognita.P012.BSP.card_demand_le`) |
| lem:bsp-grid | frozen | Incognita.Statements.P012.bsp_grid_ranks | (G1)–(G7) and the growth of $\log t_j$; proved by `Incognita.P012.bsp_grid_ranks` (`Incognita/P012/BSP/GridRanks.lean`) |
| lem:bsp-leader | frozen | Incognita.Statements.P012.bsp_wrong_leader_summable | proved by `Incognita.P012.bsp_wrong_leader_summable` (`Incognita/P012/BSP/Leader.lean`): the deterministic Steps 1 and 2 are `Incognita.P012.BSP.wrong_leader_cases` and `Incognita.P012.BSP.threshold_le_sum_of_isCertified`; both series are bounded by series $\sum_j(\log\tl_j)^\beta e^{-c(\log\tl_j)^p}$ (`Incognita.P012.Grid.summable_rpow_mul_exp_neg`) |
| lem:bsp-good | frozen | Incognita.Statements.P012.bsp_good_batches | the event $\mathcal G_j$ is `Incognita.BatchedBandits.BSP.IsGood`; proved by `Incognita.P012.bsp_good_batches` (`Incognita/P012/BSP/Good.lean`), with $\ell_2=3$ (the summability does not depend on the rank): the setting (P1)–(P2) is `Incognita.P012.exists_accuracy`, Steps 1 to 4 are `Incognita.P012.BSP.isGood_of_accurate` (its lemmas are in `Incognita/P012/BSP/GoodStep.lean`), the inaccurate means of Step 5 are `Incognita.P012.BSP.exists_inaccurate_le` |
| lem:bsp-decomp | frozen | Incognita.Statements.P012.bsp_count_decomposition | pathwise; $\ell_3\ge\ell_2$ is $\ell_3\ge3$ (modelling decision 32); proved by `Incognita.P012.bsp_count_decomposition` (`Incognita/P012/BSP/Batch.lean`), from `Incognita.P012.BSP.pullCount_le_max` on each batch |
| lem:affine-regular | frozen | Incognita.Statements.P012.isRegularIn_of_affine_rescaling | both claims; proved by `Incognita.P012.isRegularIn_of_affine_rescaling` (`Incognita/P012/AffineRegular.lean`): the limit $v$ is a fixed point of $\tilde m$, continuous at $v$, which replaces the paper's sequence |
| lem:fluct | frozen | Incognita.Statements.P012.last_batch_both_instances | proved by `Incognita.P012.last_batch_both_instances` (`Incognita/P012/LastBatch.lean`), by the paper's route: `lem:tilted` and `lem:typical` at a fixed $\ell$ (`Incognita.P012.measureReal_le_of_logLikelihoodRatio_le`), then the goal $\mathbf P_\theta(G_\ell)\to0$ for any two instances of the class (`Incognita.P012.eventually_measureReal_forall_sum_le`); the split of Step 3 is on $t_{\ell+1}\le2N_a(t_{\ell+1})$ instead of the pulls of $a$ in batch $\ell+1$, so that $x>1$ is not used |
| lem:midpoint | frozen | Incognita.Statements.P012.bhattacharyya_midpoint | (i) and (ii); proved by `Incognita.P012.bhattacharyya_midpoint` (`Incognita/P012/Midpoint.lean`), with $H$ as Mathlib's `Measure.tilted` of $P$ by $-\frac12\log(dP/dQ)$ |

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
| `linearClass` | `twoArmInstance_mem_linearClass` (canonical features of $\mathbb R^2$) | `linearClass_canonical` (canonical features on their maximal domain: $\Theta_{\mathrm{lin}}=\Theta_{\mathrm B}$; `WitnessesClasses.lean`) | |
| `unimodalClass` | | `unimodalClass_top` (complete graph: $\Theta_{\mathrm U}=\Theta_{\mathrm B}$) | |
| `lipschitzClass` | | `lipschitzClass_discrete` ($d=1$ off the diagonal, $L=1$: $\Theta_{\mathrm{Lip}}=\Theta_{\mathrm B}$) | |
| `tent` | | `tent_self` ($\tau^c_c=m^\star$) | |
| `IsRegularIn` | `isRegularIn_of_forall_bestArm_eq`; `isRegularIn_bernoulliClass_bool` ($(\mathrm{Ber}(\frac12),\mathrm{Ber}(\frac14))$ in $\Theta_{\mathrm B}$ on two arms, with confusing instances; `WitnessesClasses.lean`) | | |
| `Grid.explorationLevel` | | `Grid.explorationLevel_of_le` ($0$ in batch 1) | |
| `FEML.armDensity` | | `FEML.armDensity_singleton` (one instance: density $1$) | |
| `FEML.likelihood` | | `FEML.likelihood_zero` (no observation: $1$); `likelihood_eq_histLikelihoodRatio` (LMLExplore's likelihood ratio of the history, with respect to the sum of the instances) | |
| `FEML.mle` | | `FEML.likelihood_le_mle` (it maximises the likelihood) | |
| `FEML.IsUnderexplored` | | | `FEML.not_isUnderexplored_zero` ($w=0$: never) |
| `FEML.next`, `feml` | `exists_feml_run` (a run on every grid) | `FEML.next_of_lt`, `FEML.next_of_exists`, `FEML.next_of_forall_not` (the three branches of Algorithm 1) | |
| `tiltedMeasure` | | `tiltedMeasure_self` (the tilt $\theta$ gives $\mathbb P_\theta$) | |
| `logLikelihoodRatio` | | `logLikelihoodRatio_one`; `logLikelihoodRatio_eq_log_histLikelihoodRatio` (over the first $n$ rounds, with Mathlib's `rnDeriv`: $\log$ of LMLExplore's `histLikelihoodRatio`) | `logLikelihoodRatio_singleton_eq_bot` ($\log0=-\infty$, not $0$) |
| `IsTiltComparable` | `exists_isTiltComparable` (the densities exist for every $\rho$ with finite divergences) | | |
| `BSP.localAlternatives` | | `BSP.confusing_subset_localAlternatives` (at $\mu(\theta)$ and $\rho=0$ it contains $\Lambda(\theta)$) | |
| `BSP.feasible` | | `BSP.zero_mem_feasible` (no localised alternative: $0$ is feasible) | `BSP.zero_notMem_feasible` (one localised alternative: $0$ is not) |
| `BSP.leader` | | `BSP.leader_of_exists`, `BSP.leader_of_forall_not` (first maximiser over the well-sampled arms, or over all the arms); `BSP.pseudoMean_leader_eq_reference` (same empirical mean as P000's `HY.reference 0` at $t_\ell$ and $U_\ell$; only the tie rule differs) | |
| `BSP.next`, `bsp` | `exists_bsp_run` (a run on every grid) | `BSP.next_of_lt`, `BSP.next_of_exists`, `BSP.next_of_forall_not` (the three branches of Algorithm 2) | |

The checks of `FEML` are in `Incognita/BatchedBandits/FEML.lean`, except
`likelihood_eq_histLikelihoodRatio` (`Checks.lean`) and `exists_feml_run`
(`Incognita/P012/Witnesses.lean`). Those of `tiltedMeasure`, `logLikelihoodRatio` and
`IsTiltComparable` are in `Incognita/BatchedBandits/TiltedMeasure.lean`. Those of `BSP` are in
`Incognita/BatchedBandits/BSP.lean`, except `exists_bsp_run` (`Incognita/P012/WitnessesBSP.lean`),
which also has a second witness for `IsRegularIn`, with a confusing instance
(`isRegularIn_classQuarters`).

Non-vacuity of the frozen statements: `Incognita/P012/Witnesses.lean` and, for those on the tilted
measure and the last batch, `Incognita/P012/WitnessesTilt.lean`, for the lemmas on `BSP`,
`Incognita/P012/WitnessesBSP.lean`, and for `thm:struct-upper`, `lem:affine-regular`, `cor:linear`,
`cor:unimodal`, `cor:lipschitz` and `cor:order`, `Incognita/P012/WitnessesClasses.lean`, and for the
statements on the text after the corollaries, `Incognita/P012/WitnessesRemarks.lean`
(`<name>_satisfiable`).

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
25. **The tilted measure** (`def:tilted`). $\mathbf Q_\ell$ is a law of trajectories, LML's
    `trajMeasure` against LML's `Environment.banditSeq` (a bandit whose reward laws depend on the
    round): $\theta$ at the rounds `n < g.t (ℓ - 1)`, the tilt afterwards. P000 has another tilted
    measure, on the reward stacks and for one arm; the paper's Definition `def:tilted` is on the
    trajectories and for the whole instance. $O_\ell$ is `batchObs` at $r=t_\ell$, $M=t_{\ell+1}$,
    and $\sigma(O_\ell)$ is its comap.
26. **The log-likelihood ratios.** The versions of the densities are arbitrary measurable functions
    to `ℝ≥0` satisfying `IsTiltComparable` (equal to $1$ at $a^\star(\theta)$), as in the paper, and
    not Mathlib's `rnDeriv`. $S^\rho\in[-\infty,\infty)$ is in `EReal` with `ENNReal.log`, because
    `Real.log 0 = 0` would give a wrong value where a density vanishes; $e^{-S^\rho}$ is
    `EReal.exp (-S)`.
27. **One arm changed** (`thm:fluct`): "$\lambda$ differs from $\theta$ on one arm $b$ only" is
    `l b ≠ θ b` and `l c = θ c` for `c ≠ b`. "$\lambda_b$ coincides on the set where the density of
    $\theta_b$ is positive with a multiple of $\theta_b$" is the equality of the restriction of `l b`
    to this set with `c • θ b`, `c : ℝ≥0`.
28. **The class $\Theta_{q,r}$** (`cor:twofull`) and the constants $\mathrm{Bh}_{q,r}$,
    $\mathrm{Ch}^\star_{q,r}$ and $w$ are variables with their defining equations, as in decision 22.
    The maximum over $s\in[0,1]$ is a supremum in `ℝ≥0∞`; `twoFull_constants` says that it is attained.
29. **The strictly convex allocation** (`def:bsp-feasible`, `lem:bsp-alloc`). Allocations are real
    vectors `η : α → ℝ`, non-negative by the definition of `BSP.feasible`; the constraints are in
    `ℝ≥0∞` with LMLExplore's `klBer`. $\eta_\sigma(\vartheta,a,\rho)$ is `BSP.allocation Θ σ v a ρ`,
    a chosen minimiser if there is one and `0` otherwise; that it exists and is unique is
    `bsp_allocation_unique`, so the choice does not matter where the paper uses it.
30. **`BSP`** (`def:bsp`). The quantities at $t_\ell$ are functions of a history of at least $t_\ell$
    rounds, cut off at `g.t ℓ`, as for P000's `HY` in the same roadmap. $Z_\ell$ is in `ℝ≥0∞`, the
    comparison $Z_\ell\ge h_\ell$ is with `ENNReal.ofReal h_ℓ`. The round `n` is the paper's
    $t=n+1$: the target is taken at `n + 1` and $N_b(t-1)$ is `pullCount' n h b`. The targets are
    natural numbers. The class `Θ`, the order `e` of the arms and `ε` are the parameters; the learner
    for imposed grids is the family `g ↦ bsp Θ e ε g`.
31. **"Pathwise" for `BSP`** (`lem:bsp-service`, `lem:bsp-decomp`): as in decision 19, with
    `BSP.next`. The rewards are arbitrary reals: if one is not in $\{0,1\}$ the leader is ambiguous,
    by definition.
32. **The ranks of the appendix.** $\ell_2$ of `lem:bsp-good` is a rank $\ge3$ from which a series
    with finite terms converges, a property that does not depend on the rank. So `lem:bsp-decomp`,
    which fixes $\ell_3\ge\ell_2$ and is pathwise, is stated for every $\ell_3\ge3$. The number
    $\delta_1$ is a variable with the paper's conditions in the two cases $\Lambda(\theta)\ne\emptyset$
    and $\Lambda(\theta)=\emptyset$.
33. **The structured classes in the statements** (`cor:linear`, `cor:unimodal`). The class is a variable
    `Θ` with its defining equation (`Θ = linearClass φ D`, `Θ = unimodalClass G`), as in decision 22.
    For $\Theta_{\mathrm{lin}}$, the conditions of `def:linear` on $D$ (non-empty, open, convex, inner
    products in $(0,1)$) and the distinct features (`Function.Injective φ`) are hypotheses of the four
    statements; $d\ge1$ is not written, since it follows from distinct features and two arms.
    The neighbours $N(a)$ are `G.neighborFinset a`.
34. **$\kappa(\theta)$ in the corollaries.** "Hence $\kappa(\theta)=x^2C(\theta)$" is a conclusion of the
    statement on `BSP`, under its $\varepsilon$ and order `e`: such objects exist and $\kappa$ does not
    depend on them, so nothing is assumed. In `thm:struct-upper` it is a statement of its own, without
    $\varepsilon$.
35. **The rescaling** (`lem:affine-regular`). $a$, $m^\star$, $\gamma$ and $\tilde m$ are variables with their
    defining equations; $\gamma$ and $\tilde m$ are functions of $m'$, defined for every real vector and used
    on $(0,1)^{\mathcal A}$. The instance $(\mathrm{Ber}(\tilde m_c))_c$ is `bernoulliBandit p` for the `p`
    with values in `unitInterval` whose coordinates are the $\tilde m_c$ (one and only one exists).
36. **Lipschitz bandits** (`cor:lipschitz`). The class is a variable `Θ` with its defining equation
    `Θ = lipschitzClass d L`, as in decision 33. The metric is a function `d : α → α → ℝ` with the axioms
    of a metric as hypotheses (`d b c = 0 ↔ b = c`, symmetry, the triangle inequality; $d\ge0$ follows), and
    `0 < L`; they are hypotheses of the four statements, although items (i) and (ii) could do with less.
    The linear program of the tents is written with finite weights in `ℝ≥0∞`, like $C_\partial$
    (decision 4). On two arms the distance $1$ with $L=1$ gives $\Theta_{\mathrm{Lip}}=\Theta_{\mathrm B}$
    (`lipschitzClass_discrete`), which is the witness.
37. **The order $x^2$** (`cor:order`), in three statements. $\kappa(\theta)/x^2$ is a quotient in `ℝ≥0∞` by
    `ENNReal.ofReal (x ^ 2)`, which is in $[1,\infty)$. "The optimal batch-end constant grows exactly as
    $x^2$" is not a separate claim: it is the second display, whose bounds depend neither on $x$ nor on the
    grid. The last sentence, on the four classes, is one conjunction, each side being for every graph,
    metric and $L$, or features and $D$, under the hypotheses of Definitions `def:unimodal`,
    `def:lipschitz` and `def:linear`.
38. **The irregular linear instance** (the example after `cor:linear`). The arms are `Bool` and $\theta$ is
    `twoArmInstance q` with `(q : ℝ) = 2 / 5`, as in the other two-arm statements (decision 22); the
    triangle is `interior (convexHull ℝ {…})` in `EuclideanSpace ℝ (Fin 2)`, with the three vertices of
    the paper. The paper writes $\hat\eta_{\ell,2}\to1/\mathrm{kl}(0.4,0.5)$ without a mode of
    convergence. Two statements say it: `linear_irregular_allocation` for the map $\eta_\sigma$, along
    all deterministic sequences under the condition of `lem:bsp-continuity`(iii), and
    `linear_irregular_bsp` for the random $\hat\eta_\ell$ of a run, almost surely. Since the paper
    defines $\hat\eta_\ell$ only at a certified leader, the second also says that the leader is
    eventually certified. The proof: `bsp_wrong_leader_summable` does not
    assume regularity and gives $\hat c_\ell=1$ for every large $\ell$ (Borel–Cantelli,
    `Incognita.P012.BSP.ae_eventually_leader_eq`);
    `Incognita.P012.BSP.exists_inaccurate_le` does not either and gives accurate means with
    $|\hat m_1-0.5|\le\rho_\ell/2$ (`Incognita.P012.BSP.ae_eventually_accurate`). After an ambiguous batch every arm has at least
    $\lceil(\log t_\ell)^2\rceil$ pulls, which certifies the leader. After a certified one, arm 2 has at least about
    $(1+\frac{3\varepsilon}4)x_\ell^2\log t_{\ell+1}/\mathrm{kl}(0.4,0.5)$ pulls, and an instance with
    optimal arm 2 within $\rho_{\ell+1}$ of $\hat m_1$ has $m_2>\hat m_1-\rho_{\ell+1}$, so the statistic
    passes the threshold $(1+\frac\varepsilon4)x_\ell^2\log t_{\ell+1}$
    (`Incognita.P012.BSP.isCertified_of_accurate`, Steps 1 to 3 of `lem:bsp-good` for any weights
    $\eta\ge0$, here $(0,1/\mathrm{kl}(0.4,0.5))$). The same count of arm 2 gives the failure of the upper bound, by Fatou's lemma.
39. **The optimal batch-end constant on two instances** (after `cor:two` and `cor:twofull`). The
    infimum over learners is `batchEndConstant`, as in decision 34. "Approached by learners of
    $\mathcal M_0$ that do not know $x$" is a family of algorithms in `InfoModel 0`, chosen after
    $\delta$ and before the grid and $x$.
40. **Sub-logarithmic exploration** (after `cor:unimodal`) is on the expected counts at the batch ends,
    $\mathbb E_\theta[N_b(t_\ell)]/\log t_\ell\to0$, for the arms $b\ne a^\star(\theta)$ not adjacent to
    $a^\star(\theta)$. The witness has three arms (the path $0-1-2$), since on two arms a unimodal
    class that is not empty has no such arm.
41. **Large $x$** (after `thm:fluct` and `cor:twofull`). The limits are along $x\to\infty$ in $\mathbb R$, of
    the expressions of the bounds in `ℝ≥0∞`, with no grid nor learner: the paper speaks of the bounds, not
    of $\kappa$. After `cor:twofull` the paper divides by $x$, and so does the statement. After
    `thm:fluct` it says that the bound "is about" $x\Delta_b/(2\mathrm{Ch}_{1/2})$: this is the
    equivalence, the quotient of the two tending to $1$. All the limits are positive and finite.
42. **Two Bernoulli instances in general** (the abstract). "Full support" is `bernoulliClass Bool`, means in
    $(0,1)$, which also holds the unique optimal arm of `ass:class`. The class is `{θ, l}` and the instance is
    its first element, which is no restriction; neither arm is assumed to be the optimal one. The paper's "at an
    instance where the latter is positive" is the hypothesis $0<C(\theta)$, and not the existence of a confusing
    instance, which is equivalent. Route of a proof: $C(\theta)>0$ gives $\Lambda(\theta)=\{\lambda\}$
    (`Incognita.P012.structuredConstant_eq_zero_of_confusing_eq_empty`), $C(\theta)=\Delta_b/\mathrm{KL}$ as in
    decision 43, and `regret_limsup_bhattacharyya` with the last claim of `two_mul_chernoffCoeff_half_le_klDiv`.
43. **One confusing instance** (after `thm:fluct`). The paper says that `prop:lower`(i) "gives the bound"
    $x\Delta_b/\mathrm{KL}(\theta_b,\lambda_b)$ without naming the bounded quantity. The statement takes
    $R_\theta(t_\ell)/\log t_\ell$, that of the theorem, with a $\liminf$ and $x\ge1$, as in the proposition.
    Route of a proof: `regret_lower_of_finite_confusing` on the class $\{\theta,\lambda\}$, where $\lambda$ is
    the only confusing instance of $\theta$; $C(\theta)\ge\Delta_b/\mathrm{KL}$ is
    `Incognita.P012.div_klDiv_le_structuredConstant`, and the weight $1/\mathrm{KL}$ on $b$ gives the equality.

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

### `Incognita.Statements.P012.structuredConstant_lt_top_of_finite` (prop:lower, the text after it)

From the Lean alone: at least two arms, `Θ` satisfying `IsStructuredClass` (finite or not), `θ ∈ Θ`. If
`confusing Θ θ` is finite, then `structuredConstant Θ θ < ∞`.

Difference with the paper's text: none in content; the reason given there is not a conclusion.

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

### `Incognita.Statements.P012.twoInstance_batchEndConstant` (cor:two, the text after it)

From the Lean alone: `1/2 < p < 1`, `Θ = {twoArmInstance 0, twoArmInstance p}`, `k = log (1/(1-p))`. On every
grid with `g.ratio → x`, `1 ≤ x`, `batchEndConstant Θ g (twoArmInstance 0)` is equal to
`ofReal x * structuredConstant Θ (twoArmInstance 0)` and to `ofReal (x/(2k))`. For every `δ > 0` there is a family
of algorithms in `InfoModel 0` which, for every such `x` and grid, is consistent at the batch ends on `Θ`, the
`limsup` of its normalised regret at `twoArmInstance 0` being at most
`ofReal ((1 + δ) x) * structuredConstant Θ (twoArmInstance 0)`.

Difference with the paper's text: none in content; the learners of the infimum are batched on the grid, as in
Definition `def:kappa` (modelling decision 39).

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

### `Incognita.Statements.P012.klDiv_batchObs` (lem:censored)

From the Lean alone: two instances `θ`, `l` with laws on `[0, 1]`, a learner batched on a grid `g` and
`ℓ ≥ 1`. Map a trajectory to its actions and rewards at the rounds `n < t_ℓ` and its actions at the rounds
`t_ℓ ≤ n < t_(ℓ+1)`. The divergence between the images of the laws of the trajectory under `θ` and `l` is
`∑_b E_θ[N_b(t_ℓ)] · KL(θ_b, l_b)`, in `ℝ≥0∞`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.tiltedMeasure_change_of_measure` (lem:tilted)

From the Lean alone: `Θ` satisfies `IsStructuredClass`, `θ ∈ Θ`, a tilt `l0` with laws on `[0, 1]` that gives
`bestArm θ` the law of `θ`, a learner batched on `g`, `ℓ ≥ 2`; `Q` is the law of the trajectory when the
rewards follow `θ` at the rounds `n < t_(ℓ-1)` and `l0` afterwards. `ρ` is an instance with the same law at
`bestArm θ`, finite divergences from `θ` and `l0`, and versions `gd`, `hd` of the densities, equal to `1` at
`bestArm θ`; `Sr` is the sum of `log gd` over the rounds `n < t_(ℓ-1)` plus the sum of `log hd` over
`t_(ℓ-1) ≤ n < t_ℓ`. Then (i) the actions and rewards before `t_(ℓ-1)` with the actions before `t_ℓ` have the
same law under `Q` and `P_θ`; (ii) `Sr` is measurable for the σ-algebra of the actions and rewards before
`t_ℓ` and the actions before `t_(ℓ+1)`, it is finite `Q`-almost surely, and `∫_F e^(-Sr) dQ ≤ P_ρ(F)` for
every event `F` of this σ-algebra.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.exists_stacks_tiltedMeasure` (lem:stackQ)

From the Lean alone: same setting (without `ρ`). There are a probability space, two families `X`, `X'`
indexed by arms and `ℕ`, all independent, with `X c k` of law `θ_c` and `X' c k` of law `l0_c`, and measurable
processes `A`, `Y` whose first `t_(ℓ+1)` rounds have the law of those of `Q`, such that `Y n` is
`X (A n) (N_(A n)(n))` for `n < t_(ℓ-1)` and `X' (A n) (N_(A n)(n) - N_(A n)(t_(ℓ-1)))` for
`t_(ℓ-1) ≤ n < t_(ℓ+1)`. For every `ρ` and versions of the densities as above, at every point, the two sums of
log-densities are the sums over the arms `c ≠ bestArm θ` and the first `N_c(t_(ℓ-1))` values of `X c`,
respectively the first `N_c(t_ℓ) - N_c(t_(ℓ-1))` values of `X' c`.

Difference with the paper's node: none in content; stacks indexed from `0`.

### `Incognita.Statements.P012.tilted_typical_values` (lem:typical)

From the Lean alone: `θ ∈ Θ`, a tilt `l0`, two instances `ρ 0`, `ρ 1` with the law of `θ` at `bestArm θ` and
finite divergences from `θ` and `l0`, and `εH > 0`. There is `pT : ℝ → ℝ` with limit `0` at `+∞` such that for
every grid, every learner batched on it, `ℓ ≥ 2`, `β > 0` and versions of the densities, the event `Tb` on
which, for both `i`, the first sum of log-densities is at most
`∑_(c ≠ bestArm θ) N_c(t_(ℓ-1)) (KL(θ_c, ρ_c) + εH) + K β` and the second at most
`∑_(c ≠ bestArm θ) (N_c(t_ℓ) - N_c(t_(ℓ-1))) (KL(l0_c, ρ_c) + εH) + K β` is in `σ(O_ℓ)`, and
`Q(Tbᶜ) ≤ pT β`.

Difference with the paper's node: none in content; `pT` depends on neither the grid nor the versions either.

### `Incognita.Statements.P012.last_batch_both_instances` (lem:fluct)

From the Lean alone: `Θ` satisfies `IsStructuredClass`, `g.ratio → x`, `1 < x`, `alg` is batched and
consistent at the batch ends on `Θ`, `θ ∈ Θ`, a real `c'` bounds `E_θ[N_b(t_ℓ)]` by `c' log t_ℓ` for `ℓ ≥ 1`
and `b ≠ bestArm θ`; `l` is confusing for `θ` with finite divergences `KL(θ_c, l_c)`; `l0` has laws on
`[0, 1]`, the law of `θ` at `bestArm θ`, and finite `KL(l0_c, θ_c)`, `KL(l0_c, l_c)`. Then `1` is at most the
`liminf` of `∑_c (E_θ[N_c(t_(ℓ-1))] KL(θ_c, l_c) + E_θ[N_c(t_ℓ) - N_c(t_(ℓ-1))] (KL(l0_c, θ_c) + KL(l0_c, l_c)))`
over `log t_(ℓ+1)`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.bhattacharyya_midpoint` (lem:midpoint)

From the Lean alone: `P`, `Q` laws on `[0, 1]` with `KL(P, Q) < ∞` and measurable densities `p`, `q` with
respect to `P + Q`; `Z = ∫ (p q)^(1/2) d(P + Q)` and `H` has the density `(p q)^(1/2) / Z`. Then
`Z = e^(-Ch_(1/2)(P, Q))`, `0 < Z ≤ 1`, `H` is a probability measure; `KL(H, P)` and `KL(H, Q)` are finite
with sum `2 Ch_(1/2)(P, Q)`; `KL(P, Q) = 2 KL(P, H) + 2 Ch_(1/2)(P, Q)`; `2 Ch_(1/2)(P, Q) ≤ KL(P, Q)`, with
equality iff `P = H`, iff `q = Z² p` for `(P + Q)`-almost every point where `p > 0`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.regret_limsup_bhattacharyya` (thm:fluct, the lower bound)

From the Lean alone: the setting of `last_batch_both_instances` without the bound on the counts nor the tilt;
`l` is confusing for `θ`, `l_b ≠ θ_b`, `l_c = θ_c` for `c ≠ b`, `KL(θ_b, l_b) < ∞`. Then
`x² Δ_b(θ) / (KL(θ_b, l_b) + 2 (x - 1) Ch_(1/2)(θ_b, l_b))` is at most the `limsup` of
`R_θ(t_ℓ) / log t_ℓ`, in `ℝ≥0∞`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv` (thm:fluct, the other claims)

From the Lean alone: `θ ∈ Θ`, `1 < x`, `l` and `b` as above. Then `b ≠ bestArm θ`;
`2 Ch_(1/2)(θ_b, l_b) ≤ KL(θ_b, l_b)`; equality holds iff the restriction of `l_b` to the set where the
density of `θ_b` with respect to `θ_b + l_b` is positive is a finite multiple of `θ_b`; and if `θ_b` and `l_b`
are mutually absolutely continuous, the inequality is strict and
`x Δ_b(θ) / KL(θ_b, l_b) < x² Δ_b(θ) / (KL(θ_b, l_b) + 2 (x - 1) Ch_(1/2)(θ_b, l_b))`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.bhattacharyya_bound_regimes` (thm:fluct, "Two regimes" after it)

From the Lean alone: `Θ` satisfying `IsStructuredClass`, `θ ∈ Θ`, `l` a confusing instance of `θ` in `Θ` with
`l b ≠ θ b`, `l c = θ c` for every `c ≠ b`, and `KL(θ_b, l_b) ≠ ∞`. Write
`B(x) = ofReal (x² Δ_b(θ)) / (KL(θ_b, l_b) + ofReal (2 (x - 1)) * Ch_(1/2)(θ_b, l_b))`. If
`2 Ch_(1/2)(θ_b, l_b) = KL(θ_b, l_b)`, then `B(x) = ofReal (x Δ_b(θ)) / KL(θ_b, l_b)` for every `x > 1`. In every case,
`B(x) / (ofReal (x Δ_b(θ)) / (2 Ch_(1/2)(θ_b, l_b)))` tends to `1` as the real `x` tends to infinity.

Difference with the paper's text: "about" is read as this equivalence (modelling decision 41).

### `Incognita.Statements.P012.twoInstance_bhattacharyya` (thm:fluct, "Two regimes" after it, (a), the class $\Theta_p$)

From the Lean alone: `1/2 < p < 1`, `Θ = {twoArmInstance 0, twoArmInstance p}`. The instance `twoArmInstance p` is
confusing for `twoArmInstance 0` in `Θ`; their laws on the arm `false` differ, those on the other arm are the same;
`KL(Ber(0), Ber(p)) ≠ ∞`, and `2 Ch_(1/2)(Ber(0), Ber(p)) = KL(Ber(0), Ber(p))`.

Difference with the paper's text: the truth is $\theta^\circ$, the only instance of $\Theta_p$ with a confusing one.
The reason given, a likelihood ratio constant under the truth, is the equality condition of
`two_mul_chernoffCoeff_half_le_klDiv`.

### `Incognita.Statements.P012.single_confusing_bound` (thm:fluct, "Interpretation" after it)

From the Lean alone: `Θ` satisfying `IsStructuredClass`, a grid with `g.ratio → x`, `1 ≤ x`, `alg` batched and
consistent at the batch ends on `Θ`, `θ ∈ Θ`, `l` a confusing instance of `θ` in `Θ` with `l b ≠ θ b`, `l c = θ c`
for every `c ≠ b`, and `KL(θ_b, l_b) ≠ ∞`. Then `ofReal (x Δ_b(θ)) / KL(θ_b, l_b)` is at most the `liminf` of
`ofReal (R_θ(t_ℓ) / log t_ℓ)`. If moreover `confusing Θ θ = {l}`, the same quotient is equal to
`ofReal x * structuredConstant Θ θ`.

Difference with the paper's text: the bounded quantity and the range `x ≥ 1` are made explicit (modelling
decision 43).

### `Incognita.Statements.P012.twoFull_constants` (cor:twofull, the class, the constants and (iii))

From the Lean alone: `0 < q < 1/2 < r < 1`, `Θ = {(Ber(1/2), Ber(q)), (Ber(1/2), Ber(r))}`,
`Bh = Ch_(1/2)(Ber(q), Ber(r))` and `Chs = sup_(s ∈ [0, 1]) Ch_s(Ber(q), Ber(r))`. Then `Θ` satisfies
`IsStructuredClass`, `structuredConstant Θ θ^q = (1/2 - q) / klBer q r`, `0 < 2 Bh < klBer q r`, the supremum
is attained, and `Bh ≤ Chs ≤ 2 Bh`.

Difference with the paper's node: the attainment is the "max" of Definition `def:qr`.

### `Incognita.Statements.P012.twoFull_regret_lower` (cor:twofull (i))

From the Lean alone: same class, a grid with `g.ratio → x`, `1 < x`, `alg` batched and consistent at the batch
ends on `Θ`. Then `x² (1/2 - q) / (klBer q r + 2 (x - 1) Bh)` is at most the `limsup` of the regret at
`(Ber(1/2), Ber(q))` over `log t_ℓ`, and it is strictly larger than `x · structuredConstant Θ θ^q`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.twoFull_feml` (cor:twofull (ii))

From the Lean alone: same class with orders of `Θ` and of the arms, `w = (0, 1 / Chs)` (arm `true` first),
`ε > 0`. Then `w` is covering, `g ↦ feml eΘ e w ε g` is in `InfoModel 0`, and on every grid with
`g.ratio → x`, `1 < x`, it is consistent at the batch ends on `Θ` and the `limsup` of its regret at
`(Ber(1/2), Ber(q))` over `log t_ℓ` is at most `(1 + ε) x (1/2 - q) / Chs`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.twoFull_batchEndConstant` (cor:twofull, the text after it)

From the Lean alone: `0 < q < 1/2 < r < 1`, `Θ = {twoArmInstance q, twoArmInstance r}`, `Bh` the Chernoff
coefficient at `1/2` of the two laws of the arm `false`, `Chs` its supremum over `s ∈ [0, 1]`. On every grid with
`g.ratio → x`, `1 < x`, `κ = batchEndConstant Θ g (twoArmInstance q)` satisfies
`ofReal (x² (1/2 - q)) / (klBer q r + ofReal (2 (x - 1)) * Bh) ≤ κ ≤ ofReal (x (1/2 - q)) / Chs` and
`ofReal x * structuredConstant Θ (twoArmInstance q) < κ`.

Difference with the paper's text: none in content.

### `Incognita.Statements.P012.twoFull_bounds_tendsto` (cor:twofull, the limits in the text after it)

From the Lean alone: `0 < q < 1/2 < r < 1`, `Bh` and `Chs` as in `twoFull_batchEndConstant`. As the real `x` tends to
infinity, `ofReal (x² (1/2 - q)) / (klBer q r + ofReal (2 (x - 1)) * Bh) / ofReal x` tends to
`ofReal (1/2 - q) / (2 Bh)`. For every `x > 0`, `ofReal (x (1/2 - q)) / Chs / ofReal x = ofReal (1/2 - q) / Chs`, and
the left side tends to the right one as `x` tends to infinity.

Difference with the paper's text: none in content; the equality for every `x > 0` is not printed in the paper.

### `Incognita.Statements.P012.twoBernoulli_batchEndConstant` (cor:twofull, the sentence of the abstract)

From the Lean alone: `θ` and `l` are in `bernoulliClass Bool` (two arms, Bernoulli laws with means in `(0, 1)`, a
unique arm with the largest mean) and `Θ = {θ, l}`. If `0 < structuredConstant Θ θ`, then on every grid with
`g.ratio → x`, `1 < x`, `ofReal x * structuredConstant Θ θ < batchEndConstant Θ g θ`.

Difference with the paper's text: none in content (modelling decision 42).

### `Incognita.Statements.P012.bsp_allocation_unique` (lem:bsp-alloc (i), (ii))

From the Lean alone: `Θ ⊆ bernoulliClass α`, at least two arms, `ε ∈ (0, 1)`, `σ = log(1 + ε/10) / log K`,
an arm `a`, a vector `v` with values in `(0, 1)`, `Δ` the infimum of `v a - v b` over `b ≠ a`, `Δ > 0`, and
`0 ≤ ρ < Δ/2`. Then the set of the `η ≥ 0` with `η a = 0` and `∑_{b ≠ a} η_b klBer(v_b, m_b(λ)) ≥ 1` for every
`λ ∈ Θ` with `bestArm λ ≠ a` and `|m_a(λ) - v_a| ≤ ρ` is non-empty, closed and convex; `BSP.allocation` is in
this set, minimises `∑_{b ≠ a} (η_b (v_a - v_b))^(1 + σ)` on it, and is the only element that does; it is `0`
if there is no such `λ`.

Difference with the paper's node: none in content (modelling decision 29).

### `Incognita.Statements.P012.bsp_allocation_cost` (lem:bsp-alloc (iii))

From the Lean alone: same `Θ`, `ε`, `σ`; `θ ∈ Θ` and `η` the allocation at the means of `θ`, its best arm and
`ρ = 0`. Then `structuredConstant Θ θ < ∞`; it is positive if `θ` has a confusing instance; the cost
`∑_{b ≠ bestArm θ} η_b gap θ b` is at most `K^(σ/(1+σ))` times it; and if `θ` has a confusing instance, the cost
is smaller than `(1 + ε/10)` times it. The inequalities are in `ℝ≥0∞`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.bsp_allocation_continuity` (lem:bsp-continuity)

From the Lean alone: same `Θ`, `ε`, `σ`; `θ ∈ Θ` regular in `Θ`, `a` its best arm, `m` its means, `Δ` the
infimum of `m a - m b` over `b ≠ a`, `η` the allocation at `(m, a, 0)`, `d₀` the minimum of `Δ/4`, of the
`m_b/2` and of the `(1 - m_b)/2`. Then `Δ > 0` and `d₀ > 0`. If `θ` has no confusing instance, some
`δ₀ ∈ (0, d₀)` is such that for every `v` within `δ₀` of `m` in each coordinate and every `ρ ∈ [0, δ₀]` there is
no localised alternative at `(v, a, ρ)` and the allocation is `0`. For every `γ ∈ (0, 1)`, some `δ₀ ∈ (0, d₀)`
is such that for `v ∈ (0, 1)^α` within `δ₀` of `m` and `ρ ∈ [0, δ₀]`, `∑_{b ≠ a} η_b klBer(v_b, m_b(λ)) ≥ 1 - γ`
in infimum over the localised alternatives `λ`. For every `δ₁ > 0`, some `δ₀ ∈ (0, d₀)` is such that for such
`v` and `ρ` with `|v_a - m_a| ≤ ρ/2`, the allocation at `(v, a, ρ)` is within `δ₁` of `η` at every `b ≠ a`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.empMean_deviation` (lem:hoeffding-stack)

From the Lean alone: `θ ∈ bernoulliClass α`, any algorithm, an arm `b`, `t ≥ 1`, reals `n₀ > 0` and `w > 0`.
Under `θ`, the probability that `b` is pulled at least `n₀` times in the rounds `< t` and that its empirical
mean over these rounds is at distance at least `w` from its mean is at most `(2 + 1/w²) exp(-2 w² n₀)`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.multi_arm_klBer_tail` (lem:multi-kl)

From the Lean alone: `θ ∈ bernoulliClass α`, any algorithm, `t ≥ 2`, `δ > 0`, `c ∈ (0, 1)`. Under `θ`, the
probability that the sum over the arms of the count times `klBer(empirical mean, mean)`, over the rounds
`< t`, is at least `δ` is at most
`(4K/c)^K (log t / log(1 + c) + 2)^K exp(-(1 - c)/(1 + c) δ)`.

Difference with the paper's node: none in content; the paper's `α` is `c`.

### `Incognita.Statements.P012.bsp_batch_bounds` (lem:bsp-service)

From the Lean alone: `Θ ⊆ bernoulliClass α`, an order of the arms, `ε ∈ (0, 1)`, any grid; let the actions of
a trajectory be those of `BSP.next` on its history, `ℓ ≥ 1` and `c` the leader at `t_ℓ`. Every `b ≠ c` has, in
the rounds `< t_{ℓ+1}`, at most the maximum of its count at `t_ℓ` and of its target at `t_{ℓ+1}`, and at most
`K + U_{ℓ+1}` pulls more than at `t_ℓ`. If `2K (K + U_{ℓ+1}) ≤ t_{ℓ+1} - t_ℓ`, then: `c` has at least
`(t_{ℓ+1} - t_ℓ)/2` pulls at `t_{ℓ+1}`, this number is at least `U_{ℓ+1}`, and `c` is well sampled there; if the
leader is not certified at `t_ℓ`, every arm has at least `K + U_{ℓ+1}` pulls at `t_{ℓ+1}` and is well sampled; if
it is certified, every `b ≠ c` has at `t_{ℓ+1}` at least its target at the round `⌈t_{ℓ+1}/2⌉`.

Difference with the paper's node: none in content (modelling decision 31).

### `Incognita.Statements.P012.bsp_grid_ranks` (lem:bsp-grid)

From the Lean alone: `ε ∈ (0, 1)`, a grid (any `K`) with `g.ratio → x`, `1 < x`, and `r = (1 + x)/2`. Then
`r > 1` and there is `ℓ₀ ≥ 3` such that for every `j ≥ ℓ₀`: `2K (K + U_j)` and `K + U_{j+1}` are at most
`t_j - t_{j-1}`; `r ≤ x_j ≤ 2x`; `(1 + ε/8) log t_{j+1} ≤ h_{j-1}`; `(1 - ε/20) log t_j ≤ log(t_j/2)` and
`(log t_j)^(3/4) / 2 ≤ (log(t_j/2))^(3/4)`; `⌈(log t_j)^(3/4)⌉ ≤ U_j`; `h_j ≤ (t_j - t_{j-1}) (log t_j)^(-1/2)`;
and `r^(j'-j) log t_j ≤ log t_{j'}` for every `j' ≥ j`.

Difference with the paper's node: none in content; the number of arms of the grid is arbitrary, as in
`summable_wrong_batches`.

### `Incognita.Statements.P012.bsp_wrong_leader_summable` (lem:bsp-leader)

From the Lean alone: `Θ ⊆ bernoulliClass α`, an order of the arms, `ε ∈ (0, 1)`, a grid with `g.ratio → x`,
`1 < x`, and `θ ∈ Θ`. The series over `j ≥ 0` of `(t_{j+2} - t_{j+1})` times the probability, under `bsp` and
`θ`, that the leader at `t_{j+1}` is not `bestArm θ` converges.

Difference with the paper's node: none; the paper's index is `j + 1`.

### `Incognita.Statements.P012.bsp_good_batches` (lem:bsp-good)

From the Lean alone: the setting of `bsp_wrong_leader_summable` with `θ` regular in `Θ`, `η` the allocation at
its means and `ρ = 0`, and a real `δ₁`: if `θ` has a confusing instance, `δ₁ > 0` and `δ₁ ≤ (ε/20) η_b` for
every `b ≠ bestArm θ` with `η_b > 0`; if it has none, `δ₁ = 0`. There is `ℓ₂ ≥ 3` such that the series over
`j ≥ ℓ₂` of `K + U_{j+1}` times the probability that the leader at `t_j` is `bestArm θ` and `BSP.IsGood` fails
there converges. `BSP.IsGood`: the leader is `bestArm θ`, it is certified, and the allocation of the batch is
at most `η_b + δ₁` at every other arm.

Difference with the paper's node: none.

### `Incognita.Statements.P012.bsp_count_decomposition` (lem:bsp-decomp)

From the Lean alone: `Θ`, `ε`, the grid, `θ`, `η` and `δ₁` as in `bsp_good_batches`, a trajectory whose actions
are those of `BSP.next`; `ℓ₃ ≥ 3`, `X ≥ 1` with `x_j ≤ X` for `j ≥ ℓ₃`, `L ≥ ℓ₃` and `b ≠ bestArm θ`. The number
of pulls of `b` in the rounds `< t_L` is at most `t_{ℓ₃}` plus
`K + max(⌈(log t_L)^(3/4)⌉, ⌈(1 + 3ε/4) X² (η_b + δ₁) log t_L⌉)`, plus the sum over `ℓ₃ ≤ j < L` of `K + U_{j+1}`
for the `j` at which the leader is `bestArm θ` and `BSP.IsGood` fails, plus the sum of `t_{j+1} - t_j` for the
`j` at which the leader is not `bestArm θ`.

Difference with the paper's node: `ℓ₃ ≥ 3` instead of `ℓ₃ ≥ ℓ₂` (modelling decision 32); the paper's case is
included, since `ℓ₂ ≥ 3`.

### `Incognita.Statements.P012.bsp_infoModel_zero` (thm:struct-upper, first claim)

From the Lean alone: `Θ ⊆ bernoulliClass α`, at least two arms, an order `e` of the arms, `ε ∈ (0, 1)`. On
every grid `bsp Θ e ε g` is a deterministic algorithm, and the family `g ↦ bsp Θ e ε g` is in `InfoModel 0`:
batched on every grid, with the same kernel at a round of batch `ℓ + 1` of two grids that share their first
`ℓ` ends.

Difference with the paper's node: none in content; the family has no parameter $x$.

### `Incognita.Statements.P012.bsp_isConsistent` (thm:struct-upper (i))

From the Lean alone: same `Θ`, `e`, `ε`; on every grid with `g.ratio → x`, `1 < x`, `bsp Θ e ε g` is
consistent at the batch ends of `g` on `Θ`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.bsp_limsup_regret` (thm:struct-upper (ii))

From the Lean alone: same setting, and `θ ∈ Θ` regular in `Θ`. The `limsup` in `ℝ≥0∞` of
`ofReal (R_θ(t_ℓ) / log t_ℓ)` under `bsp Θ e ε g` is at most `ofReal ((1 + ε) x²) * structuredConstant Θ θ`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.batchEndConstant_eq_of_regular` (thm:struct-upper, last claim)

From the Lean alone: `Θ ⊆ bernoulliClass α`, a grid with `g.ratio → x`, `1 < x`, `θ ∈ Θ` regular in `Θ` with
`boundaryConstant Θ θ = structuredConstant Θ θ`. Then the infimum of the `limsup` of the normalised regret at
`θ`, over the learners batched on `g` and consistent at its batch ends on `Θ`, is
`ofReal (x²) * structuredConstant Θ θ`.

Difference with the paper's node: none in content; $\varepsilon$ does not occur in the claim.

### `Incognita.Statements.P012.isRegularIn_of_affine_rescaling` (lem:affine-regular)

From the Lean alone: `θ ∈ Θ ⊆ bernoulliClass α`, `a` its best arm, `M` its largest mean, `γ` the function
`m' ↦ min(M / m'_a, (1 - M) / (1 - m'_a))` and `mt m' c = M + γ(m') (m'_c - m'_a)`. Then `M ∈ (0, 1)`; for every
`m'` with coordinates in `(0, 1)`, `γ(m') ∈ (0, 1]`, `mt m'` has its coordinates in `(0, 1)`, takes the value
`M` at `a`, keeps every strict inequality between two coordinates, and an arm strictly above all the others
for `m'` is so for `mt m'`. If, for every `λ ∈ Θ` whose best arm is not `a`, the Bernoulli instance of means
`mt (meanVec λ)` is in `Θ`, then `θ` is regular in `Θ`.

Difference with the paper's node: none in content (modelling decision 35).

### `Incognita.Statements.P012.linear_constants` (cor:linear, the class and the constants)

From the Lean alone: features `φ : α → ℝ^d` pairwise distinct, `D ⊆ ℝ^d` non-empty, open and convex with
`⟨φ_b, β⟩ ∈ (0, 1)` for all `b` and `β ∈ D`, and `Θ = linearClass φ D`, the instances of `bernoulliClass α`
whose means are `(⟨φ_b, β⟩)_b` for some `β ∈ D`. Then `Θ ⊆ bernoulliClass α`, `Θ` satisfies
`IsStructuredClass`, and `boundaryConstant Θ θ = structuredConstant Θ θ` for every `θ ∈ Θ`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.linear_regret_lower` (cor:linear (i))

From the Lean alone: same class, a grid with `g.ratio → x`, `1 < x`, `alg` batched and consistent at the
batch ends on `Θ`, `θ ∈ Θ`. Then `ofReal (x²) * structuredConstant Θ θ ≤ limsup_ℓ ofReal (R_θ(t_ℓ) / log t_ℓ)`;
and if `E_θ[N_b(t_ℓ)] = O(log t_ℓ)` for every `b ≠ bestArm θ`, the same with `liminf`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.linear_bsp` (cor:linear (ii))

From the Lean alone: same class, an order of the arms, `ε ∈ (0, 1)`. The family `g ↦ bsp Θ e ε g` is in
`InfoModel 0`; on every grid with `g.ratio → x`, `1 < x`, it is consistent at the batch ends on `Θ`, and at
every `θ ∈ Θ` regular in `Θ` the `limsup` of its normalised regret is at most
`ofReal ((1 + ε) x²) * structuredConstant Θ θ` and
`batchEndConstant Θ g θ = ofReal (x²) * structuredConstant Θ θ`.

Difference with the paper's node: none in content (modelling decision 34).

### `Incognita.Statements.P012.linear_isRegularIn` (cor:linear (iii))

From the Lean alone: same class. First, `θ ∈ Θ` with best arm `a` and largest mean `m⋆` is regular in `Θ` if,
for every `c ≠ a` such that some `v` in the closure of `{(⟨φ_b, β⟩)_b : β ∈ D}` has `v_a = m⋆` and `m⋆ ≤ v_c`,
there is `β ∈ D` with `⟨φ_a, β⟩ = m⋆ < ⟨φ_c, β⟩`. Second, if some `u ∈ ℝ^d` has `⟨φ_b, u⟩ = 1` for every `b`
and `D` is the set of all `β` with `⟨φ_b, β⟩ ∈ (0, 1)` for every `b`, every `θ ∈ Θ` is regular in `Θ`.

Difference with the paper's node: none in content; the closure is in $\mathbb R^{\mathcal A}$ (modelling decision 10).

### `Incognita.Statements.P012.linear_irregular_allocation` (cor:linear, the example after it, the allocation)

From the Lean alone: `q = 2/5`; `φ` sends the arm `true` to the first and `false` to the second vector of the
canonical basis of `ℝ²`; `D` is the interior of the convex hull of `(1/2, 1/2)`, `(3/10, 12/25)` and `(4/5, 1/10)`;
`Θ = linearClass φ D`; write `θ = twoArmInstance q`, the instance `(Ber(1/2), Ber(2/5))`. Then: `φ` is injective, `D` is
non-empty, open and convex, with inner products in `(0, 1)`; `θ ∈ Θ`, its best arm is `true`, it has no confusing
instance, `structuredConstant Θ θ = 0`, and `θ` is not regular in `Θ`; for every `δ > 0` some instance of `Θ` with
best arm `false` has its two means in `(1/2 - δ, 1/2)`; `localAlternatives Θ v true ρ` is not empty when `ρ > 0` and
`|v true - 1/2| ≤ ρ/2`; `1 / kl(2/5, 1/2) > 0`; and for every `σ > 0`, the allocation at the means of `θ`, the arm
`true` and `ρ = 0` is `0`, while at `(v n, true, ρ n)` its coordinate `false` tends to `1 / kl(2/5, 1/2)` for all
`v n → meanVec θ` and `ρ n → 0` with `ρ n > 0` and `|v n true - 1/2| ≤ ρ n / 2`.

Difference with the paper's text: the convergence is that of the map $\eta_\sigma$, not of the random
$\hat\eta_\ell$, which is in the next statement (modelling decision 38); the conditions of `def:linear` and the
value $0$ at $\rho=0$, implicit in the paper, are stated.

### `Incognita.Statements.P012.linear_irregular_bsp` (cor:linear, the example after it, the learner)

From the Lean alone: `q`, `φ`, `D`, `Θ` and `θ` as in `linear_irregular_allocation`, an order of the arms,
`ε ∈ (0, 1)`, a grid with `g.ratio → x`, `1 < x`, and the law of the trajectory of `bsp Θ e ε g` on the bandit `θ`.
Almost surely, for every large `ℓ` the leader at `t_ℓ` is `true` and is certified, and the coordinate `false` of
`batchAllocation` at `t_ℓ` tends to `1 / kl(2/5, 1/2)`. Moreover the `limsup` of `ofReal (R_θ(t_ℓ) / log t_ℓ)` is
strictly larger than `ofReal ((1 + ε) x²) * structuredConstant Θ θ`.

Difference with the paper's text: the mode of convergence (almost sure) and the certification of the leader for
large $\ell$, which the paper leaves implicit, are stated (modelling decision 38).

### `Incognita.Statements.P012.unimodal_constants` (cor:unimodal, the class and the constants)

From the Lean alone: a simple graph `G` on the arms and `Θ = unimodalClass G`. Then `Θ ⊆ bernoulliClass α`,
`Θ` satisfies `IsStructuredClass`, and every `θ ∈ Θ` is regular in `Θ` with
`boundaryConstant Θ θ = structuredConstant Θ θ`, equal to the sum over the neighbours `b` of `bestArm θ` in `G`
of `ofReal (gap θ b) / klBer (m_b(θ)) (max_c m_c(θ))`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.unimodal_regret_lower` (cor:unimodal (i))

From the Lean alone: `linear_regret_lower` with `Θ = unimodalClass G`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.unimodal_hy` (cor:unimodal (ii))

From the Lean alone: `Θ = unimodalClass G`. The family `g ↦ hy 1 2 g` is in `InfoModel 0`; on every grid with
`g.ratio → x`, `1 < x`, it is consistent at the batch ends on `Θ`, and for `θ ∈ Θ`
`ofReal (R_θ(t_ℓ) / log t_ℓ)` tends in `ℝ≥0∞` to `ofReal (x²)` times the sum over all `b ≠ bestArm θ` of
`ofReal (gap θ b) / klBer (m_b(θ)) (max_c m_c(θ))`.

Difference with the paper's node: none in content (modelling decision 23).

### `Incognita.Statements.P012.unimodal_bsp` (cor:unimodal (iii))

From the Lean alone: `linear_bsp` with `Θ = unimodalClass G` and without the hypothesis that `θ` is regular.

Difference with the paper's node: none in content (modelling decision 34).

### `Incognita.Statements.P012.unimodal_bsp_nonneighbour_count` (cor:unimodal, the text after it)

From the Lean alone: `Θ = unimodalClass G`, an order of the arms, `ε ∈ (0, 1)`, a grid with `g.ratio → x`, `1 < x`,
`θ ∈ Θ`, and an arm `b ≠ bestArm θ` not adjacent to `bestArm θ` in `G`. Under `bsp Θ e ε g` on `θ`, the expected number
of pulls of `b` in the first `t_ℓ` rounds, divided by `log t_ℓ`, tends to `0`.

Difference with the paper's text: none in content (modelling decision 40).

### `Incognita.Statements.P012.lipschitz_constants` (cor:lipschitz, the class and the constants)

From the Lean alone: a function `d` of two arms with `d b c = 0` iff `b = c`, symmetric and satisfying the
triangle inequality, `L > 0`, and `Θ = lipschitzClass d L`, the instances of `bernoulliClass α` with
`|m_b - m_c| ≤ L d(b, c)` for all `b`, `c`. Then `Θ ⊆ bernoulliClass α`, `Θ` satisfies `IsStructuredClass`, and
every `θ ∈ Θ` is regular in `Θ` with `boundaryConstant Θ θ = structuredConstant Θ θ`, equal to the infimum of
`∑_b η_b gap θ b` over the finite nonnegative weights `η` such that, for every arm `c ≠ bestArm θ`,
`∑_b η_b klBer (m_b(θ)) (max (m_b(θ)) (max_a m_a(θ) - L d(b, c))) ≥ 1`.

Difference with the paper's node: none in content (modelling decision 36).

### `Incognita.Statements.P012.lipschitz_regret_lower` (cor:lipschitz (i))

From the Lean alone: `linear_regret_lower` with `Θ = lipschitzClass d L`, `d` and `L` as above.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.lipschitz_hy` (cor:lipschitz (ii))

From the Lean alone: `unimodal_hy` with `Θ = lipschitzClass d L`, `d` and `L` as above; the sum of the limit is
over all the arms `b ≠ bestArm θ`.

Difference with the paper's node: none in content (modelling decision 23).

### `Incognita.Statements.P012.lipschitz_bsp` (cor:lipschitz (iii))

From the Lean alone: `unimodal_bsp` with `Θ = lipschitzClass d L`, `d` and `L` as above.

Difference with the paper's node: none in content (modelling decision 34).

### `Incognita.Statements.P012.order_hy` (cor:order, the constant and HY)

From the Lean alone: at least two arms, `Θ` satisfying `IsStructuredClass`. For every `θ ∈ Θ`, the sum over the
arms of positive gap of `ofReal (gap θ b) / dInf unitLaws (θ b) (max_c mean_c(θ))` is in `(0, ∞)`. The family
`g ↦ hy 1 2 g` is in `InfoModel 0`; on every grid with `g.ratio → x`, `1 ≤ x`, it is consistent at the batch
ends on `Θ`, and for `θ ∈ Θ`, `ofReal (R_θ(t_ℓ) / log t_ℓ)` tends in `ℝ≥0∞` to `ofReal (x²)` times this sum.

Difference with the paper's node: none in content.

### `Incognita.Statements.P012.order_batchEndConstant` (cor:order, the two displays)

From the Lean alone: `Θ` satisfying `IsStructuredClass`, a grid with `g.ratio → x`, `1 ≤ x`, `θ ∈ Θ`. In `ℝ≥0∞`,
`ofReal (x²) * boundaryConstant Θ θ ≤ twoLevelConstant Θ x θ ≤ batchEndConstant Θ g θ ≤
ofReal (x²) * allLawsConstant θ`; and if `0 < boundaryConstant Θ θ`, then
`boundaryConstant Θ θ ≤ batchEndConstant Θ g θ / ofReal (x²) ≤ allLawsConstant θ`.

Difference with the paper's node: none in content (modelling decision 37).

### `Incognita.Statements.P012.order_classes` (cor:order, the four classes)

From the Lean alone: at least two arms. `boundaryConstant Θ θ = structuredConstant Θ θ` and
`0 < structuredConstant Θ θ` in each of these cases: `Θ = bernoulliClass α` and `θ ∈ Θ`; `Θ = unimodalClass G`
for a simple graph `G` and `θ ∈ Θ`; `Θ = lipschitzClass d L` for `d` and `L` as in `lipschitz_constants` and
`θ ∈ Θ`; `Θ = linearClass φ D` for `φ` and `D` as in `linear_constants` and `θ ∈ Θ` with a confusing instance.

Difference with the paper's node: none in content.

## Open problems

None so far.
