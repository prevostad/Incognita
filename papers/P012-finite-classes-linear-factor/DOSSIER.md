# Dossier of P012-finite-classes-linear-factor, version 3

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

## Roadmap correspondence

- Items served (`directions` of META.toml): **C4** (candidate direction of BatchedBandits, from
  P000v5 `oq:structured`, rated interest high): "Is $x^2C(\theta)$ the optimal first-order constant of
  the regret at the ends of the batches, on every grid with $x_\ell\to x$", in two parts, (i) a lower
  bound $\limsup_\ell \mathrm{Reg}(t_\ell)/\log t_\ell\ge x^2C(\theta)$ for every consistent batched
  learner on a structured set of instances in the sense of CMP17, and (ii) a learner of $\mathcal M_0$
  attaining $x^2C(\theta)$.
- How the paper serves it: it answers C4(i) **negatively** for every finite class of instances with
  rewards in $[0,1]$ and unique optimal arms (a structured problem in the sense of CMP17, §4: a known
  set of instances, $\Theta$ finite): `thm:main`(iii) shows that $x^2C(\theta)$ is not a lower bound as
  soon as $x>(1+\varepsilon)c_w(\theta)/C(\theta)$, and `cor:two`(iii) shows it for **every** $x>1$ on
  the two-instance class $\Theta_p$. It replaces the conjectured constant by the correct order for
  finite classes: between $xC(\theta)$ (`prop:lower`, every class, every grid) and
  $(1+\varepsilon)xc_w(\theta)$ (`thm:upper`, a learner of $\mathcal M_0$ that does not know $x$), with
  equality $xC(\theta)$ on $\Theta_p$ for every $x\ge1$ (`cor:two`).
- On the infinite side (research round 1, 2026-12-20; the owner's answer of 2026-12-19 places the
  interest of C4 there): C4(i) is answered **positively** for every class with alternatives at the
  boundary (`def:boundary`, `thm:boundary`: $\limsup\ge x^2C_\partial(\theta)$ for every learner
  consistent on the class, $x>1$), with $C_\partial=C$ under the path condition `lem:path`. This
  covers Bernoulli bandits (`cor:bernoulli`, where C4(ii) also holds: HY of P000 attains
  $x^2C(\theta)$ for every $x\ge1$, so C4 is fully answered there) and linear bandits with Bernoulli
  rewards and distinct features (`cor:linear`; in round 1 a lower bound only, the matching upper bound at
  regular instances came in research round 3). Finite classes have no alternative
  at the boundary (`lem:boundary`(ii)): the dichotomy the owner conjectured is a theorem, and the
  property that decides it is the existence of alternatives at the boundary (approached from both
  sides by instances of the class).
- Research round 2 (2026-12-20, answer to draft-judge judgement 2):
  - unimodal and Lipschitz Bernoulli bandits satisfy $C_\partial=C$ (`cor:unimodal`, `cor:lipschitz`;
    the constants are those of CP14 Theorem 4.1 and MCP14 Theorem 1), so C4(i) holds there too;
  - `cor:order`: for every class, the optimal batch-end constant lies between $C_x(\theta)\ge
    x^2C_\partial(\theta)$ and $x^2C_{\mathcal P}(\theta)$ (HY of P000, which ignores the class): on
    linear, unimodal and Lipschitz bandits the dependence on $x$ is exactly quadratic (the constant
    $x^2C$ itself was then open there; research round 3 determined it, below);
  - `thm:twolevel`: a two-level program $C_x(\theta)$ (boundary alternatives at level $x^2$, other
    confusing instances at level $x$), a lower bound for every class with logarithmic counts; it covers
    infinite $\Lambda(\theta)$ and the mixed case of `oq:mixed` (lower side);
  - `thm:fluct`, `cor:twofull`: on the class $\Theta_{q,r}$ of two Bernoulli instances with full support,
    the constant at $\theta^q$ is strictly above $xC(\theta^q)$ for every $x>1$. In general, when a confusing
    instance $\lambda$ of $\theta$ differs from it on one arm $b$ only, with $\theta_b$ and $\lambda_b$ mutually
    absolutely continuous and $\mathrm{KL}(\theta_b,\lambda_b)<\infty$, the constant is strictly above
    $x\Delta_b(\theta)/\mathrm{KL}(\theta_b,\lambda_b)$, which is $xC(\theta)$ if $\lambda$ is the only confusing
    instance and can be smaller otherwise; full support is not enough (Sanity checks); this answers the main question of the former `oq:finite` negatively
    (the constant of a finite class is not $xC$ in general; Chernoff-type coefficients enter).
- Research round 3 (2026-12-21, answer to draft-judge judgement 3):
  - **C4(ii) solved up to $(1+\varepsilon)$ for every $x>1$ on structured Bernoulli classes**
    (`def:regular`, `def:bsp`, `thm:struct-upper`): the deterministic learner $\texttt{BSP}(\varepsilon)\in\mathcal M_0$
    (which knows neither the grid nor $x$) is consistent at the batch ends on every class
    $\Theta\subseteq\Theta_{\mathrm B}$ for every $x\in(1,\infty)$, and achieves
    $\limsup_\ell R_\theta(t_\ell)/\log t_\ell\le(1+\varepsilon)x^2 C(\theta)$ at every regular
    instance $\theta\in\Theta$. (It assumes no uniqueness of the LP minimiser, but this is not new:
    VPG24 select an allocation, continuous on the instances of their Assumption 1, by a strictly convex
    objective, and DSK20 need none; what is
    new is the batched learner of $\mathcal M_0$, see Closest known.)
  - **Exact optimal constants determined on all three classical structured classes** (`lem:affine-regular`,
    updated `cor:unimodal`, `cor:lipschitz`, `cor:linear`):
    $\kappa(\theta)=x^2 C(\theta)$ for every $x>1$ on unimodal Bernoulli bandits $\Theta_{\mathrm U}(G)$
    (every instance), Lipschitz Bernoulli bandits $\Theta_{\mathrm{Lip}}(\mathrm{dist},L_{\mathrm{Lip}})$
    (every instance), and regular linear Bernoulli bandits $\Theta_{\mathrm{lin}}$ (every instance when
    the features include an intercept on the maximal domain).
- What C4 asks that the paper does not give (declared in the Scope remarks and in the Conclusion):
  removing the fixed margin $\varepsilon>0$ in $\texttt{BSP}(\varepsilon)$ and covering $x=1$
  simultaneously with $x>1$ in a single structured learner of $\mathcal M_0$, as well as extending
  $\texttt{BSP}(\varepsilon)$ beyond Bernoulli laws to general laws on $[0,1]$ or unbounded exponential
  families (`oq:boundary`); whether $C_x$ is attained when $0<C_\partial<C$ (`oq:mixed`); the exact
  constant of a finite class with full support (`oq:finite`: bracketed in general, even at $\theta^q$ on
  the class $\Theta_{q,r}$ of two Bernoulli instances); removing the margin $\varepsilon$ on $\Theta_p$ (`oq:margin`).
- Acceptance criteria of the roadmap, one by one:
  1. information model, class, criterion stated in the main result: `thm:main` (lower bound: every
     batched learner on the grid, i.e. $\mathcal M_\infty$; upper bound: $\mathcal M_0$; class: a finite
     $\Theta\subseteq\mathcal P$ with unique optimal arms; criterion: regret at the batch ends,
     $\liminf$ for the lower bound, $\limsup$ for the upper bound). Met. `thm:boundary`: every learner
     batched on the grid ($\mathcal M_\infty$), any $\Theta\subseteq\mathcal P$ with unique optimal arms,
     $x>1$, regret at the batch ends ($\limsup$; $\liminf$ under logarithmic counts). `thm:struct-upper`:
     $\mathcal M_0$, every $\Theta\subseteq\Theta_{\mathrm B}$, $x>1$, regret at the batch ends ($\limsup$,
     consistent on $\Theta$, matching $\kappa(\theta)=x^2C(\theta)$ at regular instances with $C_\partial=C$).
     `cor:bernoulli`: upper bound in $\mathcal M_0$ (HY of P000), every $x\ge1$. Met.
  2. closest known results and KNOWN entries: below; KNOWN.md has no entry (all sections "None yet").
     Met.
  3. one grid and one instance satisfying all hypotheses, the cases $x=1$, $K=2$, Bernoulli: Examples
     `ex:instance` and `ex:unimodal` (Section 6) and "Degenerate cases"; below. Met.
  4. lower bound with explicit class of learners: `prop:lower` and `thm:main`(i): every learner
     batched on the grid (it may know the whole grid), consistent at the batch ends on $\Theta$
     (`def:consistent`). Met.
  5. upper bound with the algorithm by its formula: `def:mle`, `def:feml`, Algorithm 1 (parameters
     $w,\varepsilon$; tie rules: first arm in a fixed order for forced pulls, first maximiser in a fixed
     order of $\Theta$ for the likelihood; initialisation: round robin in batch 1); membership in
     $\mathcal M_0$ proved in Step 1 of the proof of `thm:upper`, and `def:bsp`, Algorithm 2
     (parameter $\varepsilon\in(0,1)$, $\sigma=\log(1+\varepsilon/10)/\log K$; tie rules; initialisation:
     round robin in batch 1; membership in $\mathcal M_0$ proved in Step 1 of `thm:struct-upper`). Met.
  6. first-order constants explicit; second-order existential: said in "Constants and scope". Met.
  7. "optimal" never defined; optimality is a corollary pairing lower and upper bounds in one class
     (`cor:bernoulli`, `cor:unimodal`, `cor:lipschitz`, `cor:linear`, `cor:two`). Met.
  8. not a "not important on its own" result: resolves C4 negatively on finite classes and positively
     (exact optimal constant $x^2C(\theta)$ for every $x>1$) on unimodal, Lipschitz and regular linear
     Bernoulli bandits.
- Conventions of the roadmap changed: none. The class of instances is a subset $\Theta$ of
  $\mathcal P$ (the roadmap's $\mathcal P$, rewards in $[0,1]$, $m^\star<1$), and consistency at the
  batch ends is required on $\Theta$ instead of $\mathcal P$ (P006 `def:consistent` is stated for a
  subset $E\subseteq\mathcal P$, so this is P006's definition with $E=\Theta$). The criterion is the
  regret at the batch ends, as C4 asks.

## Closest known

- KNOWN.md of BatchedBandits: no entry (every section reads "None yet"). Nothing to derive from.
- Roadmap "What is known", [Lean] item 2 (grids with $x_\ell\to x$: $x^2/K_a$ for every consistent
  learner, attained by HY): this is the class $\mathcal P$. Attempt to derive `thm:main` from it:
  impossible, it concerns consistency on all of $\mathcal P$; a learner consistent only on a finite
  $\Theta\subset\mathcal P$ is not constrained by it, and `cor:contrast` shows the two classes give
  different constants at the same instance ($x^2/\log 2$ versus $(1+\varepsilon)x/\log4$ for the count
  of the second arm of $\theta^\circ$ with $p=3/4$).
- [INC-P000, Theorem 4.1 = `thm:lower`] (library, v6): the same statement as above, with the
  one-batch lemma `lem:onebatch` ($\liminf\mathbb E N_a(t_\ell)/\log t_{\ell+1}\ge1/K_{\inf}$) for
  $\mathcal P$. Our `prop:lower` is the structured analogue of `lem:onebatch`, with the same
  observation vector $O_\ell$ (credited in the appendix "Sources of the techniques"). Deriving `prop:lower` from `lem:onebatch`:
  not possible, `lem:onebatch` uses alternatives in $\mathcal P$ (any law of larger mean), ours
  must stay in $\Theta$; the proof technique is the same and is credited.
- [INC-P000, Theorem 4.1(ii)] against `thm:boundary`, `cor:bernoulli`(i), `cor:linear`. Attempt to
  derive them: P000's bound assumes consistency on all of $\mathcal P$, a stronger hypothesis than
  consistency on $\Theta$; a learner consistent only on Bernoulli (or linear) instances is not
  constrained by it. P000's proof, run with its boundary tilt (which for a Bernoulli arm is again
  Bernoulli), would give `cor:bernoulli`(i) for the unstructured Bernoulli class; it does not give
  structured classes (linear), where the alternative must change several arms inside the class and
  keep the law of the optimal arm. Our proof replaces the one-arm tilt by a tilt of the whole
  instance towards $\lambda^0$, the tightness hypothesis by logarithmic counts and Markov, and the
  Hoeffding bound on bounded log-likelihood ratios by the strong law along reward stacks (finite
  divergences suffice). Credited in Appendix "Sources of the techniques".
- [INC-P000, Theorem 7.1(b),(c)]: HY attains $x^2\sum\Delta/K_{\inf}$ on $\mathcal P$; with
  $K_{\inf}(\mathrm{Ber}(p),m)=\mathrm{kl}(p,m)$ (`lem:kinf-ber`) this is $x^2C(\theta)$ on
  $\Theta_{\mathrm B}$. Used as is for `cor:bernoulli`(iii).
- [INC-P000, Section 5, definition of HY, items (4)-(7)] (re-read 2026-12-21, revision round 2, SC2.1):
  BSP takes from HY the well-sampled set and its reference arm, the verdict threshold
  $\approx x_{\ell-1}^2\log t_\ell$, the net $K-1+U_{\ell+1}$ on ambiguity, and the paced targets
  $K-1+\min(U_{\ell+1},\lceil(1+\omega_\ell)x_\ell^2\log t/\widehat K_\ell(c)\rceil)$ with the rule "first arm
  below its target, else the leader". New in BSP: the structured allocation $\hat\eta_{\ell,b}$ in place
  of $1/\widehat K_\ell(c)$, the floor $(\log t)^{3/4}$, and the GLR test against the whole class.
- [RJX24, Definition 5.1, Theorems 5.2 and 5.4] (added to the bibliography and read in revision round 1,
  2026-12-21): batched linear bandits; the learner chooses the size of each batch from the data and the
  horizon; E$^4$ attains the sequential structured constant with three batches in expectation (Thm 5.4),
  and no asymptotically optimal learner uses fewer on some instances (Thm 5.2). Now cited in the related
  work and Table 1. Deriving `thm:struct-upper` or `thm:boundary` from it: impossible, a chosen grid lets
  the learner end its exploration batch before committing, so the factor $x$ never arises; under an
  imposed grid with $x>1$, `thm:boundary` shows that $x^2C$ is unavoidable.
- [DSK20, Algorithm 1 and (15)] (read 2026-12-21): the explore/exploit test of a sequential structured
  learner by a generalised likelihood ratio against the instances with another best arm, credited by
  the authors to OSSB. BSP's certification (V1) is this test, against the whole class, with the leader
  restricted to the well-sampled set of HY. Deriving `thm:struct-upper` from DSK20: impossible, DSK20 is
  sequential (the test is run at every round, with the threshold $\approx\log t$ of the current round);
  under imposed batches the threshold must anticipate the next batch end ($x_{\ell-1}^2\log t_\ell$) and
  a wrong exploitation costs a whole batch.
- [VPG24, Section 6, (19)-(20), Proposition 4; Section 5.1, Proposition 3] (read 2026-12-21, numbering of
  arXiv v3): because the minimisers of the structured LP need not be unique nor depend
  continuously on the instance (they state upper semicontinuity for Lipschitz Bernoulli bandits, Example 4
  (Continued); it fails for other classes, Sanity checks), they select a
  unique allocation, continuous on the instances of their Assumption 1, by a strictly convex (quadratic) objective over the
  nearly optimal allocations. `lem:bsp-alloc` and `lem:bsp-continuity` use the same idea with a
  homogeneous $\ell_{1+\sigma}$ objective over all feasible allocations; the paper no longer presents the
  absence of an LP-uniqueness assumption as an advance (SC1.2).
- Azize and Basu (arXiv:2505.05613, seen in a search result only): Bernoulli bandits under global
  differential privacy, upper bounds within a factor $\alpha$ (the ratio of geometrically increasing
  batch sizes chosen by the algorithm); privacy, chosen batches; not related to imposed grids.
- [CMP17, Theorem 1]: sequential structured lower bound $C(\theta)$. Deriving `prop:lower`: on the
  sequential grid it gives our (ii) with $x=1$; for $x>1$ it gives only $C(\theta)\log t_\ell$ at
  $t_\ell$, a factor $x$ below ours, because it does not use that the actions of batch $\ell+1$ are
  decided at $t_\ell$. Deriving the upper bound: CMP17's OSSB is sequential (it reacts at every round)
  and its analysis assumes continuity and Bernoulli/Gaussian observations; it is not batched.
- [CMP17, Algorithm 1, OSSB]: forced exploration then certainty equivalence. Our learner is in this
  family (credited), with two changes that the batched setting forces: the exploration level
  $(\log t)^2/\log t_\ell$ instead of $c(x,\hat\theta)(1+\gamma)\log t$, and an allocation covering
  every ordered pair with Chernoff coefficients instead of the solution of the KL linear program at
  the estimate. The same family is older on finite classes: [ATA89, §IV-B] (below).
- [QW26]: adversarial batch ends, orders of magnitude in $\alpha=\max_j b_j/t_{j-1}$, unstructured
  $K$-armed bandits; no first-order constant, no structured class.
- [JTXHXG21], [PRCS16], [GHRZ19]: chosen grids; do not apply.
- [KO21b]: Thompson sampling with batches imposed by the environment, ratio limit 1; not structured.
- P006 (setting), P011 (all rounds, $\mathcal P$): no overlap with structured classes.
- Sequential finite-parameter bandits, named by the draft-judge as the closest sequential setting for
  finite classes ($x=1$). Lattimore–Munos arXiv:1411.2919 (abstract read, 2026-12-20): finite-armed
  structured bandits where the mean of an arm may depend on the others, an algorithm with bounded
  regret in some cases and near-matching problem-dependent lower bounds. Not in the bibliography, so the
  citation was dropped in revision round 1 (SC1.3); for the case $C(\theta)=0$ the related work cites
  [ATA89, Theorem 4.2] (version 2). Panaganti et al. arXiv:2003.01328: not read, not cited; sequential (no batches).
- [CP14, Theorem 4.1], [MCP14, Theorem 1] (notes in `literature/notes/`): sequential constants of
  unimodal and Lipschitz bandits. Deriving `cor:unimodal`, `cor:lipschitz` from them: impossible, they
  are sequential; our corollaries show that their alternatives are alternatives at the boundary, multiply
  the constants by $x^2$, and prove the matching batched upper bound via `thm:struct-upper` ($\texttt{BSP}(\varepsilon)\in\mathcal M_0$;
  it does not need MCP14's LP-uniqueness assumption, by the selection device of VPG24). Their algorithms
  OSUB and OSLB are sequential.
- [MCP14, Theorem 2 and Appendix B] (Appendix B read 2026-12-21): multi-arm KL concentration inequality
  for predictable Bernoulli sampling rules, proved by peeling over the counts with an exponential
  martingale, in a one-sided form (lower deviations). `lem:multi-kl` uses the same method in a two-sided
  form, which the certification step of `lem:bsp-leader` needs; the paper now says so (SC1.18).
- [L83, Theorem 3] (read in `literature/index.md`): three-stage hypothesis tests with adaptive stage
  sizes; cited in related work and `oq:finite` for comparison with imposed batch schedules.
- [ATA89, Theorems 3.1 and 4.2, Lemma 3.1, §IV-B] (read for version 2): the closest sequential work for
  finite classes. Finite state space, laws of a control mutually absolutely continuous, unique best
  control. Theorem 3.1 is the lower bound with the constant $C(\theta)$ (its min–max form is the linear
  program by homogeneity); Theorem 4.2 attains it, with bounded loss when no instance is confusing. The
  scheme identifies the instance, plays its optimal arm or explores in the optimal proportions, with
  forced pulls. Deriving `thm:main` from it: impossible, it observes every reward at once. At $x=1$ it gives
  the lower bound of `thm:main`(i) for its classes, at every horizon.
- [Tsi88, §2] and [NAV13, Theorem 1, (9)] (read for version 2): the allocation of observations that
  maximises, over the pairs of hypotheses, the smallest Chernoff exponent, each pair with its own $s$. This is
  the problem behind `def:covering`; ours keeps only the pairs with different optimal arms and has a regret as
  cost. Deriving `thm:upper` from them: impossible, the number of observations is fixed and there is no regret.
- [Bal26, Theorem 5.1] (read for version 2; arXiv preprint of 2026-10-30, seven weeks before version 1): the
  martingale of `lem:mle`, for any sampling rule; `lem:mle` follows by Markov's inequality, except for the
  arms with an infinite coefficient. [KK21, (7)]: the same for one arm of an exponential family. [Hay09,
  (27)–(28)]: the moment bounded by $n$ times the largest one-round value over the inputs.
- Finite classes with full support (`thm:fluct`): the change of measure towards the normalised
  geometric mean of two laws is the classical device behind the Chernoff/Bhattacharyya exponents of
  testing two hypotheses with a fixed sample (Chernoff 1952, Bhattacharyya 1943, Cover–Thomas §11.9:
  entries Che52, Bha43, CT06 added on 2026-12-21 with checked metadata, but their texts were not
  reachable, so the paper cites them as "see also"). The identity of `lem:midpoint` is [vEH14, Theorem 30 and
  (53)] at the order $\frac12$. Version 1 said that no earlier use of this change of measure in a bandit lower
  bound was found; this was wrong. The earliest use found is [KCG14, Theorem 2 and Remark 16] (COLT 2014), then
  [KCG16, Theorem 12, (17), App. G.1] (named by the scope referee, SC1.1 of version 2; the audit does not discuss
  it): the exponent of the error of identifying the better of two arms, fixed budget, uniform sampling, is at most
  the infimum of half the sum of the divergences from an alternative to the laws of the two arms; in an exponential
  family it is approached at the common law of natural parameter $(\theta_1+\theta_2)/2$, which is the normalised
  geometric mean, and the value is $\mathrm{Ch}_{1/2}$ by [vEH14, (53)]. Deriving `thm:fluct` from it: impossible. The two
  laws are those of two arms of one instance, not of one arm under two instances; one instance is compared, not both;
  there are no batches and no regret. Later, [Bal26, Theorem 7.1, Propositions 7.3–7.4] uses the midpoint for the
  histories of two bandit instances. [Bal26, Proposition A.12(ii)] even draws a first-order regret constant,
  $4/\Delta$, from the Bhattacharyya distance, for two unit-variance Gaussian arms explored in turn by a design
  fixed in advance (the source credits the constant to Garivier, Lattimore and Kaufmann); the attribution
  audit did not mention it. Deriving `thm:fluct` from it: impossible, `thm:fluct` is about adaptive learners
  under imposed batches, and only the last batch counts by $2\mathrm{Ch}_{1/2}$. [NAV13, App. A.1, (38)–(45)]
  compares one tilted law with both hypotheses, for a fixed number of observations, as `lem:fluct` does. Deriving `thm:fluct` from
  `prop:lower`: impossible, `prop:lower` counts every sample by its divergence and gives only
  $x\Delta_b/D$.
- Literature beyond the library: no paper found that studies structured or finite-class bandits
  under imposed batch ends with a first-order constant (Searches below). The nearest structured
  batched work is RJX24 (above), with a learner-chosen grid.

## Sanity checks

- $x=1$: `thm:main` gives $C(\theta)\le\liminf\le\limsup\le(1+\varepsilon)c_w(\theta)$; on
  $\Theta_p$, $C$ and $(1+\varepsilon)C$, consistent with the sequential structured bound (CMP17).
- $K=2$, Bernoulli rewards: $\Theta_p$ is such a class (Bernoulli laws of parameters $1/2$, $0$,
  $p$). $C(\theta^\circ)=1/(2\log\frac1{1-p})$ checked in the proof of `cor:two`.
- Against the bounds $1/K_a$ and $x^2/K_a$ of the roadmap (class $\mathcal P$): at $\theta^\circ$,
  $K_2=K_{\inf}(\mathrm{Ber}(0),1/2)=\log 2$ (computed in the proof of `cor:contrast`), so the
  $\mathcal P$-constant for the count is $x^2/\log2$; the $\Theta_p$-constant is $x/\log\frac1{1-p}$,
  smaller for every $x>1$ since $\log\frac1{1-p}>\log2$ for $p>1/2$. No contradiction: consistency on
  $\Theta_p$ is weaker than on $\mathcal P$ (`cor:contrast`).
- $C(\theta)=0$ ($\Lambda(\theta)=\emptyset$, e.g. $\theta^p$): the regret of FEML is
  $o(\log t_\ell)$; the simulations give an expected regret below 1.4 at $\theta^p$ (closed form).
- $C(\theta)=\infty$: possible only if some $\lambda\in\Lambda(\theta)$ has $\mathrm{KL}(\theta_b,\lambda_b)=0$
  for every $b$, i.e. $\lambda=\theta$ on every arm, impossible since $a^\star(\lambda)\ne a^\star(\theta)$.
  So for $\Theta\subseteq\mathcal P$ with unique optimal arms $C(\theta)<\infty$ whenever $\Lambda(\theta)$
  is finite; `lem:chernoff`(iv) also gives $C\le c_w<\infty$ for finite classes.
- Ties: the optimal arm is unique by `ass:class`; ties in the likelihood are broken by the order of
  $\Theta$; the proof of `lem:wrong` bounds $\{\mathrm{Lik}(\lambda)\ge\mathrm{Lik}(\theta)\}$, so ties
  count as errors.
- Infinite divergences: $\mathrm{KL}(\lambda_2,\theta_2)=\infty$ in $\Theta_p$ (Bernoulli($p$) is not
  absolutely continuous w.r.t. the Dirac at 0); the Chernoff coefficient $\mathrm{Ch}_0$ handles it
  (finite, $=\log\frac1{1-p}$). The conventions $0\cdot\infty=0$, $-\log 0=\infty$ are declared, and
  `lem:mle` treats $\mathrm{Ch}_s=\infty$ separately.
- Consistency with every [Lean] entry of KNOWN.md: KNOWN.md has none. With the roadmap's [Lean]
  items (class $\mathcal P$): consistent (above).
- The explicit example: Example `ex:instance`, Section 6: $p=3/4$, $t_\ell=\lceil4^{x^{\ell-1}}\rceil$,
  $x\ge1.25$; every hypothesis checked there.
- `thm:boundary` against `thm:main` on a finite class: $C_\partial=0$ (`lem:boundary`(ii)), so the
  $x^2$ bound is vacuous there, consistent with the upper bound linear in $x$. Against P000 on
  Bernoulli instances: $x^2C_\partial=x^2\sum\Delta_b/\mathrm{kl}(m_b,m^\star)$, the constant of P000
  for those instances; consistent (P000's lower bound needs more, its upper bound gives the same).
- $x=1$ on $\Theta_{\mathrm B}$: `cor:bernoulli`(ii) gives $C(\theta)$ from `prop:lower`(i) (each
  alternative separately, then $s\to0$), the sequential Lai–Robbins constant for Bernoulli arms.
- $K=2$ linear class: the corollary needs no tie-breaking ($U$ is an empty union); $d=1$ with
  $K\ge2$: $\Lambda(\theta)$ is empty (the hyperplane $H$ is a point), $C=C_\partial=0$.
- Canonical features, $\mathcal B=(0,1)^K$: $\Theta_{\mathrm{lin}}=\Theta_{\mathrm B}$, and
  `cor:linear` agrees with `cor:bernoulli`(i).
- $C_\partial\le C$ always (`lem:boundary`(i)), so `thm:boundary` never contradicts the sequential
  bound times $x^2$.
- `thm:fluct` against the existing bounds (checked by an independent agent): on $\Theta_p$,
  $\theta^\circ_2=\mathrm{Ber}(0)$, $\lambda_2=\mathrm{Ber}(p)$, $2\mathrm{Ch}_{1/2}=D=\log\frac1{1-p}$, so the bound is
  $x\Delta/D=xC$, matching `cor:two`; against `thm:main`(ii), $x\,C^\star\le D+2(x-1)\mathrm{Ch}_{1/2}$ since
  $C^\star\le2\mathrm{Ch}_{1/2}\le D$, so the lower bound stays below FEML's; against `cor:order`,
  $D\ge K_{\inf}(\theta_b,m^\star)$, so it stays below $x^2C_{\mathcal P}$. At $x\to1$ it tends to $\Delta/D$, the
  sequential value.
- `cor:twofull` numbers recomputed: $q=1/4$, $r=3/4$, $x=2$: $D=\frac12\log3=0.5493$,
  $B=C^\star=\log(2/\sqrt3)=0.1438$, lower bound $1.195$, $xC=0.910$, FEML $3.476(1+\varepsilon)$, $x^2C=1.82$.
- The strict inequality needs its conditions (erratum E2; in each case the first arm has the same law under all
  the instances, and every number was recomputed for version 3):
  - a confusing instance: at $\theta^r$ in $\Theta_{q,r}$, $\Lambda(\theta^r)=\emptyset$, and the constant is
    $0=xC(\theta^r)$ by `thm:main`(ii);
  - mutual absolute continuity, not only full support: first arm of mean $0.6$, second arm uniform $U$ on
    $[0,1]$ under $\theta$ and $\frac12U+\frac12\delta_1$ under $\lambda$. Then $2\mathrm{Ch}_{1/2}=\mathrm{KL}=\log2$,
    $(0,1/\log2)$ is covering, and the constant at $\theta$ is exactly $xC(\theta)=0.1x/\log2$;
  - $C(\theta)=\Delta_b(\theta)/\mathrm{KL}(\theta_b,\lambda_b)$ for the $\lambda$ of `thm:fluct`: for the three Bernoulli instances of means
    $(\frac12,\frac14,\frac14)$, $(\frac12,\frac34,\frac14)$, $(\frac12,\frac14,\frac34)$, the bound of `thm:fluct` at the first
    one is at most $0.869x$, below $xC(\theta)=0.910x$. When an instance $\lambda'$ of
    second law $\mathrm{Beta}(14,1)$ is added to the class $\{\theta,\lambda\}$ of the item above (uniform law $U$),
    `thm:fluct` applies to $\lambda'$, and the constant at $\theta$ is still $xC(\theta)$, given by $\lambda$ ($\mathrm{Ch}_{1/2}(U,\mathrm{Beta}(14,1))=0.6954>\log2$);
  - $x>1$: at $x=1$ the bound of `thm:fluct` is $\Delta_b/\mathrm{KL}(\theta_b,\lambda_b)$ itself.
- The minimisers of the structured LP are not upper semicontinuous in general (erratum E1): on the triangle of
  `cor:linear`, $\eta_2=0$ at $(0.5,0.4)$, but $\eta_2=1/\mathrm{kl}(0.4-\delta,0.5-\delta)\to49.66$ at
  $(0.5-\delta,0.4-\delta)$ as $\delta\to0$. Nothing in the proofs uses it: `lem:bsp-continuity` is about the
  allocation of BSP, at a regular instance.
- The allocation of BSP at a regular instance: the condition $\lvert\vartheta_a-m_a\rvert\le\rho/2$ of
  `lem:bsp-continuity`(iii) cannot be dropped. In the class of means $\theta=(0.5,0.4)$, $\lambda=(0.5,0.6)$,
  $\theta_n=(0.5+1/n,0.4)$, $n\ge3$, the instance $\theta$ is regular and its allocation has
  $\eta_2=1/\mathrm{kl}(0.4,0.6)\approx12.33$. At the means of $\theta_n$ with radius $1/(2n)$, or $0$, there is no
  localised alternative and the allocation is $0$. BSP meets the condition on its good batches: its radius is
  $(\log t_\ell)^{-1/4}$, and the event $\mathcal A_j$ in the proof of `lem:bsp-good` contains it.
- `cor:unimodal` on the complete graph: every arm is a neighbour of $a$, and $C=C_{\mathcal P}$, as for
  Bernoulli bandits; `cor:lipschitz` with $L_{\mathrm{Lip}}$ large: the tents raise one arm only, and
  $C=C_{\mathcal P}$ again. `lem:twolevel`: $C_1=C$, $C_x=xC$ on finite classes, $C_x=x^2C$ when
  $C_\partial=C$.
- Simulations: the FEML count at the last end matches $(1+\varepsilon)x\log t_\ell/\log4$ up to
  rounding for all five $x$ (results.csv).
- Simulations of $\texttt{BSP}(\varepsilon)$ (revision round 1, `notebook/simulate_bsp.py`, Section
  `sec:exp-bsp`): on the unimodal instance $(0.05,0.10,0.95,0.10,0.05)$ and the linear instance with
  intercept, no batch end below $10^{18}$ is certified on the grids $\lceil4^{x^{\ell-1}}\rceil$ (except,
  in some runs, the last one, which decides a batch beyond $10^{18}$), so $\texttt{BSP}$ runs its net
  there, with the same law for both $\varepsilon$; continued to $\log t_\ell\le700$ it is certified at
  every later end and its normalised regret decreases overall, with rises after the first
  certification (linear, $x\in\{1.5,3\}$; unimodal, $x=3$, twice: the cap $U_{\ell+1}$ binds in the
  first certified batch). At the last end it is still 4.0–4.4 ($\varepsilon=0.1$) or 4.8–5.9
  ($\varepsilon=0.5$) times $x^2C(\theta)$ on the unimodal instance, 5.4–7.6 or 6.2–8.1 on the linear
  one (radius $\rho_\ell$ and the counts of the earlier nets); round 2 rewrote Section `sec:exp-bsp`
  from `results_bsp.csv`, number by number (SC2.2). Consistent with the asymptotic nature of the theorem;
  no contradiction. IMED with frozen statistics stays near $1.4<x^2C(\theta)$, which, if it persisted,
  would mean that it is not consistent at the batch ends (by `thm:boundary`).
- `thm:struct-upper` sanity checks:
  - $C(\theta)=0$ ($\Lambda(\theta)=\emptyset$): at a regular instance, `lem:bsp-continuity`(i) gives
    $\widehat\Lambda_\ell=\emptyset$ and $\hat\eta_\ell=0$ eventually, so $\texttt{BSP}(\varepsilon)$
    pulls suboptimal arms only $O((\log t_\ell)^{3/4})=o(\log t_\ell)$ times, matching $(1+\varepsilon)x^2\cdot 0=0$.
  - Unimodal 7-arm path example (`ex:unimodal`, Section 6): $x=2$, $m=(0.25,0.35,0.45,0.75,0.45,0.35,0.25)$
    gives $\kappa(\theta)=x^2 C(\theta)\approx 11.78$ vs $x^2 C_{\mathcal P}(\theta)\approx 28.09$ (factor $2.39$);
    all numbers verified in Python.
  - Non-regular linear triangle (`cor:linear` remark): $\mathcal B=\mathrm{int}\,\mathrm{conv}\{(0.5,0.5),(0.3,0.48),(0.8,0.1)\}$,
    interior point $(0.5,0.4)$ (barycentric coordinates $(18/43,15/43,10/43)$) has $\Lambda(\theta)=\emptyset$
    yet $\widehat\Lambda_\ell$ sees alternatives near $(0.5,0.5)$ from below, showing why regularity is
    needed for the convergence of $\hat\eta_\ell$ to the allocation at the true means and for `BSP`'s upper bound.
  - Consistency on non-regular instances: `lem:bsp-leader` and `thm:struct-upper`(i) do not use
    regularity, so $\texttt{BSP}(\varepsilon)$ is consistent on every $\Theta\subseteq\Theta_{\mathrm B}$.
  - Algebraic margin checks verified symbolically: $(1-\frac\varepsilon{40})(1+\frac\varepsilon8)-(1+\frac\varepsilon{40})(1+\frac\varepsilon{16})=\frac{\varepsilon(8-3\varepsilon)}{640}>0$,
    $(1+\frac{3\varepsilon}{4})(1-\frac{3\varepsilon}{20})-(1+\frac\varepsilon4)=\frac{\varepsilon(28-9\varepsilon)}{80}>0$, and
    $(1+\frac{3\varepsilon}{4})(1+\frac\varepsilon8)=1+\frac{7\varepsilon}{8}+\frac{3\varepsilon^2}{32}<1+\varepsilon$ for all $\varepsilon\in(0,1)$.

## Weak points

1. `lem:tracking`, Step 3 (the unrolled Lindley inequality) and Step 6: the induction is short and
   standard, but the indices ($\Xi(t)$, formerly $\Psi(t)$, uses the targets of round $t+1$; the recursion holds for
   $t>t_1$; the base case is $t=r_0-1\ge t_1$) are where an off-by-one could hide.
2. `lem:mle`, Step 2: the treatment of arms with $\mathrm{Ch}_s=\infty$ and of $s=0$ (convention
   $z^0=1$ for $z>0$, and the indicator $\mathbf 1(f_\lambda>0)$); the argument that, almost surely on
   the event, no such arm is pulled.
3. `prop:lower`(ii) and `thm:main`(i): the lower bound needs $\Lambda(\theta)$ finite (uniformity of
   $\ell_\alpha$ over $\lambda$); for infinite classes only item (i) is proved, and the paper says so.
   Also `lem:censored` invokes the chain rule [LS, Lemma 15.1] for a vector of observations that is not
   a full history; the conditional-law argument is written out, but a formaliser has to build the
   kernel of the actions of batch $\ell+1$.

4. `lem:twoahead`: the order of the choices ($\varepsilon$, $C$, then $\delta=\varepsilon_H=\varepsilon/(8C)$
   and $\lambda^\pm$, then $\beta$, then $\ell\to\infty$, $\beta\to\infty$, $C\to\infty$,
   $\varepsilon\to0$); the function $p_T$ depends on $C$ through $\lambda^\pm$ but not on $\ell$.
5. `lem:stackQ`: the realisation of the tilted measure on two reward stacks per arm (the "replace the
   stack by zeros from index $k$" argument); `lem:tilted`(ii): the density of the history written as
   an iterated integral, with the actions of batch $\ell+1$ included.
6. `cor:linear`, Step 4: the perturbation inside the hyperplane $H$ that breaks the ties between
   arms other than $a$ (distinct features; the case $\phi_c-\phi_{c'}=\kappa\phi_a$).

7. `thm:twolevel`, Step 3: confusing instances with an infinite divergence on some arm are invisible to
   the limit of the normalised counts; the $+\delta$ trick handles them. For $x=1$ the boundary
   constraints are derived from the confusing ones.
8. `lem:fluct`: uses only the sum of the two informations, not their maximum, because the counts are
   random; a stronger bound (the maximum, optimised over tilts) would need control of the time
   oscillations of the counts. `thm:fluct` is stated for the $\limsup$: an oscillating learner might
   keep the $\liminf$ at $xC$ (not proved either way).
9. The generalisation of `def:tilted`/`lem:typical` (any tilt with $\lambda^0_a=\theta_a$ and finite
   divergences) changed two existing nodes; checked by an independent agent.
10. `lem:bsp-continuity` (Research round 3): continuity of $\eta_\sigma(\vartheta,a,\rho)$ at a regular instance
    uses $|\vartheta_a-m_a|\le\frac12\rho$ so that $\Lambda(\theta)\subseteq\Lambda_\rho(\vartheta,a)$; in `lem:bsp-good`,
    that condition is guaranteed with summable failure probability by $a\in W_i$ ($N_a(t_i)\ge\frac12(\log t_{i-1})^2$).
11. `lem:multi-kl` (Research round 3): $(1+\alpha)$-peeling + simplex discretisation + product martingale;
    all edge cases ($N_b=0$, $\hat m_b\in\{0,1\}$, $x_b=\kl(1,m_b)$ or $\kl(0,m_b)$) treated explicitly.
12. `lem:bsp-good` (Research round 3): rank conditions enforced for all $i\ge\ell_2-1$ (including $i=\ell_2-1$
    and odd $t_i$).

All new nodes of Research round 3 (`def:regular`, `def:bsp`, `thm:struct-upper`, `lem:bsp-alloc`–`lem:bsp-decomp`,
`lem:affine-regular`, and updated `cor:linear`, `cor:unimodal`, `cor:lipschitz`) were checked line by line by an
independent read-only mathematical proof referee subagent (2026-12-21); every defect it found (strict inequality at
$C(\theta)=0$ in `lem:bsp-alloc`, the triangle point $(0.5,0.4)$ and phrasing in `cor:linear`, the $i=\ell_2-1$ and odd
$t_i$ rank conditions in `lem:bsp-good`, `lem:hoeffding-stack` relaxed to $u>0$ and $\ge\eta$, $\rho\in[0,d_0)$ in
`lem:bsp-continuity`, checking $\{0,1\}^{t_\ell}$ before computing $Z_\ell$ in `def:bsp`/`alg:bsp`, `\uses`
completeness, and the $\Phi\to\Psi$ notation clash) was fixed.

The proofs of research round 1 were checked by two independent read-only agents (2026-12-20): no
mathematical defect; their minor points were fixed (an added item `cor:bernoulli`(ii) for $x=1$,
the hypothesis of `cor:linear` weakened from general position to distinct features).

## Searches

Run on 2026-12-19 (by the author and a search agent, general web search and arXiv):

- "batched bandits structured asymptotically optimal regret Graves-Lai": Graves–Lai type sequential
  papers (Cuvelier et al. 2102.07254, Van Parys–Golrezaei 2007.07302, Jun–Zhang 2006.08754); Jin et al.
  DETC 2002.09174. None batched and structured.
- "batched bandits finite hypothesis class asymptotic regret": CROP (Jun–Zhang, finite hypothesis
  class, sequential), Ren–Jin–Xu 2406.04137 (batched linear, chosen grid). Nothing combining both.
- "bandits fixed batch grid asymptotically optimal instance-dependent regret": Ren–Jin–Xu; batched
  Thompson sampling 2108.06812; nothing with imposed grids and structure.
- "multistage hypothesis testing Chernoff information asymptotic sample size three-stage Lorden":
  Lorden 1983, Bartroff 0712.0721, 2206.09433, survey 2403.18782 (multistage tests; stage sizes chosen
  by the tester).
- "Qiao Wu 2611.17500 adversarially batched": QW26 (already in the bibliography).
- "limited adaptivity structured bandits asymptotic optimality rarely switching": minimax or sequential
  results only.
- "Chernoff 1959 sequential design of experiments batched multistage": Naghshvar–Javidi 1203.4626,
  2501.11459, Mukherjee et al. 2012.08073; no regret constants under imposed batches.
- "Graves-Lai lower bound delayed feedback structured bandits": nothing relevant.
- "Almost optimal anytime algorithm for batched multi-armed bandits", "predetermined update times
  log t_{l+1}/log t_l": JTXHXG21, PRCS16, Esfandiari et al. (AAAI 2021), batched best-arm 2310.14129.
- "'minimal exploration in structured stochastic bandits' batched": no paper citing CMP17 that adds
  batches; Tuynman–Degenne 2502.01425 (batch complexity of pure exploration, not regret).
- "bandit finite set of models Chernoff information instead of KL batched": Kaufmann–Kalyanakrishnan
  COLT 2013 (Chernoff information in best-arm identification), not regret.
- "group sequential test fixed analysis times Chernoff information": Nitinawarat et al. 1205.0858,
  1608.07014 (controlled sensing, fixed sample); no imposed batches in bandit regret.
- Following references: Agrawal–Teneketzis–Anantharam (finite parameter space, sequential).

Conclusion: no published result found on the first-order regret constant of structured or finite-class
bandits under imposed batch ends.

Run on 2026-12-20 (research round 1, for `thm:boundary`, `cor:bernoulli`, `cor:linear`), web search:

- "linear bandits batched feedback fixed batch schedule asymptotic lower bound two batches
  exploration regret constant": Ren–Jin–Xu 2406.04137 (chosen grid, batch-complexity lower bound),
  batched GLM bandits (minimax), 2605.30976 (1-bit communication), 2202.06657 (batch size,
  minimax-type). No first-order constant under imposed batch ends.
- "Bernoulli bandits batched regret lower bound consistent learner batch ends ratio of logarithms
  x^2 Kullback-Leibler": Azize–Basu 2505.05613 (DP, chosen geometric batches), QW26, GMS19
  (1602.07182), bounded-regret papers. Nothing on imposed batches with a factor $x^2$.
- The draft-judge's five queries of 2026-12-20 (its report) cover the finite-parameter sequential
  line (Agrawal–Teneketzis–Anantharam, Lattimore–Munos, Panaganti et al.) and found nothing batched.

Run on 2026-12-20 (research round 2): no new search; the draft-judge's queries of judgement 2 (its
report) found nothing on structured bandits under imposed batch ends. Opened: the arXiv abstract page
of Lattimore–Munos 1411.2919.

The new results of research round 2 were checked by two independent read-only agents (2026-12-20): no
mathematical defect; fixed: loops excluded from the graph of $\Theta_{\mathrm U}$, the class of CP14
(means in $[0,1]$), `lem:twolevel`(iv) added ($C_\partial>0$ when an alternative at the boundary
exists), the midpoint's divergences described as summing to $2\mathrm{Ch}_{1/2}$, wording.

Revision round 1 (2026-12-21), reading for the scope referee's SC1.1, SC1.2, SC1.5 and SC1.18 (by a
bibliographer agent, web pages fetched, no new search queries): arXiv:2007.00969 (DSK20) pp. 5–7,
Algorithm 1, (15)–(17), and the paragraph relating the test to OSSB; arXiv:2007.07302v3 (VPG24) §5.1
pp. 17–20 and §6 pp. 25–28 (Algorithms 2–3, (19)–(20), Propositions 4–5); arXiv:2406.04137 (RJX24)
pp. 3–7 (Definition 5.1, Theorems 5.2 and 5.4); arXiv:1405.4758 (MCP14) Appendix B pp. 14–18; the
Crossref, zbMATH and Open Library records of Che52, Bha43 and CT06 (texts not reachable). Recorded in
`literature/index.md` and the notes.

Version 2 (2026-12-30) ran no new search. Its sources come from the 43 queries of the attribution audit
(`catalogue/attribution/P012.md`, 2026-12-24). The PDFs of ATA89, Tsi88, NAV13, Hay09, vEH14, Bal26, KK21 and
CP14 were fetched and the cited parts read again in them.

Version 2, revision round 1 (2026-12-30), for SC1.1, web search: "lower bound probability of error adaptive sampling
two populations change of measure to midpoint natural parameter Bhattacharyya distance both hypotheses controlled
sensing bandit before 2014": KCG16 and later work on identification; nothing earlier (excerpts only). KCG14, the
conference paper of the authors of KCG16, was then opened: it has the same bound.

Version 3 (2026-12-31) ran no search and cites no new source.

## Reading notes

No new source was read for a citation in this session beyond what `literature/index.md` already
records as read: GMS19 (Lemma 1, (8), §4.1 inequality), CMP17 (§4 Theorem 1, Algorithm 1), LS (Lemma
15.1 statement), HT15 (Algorithm 1), KO21b (whole), QW26 (setting), JTXHXG21 (Theorem 4), PRCS16,
GHRZ19, BK96, LR85 (classics). GL97 is cited as "see also" only (not read). The library papers P000
(read in v5, unchanged in v6: Theorem 4.1, its one-batch lemma and its proof, the definition of HY) and P006 (v1: Section 3
definitions) were read in the repository.

Research round 2 (2026-12-20): CP14 (Theorem 4.1) and MCP14 (Theorem 1) through their notes in
`literature/notes/`; Lattimore–Munos arXiv:1411.2919 (abstract page only); P000 (read in v5, unchanged in v6), the definition of
HY and the outline of its upper bound for $x>1$ (the lemma on the leader, the deviation inequality for
pairs), read in the repository for `oq:boundary`.

Research round 3 (2026-12-21): MCP14 Theorem 2 and Theorem 3 through `literature/notes/MCP14.md`;
P000 (`lem:single`, `lem:pair`, `def:hy`, Section 7.1; read in v5, unchanged in v6) read in the repository; `L83` (Theorem 3,
already recorded as read in `literature/index.md`) and `ATA89` (cited as "see also" only, as recorded
in `literature/index.md`).

Version 2 (2026-12-30), read in the PDFs: ATA89 (scan, pp. 258–265: Theorem 3.1, Lemma 3.1, §IV-B with (4.7),
Theorem 4.2), Tsi88 (scan, pp. 167–174), NAV13 (arXiv v6: §III up to Theorem 1, App. A.1 with (32)–(34) and
(38)–(45)), Hay09 (arXiv: the adaptive method of §III, (24)–(29)), vEH14 (arXiv: Theorem 3, Theorem 30 with (53),
Remark 3), Bal26 (arXiv v1: §2 opening, §5, §7, App. A.5–A.7), KK21 (JMLR: §2.3 with (7)), CP14 (arXiv: App. A,
proof of Theorem 4.1). In revision round 1: KCG16 (JMLR PDF: §5.1 with Theorem 12, (17) and the formula of $I^*$ for
exponential families, App. G.1, G.2 with Lemma 27 and Remark 28), KCG14 (arXiv v2: §2, Theorems 1–2, §4, §6.1, App. D;
Theorem 2, Lemma 15 and Remark 16 compared with the PMLR PDF of 2014: the same), Hay09 (the definition of the one-round
value in Theorem 1, and (27)–(29)). The earlier remarks above that ATA89 is "see also" only describe version 1.

## Changes

**Version 3 (2026-12-31, revise, claude-opus-5-6; errata E1 and E2).** Sentences of the text around the
results change. No definition, assumption, result of the paper, algorithm, figure, open question, label or macro
changes: a script compared them with version 2. No source is added. In the nodes, only this changes:

- `lem:mle`, proof, Step 2: "pulled before $t$" becomes "pulled up to round $t$", which is what the step proves and uses;
- `cite:MCP14-thm1` (cited, used in no proof): the statement says that the arms are points of the real line, with
  the distance between them as metric, and names the constant; before, only the text around it said so;
- `\uses`: missing definitions added in the statements of `cor:unimodal`, `cor:lipschitz`, `cor:twofull`,
  `cite:MCP14-thm1`, and in the proofs of `cor:two`, `cor:contrast`, `cor:bernoulli`, `cor:linear`, `cor:order`,
  `lem:affine-regular`, `cor:unimodal`, `cor:lipschitz`, `cor:twofull`.

In the text:

- **E2** (conditions under which the constant is strictly above $xC(\theta)$):
  - abstract; `sec:intro`, the paragraph before "Our contributions" (it now defines $\Theta_{q,r}$ and speaks of
    $\theta^q$) and the item "The last batch counts by a Bhattacharyya distance" (hypotheses of `thm:fluct`, its
    bound displayed, comparison with `prop:lower`(i) for $\lambda$ alone; the bracket is left to `sec:fullsupport`);
  - `tab:comparison`, row of `cor:twofull`; `sec:main`, "Why the two-instance class is exact"; `sec:infinite`,
    "Interpretation" of `thm:boundary` (linear bandits: $\Lambda(\theta)\ne\emptyset$, distinct features);
    `sec:fullsupport`, first two paragraphs; `sec:open`, first paragraph.
  - The same omission, in places that E2 does not name: `sec:main`, "Constants and scope" ("in general strictly
    above"); the title of `sec:fullsupport` ("not always"); "Interpretation" of `thm:fluct` (the bound for $\lambda$
    alone is that of `prop:lower`(i); it is $xC(\theta)$ when $\lambda$ is the only confusing instance);
    `sec:open`, last limitation.
- **E1** (minimisers of the structured linear program): `sec:related` and "The choice of the allocation" in
  `sec:infinite` say that they need not be unique nor depend continuously on the instance. For the same reason,
  the selection of VPG24 is said to be continuous on the instances of their Assumption 1 (`sec:related`,
  `sec:infinite`). The allocation of BSP is said to converge, at a regular instance, as the means converge and the
  radius tends to $0$, if the radius is at least twice the error on the mean of the optimal arm, which is
  `lem:bsp-continuity`(iii) (`sec:overview`, item 1 of the structured upper bound; `sec:attribution`; opening of
  `sec:pf-struct-upper`). "At a regular instance" is added in item 4 of the same list and in step 4 of "How BSP
  controls the leader" (`sec:infinite`).
- `sec:exp-feml`, "Degenerate cases": the regret $o(\log t_\ell)$ is stated for $\mathrm{FEML}(w^p,\varepsilon)$ at
  $\theta^p$ (`cor:two`(ii)). A general covering allocation $w$ with $c_w(\theta)>0$ still explores when
  $\Lambda(\theta)=\emptyset$.
- This file: Roadmap correspondence, the entry on VPG24, three sanity checks, the version of P000. Title block: the date, a sentence on version 3.

**Version 2 (2026-12-30, revise, claude-opus-5-6; source correction asked by the audit
`catalogue/attribution/P012.md`).** No definition, assumption, statement, proof, algorithm, figure, open
question, label, macro or `\uses` changes: a script compared every environment with version 1. No open erratum.

- **ATA89** (correction 1): the constant and the attaining scheme on finite classes, credited in the
  introduction ("The question"), `sec:related` ("Sequential structured bandits", "Closest related work",
  a new row of `tab:comparison`), after `def:gl`, "The classical result" and "Comparison with the sequential bound"
  of `sec:main`, before `def:mle` (the scheme, next to the learner of `def:feml`), and `sec:attribution`. "See also" removed.
- **Tsi88, NAV13** (correction 2): the source of `def:covering` and of the union over pairs of `lem:wrong`:
  new paragraph "Tests that choose their observations" of `sec:related`, one sentence after `def:covering`, a new row
  of `sec:attribution`.
- **ATA89, Lemma 3.1** (correction 3): the strong law of `lem:typical`: after the lemma, `sec:attribution`
  ("source not known" removed).
- **CP14, App. A** (correction 4): the reduction to the neighbours in `cor:unimodal`: after the corollary,
  `sec:attribution`. The source has the reduction (Step 2 of our proof) and the instance with one
  neighbour raised (our $\lambda^+$, without checking its paths); the instance $\lambda^-$ is not in it, and the paper says so.
- **Bal26, KK21, Hay09** (correction 5): `lem:mle`: "Tests that choose their observations", after the lemma,
  `sec:attribution` ("no source found" removed).
- **Bal26, NAV13** (correction 6): `thm:fluct`, `lem:fluct`: the sentence "We found no earlier use of this change of
  measure in a bandit lower bound" is replaced, in `sec:fullsupport` and in `sec:attribution`; what stays new is
  the tilt of the last batch alone and the regret constant under imposed batches.
- **KCG14, KCG16** (SC1.1 of the scope referee): the change of measure to the midpoint in a bandit lower bound, credited
  before Bal26 in `sec:related` ("Tests that choose their observations"), `sec:fullsupport` and `sec:attribution`.
- Wording (SC1.2, SC1.3): the condition of ATA89 (common finite supports) is written wherever its lower bound is
  credited; the one-round value of Hay09 is "the largest over the inputs".
- **vEH14** (correction 7): `lem:midpoint`: before the lemma, "The tilt towards the normalised geometric mean",
  `sec:attribution`. CT06 and Che52, not read, stay as "see also".
- From the audit's table of techniques: [ATA89, §IV-B, (4.7)] for the test (V1) of `def:bsp` ("Sources" paragraph,
  `sec:attribution`), and [vEH14, Theorem 3] for $2\mathrm{Ch}_{1/2}\le\mathrm{KL}$ (before `lem:midpoint`).
- `refs.bib`: new keys Tsi88, NAV13, Hay09, vEH14, Bal26, KK21, KCG14, KCG16. Title block: the date, and a sentence on version 2.
