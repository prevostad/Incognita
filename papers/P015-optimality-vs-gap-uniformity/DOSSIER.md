# Dossier of P015-optimality-vs-gap-uniformity, version 3

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

## Roadmap correspondence

- Items served (`directions` of META.toml):
  - **D1** ("Is there an algorithm in $M_0$ (or $M_1$) that attains $x^2$ with explicit second-order
    terms of reasonable size? Or a lower bound on the second-order term that shows a price for not
    knowing the grid?"). The paper proves a price, but of another nature than the one D1 suggests: it
    is paid even by a learner that knows the grid. For $x>1$ no batched learner has both the constant
    $x^2/K_a$ and a finite-time bound polynomial in the inverse gap and subpolynomial in the round
    (`cor:incompatible`). The exact price is computed for Gaussian rewards (`thm:main`), with a
    learner of $M_0$ that pays it up to a factor $1+\omega$ (`thm:upper`). When the grid is known,
    $x^2$ is possible with any superpolynomial function of the inverse gap, up to a factor $t^{o(1)}$ (`thm:boundary`).
    Functions $\Psi$ that are neither bounded by a polynomial nor superpolynomial (when $\log\Psi(u)/\log u$ is unbounded with a finite
    $\liminf$) are covered by neither statement.
  - **C1** (from P000 `oq:remainders`): answered **negatively**. Its bound, restricted to Bernoulli
    laws with means in $[1/4,3/4]$, is of the form excluded by `cor:incompatible` (paragraph "Example"
    after it): $K_a\ge2\Delta_a^2$ (Pinsker), $1/(1-m^\star)\le4$, and $r_\ell$ does not depend on the instance.
    One grid with $x>1$ is enough, while C1 asks for every $x\in[1,\infty)$.
- What the items ask that the paper does not give (said in words in the Scope remark, in "Nature of
  the bounds" and in the conclusion): no explicit value of the constants of the finite-time bounds; no
  practical learner (NAP is worse than batched UCB at $t\approx3\cdot10^5$, Section `sec:examples`);
  upper bounds for Gaussian rewards with known variance only, not for laws on $[0,1]$; the case
  $\beta=x$; attainment without the factor $1+\omega$ in $M_0$ (`oq:remainder`).
- Acceptance criteria of the roadmap, one by one:
  1. Information model, class of instances and grids, criterion: in `thm:main` (batched learners that
     may know the grid for the lower bound, $M_0$ for NAP, known grid for item (iii); means in
     $[0,1]$, unit variance; grids of $\mathcal G_x$, $x>1$; expected counts at batch ends, $\limsup$
     for (i), $\lim$ for (ii)–(iii)). Met.
  2. Closest known: below, and "Closest related work" in the paper. Met.
  3. Explicit grid and instance: Example of Section `sec:examples`; $x=1$, $K=2$, Bernoulli: below. Met.
  4. Lower bound, class of learners: batched on the grid, $\beta$-uniform (Definition `def:uniform`),
     may know the whole grid. `thm:price` asks consistency and optimality at one instance only. Met.
  5. Upper bound: Algorithm `alg:nap` with every quantity by a formula, the ties, the first batch, the
     conventions $0/0$ and $c/0$; it uses $t_1,\dots,t_\ell$, the rewards up to $t_\ell$, the counts
     and the round: it is in $M_0$ (Definition `def:nap`). The scheduled version (`def:schedule`) knows
     the grid and is not claimed to be in $M_0$. Met.
  6. First-order constants explicit; second-order terms existential (constants $C$, $C'$, $\ell_0$), said
     in "Nature of the bounds". Met.
  7. "Optimal" is used for a pair of bounds in one class only. Met.
  8. Not a "not important on its own" result: matching bounds that settle a direction, and a refutation of
     the natural conjecture that the remainder of HY is an artefact. The statements on the worst-case
     regret (`thm:upper`(iii), `cor:minimax`, last claim of `thm:boundary`) touch what the roadmap puts out
     of scope as an aim; here they only locate the price (it is not a price of the worst case).
- Conventions of the roadmap changed: rewards in a one-parameter exponential family with means in a
  compact $J$ (Gaussian $\mathcal N(m,1)$, $J=[0,1]$, for the main theorem) instead of laws on $[0,1]$;
  so $K_a$ becomes $\mathrm{kl}(\mu_a,\mu^\star)$. Declared in the setting (paragraph "Change of reward class" of
  Section `sec:setting`), with its reason: the quadratic divergence makes the optimisation over the paths explicit.
  Bernoulli laws are covered by the lower bounds and are in both classes.

## Closest known

- **KNOWN.md**: no entry.
- **INC-P000 v6, `thm:main` (Theorem 7.1) and `thm:lower` (Theorem 4.1)**: $x^2/K_a$ is the optimal constant
  among consistent learners, attained by HY in $M_0$. Attempt to derive our lower bound from it: the
  proof tilts one batch towards the best mean and uses consistency at one fixed instance. Applied to
  each instance of gap $\sigma$ it gives $x^2$ and nothing more, and it cannot give more since HY attains
  $x^2$. The step that fails: the instance must have a gap $\sigma$ that tends to 0 with $\ell$ and is chosen
  after the learner's decision in batch $\ell+2$; consistency says nothing there, uniformity does. For the
  upper bound: HY has no finite-time bound uniform over the instances, and `cor:hy` shows that no
  polynomial one exists, so nothing can be read from it.
- **[JTXHXG21, Theorem 4]**: an anytime algorithm with $O(\log\log T)$ batches on a static grid does not attain
  the sequential constant. This is a statement about the sequential constant ($x^2>1$ after P000); it does
  not see finite-time bounds.
- **[RJX24, Theorems 5.2, 5.4, 5.7]**: linear bandits, known horizon, chosen adaptive batches: asymptotic
  optimality and minimax optimality (up to logarithms) together. No contradiction: there the learner may
  end a batch when its evidence is sufficient. It shows that the trade-off is due to the imposed ends. With orthonormal
  arms (our deduction: $d=K$, and the program (3.1) of the source gives $\sum_a2/\Delta_a$) the model contains unstructured
  bandits with a unique optimal arm. Theorem 5.2 is a lower bound on the number of batches; "attained" rests on 5.4 and 5.7.
- **[JXXG21, Theorems 3.3, 6.1 and 6.3, Section 6.2]** (arXiv numbering): two arms, 1-sub-Gaussian rewards, horizon known. A
  batched algorithm attains the sequential constant with a number of batches bounded in expectation (gap known: 6.1; unknown:
  6.3), and a sequential one is asymptotically and minimax optimal at once (3.3). Its Section 6.2 calls the batched
  version of the second property "an interesting open question". This is our question for batches that the learner chooses. It does not
  threaten the novelty: with chosen batches the learner looks when its evidence is sufficient, the constant is the
  sequential one, and no lower bound or trade-off is stated in the parts read. Our proof uses that the ends are imposed (three successive
  decisions at ends fixed in advance), so it says nothing on their question, which the paper says.
- **[KMS21, Theorem 5.3]**: a published claim on that question: B-MOTS-J, Gaussian rewards, batches closed when a count doubles, both
  properties at once. Cited as a claim (owner's answer of 2026-12-27). Reason, read in the arXiv version: the asymptotic part is said to be
  "similar to the proof of Theorem 5.2" with Lemma B.18, whose leading term is $4\log T/\Delta_a^2$, whereas the
  statement needs $2\log T/\Delta_a^2$. We do not say that the statement is false. No threat to the novelty: the ends are chosen.
- **[FG24, Theorem 4 and Proposition 7]**: sequential feedback; a regret tail lighter by $1+b$ in the exponent multiplies the constant by
  $1+b$, and a version of KL-UCB attains it. *Attempt to derive `thm:lower`:* its hypothesis bounds the probability of a count of order
  $T$, a $\beta$-uniform learner satisfies no such bound beyond Markov's inequality, and the theorem has no batches; for
  sequential feedback uniformity has no price, so no argument that ignores the imposed ends can give our constant.
- **[TBFX25, §6.1, Theorems 17-18]**, reporting Lai and Shih (Biometrika 2004, not read: behind a paywall): with imposed analysis times, the
  least expected size of a test is between two consecutive times, to first order. Fixed hypotheses; nothing uniform in a vanishing gap.
- **[Pro03, §2, §3, §4.2]**: two-stage tests; stage scores independent and Gaussian although the second size depends on the first stage;
  sum of their squares as a statistic. Source of a tool of `lem:noise`; no bandit, no unknown means, hence no dispersion.
- **[L83, Theorem 3 and its proof]**: multi-stage tests; an intermediate law forces the sample size before the last stage. P000's
  lower bound is the bandit form of this mechanism. The hypotheses are fixed there, as in P000, so it gives $x^2$ at most;
  the step that is not in it is the choice of the final gap after the cost of the path.
- **[MG17, Theorems 1–2] (known horizon), [LS, Theorem 8.1]**: sequential, both properties hold. Our factor tends to 1 as
  $x\to1$.
- **[Lai87, Theorem 2]**: sequential, known horizon, one-parameter exponential families: the count is equivalent to
  $\log(T\Delta^2)/\mathrm{kl}$ uniformly over gaps much larger than $T^{-1/2}$. The sharpest sequential contrast.
- **[WF23, Theorems 1.1 and 1.3]**: sequential interactive decision making; the lower-order terms of an instance-optimal algorithm
  must pay for learning the optimal allocation. There the price is in the lower-order terms and the first-order constant is
  attained; here the price multiplies the constant. Neither implies the other.
- **[PRCS16, Proposition A.1 and proof of Theorem 4], [GHRZ19, Lemma 2]**: two-point lower bound on a given grid with a gap of order
  $1/\sqrt{t_{\ell-1}}$, for two Gaussian arms, then for $K$. It is `prop:threshold`(ii) (the exponent $1-1/(2x)$) in the Gaussian case, so
  this item is known there and new only for the other families; its argument gives `prop:threshold`(i). Both are credited
  (Section 6.3 and Appendix `sec:attribution`); neither gives a first-order constant.
- **[GHRZ19, §3.2, Lemmas 4-5]**: the hard instance has the gap of the event, among $M$, that the policy makes likely. Precursor
  of the gap chosen after the cost in `lem:middle`. The gaps are $M$ given values and the aim is the minimax regret: no path over three
  batches, and no gap that tends to 0 with the cost of a path.
- **[KO21b, Theorem 1]**: slowly growing batches, $x=1$. **[QW26, Theorems 1–4]**: adversarial ends, orders
  of magnitude.
- **INC-P011**: all rounds against batch ends, in $M_0$. Another trade-off (the $\liminf$ over all rounds), no
  uniformity over the gap; not used.
- **INC-P012** (finite classes, linear factor) serves C4; with finitely many instances the smallest gap is bounded
  below and uniformity is automatic, so there is no intersection with our statement.

## Sanity checks

- $x\to1$: $x^2(x+\beta)/(1+\beta)\to1$ for every $\beta$, the sequential constant, where the two properties are
  compatible. For $x=1$ the theorems do not apply ($1<x$ is used in the size of batch $\ell+3$ and in the
  recursion).
- $\beta\to\infty$: the factor tends to $x^2$, P000's constant for consistent learners. $\beta=x$: $2x^3/(1+x)$.
- $K=2$: Example of Section `sec:examples` ($x=1.4$, means 1/4 and 3/4, $\beta=2.8$, $\omega=0.1$): sequential constant 8,
  consistent $15.68$, uniform $17.33$, NAP $19.06$. All hypotheses hold: $(1+\omega)x=1.54\le2.8$, $\mu^\star=3/4<1$, grid
  $t_1=10$, $t_{\ell+1}=\lceil t_\ell^{1.4}\rceil$ in $\mathcal G_{1.4}$.
- Bernoulli, means 0.3 and 0.6, $x=1.4$: $1/K_a\approx5.44$, $x^2/K_a\approx10.66$, bound of `thm:lower`(ii)
  $12.24$ ($\beta=1.6$), $11.73$ ($\beta=2.8$), $11.02$ ($\beta=10$): between $x^2/K_a$ and the Gaussian-type factor
  ($2.250$, $2.155$, $2.025$ times $1/K_a$ against $2.262$, $2.166$, $2.031$). Script `notebook/check_constants.py`.
- Several optimal arms: allowed everywhere; "arm 1" denotes any optimal arm in Appendix C.
- Equal arms: no sub-optimal arm, statements empty.
- The learner that never explores after the first batch: not consistent; excluded by every hypothesis.
- `cor:incompatible` against `thm:boundary`(ii): same form of bound, $\varphi(t)\Delta^{-2q}$ impossible,
  $\varphi(t)\Psi(1/\Delta)$ possible for $\Psi$ superpolynomial. `thm:price` does not contradict (ii): its instance
  has a gap $\sigma$ which is a power of $t_\ell$, and $\Psi(1/\sigma)$ is larger than every power there.
- `thm:upper`(iii) against `prop:threshold`(ii): $1-\frac1{2x}+\frac\omega8$ above $1-\frac1{2x}$.
- KNOWN.md has no [Lean] entry. The roadmap's [Lean] results (lower bound $x^2$; HY attains $x^2$) are used in `cor:hy`,
  not contradicted.
- Numerical: closed form of the minimum and of the fixed point against a numerical optimiser; NAP simulated up
  to $10^{157}$, medians 2.42 and 2.28 for limits 2.49 and 2.38. The mean is not checked: rare runs dominate it.

## Weak points

1. `thm:boundary` (Subsection `sec:pf-boundary`), Step 2. It relies on the convention (Definition `def:rank-constants`) that every
   "for $\ell$ large" of Appendix C depends only on the grid, $K$ and the two pairs used at $t_{\ell-1}$ and $t_\ell$ (and on $g$ under
   Assumption `ass:gap`). The lemmas where the pair of $t_{\ell-1}$ enters are `lem:spring`, `lem:poor`,
   `lem:alt` (Step 5), `lem:path` (Step 3); each uses $\beta'\le\beta$, $\omega'\ge\omega$ in the right direction. A
   referee should check these four places.
2. `lem:alt` and `lem:net`: the bookkeeping of the margins ($\kappa$, $\gamma$, $\omega/8$, $\omega/4$), in particular Step 5 of `lem:alt`
   (a plan was capped), where the loss $1+\tau$ of `lem:noise`(iii) must be smaller than the margin of the net.
3. `prop:key`, Step 2: the log-likelihood ratios over three groups of batches with different means, under $\mathbb Q_\ell$, and
   the choice of $\sigma$ after the value $\zeta$ of the cost, which depends on $\ell$ but not on the outcome (`lem:middle`).

4. `lem:unroll` states for any sequence of pairs what was inside the proof of `thm:upper`(i). Its hypothesis is that
   `lem:onestep` holds from $\ell_0$ on; `lem:noisy` and `thm:boundary` use it, and it uses neither, so there is no circle.

## Searches

All on 2026-12-24.

- "batched bandits impossibility simultaneously asymptotically optimal regret and finite-time instance-dependent bound
  polynomial in inverse gap static grid": JTXHXG21, Robust Batched Bandits (arXiv 2510.03798), RJX24. No trade-off.
- "trade-off asymptotic optimality and minimax optimality batched multi-armed bandit doubly exponential grid
  Lai-Robbins constant lower bound": MG17, JXXG21 (read since: Closest known), JTXHXG21. No trade-off.
- "multistage hypothesis tests three-stage Lorden geometric stage sizes uniformly small gap": L83, Bartroff
  (2007), Xing–Fellouris (arXiv 2206.09433). Nothing uniform in the gap.
- "asymptotically optimal bandit algorithm lower-order term must be superpolynomial in 1/gap": nothing.
- "optimal batched linear bandits asymptotically optimal and minimax optimal simultaneously": RJX24.

Version 3 (2026-12-28): the sources come from the attribution audit (`catalogue/attribution/P015.md`), not from new searches on the
results. One search, "Lai Shih 2004 Power, sample size and adaptation considerations in the design of group sequential clinical trials
Biometrika pdf": only the publisher's page, access refused to non-subscribers; the original is not cited.

The works named here by an arXiv number or a year only were seen in search results, not read, and are not cited in the
paper.

## Reading notes

- INC-P000: setting, Theorems 4.1 and 7.1, Definition 5.1 (HY), Section 10 (open questions), read in v5; identical in v6
  (`dependency-checks.md`). INC-P006 v1: Section 3 and Proposition 4.2.
- JXXG21: sections and theorems listed in `literature/notes/JXXG21.md`, read on the ar5iv page (two arms, 1-sub-Gaussian,
  $T$ known, check times chosen by the learner; round complexity as defined in its footnote 1).
- Published sources: the parts cited are recorded as read in `literature/index.md`. LR85 is cited as the classical
  source of the sequential lower bound and of its change of measure; the statement used is that of BK96, Proposition 1, and LS.
- Version 3, read on 2026-12-28 in text layers: [KMS21, contributions, §5, Appendices B.3 and B.4] (arXiv v1), [ZJM20, §5.1 with Theorem 3
  and the paragraphs after (4)] (arXiv). Not read again, cited from the readings recorded in `literature/index.md` and in the notes: HT10 §3,
  PRCS16 Appendix A, FG24 §5.2 and §6.1, Pro03, TBFX25 §6.1, GHRZ19 §3.2, RJX24 §3 and §5, BK96 (proof of Proposition 1).

## Changes

**Version 3 (2026-12-28, erratum E2, and the attributions of the audit `catalogue/attribution/P015.md`, by the owner's answer of
2026-12-28) against version 2.** No definition, assumption, statement, proof, algorithm, figure, open question, label, macro or `\uses`
changes (compared by a script, environment by environment). The text changes are:

- **E2**, `sec:examples`, "Interpretation of Figure `fig:counts`": first sentence replaced by what holds end by end (10: equal; 26: NAP below
  UCB and Thompson sampling; from 96 on, in the two panels over time: above; last end: gap by gap). The restriction to the plotted panels
  is ours: at the gap 0.05, NAP is below both at 96 (bands overlapping) and at 7680.
- Same paragraph, not in E2: "For small gaps it behaves as if the arms were equal up to the last batch" was not supported (at 7680 the bad
  arm has 36%, 29%, 21% of the pulls at the gaps 0.05, 0.08, 0.12, for all the learners but BaSE to within 2 points). Replaced by a
  comparison of the regrets (ratio at most 1.103 up to 7680, up to 6.8 at the last end). Script `notebook/check_erratum_e2.py`.
- **Rule of DMED**: [HT10, §3, (3)] instead of HT15 (Section 6.1, `sec:attribution`). HT15 stays for the index of IMED.
- **Exponent $1-1/(2x)$**: [PRCS16, Proposition A.1 and proof of Theorem 4] for two Gaussian arms, before GHRZ19 (Section 6.3, `sec:attribution`).
- **Batch scores**: [Pro03] for their independence and for the sum of their squares, [ZJM20, Theorem 3] for the asymptotic form in batched
  bandits (`sec:overview`, `sec:attribution`). The dispersion (unknown means) stays "source not known".
- **Gap chosen after the behaviour of the policy**: [GHRZ19, §3.2, Lemmas 4-5]; what is new is said next to it (`sec:related`, `sec:attribution`).
- **A stronger guarantee paid in the constant**: [FG24], new paragraph of `sec:related` and row of `sec:attribution`.
- **First-order cost of imposed analysis times**: Lai and Shih through [TBFX25, §6.1] (`sec:related`, `sec:attribution`).
- **Batches chosen by the learner**: the claim of [KMS21, Theorem 5.3] (`sec:related`, a row of `tab:comparison`, "Gap with the literature"); RJX24
  covers unstructured bandits with a unique optimal arm; its row of `tab:comparison` cites Theorems 5.4 and 5.7 instead of 5.2 and 5.7.
- `sec:attribution` is split into two tables (one no longer fits on a page). BK96 added next to LR85 for the change of measure.
- `refs.bib`: new keys FG24, HT10, KMS21, Pro03, TBFX25, ZJM20. Title block: the date, and a sentence on the versions in the footnote.

Version 2 (2026-12-27, erratum E1) against version 1. No statement, proof, constant, figure or open question changed.

- `cite:INC-P000-thm:main`: its title cites P000's Theorem 7.1(b) instead of 6.1(b). The restated content is unchanged.
- Text outside the nodes: the same number corrected in the introduction ("Asymptotic optimality"), in "Imposed batches", in
  Table `tab:comparison` and in "Closest related work".
- All other nodes: unchanged.
- This dossier: the same number corrected in Closest known and in Reading notes, and P000 named at version 6, as in `depends_on`
  (dependency check P000v5 -> v6: not affected).
