# Dossier of P014-grid-by-grid, version 3

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

## Roadmap correspondence

- Items served (`directions` of META.toml):
  - **D3** ("Mixed regime. When $\liminf_\ell x_\ell=1<\limsup_\ell x_\ell$: a grid-by-grid benchmark is
    known from below only; is there a matching upper bound?"). Answer: yes.
    - Long batches ($B_\ell/\log t_\ell\to\infty$): `thm:main`. The benchmark is $\log t_{\ell+2}/K_a$ at each batch end;
      one learner of $M_3$ attains it as a limit on all grids with bounded ratios.
    - Long batches separated by groups of short ones (batches of one round included): `thm:groups`, every $K$.
      The law holds with each group counted as one end.
    - Every grid with bounded ratios, every $K$: `thm:allgrids`. The benchmark of the regret is the value
      $\Gamma_\ell(\vartheta)$ of a linear program; lower bound for constant windows, upper bound for any diverging
      window. `cor:logbatch` is a grid with a batch of length $c\log t$ where the two agree.
    - Unbounded ratios: `thm:dichotomy`, `cor:infinite` (two options at each end; one batch ahead is
      enough, up to a diverging factor, when the ratios tend to infinity not too fast).
    - What a learner loses when it knows less: `thm:price` (ends known), `thm:units` and `thm:horizon`
      (short batches allowed: a number of ends is worth nothing, a horizon $t^Y$ gives $\max(1,X^2/Y)$),
      `thm:adapt` and `cor:three` (the bound $X$ must be known if fewer than three ends are).
  - **C2** ("Does $\liminf_\ell\mathbb E_\nu[N_a(t_\ell)]/\log t_\ell\ge x^2/\mathcal K_{\inf}(\nu_a,\mu^\star)$ hold without the assumption
    [of logarithmic counts], or is there a consistent learner that violates it?"). Answer: it is violated on
    every grid with $x_\ell\to x>1$, and the best value is $x/K_a$: `cor:liminf`.
  - **D2** ("Explicit bounds at batch ends, valid for every grid, that match the first-order constants").
    `thm:explicit` and `cor:uniform`: an explicit bound with leading term $\log t_{\ell+2}/K_a$, second
    order $2X^{1/3}(\log t_{\ell+2})^{2/3}/K_a$ and a remainder that depends on the grid only through $t_1$
    and $X$. "Every grid" is restricted to $x_\ell\le X$ and $B_\ell\ge2K\lceil(\log t_{\ell+1})^2\rceil$ for $\ell\ge2$.
- What the items ask that the paper does not give: on grids with groups of batches of every length around
  $\log t_\ell$, the two windows of `thm:allgrids` may give different values, and no single sequence is shown to be
  optimal; for unbounded ratios, which plan is best for a given criterion; the price of a horizon on all grids
  with bounded ratios (`oq:horizon`); for D2, a remainder of moderate size (`oq:size`). The learners of
  `thm:allgrids` and of Section 5.1 know the whole grid and have no explicit remainder.
- D1 is not claimed. `thm:conv` gives a learner of $M_0$ that attains $x^2$ on convergent grids with
  explicit second-order terms from the rank where Assumption `ass:level` holds, but the constants are not "of
  reasonable size", and in our simulation of the regret (`fig:regret`) the uninformed learner is far worse than HY.
- Acceptance criteria of the roadmap, one by one:
  1. Information model, classes, criterion: in `thm:main` ($M_3$ for the learner, every batched learner
     for the lower bound; $\mathcal P$; grids with bounded ratios; batch ends; $\liminf$ and limit; counts and
     regret), `thm:price`, `thm:conv` (all rounds for the $\limsup$). Met.
  2. Closest known and why not a corollary: below. Met.
  3. One grid and one instance with all the hypotheses: `ex:instance`; $x_\ell\to1$, $K=2$, Bernoulli:
     Sanity checks. Met.
  4. Lower bound, class of learners: batched on $g$, consistent at the batch ends on $\mathcal P$, counts of
     $a$ in $O(\log t_\ell)$; it may know the whole grid. Met.
  5. Upper bound, algorithm by its formula: `def:algo`, `def:informed`, `def:thinned`, `def:prepare` (any grid,
     any plan in the sense of `def:plan`, and the rank $k_0$ from which the rules are followed), `def:horizonlearner` (parameters,
     ties, initialisation); information used: `lem:member`, `lem:sees`. Met.
  6. First-order constant explicit; second-order terms explicit under `ass:level`, with an explicit
     rank for $M_3$ in `cor:uniform`; the rank is existential in `thm:main`(ii), `thm:price`, `thm:conv`. Met.
  7. "Optimal": used for the pairs `thm:main`(i)-(ii), `thm:groups`(i)-(ii), and for `thm:allgrids` only when the
     two windows agree, among learners with logarithmic regret. Met.
  8. Not a "not important" result: matching bounds for D3. Met.
- Conventions changed: none for the setting. The benchmark is normalised by $\log t_{\ell+2}$ and not by
  $L_\ell$, since no function of $L_\ell$ alone describes a non-convergent grid.

## Closest known

- **KNOWN.md** of BatchedBandits: no entry.
- **The roadmap, "What is known", [paper] result on non-convergent grids**: on
  $\lbrace\limsup x_\ell\le X\rbrace$ the minimax constant is $X^2$ in every information model, attained by an
  epoch-based learner of $M_0$ that knows $X$; no learner of $M_{\le2}$ adapts to $\limsup x_\ell$; no
  first-order constant with unbounded ratios. Its proofs are not public and were not seen.
  Differences: there the count is divided by $L_\ell$, a worst case over the class; here by
  $\log t_{\ell+2}$, end by end. With $L_\ell$ the worst case is $X^2$ for every model and does not
  distinguish them; with $\log t_{\ell+2}$ the models have the factors $X^2,X^2,X,1$. "No first-order
  constant with unbounded ratios" is about $L_\ell$ (the one-batch bound makes the count divided by
  $L_\ell$ unbounded); `cor:infinite` is about $\log t_{\ell+1}$ and `thm:dichotomy` about $\log t_{\ell+2}$: no
  contradiction, and they do not follow.
  Attempt to derive `thm:price` from it: the $M_0$ upper bound ($k\in\{0,1\}$) follows from the owner's
  result, since $\log t_{\ell+2}\ge L_\ell$: this part **overlaps**. The non-adaptation statement and
  `thm:adapt`, `cor:three` describe the same phenomenon: this part **overlaps**. We know only the sentence of
  the roadmap. `thm:adapt` was proved here from `thm:dichotomy`(i) and states a loss on the class of ratios
  tending to 1, and the exact number of ends (three) that removes it. `thm:main`(ii), the factor $X$ for $k=2$ and the lower bounds
  $X^2$ and $X$ in this normalisation do not follow from the statements in the roadmap.
- **INC-P000 v5, Lemma C.7(ii)** (`lem:twobatches`): $\liminf K_aE N_a(t_{\ell-1})/\log t_{\ell+1}\ge1$ when
  $\liminf B_\ell/t_\ell>0$ and $E N_a(t_\ell)=O(\log t_{\ell+1})$. It has **no condition on the ratios**, and its
  hypothesis on the count is that of `thm:short` with $q_\ell=\ell+1$. So on the grids with
  $\liminf B_\ell/t_\ell>0$ it **is**, after a shift of the index:
  - `thm:main`(i);
  - `thm:dichotomy`(i) with $J$ the set of all ranks;
  - hence the $\limsup$ of `cor:infinite`(i), since $x_\ell\to\infty$ gives $B_\ell/t_\ell\to1$.

  Its proof uses the length of the last batch only, so it can be run along the ends followed by a long batch;
  with Lemma C.1 for the other ends this nearly gives `thm:main`(i) on every grid with bounded ratios.
  All this is said in the paper ("Closest related work", the table of comparison, the table of sources).
  What `thm:short` adds: groups of short batches are skipped (`cor:critical`, `thm:groups`,
  `thm:allgrids`); the bound holds along any infinite set of ranks (used in `cor:infinite`(iii) and
  `thm:adapt`); no condition on the lengths of batch $\ell+1$ and of the batch after the group.
- **INC-P000 v5, `oq:liminf`** (C2): answered by `cor:liminf`.
- **INC-P000 v5, Theorem 4.1**: convergent grids; it is `thm:main`(i) when $x_\ell\to x$.
- **INC-P000 v5, Theorem 6.1, Proposition E.7**: HY attains $x^2$ on convergent grids. Attempt to
  derive `thm:main`(ii): HY plans with an estimate of the limit $x$; on a grid that alternates between
  ratios 1 and 2 no value of $x$ gives $\log t_{\ell+2}$, and its analysis splits into the cases $x>1$ and
  $x=1$. Fails at the first step. `thm:conv` overlaps with Theorem 6.1 at the batch ends; it adds the
  bound over all rounds for $x=1$ and an explicit form.
- **INC-P000 v5, Definition 5.1 (HY)** against `def:algo`: `TwoAhead` is close to the paced phase of HY. Common
  to both, items (3) and (5)-(7) there: the reference among the arms with enough pulls, the rejection when
  the count times the estimated divergence reaches a level, a net of the order of the square of the level, a
  target "level over estimated divergence" cut at the net, and the rule "first arm below its target, else the
  leader". Different here: the level is read on the known ends and not on an estimate of $x$; the nets are cut
  to fit in the batch; one arm and one phase (no IMED phase, no pseudo-observation, no consistency threshold).
  Said in the paper after `def:informed` ("Comparison with HY"). The algorithm is not claimed as new;
  its analysis on non-convergent grids is.
- **INC-P012 v1** (Theorems 4.1, 5.1, 5.6, Definition 5.9, Corollaries 5.10 and 5.12): structured classes, on
  convergent grids, for learners of $M_0$: the constant is $x^2$ times a sequential one at regular instances of
  unimodal and Lipschitz Bernoulli bandits, and grows at most linearly in $x$ on finite classes. It gives none of our
  theorems: its grids have a limit ratio, and it has no learner that knows some ends ahead. It
  answers `oq:structured` on convergent grids for $M_0$; the question is now stated for what remains.
- **[QW26, Theorem 1, Theorem 4]**: orders in a growth parameter, finite horizon; no constant. It separates
  learners given all update times from learners told of an end when it occurs, with no constant for the
  difference (`thm:price` gives them, and the cases between).
- **[KO21b, Theorem 1]**: Thompson sampling, batches of subexponential growth.
- **[JTXHXG21, Theorem 4]**: qualitative, no constant.
- **INC-P011 v1, `lem:diagonal`**: grid built in stages against the learner, ending one batch at a low
  point between ends. `thm:price` uses the same principle with two inserted batches. Its Definition C.4
  (`def:postponed`) places rare pulls late in a batch, as rule (d) of `def:prepare` does; credited.

Added in version 3, from the attribution audit (`catalogue/attribution/P014.md`):

- **INC-P000, Lemma C.1 and Theorem 4.1**, for the corollaries of Section 5.1. The two lower bounds of `cor:liminf` are these two results; the
  $\liminf$ of `cor:infinite`(i) is Lemma C.1, and its $\limsup$ follows from Lemma C.7(ii) (above). So these lower bounds are known inside the
  library; the learners of the two corollaries are not there. Said in "Closest related work".
- **[BB94, Theorem 3.4]**, then [Bre98, Section 1]: a finite lookahead counted in requests does not improve the competitive ratio, since each request
  can be repeated. This is the idea of `thm:units`. Attempt to derive `thm:units` from it: their proof turns a learner with a lookahead into
  one without, for the ratio of two costs of a server system on finite sequences of requests. Here a batch of one round is not a copy of the batch before, the
  criterion is a $\limsup$ along the ends of an infinite grid, and the value $X^2$ comes from `thm:main`(i). Only the idea carries over.
- **[JW06, Theorems 3 and 4]**: online travelling salesman on a half-line, each city announced a time $a$ in advance; best competitive ratio
  $\max(1,\frac32-a/L)$. An analogue of `thm:horizon` in another problem. Neither the bound nor the proof gives ours.
- **[L17, Theorem 7]**: sub-Gaussian rewards of unknown scale; a learner consistent for every scale has $\limsup R_n/\log n=\infty$ on every instance with a
  sub-optimal arm. The earliest source found for the phenomenon of `thm:adapt` and `cor:three`(i)-(ii). The source omits the proof. The unknown bound is on the
  rewards and the grid plays no role, so it gives nothing for a fixed class of laws.
- **[HS23, Theorem 11]**, later: rewards of unknown range, $\liminf R_T/\ln T=+\infty$ for every consistent learner. An analogue of `thm:adapt` and `cor:three`(i)-(ii).
  The proof shows $\mathcal K_{\inf}=0$ on the larger class of laws. Here the class of laws is fixed and $\mathcal K_{\inf}>0$, so it gives nothing.

## Sanity checks

- $x_\ell\to1$: `thm:main` gives $1/K_a$ on $\log t_\ell$, the sequential constant. $x_\ell\to x$: $x^2$, as P000.
- $K=2$, Bernoulli(0.8), Bernoulli(0.4): `ex:instance`, $K_a=\mathrm{kl}(0.4,0.8)\approx0.3819$, $1/K_a\approx2.62$.
- $X=1$ in `thm:price`: every factor is 1.
- `thm:price` with $k\ge3$ against `cor:critical`: the grid of the corollary has batches of length of
  order $\log t_\ell$, so it is not in $\mathcal G_X$; no contradiction. `thm:groups` gives the right value there.
- `thm:units` against `thm:price`: factor $X^2$ for every $k$ against 1 for $k\ge3$. The class is larger
  (batches of one round between the long ones). In both, the denominator is the optimal value on each grid.
- `thm:horizon`: $Y=1$ gives $X^2$ ($M_0$); $Y=X^2$ gives 1; continuous in $Y$; $X=1$ gives 1.
- `thm:allgrids`: long batches give $S(\nu)\log t_{\ell+2}$; one sub-optimal arm gives
  $\Delta_a\max_j(\beta_j/K_a-(t_j-t_\ell))$. `cor:logbatch`: $c\to0$ gives $x^2S(\nu)$, $c\to\infty$ gives $xS(\nu)$. Equal gaps: any order of the
  arms gives the same value.
- `cor:infinite` against `cor:liminf`: same mechanism; for $x\to\infty$ the ratio $x^2/x$ of the two plans diverges.
- `Prepare` with $\psi_\ell=\log t_{\ell+2}$: no hurried end, the bound of `thm:main`. The played arm and the reference
  coincide unless the previous end is hurried.
- Counts of the two plans of `thm:dichotomy` on a grid whose ratios tend to infinity: in the paper since revision
  round 2 (`fig:plans`, from `notebook/check_prepare.py`; 2000 runs, ends up to $10^{2560}$). They follow
  $\log t_{\ell+2}$ and $\gamma_\ell\log t_{\ell+1}$. Limits: two arms, and a normal approximation of the rewards of the
  batches with at least $10^{15}$ pulls of an arm, replaced by the mean beyond $10^{300}$ pulls.
- `Prepare` on a grid with short batches, where `ass:plan` fails (for example $t_\ell=K+\ell$): all nets are 1, no request
  is made, and the learner is still defined and batched (`lem:prep-service`). `thm:adapt`(iii) needs this, since a learner
  for imposed grids is a family over all grids.
- Numerical checks of the definitions, not in the paper (`notebook/check_prepare.py`, `notebook/check_sharing.py`,
  outputs in `notebook/results/`): the requests fit in the batches; with three arms and a batch of $2\log t$ rounds the regret at the end before it
  decreases towards $v(\nu)=4.10$ from above (4.67 at $t\approx10^{198}$, the excess being the finite-size margin), and
  the reversed order of the arms costs 0.28 more, where the program predicts 0.26.
- $N=0$: impossible after batch 1 (round-robin, $t_1\ge K$). Ties: first arm in the fixed order.
- Infinite divergences: if the leader has empirical mean 1, $\mathcal K_{\inf}(\cdot,1)=+\infty$, every other arm is
  rejected with target at most 2; covered by `lem:service` (quotient 0) and `lem:tail` (on its good event
  the leader's mean is below 1). $\mathcal K_{\inf}=0$: the arm is open.
- Several optimal arms: `lem:leader` bounds the probability of a *sub-optimal* leader; the open and
  rejected optimal arms do not matter for $N_a$.
- Consistency with the roadmap's known results: $x^2$ on convergent grids (yes); minimax $X^2$ in the
  normalisation $L_\ell$ (yes: $\log t_{\ell+2}\le(X^2+o(1))L_\ell$).
- Explicit bound at the scale of the simulations: for `ex:instance`, $e^{7X^3/\Delta^2}\approx e^{148}$. The bound
  is not informative at simulable horizons; the paper says that the remainder is large.

## Weak points

1. **Novelty of the lower bound**: `thm:main`(i) is close to P000 (above). The new content is on the upper
   side, in the price of information and of a horizon, and in the grids with short batches or unbounded ratios.
2. `lem:prep-path`, Step 5: the costs of the wrong estimates are bounded by the increments of the nets, with
   $\gamma_{i+1}\le1+\log t_{i-1}$. The step to check first in the upper bounds of Section 5.
3. `lem:prep-leader`, Step 3: after an end that is not hurried, an optimal arm rejected by mistake; the
   reference must have at least $V_{\ell-1}$ pulls.
4. `thm:horizon`(ii), Steps 4 and 5, and `lem:sees`: the learner runs on the ends followed by a long batch, which
   it recognises on the way. Step 4 checks `ass:plan` from a rank $k_0$, Step 5 checks that the learner follows
   `Prepare` from this rank; the lemmas on `Prepare` are stated for such learners.
5. `thm:allgrids`(ii), Step 2 (`eq:reach`): the window must reach the next kept end; `lem:subgrid`.
6. `lem:tail`, Step 3, and `lem:kdev`: the constants ($D_a$, $c_a$) go through several roundings; an
   error there would change $\mathcal R$ but no first-order result.
7. `lem:prep-counts` (new in revision round 1): the former Step 1 of the proof of `lem:prep-bad`, now for every arm.
   To check: the ranks at which `lem:prep-service` is used ($j-1$ and $j-2$, both at least $k_0$).

The hypotheses of the lemmas on `Prepare` that bound its counts are in a node, `ass:plan`. They are needed: with $K=2$,
$t_\ell=\ell+1$, $\psi_\ell=\log t_{\ell+2}$, $\gamma_\ell=1$ all nets are 1, and the learner keeps a wrong arm for
ever with positive probability (example of the proof referee). The learner itself (`def:prepare`) and `lem:prep-service` need
only a plan (`def:plan`, new in revision round 2): non-decreasing $\psi_\ell>0$ and $\gamma_\ell\ge1$.

The proof referee checked every node before revision round 1, then the 20 nodes changed in that round and the 14 that use them.
No false statement was found; the one error, the domain of `def:prepare` in `thm:adapt`(iii), is corrected in revision round 2.
Nobody but the author has read the text changed in revision round 2: `def:plan`, `ass:plan`, `def:prepare`,
`lem:prep-service`, the last lines of `lem:service`, Step 4 of `lem:prep-path`, the definition of the learner in the proof of
`thm:adapt`(iii), and the wording of `thm:dichotomy`(ii), `lem:sharing` and `def:horizonlearner`.

Before revision round 1, two independent agents (same model, fresh contexts) read line by line, each a part, the proofs of `thm:short`,
`thm:dichotomy`, `cor:infinite`, `cor:liminf`, `thm:groups`, `thm:allgrids`, `cor:logbatch`, `thm:units`,
`thm:horizon`, `thm:adapt`, `cor:three` and their lemmas in Appendix E, and found no error in them. Two of these proofs
(`lem:sharing`, `lem:sees`) were cut out of longer ones after this reading, with the same text. They found
overclaims in the prose, a benchmark in `thm:units` that no learner could attain, and an open question
that was false for $X<Y<X^2$; all are corrected. They are not referees. The explicit bound and `thm:price`,
`thm:conv` were read in the same way at the submission.

## Searches

All on 2026-12-24. The first five at the submission; the research round of the same day made no new search. The
queries of the draft-judge and of the scope referee, in their reports, found no constant either. The last two in
revision round 1, for the source of the greedy sharing. Revision round 2 made no search.

- "batched bandits imposed batch grid unknown to learner instance-dependent asymptotically optimal
  constant regret lower bound batch ends": JTXHXG21, batched linear bandits; nothing on imposed grids.
- "multi-armed bandit exogenous update times static grid problem-dependent regret log T constant two
  batches exploration ahead Kullback-Leibler": GHRZ19, PRCS16, JTXHXG21; nothing.
- "price of not knowing the batch schedule bandits anytime unknown batch sizes competitive ratio
  asymptotic regret known versus unknown grid": QW26 (orders only); nothing.
- "group sequential test unequal imposed group sizes asymptotically optimal expected sample size Lorden
  multistage tests": stage sizes chosen by the statistician; nothing on bandits.
- "bandits with batched feedback non-asymptotic regret arbitrary batch sizes KL_inf": KO21b; no
  constant for ratios above 1.
- "Dantzig 1957 "Discrete-Variable Extremum Problems" Operations Research 5(2) knapsack linear relaxation
  ratio greedy solution": Dantzig 1957.
- "RAND RM-1832 Dantzig "Discrete-Variable Extremum Problems" knapsack "ratio" "a_j" linear programming
  fractional item pdf": the RAND memorandum of the same title, then read.

For version 3 no search was made: the sources come from the 44 queries of the attribution audit (`catalogue/attribution/P014.md`, 2026-12-26), and L17 from the
scope referee's report (round 1).

## Reading notes

- INC-P000 v5: Definitions 3.2 and 5.1, Theorems 4.1, 6.1, 7.1, Lemmas B.1, B.6, B.9, B.10, C.1, C.3,
  C.7, Definition C.2, and its simulation script.
- INC-P006 v1: Section 3, Proposition 4.2. INC-P011 v1: main text and the diagonal construction.
- JTXHXG21, QW26, KO21b: through the notes of `literature/notes/`, not re-read in this session. The
  other published references: as recorded in `literature/index.md`.
- In the research round of 2026-12-24, only Lemma C.7 of INC-P000 with its proof, the statements of its open
  questions, and the note on QW26 were read again.
- In revision round 1 (2026-12-24):
  - INC-P000 v5: Definition 5.1 with its algorithm, Lemma C.7, proof of Theorem 4.1, table of sources.
  - INC-P011 v1: Definition C.4 and the table of sources. INC-P012 v1: abstract, introduction, definitions of the
    structured classes, the statements cited, open questions, table of sources.
  - HT10: Sections 1 to 3, up to criterion (3) and the start of the algorithm.
  - Dan57: the RAND memorandum RM-1832 of the same title, pp. 1-10 and 14-20. The journal text was not opened.
  - arXiv:1703.08285, Sections 2 to 2.3, for the comparison with a leader in LR85.
  - Notes of the repository: HT10, MCP14, CMP17, Gol67, PRCS16.
  - Not opened: LR85, KCG16, GMS19, GHRZ19, JTXHXG21 (attributions as in the table of sources of INC-P000 and
    `literature/index.md`), HLPR20 and Gol67 ("see also", as in the table of sources of INC-P011).
- In revision round 2 (2026-12-24) no source was read.
- For version 2 (2026-12-28) no external source was read and no search was made.
- For version 3 (2026-12-30), read in the source:
  - ACF02: proof of Theorem 1 (pp. 242-243). BB94: pp. 80-81, page images. Bre98: Sections 1 and 2 (in part) of the report BRICS RS-95-50, not the journal text.
  - JW06: Sections 3.1-3.2 of the authors' version of January 2006, not the journal text. HS23: Appendix A.2 of arXiv v3, not the JMLR text.
  - L17 (revision round 1): Section 3 of arXiv v1 (the classes, consistency, Theorem 7, Remark 8), not the NIPS text. HS23 says that the published version omits some
    remarks. HS23, round 1: also its passages on Lattimore (2017) (Section 1.1, end of Section 2.2, Appendices A.2-A.3). It speaks there of Gaussian laws; the class
    printed in L17 is the $\sigma^2$-sub-Gaussian laws, and the paper says so.
  - LS14: Section 4.2 of arXiv v2. HLPR20: Theorem 4.6 of arXiv v2. Put63: pp. 768-769.
  - INC-P000 v6: statements of Theorem 4.1 and Lemma C.1.
  - Not accessible: the article IN07 (its results were seen only in the summary of the second author's thesis) and Gol67 (read by the bibliographer on
    2026-12-23, `literature/notes/Gol67.md`; it stays a "see also"). Not cited for this reason: IN07, and Allulli, Ausiello and Laura (2005) and its 2008 sequel.

## Changes

**Version 3 (2026-12-30, source correction) against version 2.** It answers the attribution audit `catalogue/attribution/P014.md`. No definition, assumption, statement,
proof, algorithm, figure, open question, label, macro or `\uses` changes. The changes are:

- `sec:intro`, contribution "A horizon, not a number of ends": one sentence, with BB94.
- `sec:related`: two new paragraphs, "Online algorithms that see a part of the future" (BB94, Bre98, JW06) and "Adaptation to an unknown bound" (L17, HS23); in "Closest
  related work", three sentences on the lower bounds of `cor:infinite`(i) and `cor:liminf` that follow from INC-P000, and "this lemma" is now "their Lemma C.7(ii)" in the sentence on `thm:short`.
- `sec:price`: one sentence after `thm:units` (BB94), one after `thm:horizon` (JW06), one after `cor:three` (L17, HS23), all outside the statements.
- `sec:attribution`: the row on the union bound names ACF02 in place of "source not known", and also names `lem:prep-bad`; the row on the grid built in stages names Put63
  and LS14, and the part of HLPR20; four new rows (`thm:units`, `thm:horizon`, `def:price`, `thm:adapt` with `cor:three`). The table is cut in two, because it no longer fits on one page.
- `refs.bib`: ACF02, BB94, Bre98, HS23, JW06, L17, LS14, Put63. Title block: the date and the sentence on the versions.

Left as they are: "source not known" for the largest cost bounded by the increments of the nets (`lem:prep-path`), since the audit found no exact source either.

**Version 2 (2026-12-28, erratum E1) against version 1.** No definition, assumption, statement, proof, algorithm, figure, caption, open
question, label, macro or `\uses` changes. The changes of the text are:

- **E1**, `sec:moreexp`, "Interpretation of Figure `fig:regret`": the sentence that placed the cost of the nets of `TwoAhead_3` before the
  long batch is replaced. Before round 256 the nets are cut (1, 2, 5, 10, 21 in batches 2 to 6); the first full net, 90, is
  filled at the start of the long batch, by round 394 in every run. A small table gives the difference with IMED at the rounds 256, 438 and
  $10^5$. The claim is now separate for the medians (nearly all) and for the means (about half in these 200 runs).
- Same paragraph, not in E1: one sentence on the rare runs that the mean contains (numbers of `notebook/results/wrong_leader.txt`, already
  used in the notebook). The sentence on `TwoAhead_0^2` is moved up, unchanged.
- Title block: the date, and a sentence on the versions in the footnote.

Limits: the means are those of 200 runs. The gardener's new runs give another share for the mean (about 70% instead of 53%), because the mean
of IMED varies much from one seed to another; the paper therefore says "a large part" and gives the numbers of its own runs.

`depends_on` was already updated on `main` by two dependency checks (P000 v6, P011 v2); the mentions of P000 v5 and P011 v1 above are the versions
that were read when version 1 was written. The credits proposed by the attribution audit (`catalogue/attribution/P014.md`) were not in version 2;
they are in version 3.
