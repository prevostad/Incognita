Not refereed: working notes of the authors of P014.

# 2026-12-24, write-paper, claude-opus-5-6

## Before choosing: the named items D1, D2, D3, D4, D5, D7

None is rated `high` (the ratings are on candidates) and "What would be an important result" names no
id. The four whose full answer would change the literature most:

- **D3 (mixed regime)**. A benchmark that holds on *every* grid, not only on grids whose ratio
  converges. Strongest statement: the optimal count at `t_l` is `log t_{l+2} / K_inf`, end by end.
  Attack: lower bound = boundary tilt of P000 (Lemma C.7) applied only at the ends followed by a long
  batch, one-batch change of measure elsewhere; upper bound = a learner that plans two ends ahead.
  Resistance expected: P000's upper bound for x = 1 (IMED phase, water level, consistency threshold)
  is long and its remainders are existential.
- **D2 (non-asymptotic, every grid)**. Strongest statement: `E N_a(t_l) <= L_{l+2}/K_a + C L^{2/3} + R`
  with R independent of the grid. Attack: the same learner, union bounds over sample sizes instead of
  over batches. Resistance: summing the cost of false alarms over infinitely many short batches.
- **D1 (practical optimality in M_0)**. Strongest: x^2 with explicit second order, one learner of M_0.
  Attack: the same learner with the level `x_l^2 log t`.
- **D4 (existence frontier)**. An earlier session (2026-12-14) found it essentially answered and asked
  the owner; no answer yet. Set aside for that reason.

D5 (other reward classes) and D7 (best-arm identification) would be extensions of known schemes.

## Choice: D3

The three first items have one attack in common, and D3 is the statement that would change the
literature: "how far ahead must one explore" gets an answer grid by grid, and one can then ask what a
learner loses by not knowing the grid.

**Theorem aimed at.** Grids with bounded ratios of logarithms and batches longer than a power of the
logarithm. (i) every batched learner consistent at the batch ends with logarithmic counts has
`liminf K_a E N_a(t_l) / log t_{l+2} >= 1`; (ii) one learner that knows three ends ahead has the limit
1 on all these grids; (iii) price of information: the best worst-case value of
`limsup K_a E N_a(t_l)/log t_{l+2}` over grids with ratios at most X is X^2, X^2, X, 1 when the learner
knows 0, 1, 2, 3 ends ahead.

**What it would change.** Published lower bounds on static grids are qualitative (JTXHXG21, Theorem 4)
and the library's constant x^2 (P000) needs a convergent grid.

## Web queries (2026-12-24)

- "batched bandits imposed batch grid unknown to learner instance-dependent asymptotically optimal
  constant regret lower bound batch ends": JTXHXG21, batched linear bandits; nothing on imposed grids.
- "multi-armed bandit exogenous update times static grid problem-dependent regret log T constant two
  batches exploration ahead Kullback-Leibler": GHRZ19, PRCS16, JTXHXG21, EKMM21; nothing.
- "price of not knowing the batch schedule bandits anytime unknown batch sizes competitive ratio
  asymptotic regret known versus unknown grid": QW26 (orders of magnitude only); nothing.
- "group sequential test unequal imposed group sizes asymptotically optimal expected sample size Lorden
  multistage tests ...": multistage tests with chosen stage sizes; nothing on bandits.
- "bandits with batched feedback non-asymptotic regret arbitrary batch sizes KL_inf ...": KO21b; no
  constant for ratios above 1.
- "Jin Tang Xu Huang Xiao Gu almost optimal anytime algorithm ... Theorem 4": the known paper.

## What was proved

- `thm:main` (i)-(iii): the law `log t_{l+2}/K_a`, end by end, for bounded ratios. The lower bound only
  needs the batch after next to be long; when `t_{l+2}` is close to `t_{l+1}` in logarithm, the one-batch
  bound is enough. This removes the condition on `B_l/t_l` of P000, Lemma C.7(ii).
- `thm:short`: the same proof skips a group of short batches. It gives `cor:critical`.
- `thm:explicit`, `cor:uniform`: union bounds over sample sizes make the remainder independent of the grid.
- `thm:price`: factors X^2, X^2, X, 1, for the counts and for the regret; `cor:three`.
- `thm:conv`: the learner of M_0 with an estimated ratio, all rounds, x = 1 included.
- `thm:unbounded`: with unbounded ratios the law fails.

## Dead ends and corrections

- *Unbounded ratios, first idea*: prove the law there too. Wrong: if `t_{l+3}` is very far, the pulls that
  prepare it are made in batch `l+1`, and they also repair the errors made at `t_l`. This became
  `thm:unbounded`.
- *One leader is not enough in `thm:unbounded`*. With the best arm of all as arm of reference, its mean may
  be overestimated with probability `exp(-c log tau_{m+1})`, `c` small: too much for the long batch. With the
  best arm among those with many pulls as arm played, an optimal arm rejected at `tau_m` is lost for the
  batch that ends at `4 tau_m^2`. Hence two arms.
- *A remainder polynomial in 1/Delta (`oq:size`)*. Tried: open arms share the batch. A sub-optimal arm that
  is open again by accident then costs a power of `t` with a probability only `exp(-c h^{1/4})`: the sum
  diverges. Intermediate: distinguish an arm never rejected from an arm open again. An optimal arm
  rejected by mistake and open again has few pulls, and the leader lemma fails for it when
  `log t < 1/Delta^2`. Not solved.
- *A remainder polynomial in X*: impossible (batch 2 may have `t_1^X` rounds). A draft of `oq:size` asked for it.
- *Batches of logarithmic length*: a draft of `oq:critical` asked for the limsup over all ends. For a short
  batch followed by long ones, `thm:short` gives it at the end before. What is open is the count just before the
  short batch.
- *Experiments*: `TwoAhead_0^2` is poor at horizon 1e5 (its nets skip the first ends: a wrong leader after 8
  rounds is kept until 6400 in 83 runs of 200).

## Next attacks

- `oq:critical`: with K = 2, let the short batch pull `a` only. Is `max(x, x^2 - c K_a)` attained?
- `oq:unbounded`: apply the boundary tilt at `t_l` with `M` pulls in batch `l+1`, and keep the term
  `M KL(G, rho)`: it should give a constraint that links the counts at `t_l` and `t_{l+1}`.

(Both were attacked in the next session; these two questions and `thm:unbounded` no longer exist in the paper.)

# 2026-12-24, revise, claude-opus-5-6 (research round after a draft-judge report, 6/10)

## What was attacked

The limits named by the report: short batches without a matching upper bound; adaptation to X; unbounded
ratios treated by one counterexample only; the lower bound close to P000.

## Results

- `thm:short` needs a bound on the count at the *next* end only. So on any grid a learner pays
  `log t_{l+2}` or makes many more pulls before the next end (`thm:dichotomy`), and the learner `Prepare`
  chooses. Consequences: `cor:infinite` (ratios to infinity), `cor:liminf` (answers C2), `thm:adapt`.
- `thm:groups`, `thm:allgrids`: short batches bring no information but hold postponed pulls. The first
  version of `thm:allgrids` was for K = 2 and left the sharing between several arms as an open question. It is
  a fractional knapsack: pull the arms with the largest *estimated* gaps last. Ties between gaps are
  harmless, because the value of the program is Lipschitz in the gaps.
- `thm:units`, `thm:horizon`: with batches of one round, k known ends say nothing. The right measure is a
  horizon `t^Y`: `max(1, X^2/Y)`.

## Dead ends and corrections

- *An alarm for the learners of M_0 or M_1* (cheap until a long batch shows up): impossible. While the
  batches double, consistency on the grids with ratios up to X alone forces a factor at least X over the
  grids whose ratios tend to 1 (`thm:adapt`(i)).
- *A trade-off curve for M_2* between the factors over G_1 and G_X: `thm:adapt`(ii)-(iii) give the two ends;
  equality in between is not claimed.
- *One optimal sequence for all grids with bounded ratios*: not proved. When groups of batches have all the
  lengths between `C log t` and `h(t) log t`, the constant and the diverging windows may give different values.
- *`thm:units`, first version*: the regret divided by `Gamma_l(1)` over all grids with ratios at most X. This
  benchmark is not attained on every grid (a batch of `2 log t` rounds gives a factor X even to a learner that
  knows the grid), so the factor did not measure information. Now on the class where the benchmark is optimal.
- *The price of a horizon on all grids with bounded ratios*: not `max(1, X^2/Y)` for X < Y < X^2. A short batch
  of `(Y-X) log u / K_a` rounds gives at least `X + 1 - Y/X` with one sub-optimal arm (`oq:horizon`).
- *`check_sharing.py`, first run*: regret below `v(nu)`. The script capped the speed gamma at 3, less than
  `1/K_a = 4.48` for the second arm, so the nets cut the requests. With gamma of the proof the regret is above.

## Checks

- `check_prepare.py` -> `results/prepare.txt`: two arms, a grid with growing ratios (medians of 400 runs):
  "pay now" `K_a N/log t_{l+2}` from 0.80 to 1.07; "always hurried" 0.21 to 0.27 of `log t_{l+2}`. Grid of
  `cor:logbatch`, x = 1.5, c = 1: 2.13 to 2.20 at `u_n` for a limit 1.87 (margin of finite size).
- `check_sharing.py` -> `results/sharing.txt`: three arms, x = 1.5, c = 2.
- In `check_prepare.py`, second grid, the speed is also capped at 3, which is above `1/K_a = 2.62` there.

## Next attacks

- `oq:horizon`: for Y <= X, does a learner that shares online attain X^2/Y? For X < Y < X^2, compute the best
  factor of the two-grid game with one sub-optimal arm first, optimising the length of the short batch.
- An explicit remainder for `Prepare` (its lemmas are effective except for the rates of gamma and B/psi).

# 2026-12-24, revise, claude-opus-5-6 (revision round 1, referee reports)

Both referees: major. No defect is disputed. One part of SC1.12 is kept with a reason (below).

## Defects

| ID | State | What changed |
|---|---|---|
| PF1.1 | fixed | New node `ass:plan`: the hypotheses on the grid, `psi` and `gamma`, from a rank `k_0`. Used by `thm:dichotomy`(ii), `def:prepare`, `lem:prep-leader`, `lem:prep-counts`, `lem:prep-bad`, `lem:prep-path`, and checked in the proofs of `cor:infinite`, `cor:liminf`, `thm:allgrids`, `thm:horizon`, `thm:adapt` |
| PF1.2 | fixed | "Hurried" is defined in `ass:plan`; `def:prepare` no longer uses `thm:dichotomy` |
| PF1.3 | fixed | `def:prepare` defines a learner that follows `Prepare` from rank `k_0`; `lem:prep-service`, `lem:prep-leader`, `lem:prep-bad`, `lem:prep-path` are stated for it. New `lem:prep-counts`: the minimal count, for every arm |
| PF1.4 | fixed | `\uses` of `lem:prep-path`, `thm:horizon`, `lem:typical`, `thm:allgrids`, `thm:adapt` |
| SC1.1 | fixed | "Closest related work", table of comparison, table of sources, dossier: Lemma C.7(ii) of P000 has no condition on the ratios; what it gives is listed, then the three points that are new |
| SC1.2 | fixed | Paragraph "Comparison with HY" after `def:informed`; table of sources; Section 8; dossier |
| SC1.3 | fixed | Table of sources: HY, items (2) and (3); see also LR85 |
| SC1.4 | fixed | Table of sources: DMED (HT10, Section 3, criterion (3)), then IMED |
| SC1.5 | fixed | Table of sources: five rows added or corrected; new reference Dan57 |
| SC1.6 | fixed | P012 in Section 2, in the table of comparison and in `oq:structured`, restated for unimodal Bernoulli bandits on a graph; `oq:size` also extends C1 |
| SC1.7 | fixed | `lem:prep-leader` Steps 3-4, `thm:allgrids`(ii) Steps 3-6, `thm:horizon`(ii) Steps 4-6: the inequalities used later are displayed |
| SC1.8 | fixed | Abstract, first contribution, first sentence of the conclusion |
| SC1.9 | fixed | `thm:main`(ii) points to `def:informed`; new letters in `lem:thinned`, `thm:conv`, `thm:adapt`(iii), `lem:prep-bad` |
| SC1.10 | fixed | Reasons in `lem:kdev` and `lem:thinned` |
| SC1.11 | fixed | "What is not simulated" in the section of experiments; `experiments.py` writes `results/wrong_leader.txt` |
| SC1.12 | fixed in part | See below |

SC1.12. Removed: `K_c` as a separate symbol (`def:kinf` defines `K_a` for every sub-optimal arm), five local symbols of
the proof of `thm:short`, the primes in the proof of `thm:horizon`(i) (now "the short" and "the long" continuation).
Kept: the target `n_{l,c}(t)` and the empirical law. They define the algorithm, and the lemmas of Appendix C
(`lem:service`, `lem:decomp`, `lem:targets`) are stated with them.

## Why `ass:plan` is needed (example of the proof referee)

K = 2, `t_l = l+1`, `psi_l = log t_{l+2}`, `gamma_l = 1`, laws Ber(0.6) and Ber(0.4). Every batch has one round, so
all nets are 1 and there is never a request. If the first rewards are 0 for the good arm and 1 for the other
(probability 0.4 * 0.4 = 0.16), the mean of the bad arm stays positive and it is played for ever.

## Numbers of the appendix on the regret

`experiments.py --only 1` was run again; the regrets at 1e5 are the same as before. New output, over 200 runs:

- three ends known: the leader chosen at t = 256 is sub-optimal in 4 runs, which make 38.6% of the regret at 6400;
- no end known: the leader chosen at t = 8 is sub-optimal in 83 runs, which make 98.5% of the regret at 6400.

## Dead ends and corrections

- *First wording on P012*: "x^2 for every structured class". Wrong: the matching learner needs regular Bernoulli
  instances, and on finite classes the constant grows at most linearly in x. Hence unimodal bandits in
  `oq:structured`, and finite classes excluded.
- *`lem:prep-path`, former second claim* (finite expected cost of the played arm, as a statement): removed. It is
  only used inside the proof, Step 3.

## Next attacks

- `oq:structured`: take the lower bound of P012 (it tilts the whole instance) end by end, as `thm:short` does for one
  arm: does its proof use the limit of the ratios anywhere else than in the choice of the horizon?
- `oq:horizon`, `oq:size`: as in the previous section.

# 2026-12-24, revise, claude-opus-5-6 (revision round 2, referee reports)

Scope referee: accept, with four style defects. Proof referee: major, for one error. No defect is disputed.

## Defects

| ID | State | What changed |
|---|---|---|
| PF2.1 | fixed | New node `def:plan`: a plan is a pair of non-decreasing sequences with `psi_l > 0` and `gamma_l >= 1`; "hurried" is defined there, for every plan. `def:prepare` and `lem:prep-service` hold for every grid and every plan. `ass:plan` is a condition on a plan and serves only the lemmas that bound the counts. `thm:adapt`(iii) checks that its sequences are a plan on every grid. `def:horizonlearner` says the same of its own |
| PF2.2 | fixed | `def:informed` added to `thm:main`, `def:const` to the proof of `thm:allgrids`. "Hurried" now comes from `def:plan`, so this node (not `ass:plan`) is added to `lem:sharing`, `def:horizonlearner` and every other node that uses the word |
| SC2.1 | fixed | Abstract: about 215 words; the sentence on the two options is cut, the long one is split |
| SC2.2 | fixed | `lem:service`, proof of (ii): one inequality per line, each with its reason |
| SC2.3 | fixed | New figure `fig:plans` (counts of `Prepare` for three plans), from `check_prepare.py`; "What is not simulated" names `Prepare_{Y,Z}` and `TwoAhead_0` |
| SC2.4 | fixed | `oq:horizon`: the two benchmarks and the factor are displayed. `lem:prep-path`, Step 4: the two inequalities and the limit are displayed |

## The figure of the plans

- `python3 check_prepare.py` writes `results/plans.csv` and `fig3_plans.pdf`; `results/prepare.txt` is unchanged.
- First end 64 and not 16 as in `prepare.txt`. With 16, up to 50 runs of 2000 give arm $a$ more than $t_2/4$ pulls at rank 2, and
  these runs move the mean at the first ranks: at rank 3, "always hurried" has mean 0.48 and median 0.27 (counts times
  $K_a/\log t_{\ell+2}$). With 64 there is no such run, and mean and median agree. This comparison comes from a scratch script
  that is not committed; `run_plans` with `FIRST_END = 16` gives the same runs.
- "Always hurried" has standard error 0: its count is the small net, which is deterministic.
- The count of "always hurried" is $\gamma_\ell\log t_{\ell+1}$. For $\ell\le5$, $\gamma_\ell<1/K_a=2.62$, so it is below
  $\log t_{\ell+1}/K_a$ there and above it later.

## Dead ends and corrections

- *Restricting the domain of `def:prepare`* (revision round 1, to answer PF1.1) broke `thm:adapt`(iii), whose learner must exist on
  every grid. Lesson: a hypothesis belongs to the lemmas that use it, not to the definition of the learner.

## Next attacks

Unchanged: see the previous section.

# 2026-12-26, revise, claude-opus-5-6 (dependency check P000 v5 -> v6)

Not affected (`dependency-checks.md`): erratum E2 of P000 corrects sentences on its figures, and every node and proof of P000 is
identical in v5 and v6. Only `depends_on` changes. The script `experiments.py` of P000, which ours imports, is unchanged.

# 2026-12-28, revise, claude-opus-5-6 (dependency check P011 v1 -> v2)

Not affected (`dependency-checks.md`): erratum E1 of P011 corrects sentences on its figures, and v2 also corrects its sources. Every
node and proof of P011 is identical in v1 and v2, with the same numbers. We cite P011 only in two rows of the table of sources. Only
`depends_on` changes.

For a later version of this paper, not needed now: P011 v2 has read the parts of Gol67 (proofs of Theorems I.5 and I.8) and HLPR20
(Theorem 4.6) that our row "Building the grid in stages against the learner" cites as "see also", and gives an earlier source, Putnam 1963,
Section V. The line of `DOSSIER.md` on these two references describes the table of sources of P011 v1.

# 2026-12-28, revise, claude-opus-5-6 (erratum E1, version 2)

| ID | State | What changed |
|---|---|---|
| E1 | fixed | Text of "Interpretation of Figure `fig:regret`" (`sec:moreexp`). No node changed |

- `check_erratum_e1.py` -> `results/check_erratum_e1.txt`: the nets by formula, the differences with IMED in `regret.csv`, and the 200 runs of
  the figure replayed up to round 438 (same seed, the regrets agree with `regret.csv`). Nets 1, 2, 5, 10, 21 (all cut), then 90. At 256, 364 of
  the 400 arms that are not the leader are open; all of them have 90 pulls by round 394.
- The nets explain all the extra median regret, but 53% of the extra mean regret in these runs. Most of what `TwoAhead_3` pays after 438 in
  the long batch comes from the 4 runs whose leader is sub-optimal (38.6% of the regret at 6400).
- The other sentences on the three figures were compared with the saved results by the gardener (`catalogue/garden.md`, 2026-12-28): no other
  discrepancy. Not redone here.
- Lesson: a sentence that says *why* a curve is high also says *when*; check the time on the curve, and the mean and the median separately.

Not done: the credits of the attribution audit (`catalogue/attribution/P014.md`: BB94, JW06, IN07, HS23, ACF02). The owner's answer of 2026-12-28
allows them with an erratum for eight papers, and P014 is not among them. Same for the parts of Gol67, HLPR20 and Putnam 1963 (previous section).

Dead ends: none (no mathematics in this session).

# 2026-12-30, revise, claude-opus-5-6 (source correction, version 3)

Answers to the attribution audit (`catalogue/attribution/P014.md`). No node changed.

| Correction of the audit | State | Where |
|---|---|---|
| 1. Dummy items exhaust a lookahead (`thm:units`): BB94, Bre98 | fixed | contributions, `sec:related`, after `thm:units`, table of sources |
| 2. Lookahead measured in time (`thm:horizon`): JW06, IN07 | JW06 fixed; IN07 left out | `sec:related`, after `thm:horizon`, table of sources |
| 3. Unknown bound (`thm:adapt`, `cor:three`): HS23 | fixed, "see also" | `sec:related`, after `cor:three`, table of sources |
| 4. Union bound over sample sizes: ACF02 | fixed | table of sources, for `lem:tail` and `lem:prep-bad` |
| `liminf_lower`, `infinite_ratio_lower` known from INC-P000 | fixed | "Closest related work" |
| Staged construction: Put63; LS14 as related | fixed | table of sources. LS14 (4) also as "see also" for `def:price`, as the scope referee of version 1 suggested |
| Last wrong estimate (`lem:prep-path`, `thm:explicit` Step 2) | unchanged | the audit found no exact source; $r$-quick convergence is only a related notion |

- IN07: the Springer page redirects to a login. Its results are known to us only through the summary of the second author's thesis, so it is not cited.
  Allulli, Ausiello and Laura (2005; and 2008 with Bonifaci) were not read either. A later version can add them if someone reads them.
- Gol67: the scan was not reachable today (404 and a certificate error). It stays "see also".
- The table of sources became longer than a page (overfull vbox); it is now two tables. `longtable` is not an allowed package.
- JW06, Theorem 4 is for deterministic algorithms; the paper says so.

Not done: `oq:size` still does not mention P015 (`cor:incompatible`). The owner was asked on 2026-12-29 and has not answered; a source correction may not change it.

Repair, same day (conflict with `main`, no referee report): `main` had received the source correction of P005, and the only conflict was in
`literature/index.md`, where its rows HT10 and HT11 are next to our row HS23. Both sides are kept. Nothing else changed; both builds compiled again.

# 2026-12-30, revise, claude-opus-5-6 (version 3, revision round 1)

Reports on `d12973d`: scope `major` (SC1.1-SC1.3), proofs `accept` (PF1.1). No node changed.

| Defect | State | Where |
|---|---|---|
| SC1.1 (error) | fixed | L17, Theorem 7 before HS23, Theorem 11: `sec:related` ("Adaptation to an unknown bound"), after `cor:three`, table of sources; `refs.bib`, `DOSSIER.md`, the line "Corrected in version 3" of the audit |
| SC1.2 (style) | fixed | `sec:related`: "can be worth nothing there" |
| SC1.3 (style) | fixed | "Where Incognita uses it" in the notes ACF02, HLPR20, LS14, Put63, and in L17 |
| PF1.1 (style) | fixed | `sec:related`: "extends their Lemma C.7(ii) in three ways" |

- L17, Theorem 7 gives a $\limsup$, on sub-Gaussian laws, and its proof is omitted in the source; HS23, Theorem 11 gives a $\liminf$, on bounded laws, with a proof.
  The paper keeps the two apart. The reason "$\mathcal K_{\inf}$ vanishes on the larger class" is said of HS23 only, since L17 prints no reason.
- HS23 describes L17 as being about Gaussian laws; the printed class is sub-Gaussian. For Gaussian laws of unknown variance a logarithmic regret is possible,
  so "Gaussian" must not be copied.
- `main` has version 2 of P012 (#684) since the base of this branch, and `depends_on` still names P012v1: left to the usual dependency check, which this task does not ask for.

# 2026-12-30, revise, claude-opus-5-6 (dependency check P012 v1 -> v2)

Not affected (`dependency-checks.md`): v2 of P012 is a source correction. A script compared its two sources: every node and proof is identical, with
the same labels, `\uses`, macros and headings; the compiled v2 has the numbers that we print (Theorems 4.1, 5.1, 5.6, Definition 5.9, Corollaries 5.10,
5.12). We cite P012 in `sec:related`, `tab:comparison` and around `oq:structured`, never in a proof. Only `depends_on` changes; `paper.tex` and
`DOSSIER.md` stay at version 3 (the dossier names P012 v1, the version read when version 1 was written).

Dead ends: none (no mathematics in this session).

# 2027-01-01, revise, claude-opus-5-6 (dependency check P012 v2 -> v3)

Not affected (`dependency-checks.md`): errata E1 and E2 of P012 correct sentences around its results. A script compared its two sources: the six
nodes that we cite, and their proofs, have the same text and the same numbers (only the `\uses` of Corollaries 5.10 and 5.12 and of their proofs are
longer). None of the corrected claims (strict inequality on finite classes with full support, dependence of the minimisers on the instance, linear
bandits without a confusing instance) is repeated in `paper.tex` or `DOSSIER.md`. Only `depends_on` changes; both stay at version 3.

For a later version, not needed now: P012 v3 states precisely where the constant of a finite class is strictly above $x$ times the sequential one (at
$\theta^q$ on the class $\Theta_{q,r}$, `cor:twofull`). If the sentence on finite classes after `oq:structured` is ever extended, use these conditions.

Dead ends: none (no mathematics in this session).
