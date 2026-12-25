# Dossier of P016-value-of-source-data, version 1

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted (the roadmap has none).

## Roadmap correspondence

- Items served (`directions` of META.toml): **C7**, **D1**, **D2**.
- **C7** (P013v1 `oq:random-lower`; interest high) asks, for $d\in\{\mathrm{TV},\mathrm{KS},W_1,\mathrm{mean}\}$ and
  adaptive source sizes with $\mathbb E N'_k(T)<\infty$, whether every consistent learner on $\Theta$ satisfies
  $\liminf_T\mathbb E N_a(T)/\log T\ge\liminf_T\mathbb E[D_a(N'_a(T)/\log T)]$, or whether a learner can beat this quantity.
  Answer:
  - *yes for every arm that is not critical* ($b_a\ne\mu^\star$, or $\mu^\star=1$, or $\mathcal K^\infty_a=\infty$): `thm:main`(iii), with no moment condition, for learners
    consistent for the strategy at hand only (a larger class than C7's), and in the stronger form of a bound in probability (`thm:main`(ii));
  - *yes for critical arms when $N'_a(T)/\log T$ is tight*: `thm:main`(i), (iii);
  - *narrowing*: C7 lets the sizes be any measurable function of the source stacks. The two answers above hold for size rules (case (A) of `ass:pair`). For other sizes they need case (B):
    a learner consistent for all deterministic sizes, and $\log(1+\max_jN'_j(T))/\log T\to0$ in probability. Sizes that look at unseen values and reach a power of $T$ are not covered, even
    for a learner consistent for all strategies; `prop:peek` does not settle them, since its learner is consistent for one strategy only. The paper says so after `thm:main`;
  - *no for critical arms with $N'_a(T)/\log T\to\infty$*: `thm:tight` gives a learner consistent for every source strategy with
    $\mathbb E N_a(T)=O(1)$, while $\mathbb E[D_a]\ge1/\mathcal K^\infty_a$, positive for instance for the mean drift (`ex:boundary`);
  - the upper bound of P013 is therefore exact; `cor:exact` gives a learner that attains the constant in $L^1$, on the closed class as well (P013 `thm:fast` is stated for strict drift).
- **D1** states a conjecture of the owner (2026-12-05): for the mean drift, a suboptimal arm with $\mu'_a<\mu^\star-L_a$, every learner of one of the
  four drift classes of P008 and every source strategy with finite expected sizes,
  $\liminf_T\mathbb E[N_a(T)]/\ln T\ge\liminf_T\mathbb E[(1-\mathcal K'_aN'_a/\ln T)_+]/\mathcal K_a$. This is `thm:several` with $m=1$ (second display), for each of the four
  sets, written $\Theta_1,\Theta_1^<,\Theta_1^+,\Theta_1^{+,<}$ in the paper ($\mathcal P_L$ and its variants in P008). Both parts (a) (sizes independent of the source values) and (b) (sizes that depend on them) are covered by
  case (A) of `ass:pair`. No hypothesis like that of K7(a) is needed: the learner is only consistent for the strategy at hand.
  Symbols: $\mathcal K_a$, $\mathcal K'_a$ of D1 are $\mathcal K_a$, $\mathcal K^{(1)}_a$ here; $\ln$ is $\log$.
- **D2** (the case $\mu'_a=\mu^\star-L_a$ with $\mathbb E N'_a/\log T\to\infty$): Section `sec:boundary`. There is no constant: `prop:scale` (each learner has a rate
  up to which the classical constant persists), `thm:tight` (each rate is beaten by a learner, with $O(1)$ pulls), `cor:nobest`. The same learner is first-order optimal on
  the whole closed class $\Theta$, best arm at its own boundary included (`thm:tight`(i)). `prop:price` measures what is given up: a regret larger than a power of $T$ at gaps of order $1/\sqrt{g(T)}$, for every learner that profits.
- What the items ask that the paper does not give: the exact exponent of the price of a rate (`oq:rate`); any second-order term (`oq:second`); for several sources, no upper bound (that of K6 is quoted).
- Not declared: the lower-bound half of D4 for independent or dependent sources with a mean drift (`thm:several`, $m\ge2$), which matches K6.
- Library open questions touched: P008 `oq:fluctuations` (D1) and `oq:boundary` (D2); P010 `oq:constants`, first question: yes. The infimum over $\mathcal C_{\det}$ of the lower limit is
  $D_a(c)$: lower half by `thm:main`(iii) with deterministic sizes, upper half by `cor:exact`, since Capped-Transfer is in $\mathcal C_{\det}(\Theta)$. Stated after `cor:exact`.
- Acceptance criteria of the roadmap, one by one:
  1. Source model, drift, consistency class, criterion in the main result: `thm:main` with `def:model`, `def:size-rule`, `def:class`, `ass:pair`. Met.
  2. Closest known, and why it is not a corollary: below, and Section `sec:related`. Met.
  3. One explicit (target, source, size strategy) satisfying all the hypotheses: `ex:informative` (three size rules) and `ex:boundary`. Met.
  4. Lower bound with its class of learners: $\mathcal C(\mathcal I,N')$ and $\mathcal C_{\det}(\mathcal I)$, `def:class`. Algorithms completely defined: `alg:tight` with
     `def:rounded`, `def:tight`, `eq:tau`. Met.
- Conventions changed: the source stacks are indexed by a finite set $\mathcal J$, so that one model covers one and several sources; $\mathcal K_{\inf}$ is defined with
  $m(Q)\ge\mu$ as in P013 (P008 uses the strict inequality; equal below $1$, explained in Appendix `sec:cited`); $L\in(0,\infty)^K$ instead of $(0,1)^K$; the class of learners is not that
  of PMRM26, P008 and P013: in case (A) the learner is consistent for one strategy only, the one at hand, which makes the lower bounds stronger.

## Closest known

- **K2** ([PMRM26, Theorem 2]) and **INC-P008 `thm:main`**: the bound $D_a(\mathbb E[N'_a]/\log T)$. Attempt to derive `thm:main` from it: the bound averages $N'_a$
  before the positive part, so by Jensen it is weaker; applying it conditionally on $N'_a=n$ fails because the learner is not assumed consistent conditionally on the size, and,
  when the sizes depend on the source values, conditioning changes the law of these values. `prop:exchange` avoids conditioning.
- **K3** ([PMRM26, Theorem 3]), **K6** ([PMRM26, Theorem 6]): upper bounds. `thm:several` is the matching lower bound at $\mu^\dagger=\mu^\star$. No lower bound follows from them.
- **K4** ([PMRM26, Proposition 4]): K2 and K3 agree when $\mathbb E|N'_a-\mathbb EN'_a|=o(\log T)$; `thm:several` removes the condition, except at the boundary with large sizes.
- **K5** ([PMRM26, Theorem 5]): misspecified drift; not used. Attempt to derive `thm:tight` from it by running KL-UCB-Transfer with a wrong bound $L_k\pm s$: for fixed $s>0$ the
  constant changes, and a vanishing $s$ needs constants uniform in $s$, which K5 does not state. With $L_k+s$ a critical arm still costs a constant times $\log T$: only the drop rule removes it.
- **K7(a)** ([PMRM26, §4.2]): the example $N'_a\in\{0,T\}$, solved there by conditioning on $\{N'=0\}$ for a learner whose restriction to no source data is consistent.
  `thm:main` contains it, without that hypothesis, and the paper credits the example.
- **K7(b)**: unknown $L$; unrelated.
- **K8**: KL-UCB-Transfer, simulated in Section `sec:examples`.
- **[LR85]**: the argument in probability, without source data. Only the standard fact is used and credited; the proof is written in full (`lem:change`, `prop:general`). The source itself was
  not read (see Reading notes). What is added: the prior data in the likelihood ratio, the disappearance of the size rule, the partition of the ratio, and the sizes that are not size rules (case (B)).
- **[PMM25, Theorem 3]**: deterministic sizes, in expectation; same constant $D_a$. Our result with deterministic sizes gives it in probability.
- **INC-P013 `thm:fast`**: the upper bound $\mathbb E[D_a]$ for strict drift. `lem:opt` is a variant of its `lem:opt-fast`, `lem:sub` of its `lem:sub-sched`; both proofs are written in full because the
  drift bound is enlarged by $\sigma_t\to0$, and so is the precision. Attempt to derive `thm:tight`(i) from `thm:fast`: its constants blow up as $d(\nu_i,\nu'_i)\to L_i$ for the best arm. Attempt for (ii): at the
  boundary $D_a\ge1/\mathcal K^\infty_a$, so `thm:fast` only gives $O(\log T)$.
- **[CL24, Theorem 1]** (trade-off for learners that do not know the drift bound) against `prop:price`(i): there the offline law is kept and the drift changes, which is not allowed here (the drift
  bound $L$ is known and both instances satisfy it). The alternative of `prop:price` must move the source law, by $\sqrt{\log T/n}$, and the exponent $1-c^2/2$ is the cost of this move. CL24 is
  credited for the form of the trade-off only; the source of the shift is not known.
- **[CL24, Theorem 3]**: Gaussian laws, deterministic offline sizes, in expectation. The random size cannot be read into it.
- **[AJSS23, Appendix J]** (no drift, offline data from an unknown adaptive policy, one-parameter exponential families): Proposition J.1 is
  $\liminf_T(\mathbb E N'_a+\mathbb E N_a(T))/\log T\ge1/\mathrm{KL}$ for consistent learners, and Theorem J.2 an upper bound with the expectation outside the positive part (unit-variance Gaussian laws). So the gap closed
  here for a drift exists there too. `thm:main` does not contain this case ($L>0$), but `prop:exchange` allows any class of instances: this is `cor:same-laws`. Attempt to derive `cor:same-laws` from
  Proposition J.1: its proof averages the two counts together, so it gives only the positive part of the mean. The constant $8/\Delta_a^2$ of Theorem J.2 is not the lower constant $2/\Delta_a^2$, so no
  exact asymptotics is claimed without drift.
- **[HZT26, Lemmas 11 and 21]** (no drift, a free budget of order $\log T$, one-parameter exponential families) against `cor:budget`: Lemma 11 bounds the regret through the expected numbers of free samples, and
  covers adaptive collection; Lemma 21 finds the best deterministic budget, in decreasing order of the gaps. Attempt to derive `cor:budget` from them: with a drift the source and target divergences differ and depend on $L$, so
  the alternatives must move two laws; their bound has no such alternative. The scheme (a bound through expected sizes, then an optimisation over the budget) does transfer: since $\mathbb E N'_k=O(\log T)$, the change of measure of
  INC-P008 `prop:fixed` with the alternatives of `thm:main` would give the lower bound of `cor:budget`. The paper says so. Random sizes are therefore *not* claimed as new in this corollary; the drift, the
  budget in expectation and the learner are.
- **[ZB17, Algorithm 1, Theorems 3 and 4]**, **[SBSS20, Algorithm 2, Theorem 6, Lemma 21]** (known bounds on the means) against `thm:tight`: a known ceiling is an infinite source. For a ceiling below $\mu^\star$ they have $O(\log\log T)$ and $O(1)$
  pulls; for a ceiling equal to $\mu^\star$ their upper bounds are of order $\log T$, and the lower bound of ZB17 assumes a ceiling above $\mu^\star$. Attempt to derive `thm:tight`(ii) by plugging an estimated ceiling into their pruning rule: the
  rule compares with known lower bounds, not with data, and their bounds are not bounded in $T$ at equality. The margin $\tau_t\to0$ and the leader are what make the boundary case work.
- **INC-P010 `prop:subpoly`** against case (B) of `prop:exchange`: same union over the sizes, for size rules bounded by a deterministic $T^{o(1)}$; it transfers consistency, not a lower bound. Added here: sizes that are not
  size rules, a bound in probability on the sizes, and a bound in probability on the pulls.
- **INC-P003 `lem:lookahead`** against `prop:peek`: a size that reveals the next source value; only the divergence identity is shown to fail there, not a lower bound on the pulls.

## Sanity checks

- No source data: `thm:main` is the Lai–Robbins bound in probability. $\mu^\star=1$: $D_a\equiv0$, empty statement; no alternative exists.
- $K=2$, Bernoulli laws: `ex:informative`, `ex:boundary`; constants $1/\mathrm{kl}(.5,.7)=11.47$, $\mathrm{kl}(.3,.45)=0.0472$.
- Critical arms and $\mathcal K^\infty_a$: `def:constant` asks $\mathcal K^\infty_a<\infty$. An arm with $b_a=\mu^\star$ and $\mathcal K^\infty_a=\infty$ exists: $d=\mathrm{TV}$, $L_2=\frac12$,
  $\nu_2=\nu'_2=\frac12\delta_0+\frac12\delta_{1/2}$, $\mu^\star=\frac34$ (the only admissible law is $\frac12\delta_{1/2}+\frac12\delta_1$). Then $D_a(c)\to0$ and `thm:main`(ii), (iii) hold without tightness.
- Several optimal arms: allowed everywhere (the alternative makes $a$ the unique optimal arm; `lem:cap-opt` handles ties of optimal arms).
- Infinite divergences: $\kappa,\kappa'_j$ are finite in `prop:exchange`; in `thm:main` finiteness comes from $y_r,c_r>0$ and $J_a(y_r,c_r)<1$.
- Huge sizes: on the event of `prop:exchange`, $N'_j\le\log T/\kappa'_j$ whenever $\kappa'_j>0$, so no moment and no cut-off is needed.
- Test against a possible counterexample: a learner that pulls more on runs with a rich source and less on runs with a poor one, keeping the mean. It is not consistent for the alternative: excluded by `prop:general`.
- `prop:peek` against `thm:main`: the sizes there are not size rules, and the learner is not in $\mathcal C_{\det}(\Theta)$ (with constant sizes the decoded value is meaningless), so neither case of `ass:pair` holds.
- `thm:tight` against `prop:scale`: the learner's own rate from `prop:scale` is then below its $g$; no contradiction.
- `prop:price`(i) against consistency: the alternative instance depends on $T$ and its gap tends to $0$, so there is no contradiction with $\mathbb E N_k=o(T^\alpha)$ on each fixed instance. It is void for $c\ge\sqrt2$.
- `prop:price`(i) against (ii): the gaps of (ii) are at least $3\tau_T$, and $\sqrt{g(T)}\,\tau_T\to\infty$, so the two regimes are disjoint for $T$ large.
- `thm:tight` with an optimal arm that is itself droppable: on the typical event the leader is then optimal (`lem:cap-opt`(a)), and the leader is never dropped, so some optimal arm always competes.
- `thm:tight`(ii) with ties: every optimal arm has few pulls when a critical arm is pulled late, so the rest of the pulls went to suboptimal arms; this contradicts `lem:cap-opt`(b) at an earlier round.
- Consistency with KNOWN: K2 is implied by `thm:several` (Jensen) when the sizes are tight; K3, K6 are matched on the arms that satisfy the tightness hypothesis of `thm:several`. At the boundary with
  large sizes K3(ii) and K6 still hold, but they are not optimal (`thm:tight`). K7(a) contained.
- `cor:same-laws` with $N'=0$: Lai–Robbins, for any family $\mathcal Q$ of laws on $[0,1]$. With $\mathcal Q=\mathcal P$: $\kappa_a=\mathcal K_{\inf}(\nu_a,\mu^\star)$ when $\mu^\star<1$.
- `oq:second` is not trivial in the class with regret $O(\log T)$ on every instance only: a learner that ignores the alternatives of gap below $\eta_T\to0$ stays in it with a shortfall of order $\eta_T\log T$, which can be any
  $o(\log T)$. The class of the question asks for $C\log T/(\mu^\star-\mu_k)^2$ with one constant $C$ for all instances.
- Simulations (`notebook/simulate.py`, `simulate.txt`): the option `--check` compares the fast decision rule with the direct computation of the indices; no difference in the
  decisions tested (about 219 000 for each of Capped-Transfer, KL-UCB-Transfer and kl-UCB).

## Weak points

1. `lem:sub`, part (b): uniformity over the source strategies and the events $\mathcal E$. The threshold on $T$ and $\theta_T$ depend only on the instance, $\gamma$ and the schedule; to be checked in Steps 3 and 5. Step 4 (mixing) brings the enlarged drift bound back to $L_a$.
2. `lem:opt`: the bound must hold for a whole dyadic block at once, and the precision $\sigma_t$ must cost less than the bonus $(M_t+1)\psi(M_t)$. The factor $\frac18$ of `def:tight` leaves $\frac34\psi$ after the cube in `cite:INC-P013-lem:types-dev`.
   Then the proof of `thm:tight`(ii), Steps 3 and 4: a late pull of a critical arm forces an atypical round in $[t/(2K),t]$, and the block bound makes this summable.
3. `prop:exchange`, case (B): the union over the sizes uses the same events $G_T(\delta/2)$, $G'_T$ for all sizes, and a maximising sequence of sizes as one deterministic strategy.

At finite horizon the simulations use small numerical factors in the schedule, stated in the paper; with factors $1$ the corrections dominate at $T\le10^5$.

## Searches

All on 2026-12-25, web search; only excerpts of the results were seen.

- "asymptotic lower bound number of pulls suboptimal arm 'with probability' historical offline data random sample sizes": PMRM26, PMM25, AJSS23; no bound in probability with historical data.
- "offline-to-online multi-armed bandit instance-dependent lower bound adaptively collected offline data": CL24, arXiv 2505.23165, 2512.21925, 2612.40103; nothing on random offline counts.
- "multi-armed bandit transfer learning known upper bound on arm mean from source, boundary case": PMRM26, arXiv 1302.1611; nothing on the boundary case.
- "Lai Robbins 1985 lower bound in probability": arXiv 2611.33056 (Theorems 1–2 of LR85 treated as statements in probability), 1702.00001; no extension to prior samples.
- "bandits with historical data random stopping size sample-path lower bound": AJSS23, arXiv 1910.08693, 2612.15875, 1807.03558; none.
- "superefficiency Hodges bandit pointwise consistent policy o(log T)": arXiv 2006.08754, 1711.00400, 2007.07302; none on a boundary instance.
- "value of adaptive versus fixed design offline data collection": arXiv 1910.08693, CL24, AJSS23; no result of the type of `cor:budget`.
- "'Bandits with historical data' OR 'offline-to-online bandit' 2026": PMRM26 is the closest.
- "fragility of optimized bandit algorithms regret tail change of measure polynomial regret nearby instance lower bound": arXiv 2109.13595, 2604.14876 (tails of the regret on a fixed instance); not the statement of `prop:price`.
- "bandit with offline data or known mean bound: bounded regret on favourable instance implies polynomial regret at small gap instance": CL24 (Theorem 1, credited), arXiv 1302.1611, 2502.08259, 2612.06557; no statement at a known drift bound.
- "Agrawal Juneja Shanmugam Suggala offline data regret-minimization": the excerpts mention an appendix with offline counts in expectation. It was read in the revision (Appendix J) and is cited.
- Revision, 2026-12-25: the works named by the referees were read at their source (list below); no new search on the main result was made, since the draft judge and the scope referee had searched for it on the same day and found nothing closer.

## Reading notes

- PMRM26: §4.2 (tightness, boundary), §8 (Theorem 6) and §10, in the text layer of the arXiv v1 PDF.
- LR85 was not opened. It is cited for the classical bound and for its form in probability, a standard fact.
- P013, P008, P003, P006, P010: the cited nodes were read in the sources; their numbers were checked by compiling the papers.
- AJSS23: Appendix J, text layer of the arXiv v1 PDF. HZT26: Lemma 21 and the oracle allocation, text layer; Lemma 11 through the note and the end of its proof. SBSS20: Algorithm 2, Theorem 6, Lemma 21, text layer of
  arXiv v5. Lai09: Section 2.1. ZB17 and Agr20: through the notes of the repository.
- W45 was not opened: it is credited as recalled by Lai09, Section 2.1, and the paper says so.
