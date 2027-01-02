# Dossier of P018-structured-prior-data, version 3

Refereed and versioned with `paper.tex`, never compiled into the PDF.

## Roadmap correspondence

- Item served: **C10** (from `oq:general` of INC-P016, extends D1 and D6), whole. It asks, for a $K$-armed bandit with laws
  $\nu_{\theta,k}$, $\theta$ in a known compact set, divergences finite and continuous, and prior data $Z$ of law $P_\theta$:
  (a) is the pseudo-regret of every consistent learner at least $v_T(Z)-\varepsilon\log T$ with probability tending to one?
  (b) does one learner reach at most $v_T(Z)+\varepsilon\log T$, in the same sense, for every $\theta$?
- Correspondence of the symbols:

| C10 | Paper |
|---|---|
| compact set, $\nu_{\theta,k}$, continuity of the divergences | `def:model`, `ass:model` |
| $Z$, $\lambda_\vartheta$ | $Z_T$ (`def:game`), $\lambda_T(\vartheta)$ (`def:realised`) |
| $\mathcal A_\theta$ | $\mathcal A_\theta$ (`def:value`) |
| $v_T(Z)$, with $(\log T-\lambda_\vartheta)_+$ | $v_T(Z_T)$ (`def:realised`); the positive part is not written, because the left-hand side is nonnegative |

- Answers.
  - Finite set of parameters: **yes** to (a) and (b), for arbitrary prior data, and in $L^1$ (`thm:finite`).
  - Infinite set: **no** to (a), as stated, even for a regular $\theta$: $v_T(Z_T)=\infty$ almost surely while a consistent learner has a
    regret of order $\log T$ (`prop:literal`). The right quantity is $V_\theta(c_T)\log T$, with $\sum_jN'_j\kappa'_j(\theta,\vartheta)$ in
    place of $\lambda_T(\vartheta)$. With it: **yes** to both, for source data of random sizes, at every regular $\theta$ (`thm:main`).
  - At irregular $\theta$: the lower bound is attained by a learner that depends on $\theta$ (`thm:pointwise`), and by one learner at almost
    every $\theta$ for any given finite measure (`thm:almost`). One learner for all $\theta$ is impossible in general (`thm:generic`,
    `prop:frontier`), as [Ram26, Appendix C] shows for a class without structure. The exceptional set of `thm:generic` is meagre and may have full
    measure (`prop:frontier`(iii)).
  - Beyond the item: the exact price $\Gamma_{K-1}$ of an unknown horizon in presence of prior data for $K$ arms, equal to $1$, $4/3$ for
    $K=2,3$, with limit $e$ (`thm:price`). The upper bound holds for all compact models.
  - For simulations: a version of the learner with constant parameters for finite Bernoulli classes, with an excess of at most
    $V_\theta(0)/\sqrt w$ (`prop:fixed`).
- What the item asks that the paper does not give: the exact constant of one learner at every irregular $\theta$ (`oq:frontier`); the
  answer for prior data that are neither source samples nor in a finite class.
- Acceptance criteria of the roadmap, one by one:
  1. *Source model, drift condition, consistency class, criterion*: `thm:main` with `def:source` (random sizes, any size rule, any
     dependence on $T$), `def:cons`, criterion in probability and in $L^1$. The drift condition is replaced by the known set of
     parameters: a bound $|\mu_k-\mu'_k|\le L_k$ is a choice of this set (Corollary `cor:product` treats arms without common parameter).
  2. *Closest known and why not a corollary*: next section.
  3. *One explicit instance with all hypotheses*: `def:three` with `ex:three`, and `ex:shift` (finite Bernoulli classes with one or three sources and
     sizes of order $\log T$), and `prop:shift` (a continuum).
  4. *Class of learners and complete algorithm*: `def:cons`; `alg:ptc` with `def:cells`, `def:laplace`, `def:evidence`, `def:sched`
     and `def:ptc` (slow schedule: `def:slow`; constant parameters: `def:fixed`); the anytime learner is `def:apt` with `def:epochs`,
     `def:missing` and `def:apaths`.
- Conventions of the roadmap changed: the drift condition is replaced by the set $\Theta$, as C10 does; $N'_k$ is written $N'_j(T)$ since
  the sources need not be attached to arms.

## Closest known

- **INC-P016, `thm:main`, `prop:general`, `prop:exchange`** (no structure across the arms, known drift bound, random sizes: the
  exact regret with the realised sizes). *Attempt to derive `thm:main`:* `prop:general` gives the lower bound for one alternative that
  moves one arm. (i) An alternative may now move several arms, so one gets one linear inequality for all pulls per
  alternative and not a bound per arm; `lem:exchange` does this with the same tools. (ii) The passage to the programme needs all
  alternatives at once, and P016 leaves it open: it is `lem:lower`. (iii) For the upper bound the index policy of P016 has no
  meaning here, since pulling the arm with the largest index does not carry out a joint allocation. The attempt stops there.
- **K2, K3, K4** (published; one-arm-at-a-time bounds with means of the sizes). *Attempt:* same as above, and K2 has the mean of the
  sizes, which is smaller by convexity. For arms without common parameter `cor:product` has the same form.
- **K7(a)** (sizes equal to $T$ or $0$). Consistent with `thm:main`: the regret is governed by the realised size. K7(b) (no bound $L$)
  is the case of a set $\Theta$ where the source gives no information.
- **K5** (misspecification): not covered; $\theta\in\Theta$ is assumed. **K6** (several sources): any finite number of sources here.
- **[CMP17, Theorems 1 and 2]** (structured bandits, no prior data). *Attempt:* Theorem 1 for the pair (source, target) seen as one
  bandit fails, because the learner does not choose the source pulls and the horizon of the source is of order $\log T$; and it is in
  expectation, so with random sizes it yields at best the value at the mean sizes. Theorem 2 needs a unique optimal allocation and
  Bernoulli or Gaussian laws, attains the constant up to a factor $F(\varepsilon,\gamma,\theta)\to1$ only, and OSSB tracks the programme with a
  deterministic right-hand side.
- **[CMP17, Algorithm 1, Theorem 2, end of Section 6]** (constant parameters $\varepsilon,\gamma$ with the explicit bound
  $(1+\gamma)(C(\theta)+2\varepsilon\psi(\theta))\log T$). *Attempt for `prop:fixed`:* without prior data and with a unique allocation it gives a statement
  of the same kind, so the idea of a constant margin is theirs, and the paper says so. Their bound has no source term, and their proof uses the
  continuity of the optimal allocation in the parameter, hence uniqueness. `prop:fixed` adds the source and drops uniqueness, for finite
  Bernoulli classes only. Its excess is $V_\theta(0)/\sqrt w$, not a multiple of $V_\theta(c_T)$.
- **[Ram26, Appendix C, Lemma 5(a) with Theorem 3, Corollary 9.1]** (product models $\mathcal L^K$, no prior data: when does one policy attain the
  lower bound at every instance?). The closest work for Section 5.
  *Attempt for `prop:frontier` and `thm:generic`:* the Baire argument of Appendix C applies to the model of `prop:frontier`. There
  $s\mapsto\mathbb E_{\theta_s}[R_T]/\log T$ is continuous at each fixed $T$, and $V_{\theta_s}$ is $0$ on a dense set and positive on another, so it has no
  point of continuity and is not a pointwise limit. This gives "no learner has the limit $V$ everywhere", which is the title of `prop:frontier`, and the paper
  says so. The attempt stops there: a contradiction with the existence of a limit gives no level. `thm:generic` gives the level (the envelope
  $V^\sharp$) and the place (outside a meagre set), for the upper limit, for every model of `def:model` with structure and prior data. It
  uses the lower bound `thm:main`(i) at each parameter and open sets of parameters, not a limit. `prop:frontier`(iii) (full measure) has no counterpart there.
  *Attempt for `thm:almost`:* if $\Theta_1$ is a product of countable classes, Lemma 5(a) and Theorem 3 give one policy that attains the bound at every
  instance. This is `thm:almost` for a measure that charges every point, and there his result is more general (infinite divergences, unbounded laws,
  anytime). His e-process compares two arms, so it has no meaning for a structure that ties the arms, and it has no slot for source samples. For
  an uncountable class there is no almost-everywhere statement.
  *Conversely:* his class of Appendix C is not covered by ours, since some divergences are infinite (`ass:model` fails), and we have no necessary
  and sufficient condition like Corollary 9.1 (`oq:frontier`).
- **[ATA89, Theorems 3.1 and 4.2]** (finite parameter set, no prior data: lower bound in probability and an algorithm that attains it).
  *Attempt for `thm:finite`:* conditioning on $Z_T$ gives a finite class, but with a right-hand side $\log T-\lambda_T(\vartheta)$ that changes
  with $T$ and with the data. Their algorithm compares the likelihood ratio with a fixed threshold in $n$ and has no slot for it. Without
  prior data `thm:finite` is their result, and the paper says so.
- **[VPG24, Theorem 3]** (closed convex classes of laws on a finite reward set, interior parameter, unique best arm, factor
  $1+\varepsilon$). The closest result without prior data for laws that are not parametric. *Attempt for `cor:noprior`:* its class is
  convex and its rewards are finitely many, and the constant is reached up to $\varepsilon$ only. It allows infinite divergences, which we do not. Neither
  result contains the other.
- **[DM23, Theorems 3.2, 3.3 and 5.2]** (interactive decision making). The nearest algorithm. *Attempt:* prior data are not a
  decision, so they do not enter the model. If one conditions on the prior data, the class of conditional problems depends on
  $T$ and on the data, and Theorem 3.3 is asymptotic for a fixed class. For infinite classes Theorem 5.2 needs three conditions, and
  its constant is the closed value ($\overline V$), not $V$. We found that Theorem 3.2 of [DM23] does not hold for infinite classes with
  the constant defined there (`ex:irregular` without the point $\vartheta_0$, and Appendix E.3). Both referees of round 1 checked this and
  agree. Appendix B.5 of [DM23] has an example of the same kind and concludes that the bound of [TPL21, Theorem 1], which has the
  value without closure, "is not tight". `thm:pointwise` gives the opposite conclusion at each parameter, for bandits of our class.
- **[LM14, Appendix A]** ($K=2$, ambiguous parameters: no alternative keeps the mean of the best arm, but alternatives come arbitrarily
  close). *Attempt for `thm:almost` and `thm:generic`:* Theorem 10 gives one learner with a bounded regret at the ambiguous parameters
  that satisfy (11), and a logarithmic regret elsewhere without a constant. In the model of `prop:frontier`, (11) fails outside a meagre set,
  so there is no contradiction with (ii). There is no exact constant, no measure and no category statement there. The proofs of the general
  ambiguous case are omitted in the source. The comparison is in Appendix E.3 of the paper.
- **[DSK20, Theorem 3]** (no prior data, no knowledge of the horizon, regular one-parameter structures). It shows that the price is 1 without prior data.
  *Attempt for `thm:price`:* its proof uses that the target allocation does not depend on $T$ up to the factor $\log T$, which fails here.
- **[CKNY08, Theorem 11]** (incremental fractional medians: the average of the random bids is a deterministic monotone fractional
  solution). The path of Step 2 of `lem:goods` is this average, and the paper says so. *Attempt for `thm:price`:* the theorem is for
  a metric median problem with known distances and has the ratio $2e$. In the bandit the feasible sets are estimated and change with the
  estimate, and the ratio of the average problem in dimension $d$ is not studied there. The attempt stops there.
- **[BBDFGKPZ26, Theorems 6 and 9]** (incremental fractional vertex cover on trees, ratio $3/2$). *Attempt for `thm:price`(iii):* this is a
  problem of the form of `def:goods`, so a tree with $d$ vertices gives a lower bound on $\Gamma_d$. Their binary trees give at most $3/2$, below
  `lem:goods` for $d\ge4$, and their upper bound uses the tree. Neither $\Gamma_2=4/3$ nor the bound $e$ follows.
- **[CKNY08, Theorems 1 and 2]** (online bidding). *Attempt for `thm:price`:* (i) the random grid gives $e$ in expectation for one
  monotone sequence of thresholds. Here the purchases are vectors, made with estimates that change, for constraints that change, and the
  learner is not randomised; `lem:cost` and `lem:purchases` do this. (ii) The lower bound of Theorem 2(b) is stated for bids in $[n]$,
  but its proof already contains the relaxation used here. The programme (LP) in the proof of Lemma 1 has variables $x(t,b)\ge0$ for all $t,b\in[n]$; with
  $q_b(T)=\sum_{t\le T}x(t,b)$ it is (B1)-(B3) of `lem:bidding` for the prices $1,\dots,n$. Lemma 2 gives explicit dual variables with the ratio $(1-o(1))e$.
  With Step 3 of `lem:goods` for these prices, this gives $\liminf_d\Gamma_d\ge e$ (our deduction). `lem:bidding` adds the geometric grid and a bound for each
  $d$, with its own proof. Steps 3 to 8 of the proof of `thm:price` build a bandit that realises the programme, which has no analogue there. (iii) The value for a fixed number of arms has no analogue there. No statement of [CKNY08] is used in a proof.
- **[BK18, Remark 8]** (factor 4 on a bound $C\log T$ by restarts). *Attempt:* applied to `thm:main` it multiplies $\sup_c V_\theta(c)$, not
  $V_\theta(c_T)$, and the ratio to $V_\theta(c_T)$ is unbounded.
- **[SLS25, Theorem 1]** (offline data, horizon doubled when unknown). The budget term of its upper bound is doubled. There is no lower bound for an
  unknown horizon in the parts read, so no price.
- **[GK16, §3.1, Lemma 7] and [DK19, Proposition 5, Lemma 6, Theorem 7]** (tracking of the cumulated optimal weights; convergence of the
  averages when the optimum is not unique). *Attempt for `lem:purchases`:* Lemma 6 of [DK19] needs one limit set of weights. Here the target moves with
  the epoch, and a uniform average would keep the wrong early estimates with a weight $1/u$, which is not smaller than the margin $1/w_u^2$ in general.
- **[AJSS23], [HZT26], [CL24]**: offline samples of the arms themselves or with a known bias bound; alternatives move one arm.

Added in version 2, from the attribution audit (`catalogue/attribution/P018.md`):

- **[MM07, Lemma 3.2 and its proof]** (2007; any sequence of estimators): the laws where an estimator is good at all large sample sizes form a meagre set, by
  continuity in total variation at a fixed sample size and closed nowhere dense sets. This is the scheme of the proof of `thm:generic`, earlier than [Ram26] and closer to
  it, since it bounds an upper limit outside a meagre set. *Attempt to derive `thm:generic`:* their hypothesis is a two-point condition on the entropy, with laws $Q_n\to P$
  that are hard to tell from $P$ at the sample size $n$. It gives an error probability, not a regret of order $\log T$ with its constant. The level $V^\sharp$ needs
  `thm:main`(i) at the neighbouring parameters. Only the scheme carries over.
- **[Cov73, Theorems 1 and 2]** (1973; is a mean in a given countable set?): right from some time on at every point of the countable set and at almost every other
  parameter, by a threshold relaxed so slowly that the sets of bad parameters have summable Lebesgue measures. This is the choice of the tolerances in `thm:almost`.
  In the model of `prop:frontier`, arm 1 is a coin and alternatives exist exactly at the rational $s$, so Cover's problem is contained in it. *Attempt to derive
  `prop:frontier`(iii):* use the test on the rewards of arm 1, and commit to this arm if it says "irrational". Consistency would need the probability of this answer at a rational
  parameter to be $o(T^{\alpha-1})$ for every $\alpha>0$, which the source does not give (it has finitely many errors, almost surely), and it says nothing for a general class, for the value with a tolerance, or for prior data.
- **[KSN95, Theorem 2]** (not read, "see also"), proved in [Les26, Proposition B.1] (later than version 1): a test for the coin that is eventually right at every rational is so only at a meagre
  set of irrationals. The same contrast as in `prop:frontier`(ii), without a bandit and without a level.
- **[Vil39, Chapter V, (22)-(23)]** (1939): for coin tossing every mixture of likelihood ratios is a martingale, with a bound uniform in the sample size. `lem:laplace`(b) is
  this for the uniform mixture, on $2^h$ cells, for several stacks with random counts.
- **[VPG24, Section 5.1]**: a two-armed Bernoulli example where the constant is discontinuous in the parameter. Their Assumption 1 excludes such parameters; Section 5 of the paper studies them.
- **[CMP17, Theorem 2], hypotheses**: the best arm is unique (their Assumption 1), for every parameter as the proof of their Lemma 1 uses it. The model of `prop:frontier` has ties at the
  $\tau_s$, so their theorem does not apply to it and there is no contradiction.

## Sanity checks

- No source ($\mathcal J=\emptyset$): `cor:noprior`, the Graves–Lai constant. Infinite sizes: only the alternatives that keep the
  source laws remain. $K=2$: one variable, so $V_\theta(c)$ is $\Delta$ times the supremum of
  $(1-\sum_jc_j\kappa'_j)_+/\kappa_k$ over the alternatives, $k\ne k^\star$ (`cor:product` has this form).
- No alternative ($\mathcal A_\theta=\emptyset$): $V_\theta=0$ and the regret of the learner of `thm:pointwise` is $o(\log T)$; example `ex:irregular`.
- Source laws equal to the target laws: one source sample replaces one pull of the same arm, and samples of the best arm are worthless.
- `thm:price` when the sizes grow proportionally to $\log T$: $c_T$ is constant, no conflict between horizons is
  expected, and (i) gives $\Gamma_{K-1}$ only (`oq:horizon`). When $V_\theta(c_T)=0$: (i) says that the anytime learner has a regret $o(\log T)$: the paths then cost
  $o(L_u)$ by `lem:cost`(c).
- `thm:price` against `prop:three`: with three arms and three parameters the loss is at least $14\%$, below the $33\%$ of `thm:price`; the
  best path for this source size loses $21\%$ (linear programme; at least $20.9\%$ by hand, from two horizons: erratum E1).
- `thm:price`(iii): the bounds were compared with the linear programme for $d\le12$ and three bases, and $\Gamma_2\le4/3$ with a random search over
  up to six points.
- `thm:price`(i) for $K=2$: one suboptimal arm, the needed number of pulls is nondecreasing in $T$ for fixed source data, price $1$.
- `thm:price`(i) without prior data and with $K=3$: the bound is $4/3$ times the value, while the price is $1$ [DSK20]. No contradiction: (i) is a worst case.
- `thm:almost` against `prop:frontier`(ii): the learner of `thm:almost` for the Lebesgue measure has a regret $o(\log T)$ at almost every $s$,
  and pays $\overline V$ on the complement of a meagre set, which is then a null set. Both hold together, since a meagre set may have full measure.
- `thm:almost` with a point mass is `thm:pointwise`. If every $\theta$ is regular it adds nothing to `thm:main`.
- `prop:fixed` with $w\to\infty$: the excess $V_\theta(0)/\sqrt w$ tends to $0$. In the two examples $w=100$, $w\kappa_\circ\ge2.04>1.1$ and
  $1.1\,H_\theta/\Delta_{\min}=34.4<100$. It bounds the limits of Figure 2 by $0.53$ and $0.35$; observed: $0.54$ and $0.32$ at $\log T=2560$.
- Consistency with the `[Lean]` entries of KNOWN.md: there are none. The published entries K2–K7 are compared above.
- Explicit example with all hypotheses: `ex:shift` (3249 parameters, Bernoulli means in $[0.1,0.9]$, finite class, hence regular),
  with the values $1.68$, $0.90$ and $0$ computed by linear programming.
- Numerical checks (`notebook/`): the learner of `prop:fixed` at $\log T$ up to $2560$ settles at $1.2$ times the value, as its margin
  predicts; the anytime learner has a ratio of at most $1.27$ to the value with the best path and between $2.74$ and $2.87$ with the
  explicit path, restarts of Plan-Test-Commit between $1.8$ and $5.8$, and the learner that knows the horizon about $1.1$,
  up to $1.2$ near the point where the source becomes insufficient; the linear programme
  of `lem:bidding` has the values $1.72$ to $2.43$ for growing $d$.
- A result against the paper's learner, stated in the text: at $T=10^5$ with sources on arms 2 and 3, OSSB without the source ($28\pm3$) is better than
  Plan-Test-Commit with it ($45\pm4$). The first-order values predict the reverse, so the horizon is far from the asymptotic regime.

## Weak points

1. `thm:almost`, Steps 1 and 2 (new in round 1): the bad event must be a union over all constant sizes $n\in\mathbb N^{\mathcal J}$, so that one
   sequence of tolerances serves every size rule. This needs that $T(g,\varepsilon)$ of `lem:tolerance` does not depend on the sizes, and that the
   probability of this event is a Borel function of $\theta$. The regret of the learner with a random size rule is then that of the constant
   sizes at $n=N'(T)$, because the learner is not randomised.
2. `prop:fixed` (new in round 1), Steps 2 and 3: with a constant $w$ the likelihood ratios must give the exact laws of the arms before the first
   plan, and the alternatives that change the law of $k^\star$ or of a source with $N'_j>m_T$ are excluded by $m_T$ samples only if
   $w\kappa_\circ>1+w^{-1/2}$.
3. `lem:purchases`, Steps 2, 4 and 5: the learner follows an average of the paths of its past estimates. The total weight $r_u$ of the
   early estimates must be negligible with respect to the margin $1/w_u^2$, which uses $w_u\le\log L_u$ (S1), while the weights must
   move so slowly that $\sum\alpha_uL_u=o(L)$ (Step 1 of the proof of `thm:price`). The constants must satisfy $C_0=C_1+C_2+2$. Checked by
   referee-proofs in round 1, before the change of notation and the split into `def:epochs`, `def:missing`, `def:apaths`, `lem:explore` and `def:safe`.
4. `lem:cost`(c): the path of the estimate of epoch $v$ must meet the constraints of all the epochs $s\in[v,u]$, computed at this estimate, for
   the cost of the last one at $\theta$. Constraints with a small divergence of the best arm appear and disappear with $s$.

Notation changed in round 2, to be checked for leftovers: the good event is $\Omega_T$ (it was a script G), the target of the anytime learner is
$\bar z_u$ (it was $g_u$), and in the proof of `prop:fixed` the logarithm of the horizon is written in full and the smallest divergence is $\kappa_{\min}$.

Changed in round 3, to be checked for leftovers: $M_T$ and $\eta_T$ are defined in `def:slow` (they were in `def:sched`), and TV before `lem:cont`. In the
proof of `lem:truncated`, $\zeta\Delta_{\min}^2$ and $H_\theta/\Delta_{\min}$ are written in full. In that of `prop:fixed`, $\xi$ is $\xi_T$ and the means are $\mu_k(\cdot)$.

Versions of the densities. The realised value of an infinite class is an infimum over uncountably many densities, each defined up to a null set only.
`def:realised` says that versions are fixed, and `prop:literal`(i) is stated for the continuous versions, which are unique since the source laws charge every interval.

Other doubts. `lem:lower` with `lem:usc` and `lem:value`(d): the passage to sizes that are not of order $\log T$ (coordinates equal to $\infty$) uses the
continuity of $\overline V_\theta$ on $[0,\infty]^{\mathcal J}$ and fails without regularity; `thm:main`(i) keeps a bounded $c_T$ for this reason.
The results are asymptotic and the schedule is not explicit: the rate at which $w_T$ may grow depends on the modulus of
continuity of the divergences. The experiments therefore use constant parameters: covered by `prop:fixed` in Figures 1 and 2, not covered by any
statement for the anytime learner of Figure 3, as its caption says. The factor $e$ is approached by models whose number of arms tends to
infinity. The learner of `thm:price` computes, for each estimate, a path through infinitely many future epochs: it exists by compactness
(`lem:paths`), and the paper gives no algorithm for it, except the explicit path with the ratio $e$.
Condition (G3) of `def:evidence` settles measurability for infinite $\Theta$; a prior evidence that is not discrete would need a selection argument.

## Searches

All on 2026-12-27, by a search engine; the excerpts and abstracts of the results were read, and the works cited in the paper were opened.

- "structured bandits asymptotically optimal regret Graves-Lai constant with offline historical data warm start lower bound": [PMM25],
  [DSK20], [JZ20], arXiv 2510.25811, 2007.07302, 2102.07254; none has both structure and prior data with an exact constant.
- "instance-optimal structured bandits offline data prior data semi-infinite program offline-to-online": arXiv 2508.08420, 2606.04305,
  [AJSS23], [JZ20]; none.
- "Combes Magureanu Proutiere OSSB assumptions ...": [CMP17], unique allocation, Bernoulli or Gaussian.
- "Dong Ma Asymptotic Instance-Optimal ... T2C": [DM23]; Wagenmaker and Foster, PMLR 195 (not read).
- "anytime versus known horizon ... structured bandit constant": [JZ20], arXiv 2005.11593, 2002.09174; no separation of constants.
- "bandits historical data common unknown shift ...": [CL24], arXiv 2506.16658, 2512.21925, 1910.08693, 2604.24016; no result with a common
  unknown shift and an exact constant.
- "Gheshlaghi Azar Lazaric Brunskill sequential transfer finite set of models": arXiv 1307.6887, a finite set of models learnt over tasks; no
  exact constant.
- "best arm identification or regret structured bandits with historical samples ... anytime impossibility": arXiv 2505.23165, 2610.42133,
  2611.33056, [AJSS23], [HZT26]; none.
- "online bidding randomized competitive ratio e optimal ...": [CKNY08].
- "unknown horizon price competitive ratio e bandit offline data anytime versus known horizon regret constant online bidding reduction": Zenodo
  25523875 and 25512916 (online linear optimisation, a price of about 1.307), arXiv 2609.17595, 2502.08259, 2606.04305, 1910.08693,
  2206.13606; none has a reduction to online bidding for bandits with offline data.

- "incremental optimization fractional covering problem nested feasible sets monotone solution competitive ratio e": arXiv 2608.24630
  ([BBDFGKPZ26]), 2605.07386, 1705.10253, 1412.8347, 2510.08883; no worst case for a given dimension.
- "incremental solutions competitive ratio fractional covering dimension two 4/3 monotone sequence ... online bidding": [CKNY08],
  [BBDFGKPZ26], arXiv 1705.10253, 2606.27469; none has the constant $4/3$.
- "multi-period capacity expansion nested solutions price of monotonicity ratio e ... incremental facility k-median": [CKNY08], works on
  incremental medians and facility location (not opened); none.

Added in the revision of round 1 (2026-12-27): the works named by the referees were opened, except [LNRW10], [LeC53] and [GL97], which are cited as
"see also". A search for the authors and pages of [LNRW10] gave SIAM J. Comput. 39(8), 3633-3669. The referee's 37 queries are not repeated.

Added in the revision of round 2 (2026-12-27): no new query. arXiv 2612.15875 ([Ram26], named by referee-scope) and arXiv 1711.00400 ([CMP17], end of
Section 6 and Appendix B.3) were opened.

Added in the revision of round 3 (2026-12-27): no new query. The sources of Lemmas A.1 and A.2 are those of the attribution audit of INC-P016
(`catalogue/attribution/P016.md`), read through the notes of `literature/`.

Changed in the revision of round 4 (2026-12-28): no new query. The paper no longer cites the library's result on the minimax constant of anytime
policies, since that paper has an erratum not yet revised. It was context in Section 2 (worst case over gaps of order $T^{-1/2}$, no prior data),
used in no proof and in no comparison of a main result.

For version 2 (2027-01-01) the sources come from the 41 queries of the attribution audit (`catalogue/attribution/P018.md`). One query was added:
- "Putter van Zwet "Resampling: consistency of substitution estimators" Annals of Statistics 1996 pdf "first category" superefficiency": the article, whose two links on
  Project Euclid return empty pages. The extracts say that superefficiency points form a set of the first category (Example 3.3). Not read, so not cited.

## Reading notes

- INC-P016 (version 1): Theorem 4.1, Propositions 4.2, 4.3 and 6.7, Corollaries 4.5 and 4.6, Lemmas B.1 to B.3 with their proofs, open questions.
- [DM23] (Appendix B.5 included), [CKNY08], [BBDFGKPZ26], [DK19], [JKMDLV20], [SLS25] and [TPL21]: see their notes in `literature/`.
- [Ram26]: Sections 1 to 5, Corollary 9.1 and Appendix C, from the extracted text of the arXiv version 1; the proofs of its Appendix A were not checked.
- [CMP17]: in addition to its note, the end of Section 6 and Appendix B.3.
- [LR85], [GL97], [LeC53], [LNRW10]: not read, cited as "see also".
- [CMP17], [DSK20], [LS17], [JZ20], [BK18], [PMM25], [PMRM26], [HZT26], [AJSS23], [CL24], [ACF02], [CGMMS13], [LM14], [VPG24], [ATA89], [GK16],
  [BK96] (Remark 7(b) and the proof of Proposition 1), [Lai09] (Section 2.1):
  through the notes and the index of `literature/`.
- For version 2 (2027-01-01), read in the source: [Cov73] pp. 862-870; [MM07] Lemma 3.2 with its proof (arXiv v1, not the journal text); [Vil39] pp. 85-93; [CKNY08] proof of
  Theorem 2 with Lemmas 1 and 2 (arXiv version); [VPG24] Assumption 1 and the example of Section 5.1 (arXiv v3); [CMP17] Assumptions 1 to 6, Theorem 2 and Appendix B.2
  (arXiv v1); [Les26] the history in Section 1, and Appendix B. Not read: [KSN95] (no free text found), cited as "see also".

## Changes

**Version 3 (2027-01-02, erratum E1) against version 2.** Two numerical sentences on `fig:price` are corrected. No definition, assumption, statement, proof, algorithm, figure,
citation, open question, label, macro or `\uses` changes.

- `sec:more-exp`, "Results": the best path without margins has the ratio $1.21$ (it was $1.20$, computed on too coarse a grid of horizons).
- `sec:more-exp`, "Results": the learner that knows $T$ pays about $1.1$ times the value far from the point where the source becomes insufficient, up to about $1.2$ times near
  it, and less at isolated horizons, with the reasons (it was "about $1.1$ times" everywhere).
- Title block: the date and the sentence on the versions.
- Here: the same two numbers in "Sanity checks". In `notebook/`: `simulate.py price` uses a finer grid that contains the point $1$, and a finer sweep for the learner that
  knows $T$; the other lines of `price.txt` are unchanged.

**Version 2 (2027-01-01, source correction) against version 1.** It answers the attribution audit `catalogue/attribution/P018.md`. No definition, assumption, statement,
proof, algorithm, figure, open question, label, macro or `\uses` changes. The changes are:

- `sec:related`: the hypothesis on the best arm in [CMP17, Theorem 2]; the discontinuity of the value credited to [VPG24, Section 5.1].
- `sec:frontier`, after `prop:frontier`: Cover's problem in "Category and measure"; the last paragraph, now called "Earlier uses of Baire's theorem", starts with [MM07], and no longer says that
  the place (outside a meagre set) is added by `thm:generic`.
- `sec:overview`: [Cov73] and [MM07] in "Degenerate parameters", [CKNY08, proof of Lemma 1] in the lower bound on the price.
- `sec:degenerate-lit`: two new paragraphs, "Rational means" and "Baire's theorem for estimators", and the sentence that opens the subsection.
- `sec:attribution`: four rows changed (mixture, Baire, Borel-Cantelli, linear programme), one added (`prop:frontier`).
- `refs.bib`: Cov73, KSN95, Les26, MM07, Vil39. Title block: the date and a sentence on the versions.

The main text now ends at the top of page 17 (it ended on page 16).
