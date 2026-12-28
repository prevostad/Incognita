# Dossier of P009-regret-beyond-log, version 3

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the owner need and the
reader does not. Written by Claude (Opus 5.5) in the owner's interactive session, at the owner's request, from
research pistes run by agents of that session; not a paper of the owner (no `human_authors`), as P004.
Every proof was checked by at least one independent AI agent before the paper was written, and the whole paper was
refereed once by three agents on 2026-11-30 (scope, proofs of Appendices A–E, proofs of Appendices F–H and of the
simulations; verdict `major`, answered in version 1). The statements are frozen in Lean, and the attribution audit
of 2026-12-24 (`catalogue/attribution/P009.md`) counts 100 of them: 99 proved, the main theorems included, and one
refuted and replaced (`statement-corrections.md`, SC1). No human referee has read the proofs.

## Roadmap correspondence

- **Items served** (`directions` of META.toml):
  - **D1 (the constant of the second-order term).** D1 asks, in one model and in the class $\mathcal S_C$ of
    [GMS19, Definition 6], for the largest $\gamma$ such that some learner of $\mathcal S_C$ has
    $\mathbb E N_a(T)\le(\log T-\gamma\log\log T)/\mathcal K_{\inf}+O(1)$ for every instance and arm, with a known
    horizon (a) and for anytime learners (b), "a lower bound and an upper bound with the same coefficient in one
    model and one class". The paper answers in two classes.
    - In D1's own class (`thm:sc`): with a known horizon, no learner of $\mathcal S_C$ has a pointwise coefficient
      below $-5/2$ outside a Lebesgue-null and meagre set of instances (every exponential family, open interval of
      parameters), and $-5/2$ is attained (Gaussian, means in $(-M,M)$, for every $C>2$ with $\mathcal S_C\ne\varnothing$):
      $\gamma^\star=5/2$, so D1's "is it 1?" is answered "no". Anytime: $3/2$, attained for $C\ge C_{\mathrm A}(M,\kappa,\ell_{\min})$.
      The answer to (b) is yes: the anytime value is smaller by exactly one.
    - In the uniform classes $\mathcal U_c$, $\mathcal U^{\rm any}_c$ (Definition `def:values`, one constant for all
      instances; `thm:main`): $-3/2$ and $-1/2$, both attained, for every compact one-parameter exponential family.
      **This is a reframing of D1** (a different class), declared in the Setting and in Section `sec:class`; the
      paper presents the uniform class as the main result because the pointwise question has no answer without a
      class (`prop:fixed`) and because the bound of `thm:sc` is of limsup type.
  - **D2 (explicit negative second order for an anytime algorithm).** D2 asks for an anytime algorithm on
    $\mathcal P[0,1]$ or one exponential family with $\mathbb E N_a(T)\le\log T/\mathcal K_{\inf}-c\log\log T+B(\nu)$,
    $c>0$, $B$, $T_0$ explicit. `thm:anytime-upper`(ii) gives \texttt{KL-UCB-R}$_{\mathcal A}$ on every compact
    exponential family with $c=1/2$, for every $t\ge3$ and with a constant uniform over the instances; (i) gives
    \texttt{UCB-R} for the Gaussian family on $\mathbb R^K$. **What is missing for D2:** the constant $C_{\rm R}$ is
    explicit in the proof (a finite sum of explicit terms) but not evaluated in closed form, and $\mathcal P[0,1]$ is
    not treated.
- **What the items ask that the paper does not give** (said in words in the Scope remark and in `sec:open`): D1 for
  $\mathcal P[0,1]$ (out of the paper by the owner's choice; `oq:model`); the upper bounds in $\mathcal S_C$ outside
  the Gaussian family; the anytime value in $\mathcal S_C$ for small $C$; a pointwise lower bound valid at every large
  horizon (ours fails along a sequence of horizons); the closed-form constant of D2.
- **Acceptance criteria of the roadmap, one by one.**
  1. Model, class of algorithms and criterion stated in the main result: yes (`thm:main`: model = one-parameter
     exponential family on a parameter set; learners horizon-dependent or anytime; criterion = uniform bound on
     $\mathbb E N_a(T)$, finite $T$ with explicit or existential thresholds).
  2. Closest known entries named, with derivation attempts: below.
  3. One instance satisfying all hypotheses on the instance, Bernoulli or Gaussian $K=2$ against K1:
     `sec:examples` (instance $(0.26,0)$, $T=10^5$, which meets the hypotheses on the instance but not the horizon
     thresholds; Bernoulli $(0.6,0.5)$ on means $[0.1,0.9]$); first order: the upper bounds give
     $\mathbb E N_a(T)\le(1+o(1))\log T/\mathcal K_a$, equal to K1 (stated for MA-3 in the paragraph "The first
     order" after `thm:ma3`).
  4. Lower bounds: the class of learners is explicit (all learners in `thm:lower`; $\mathcal S_C$ in `thm:sc`).
     Upper bounds: algorithms by their formula, parameters (default parameters of Algorithm 3 stated),
     tie rule (any rule independent of the stacks, now written in every algorithm), initialization (one pull per
     arm), anytime or not; cost per round of MA-3 stated.
  5. Constants: explicit ($C_{\rm LB}$, $c_{\rm E}$, $c'_{\rm E}$, $B_F$, 31, 32, 51.1) or existential with their
     dependence stated (thresholds of `thm:main` on $(\psi,\mathcal A,K)$, $L_2(c,C,K;\cdot)$,
     $C_2(\psi,\mathcal A,\kappa)$, $C_{\rm R}$, $T_0$ and $\varepsilon_T$ of `thm:ma3`(ii) on $K$ and the parameters).
  6. "Optimal" never defined: optimality is stated as the pairing of `thm:lower` and the upper-bound theorems.
  7. Not routine: the lower bound needs the mixture lemma and the two-stage explosion (about ten pages); no KNOWN
     entry gives it in half a page (attempts below).
  8. Not a building-block paper.
  9. Improves lower-order terms only where the directions ask (D1, D2): previous best values $-9$ (lower,
     [GMS19]) and $-3/2$ (upper, [RZ24], Gaussian, known horizon), new exact values above.
  10. Not among the "not important on their own" results: the Gaussian case is not a special case of a published
     exponential-family result; nothing is supported by simulations only.
- **Conventions of the roadmap.** Rounds numbered from $1$ and $N_a(t)$ counting the round $t$ (the house
  convention of `docs/writing.md` §2a), which gives the same $N_a(T)$ as the pinned convention; the "$-1$" of the
  forced first pull in the class bounds (as in [RZ24]); the uniform classes are new definitions, not pinned classes.
  $\mathcal K_{\inf}$ is now defined with the **strict** inequality $\mu(\lambda)>\mu^\star$, as the roadmap pins it
  and as [CGMMS13, (2)]; both infima equal $I(\theta_a,\theta^\star)$ because $\mu$ is continuous and increasing and
  $\theta^\star$ is interior (the paper says so after `def:model` and in "Conventions"). Learners: a randomization
  $U$ and maps $f_t$; for each value of $U$ a deterministic learner of P007 (Definition 3.6), and every P007 learner
  has this form (U = a sequence of uniform variables).

## Closest known

- **K5** [GMS19, Theorem 5]: in $\mathcal S_C$, $\mathbb E N_a\ge(\log T-9\log\log T-\log(KC)-o(1))/\mathcal K_{\inf}-\log2/\mathcal K_{\inf}$,
  pointwise. *Attempt:* its proof uses one alternative at distance $\varepsilon$ and the data-processing inequality at
  time $T$; the best choice $\varepsilon\asymp1/L$ gives $-3$ (checked by the verifier of T3, in the paper as a
  remark of `sec:class`). It cannot give $-5/2$ or $-3/2$: a single alternative has no factor $\sqrt{\bar\ell}$ (the
  gain of the mixture), and it gives nothing for anytime learners.
- **K7** [L18, Theorem 10]: either-or finite-time lower bound with $\log n-\log\log n$. *Attempt:* in our units its
  branch (a) gives $\mathcal K_a\mathbb E N_a\gtrsim\frac14(L-\ell_2-\log(2k_i)+\log\Delta_i^2)$: the first-order
  coefficient is $1/4$ and it rests on one alternative (read in the source on 26/11/2026): no second-order
  coefficient follows.
- **K11** [HT15, Theorem 5]: IMED, anytime, $-C'\log\log n$ with $C'$ existential, at a fixed instance. *Attempt:*
  pointwise, so it says nothing on the uniform class (and `prop:fixed` shows that pointwise bounds give every
  negative coefficient); it is an upper bound only.
- **K21** [GHMS22, Theorems 2 and 4]: KL-UCB-switch, horizon-dependent $(\log T-\log\log T)/\mathcal K_{\inf}+O(1)$
  pointwise on $[0,1]$; anytime $+O((\log T)^{6/7})$. *Attempt:* upper bounds at fixed instances; nothing on the
  lower side.
- **K20, K22** (KL-UCB++, ADA-UCB): first-order and minimax properties, no second-order coefficient; ADA-UCB is
  not an index strategy (K57, the open question of [L18, Section 2], which this paper does not answer).
- **K33** [SA11]: anytime versus horizon-dependent, for regret tails; our separation is for the expectation at
  second order, a different criterion: it does not follow.
- **K36** ($\log\log$ forced exploration in structured classes): relevant to `oq:structured` (no coefficient there).
- **K115** [Lai87, Example 1, (2.28)–(2.34)], after Chernoff and Ray (1965): the Bayes rule of the one-armed Gaussian
  bandit with horizon $N$ has the level $g(n/N)$, $g(t)=\log t^{-1}-\frac12\log\log t^{-1}-\frac12\log16\pi+o(1)$. *Attempt:* at
  a count $n$ of order $\log N$ (a fixed gap) this is $\log N-\frac32\log\log N+O(1)$, the level of `thm:main`(i): the
  **level** is known since then, and the paper says so (version 3). The theorem does not follow. The source bounds the
  counts at first order only (Theorem 2), so it has no coefficient of $\log\log N$ for $\mathbb E N_a(N)$, above or below;
  its Bayes optimality is for one prior and one unknown arm, and gives no lower bound for every learner, uniform over the
  instances.
- **K113** [Lai87, (2.4)–(2.6), Theorems 2 and 3(i)]: Lai's index with $\xi>-3/2$ has the first-order Bayes risk.
  *Attempt:* the uniform count asymptotics behind it are of first order; see also [Lai87] below for the link of
  $\xi$ with $-5/2$ and $-3/2$, upper bounds only.
- **K122** [L16, Theorems 1, 5 and 12]: the finite-horizon Gittins index. *Attempt:* its level is that of `thm:main`(i), but its
  regret bounds are of first order with unspecified constants; see [L16] below.
- **Published, not in KNOWN** (added to `literature/` by the pull request, see "Reading notes"):
  - [RZ24] Ren and Zhang, the upper bound $-3/2$ for the Gaussian family with a known horizon, uniform (Theorem 1,
    Corollary 5, read in arXiv v2); no lower bound; "anytime UCB indices left for future work" (conclusion). Their
    proof conditions on the frozen minimum of the optimal index and does not give the anytime case. Our
    `thm:hk-upper`(ii) and `thm:ma3` improve it to the third order; the exponential-family case is not in it.
  - [L16, Theorem 1 and (6)] (added in version 3; read in arXiv v3): the finite-horizon Gittins index of a Gaussian arm
    with a fixed posterior variance has the level $\log m-\frac32\log\log m+O(1)$ when $m$ rounds are left. So the level of
    `thm:main`(i) is older than [RZ24]; it is older than L16 too (K115). *Attempt:* the regret bounds of L16 (Theorem 5) are of first order with
    unspecified universal constants, and its index changes with the number of rounds left; no bound with the coefficient
    $-3/2$ on $\mathbb E N_a(T)$ is stated, and no lower bound. Page 8 explains the powers of the logarithm in words only
    ("Any higher power would lead to super-logarithmic regret"). The paper does not quote this sentence as a
    result: for the constant level $\log T-\beta\log\log T$ the normalised failure cost tends to $0$ at a fixed gap, and its
    supremum over the gaps has the order $(\log T)^{\beta-3/2}$ (`prop:fixed`), super-logarithmic only for $\beta>5/2$.
  - [Lai87]: upper confidence bounds at the level $g(n/N)$ with $g(t)\ge\log t^{-1}+\xi\log\log t^{-1}$,
    $\xi>-3/2$ ((2.5)–(2.6)); Theorem 1(ii) bounds the crossing probability by
    $O((Nd^2)^{-1}(\log Nd^2)^{-\xi-1/2})$; regret results of first order only (Theorem 2, uniform over a range of
    gaps). Page 1097 says why $\xi>-3/2$: $N$ times this bound is then of smaller order than the expected number of
    pulls, and of larger order if $\xi<-3/2$. *Attempt (our computation, version 3):* at a fixed gap the arm leaves at
    $n\asymp\log N$, where the level is $\log N+(\xi-1)\log\log N+O(1)$; so $\xi=-3/2$ is the coefficient $-5/2$ of
    `thm:sc`, and the normalised failure cost $O((\log N)^{-\xi-1/2})$ is bounded for $\xi\ge-1/2$, the coefficient $-3/2$ of
    `thm:main`. (2.12) is an upper bound, for one family of indices and at a fixed gap: it gives neither a lower
    bound nor a remainder uniform over the instances. The case $\xi=-1/2$ is Example 1 of the source (K115).
  - [Mai17] (added in version 3): Lemma 9 of arXiv v1, a bound on one block of counts for a level that varies with the
    count (the known form of `lem:maximal`, `lem:blocks-kl`(i) and, without the factor $e^{-mx^2/2}$, `lem:ma3-blocks`);
    Theorem 18, Lai's asymptotic bound of 1988 restated. *Attempt:* with $K=1$ and $\alpha=1$ in its notation,
    a failure at the round $t$ has probability $O(t^{-1}(\log t)^{-\xi-1/2})$ at a fixed gap, with a bounded sum over $t$ for
    $\xi>1/2$, that is above the coefficient $-1/2$ of `thm:main`(iii). Bounds on the failure only, asymptotic, at a
    fixed gap; no regret bound in the source.
  - [Pau99, Proposition 2.2] (added in version 3): for two laws and any stopping time $T$ with $P_0(T<\infty)\le1/b$,
    $E_1[M]_T\ge2\log b$, by Jensen's inequality; applied to the mixture of the alternatives, for a Wiener process (p. 185).
    The inequality for two laws is older: [ARR25, p. 5] credits a lower bound of this kind to Wald (1945), and
    [Lai97, §1.3] reports the optimality of the one-sided SPRT among these stopping times. Lerche (1986, IMS Lecture Notes 8)
    seems to credit it to Darling and Robbins (1967): search extracts only, so the paper cites DR67 as "see also".
    *Attempt:* this is the first step of `lem:mixture`. It has no finite horizon, no moving range of alternatives, no slightly
    good null and no factor $\log(u_1/u_0)$.
  - [Hon19]: the level $\log(t/N^\alpha)$; Theorem 1 contains $-\alpha\log\log T$ inside a first-order term
    $1/d(\mu_i+\epsilon,\mu^\star-\epsilon)$ at a fixed $\epsilon$; Remark 2 states the negative second order at the
    optimal first order as expected, not proved. The paper now says so (the previous version claimed "$-\alpha$").
  - [Pol78, Theorem 1] (read in the source):
    $\inf_{T:P_{\theta_0}(T<\infty)\le1/\varepsilon}\sup_{a\le\theta\le b}2I(\theta)E_\theta T=2\log\varepsilon+\log\log\varepsilon+O(1)$,
    attained by a mixture rule; [PS75, Theorem 1] the expansion of the expected sample size of mixture rules. The
    mixture principle of `lem:mixture`, asymptotic and for tests.
  - [ARR25, Lemma 3.6, Theorem 3.2] (read in the source, arXiv v2 of August 2026, three authors): lower bounds on
    stopping under the null from costs on disjoint alternatives with a common anchor, exponent $2\lambda$, no
    $\sqrt\lambda$: cannot fix a second-order coefficient.
  - [DP16, Theorem 3]: MOSS-anytime is minimax without the horizon ($113\sqrt{Kt}$), but its gap-dependent bound is
    $75K(\overline{\log}(2t\Delta_{\min}^2/K)+1)/\Delta_{\min}$; Section 3.2 says it has no bound of the Lai–Robbins
    form. **The previous version claimed it first-order optimal; corrected.**
  - [HKZ24, Theorem 3.2, Corollary 3.5]: the regret of UCB with a constant level is, up to $1+o(1)$ uniformly, a
    deterministic fixed-point value; at $\sqrt{2\log T}$ the worst case exceeds $\sqrt{KT}$ by $\sqrt{\log T}$.
    Its error $\sqrt{\log\log T/\log T}$ in ratio is too coarse to see a $\log\log T$ term.
- **Library papers.** P007 (setting; used for learners, runs, counts, $\mathcal S_C$ and the stack lemma). No other
  paper of this roadmap serves its D1 or D2: the D1 and D2 in the META.toml of P014 and P015 are those of
  `BatchedBandits`, and those of P016 are those of `TransferBandits`, which are other questions (explicit second-order bounds
  with batches; the constant with a drift between the source and the target). P017 (price of an unknown horizon) cites
  `thm:main` for comparison only: it treats the minimax constant, at gaps of order $T^{-1/2}$. P001 (exact minimax constant) is the paper `oq:joint` relates to; it is not cited in
  `paper.tex`, because a citation of `INC-P001` would require a `depends_on` entry for a result the paper does not
  use; the open question states the property in words ($\sup_\theta R_T\le(1+o(1))\inf_\pi\sup_\theta R_T$). The
  owner's earlier unsubmitted draft on the Gaussian second order (not in the repository) is superseded by this paper.

## Sanity checks

- **$K=2$, Gaussian, against K1.** The upper bounds give $\mathcal K_a\mathbb E N_a(T)\le L-\frac32\ell_2+O(1)$, so
  $\lim\mathbb E N_a(T)/\log T\le1/\mathcal K_a$, and K1 gives the equality for consistent learners (stated for MA-3
  after `thm:ma3`).
- **$K\ge3$.** Lower bounds: ghost arms placed at $\vartheta_0-4w_0$ (`lem:ghosts`), loss $O(K/L)$ in stage 1; the
  thresholds depend on $K$, the constants do not. Upper bounds: the reduction `lem:reduction` sees two stacks only.
- **Bernoulli.** Compact parameter set = means in a segment of $(0,1)$; `thm:main`(i), (iii) apply; the lower bounds
  need a segment of means in $(0,1)$ only; near the boundary: open (sentence of the conclusion). Laws on $[0,1]$
  with $\mathcal K_{\inf}$ are out of the paper, which only says "we expect, without proving it here, a different
  coefficient" (`oq:model`).
- **$N=0$, forced pull, $T<K$.** Learners pull each arm once; the "$-1$" removes it; lower bounds hold for all learners.
  $T<K$ is treated in `thm:hk-upper`(i) (Step 0), `thm:price`(iii) (Step 2), and `thm:ma3`(ii) ($T_0\ge\max\{K,3\}$).
  The case $\tau=0$ in the mixture lemma is treated (convention $G_0:=0$).
- **Horizons $T\le2$ (erratum E1, version 2).** \texttt{MA-3} is defined for $T\ge3$ only: at $T=1$, $\log\log T$ is
  undefined; at $T=2$, $\log\log2\approx-0.367$, so $\log_+\log\log T$ and $\sqrt{2\log\log T}$ are undefined; at
  $T=3$, $\log\log3\approx0.094>0$. The lemmas of Appendix `sec:pf-ma3` that contain $\ell_T$ now assume $T\ge3$. The
  other levels need no change: `alg:klucb` is used for $T\ge3$ (`thm:hk-upper`(i)), \texttt{UCB-2L} for $\log T$
  large, the anytime level has $\mathrm{lev}(1)=\mathrm{lev}(2):=\mathrm{lev}(3)$, `lem:2b-pn` and `lem:2b-pf` assume
  $T\ge3$, and the level of `lem:3-unif` ($T\ge2$) contains $\log\log T$ but no logarithm or root of it.
- **Ties.** Several optimal arms: the class bounds concern sub-optimal arms only; the lower-bound instances have a
  unique optimal arm; tie rules are arbitrary (independent of the stacks) in the upper bounds.
- **Infinite divergences.** None: the parameter sets are in $\Theta^\circ$.
- **Randomized learners.** `lem:stack-U` (new): the stacks are independent of the randomization; every lower bound
  uses it through `lem:stopping`.
- **Consistency with the `[Lean]` entries of KNOWN.md:** there are none.
- **Explicit example:** `sec:examples`, last paragraph.
- **Exact representation of the simulations** (`eq:exact-two`, Appendix I): checked path by path by
  `notebook/sims/check_exact_two.py` (27 000 runs, no mismatch), and independently by the proofs referee.

## Weak points

1. **`lem:mixture`, proof of (ii), and the Gaussian constants of `thm:lower`(i), (iii).** Checked line by line by
   the proofs referee of 30/11 (constants $c'_{\rm E}(1)=4.0139\cdot10^{-9}$, $C_{\rm LB}=30.418$, $C_{\rm any}=30.968$
   recomputed); the rounding of the paper is now $30.43$ and $30.98$. Since then `lem:mixture` is proved in Lean, its
   Gaussian constants included (`mixture_lower`, `mixture_lower_localized`, `mixture_constants_gaussian`), and so is
   `thm:lower` (`catalogue/attribution/P009.md` counts every active frozen statement as proved).
2. **`lem:stack-U`** (new in this version): the disintegration of the run given $U=u$ (Ionescu-Tulcea with a
   parameter) is written in three steps; it should be the first node formalised, with P007's `lem:stack`.
3. **`thm:ma3` and `lem:blocks`.** $C_{\rm HK}\le51.1$ is a floating-point evaluation without interval arithmetic
   (recomputed by the referee: $51.051$); the threshold of (ii) is about $\exp(e^{65})$. Also `thm:sc`(i)–(ii): the
   "null set" is of limsup type.

## Searches

- 25/11/2026, 15 queries (WebSearch, Semantic Scholar and OpenAlex citations of GMS19, RZ24, HT15, GHMS22): no
  third-order term for the regret; no second-order lower bound after GMS19; no anytime $-1/2$; new related works
  ARR25, Ram–Ramdas 2026 (LIL for $\mathcal K_{\inf}$), Deep–Agrawal 2026, Praharaj–Khamaru 2025,
  Liu–Wang–Kuhn–Wiesemann 2026, Qin–Jun–Zhang 2023: none threatens the main statements.
- 26/11/2026: [L18] (Theorem 10, Section 7) and [ARR25] (Section 3 in full) read in the source.
- 30/11/2026 (scope referee, 33 queries, listed in its report): no published lower bound on the coefficient of
  $\log\log T$ beyond GMS19's $-9$; no anytime uniform negative coefficient; no separation at second order; no
  third-order term; the queries that bear on the novelty statements are: "lower bound second-order term log log T
  number of pulls multi-armed bandit uniform over instances -3/2" (GMS19 only); "anytime versus known horizon expected
  regret second order log log T separation bandit lower bound" (doubling tricks, SA11); "\"log log log\" regret
  stochastic bandit third order term" (RZ24, L18, arXiv:1603.08661; no third order); "Ren Zhang On Lai's upper
  confidence bound ... lower bound" (RZ24 v2 read: no lower bound, anytime open); "peeling argument geometric grid
  maximal inequality ... Garivier Cappé 2011" (GC11, CGMMS13, Garivier 2013: the source of `lem:maximal`, now
  credited); "Darling Robbins 1967 iterated logarithm inequalities" (the block device, now credited).
- 30/11/2026 (this revision, four reading agents, WebFetch and page images): the primary sources listed under
  "Reading notes". Project Euclid answered with a captcha (not attempted); the Ann. Math. Statist. and Ann. Statist.
  papers were read in the Internet Archive copies of the Project Euclid PDFs; Lai (1987) in the JSTOR scan already
  saved by the owner.

- 30/11/2026 (revision round 1, gemini-4-neon, WebSearch): verified bibliographic metadata (titles, volumes,
  issues, pages, DOIs/ISBNs) for `BR60` (Bahadur & Ranga Rao 1960), `Ess32` (Esscher 1932), `Doo49` (Doob 1949),
  `RS70` (Robbins & Siegmund 1970), and `Ler86` (Lerche 1986), and confirmed the numbering of `LS` Theorem 9.1 and
  Lemma 9.3 (MOSS running-minimum and peeling analysis).
- 28/12/2026 (version 3): no new search on novelty. The 44 queries of the attribution audit
  (`catalogue/attribution/P009.md`, 2026-12-24) are the searches behind the new attributions. Two sources were
  fetched to check what the paper cites: the PDF of arXiv:1511.06014v3 and the PMLR PDF of [Mai17].
- 28/12/2026 (version 3, after the scope report). Three queries on the source of the lower bound for two laws: "Lerche
  \"Sequential analysis and the law of the iterated logarithm\" Darling and Robbins 1967 lower bound expected sample size …"
  and "Darling Robbins \"Iterated logarithm inequalities\" 1967 tests with power one expected sample size lower bound …"
  (extracts of Lerche's chapter that credit Darling and Robbins (1967), with a garbled formula); "Wald 1945 \"Sequential
  tests of statistical hypotheses\" lower bound expected number of observations …" (later papers credit Wald). One on the
  boundary: "Chernoff Ray 1965 … optimal boundary expansion log log 16 pi …" (nothing beyond Lai). Read: Lai (2001), §6,
  and [ARR25], p. 5. Not accessible: DR67 (PMC asks for a browser check, Europe PMC refuses), Lerche's chapter (empty page).

## Reading notes

What was read on 30/11/2026 (details and verbatim formulas in `literature/notes/`):

- [Lor70] Theorem 1 and pp. 520–525 (Corollary 1, Theorems 3–4): matches `cite:Lor70-thm1` after the renaming line.
- [She11] Theorems 1–2 and Corollary 1 (arXiv v1, the only version): $C_0=0.4748$ for standardised i.i.d. summands,
  left-continuous distribution functions; the node states the unstandardised form (renaming line in the paper).
- [RZ24] arXiv v2, whole: Theorem 1, Corollaries 3 and 5, Lemma 8, Theorem 6. **Correction of the previous reading
  note:** Corollary 5 prints $-\log\pi+1$ inside $\sigma^2(2\log T'-3\log\log T'\dots)$, that is $-\frac12\log\pi+\frac12$
  after normalisation, while Theorem 1 at the level (9) gives $-\log\pi+3$ (that is $+\frac32$): the printed constant
  seems too small; not used here.
- [Pol78] pp. 910–916 (Theorems 1–3, Lemmas 1–3); [PS75] pp. 1267–1273, 1280–1281 (Theorem 1, §7);
  [Rob70] pp. 1397–1409 ((1)–(20), §§2–4); [Far64] pp. 36–46 (Theorem 1; the proof not read);
  [DR67] pp. 1188–1192 (whole).
- [GC11] Theorem 10 and its proof (Appendix A, PMLR); [CGMMS13] Lemmas 2 and 11 (Appendices A.1.1 and C.4 of arXiv
  v3, the supplementary material); [DP16] Algorithm 1, Theorem 3, Section 3.2 (PMLR PDF).
- [HKZ24] pp. 1–12 (Theorem 3.2, Corollaries 3.4–3.5); [Hon19] whole (6 pages); [ARR25] v2 pp. 1–14, 24–29.
- [Lai87] whole (JSTOR scan); [Lai97] §1 (pp. 33–39); [FT12] arXiv v2 §1, §3; [Vov09] §§1–3.
- [LeC53]: not read (no full text found); cited only "as reported by [Vov09, Section 2]". [Bah64]: no longer cited.
- [GMS19], [L18], [ARR25], [FT12], [Lai97], [Vov09]: as before (26/11).

Version 3 (28/12/2026). "Repository": read by the bibliographer on 24/12/2026, `literature/notes/`.

| Key | Read | How version 3 cites it |
|---|---|---|
| L16 | arXiv v3, pp. 4–9 (repository); text of pp. 2–8 (28/12) | Theorem 1, (6), Theorem 5, p. 8 |
| Mai17 | arXiv v1, pp. 9–13 (repository); PMLR text of §4 up to the end of the discussion, pp. 10–14 of the PDF (28/12) | Lemma 9 of arXiv v1; Theorems 17–19 of PMLR |
| Pau99 | pp. 178–185 (repository) | Proposition 2.2 |
| Lai87 | whole (30/11) | also (2.12) and p. 1097 |
| AB09 | Appendices C and D (repository) | Appendix C (was "see also") |
| RZ24 | v2, whole (30/11; repository for §3.1 and Lemma 11) | also (12)–(13), §3.1, Lemma 11, proof of Theorem 6 |
| L18 | also Appendix A, pp. 20–22 (repository) | also Lemma 12(a) |
| Lai01 | text of pp. 338–339, §6, (6.8)–(6.11) (28/12) | §6, (6.10), "see also" |
| ARR25 | v2, text of the related work, pp. 4–5 (28/12) | p. 5, credit to Wald (1945) |
| Lai97 | §1.3 (repository) | also for the one-sided SPRT |
| DR67 | whole (30/11; the note does not mention the bound) | also "see also" for the bound for two laws |

The one-dimensional lemma of [Mai17] (Lemma 9 of arXiv v1) was not found in the PMLR text, where Theorem 17 is
followed directly by Theorem 18. The paper cites it "of the arXiv version", and `refs.bib` says which numbers
are which. Not read, so named only as reported by others: Lai (1988), Chernoff and Ray (1965), Wald (1945). Lerche (1986):
"see also" for the boundaries only.

## Interest (as expected by the author, honest)

About 6 to 7/10 on the scale of `referee-scope.md` (the scope referee gave 6/10). For: the first matching lower bound
at second order, in every compact exponential family; the first proved separation (exactly one $\log\log T$)
between known horizon and anytime in the expansion of the expected number of pulls; a third-order term with
coefficient exactly 1 and a bounded remainder (Gaussian). Against: the upper bound $-3/2$ was known for the
Gaussian family [RZ24]; the value depends on the class; the third order is Gaussian only; the central tool is a
non-asymptotic, moving-window form of Pollak's principle; the thresholds are astronomical; the paper is long
(about 131 pages at 10pt, 18 for the main text); the experiments (run on 30/11) only illustrate finite horizons.

## Ask-owner

- Ask-owner: P009 answers D1 in a new uniform class $\mathcal U_c$ (one constant for all instances: $-3/2$ known
  horizon, $-1/2$ anytime) and D1's own class $\mathcal S_C$ only in a secondary theorem (null-set form, $-5/2$;
  anytime $-3/2$ for $C$ large); do you accept this reframing of D1? (scope referee, 30/11)
- Ask-owner: D2 asks for $B$ explicit; `thm:anytime-upper` gives $C_{\rm R}$ as an existential constant whose formula is
  explicit but not evaluated: does this count as answering D2? (scope referee, 30/11)
- Ask-owner: `prop:fixed`(ii) now states what is proved ($\mathcal U_c=\varnothing$ for $c<-3/2$, so the pointwise
  coefficient $-\beta<-3/2$ of \texttt{UCB-C} is not uniform). Was the intended claim that \texttt{UCB-C} with
  $\beta>3/2$ is in no $\mathcal U_c$ at all? That would need a lower bound on its normal cost, not written.
  (proofs referee, 30/11)

## Changes

### Version 3 (2026-12-28, revise, claude-opus-5-6, erratum E2 and attributions)

**Erratum E2.** Two sentences outside the nodes, recomputed by `notebook/sims/check_erratum_e2.py`:
- `sec:intro`: "$\log\log T$ is between $1.9$ and $3.1$" (was "$2$ and $3$"); the values are $1.9326$ and $3.0313$.
- Interpretation of Figure `fig:profile`: the count "increases, up to the noise"; the only decrease among the 49 saved
  curves is named (Thompson sampling, $K=2$, $T=10^4$, $3.257\to3.248$, standard error $0.05$).

**Attributions** (the owner's answer of 2026-12-28: they are corrected in the same version as the erratum, with the
sources of `catalogue/attribution/P009.md`). Every change is outside the nodes.

| Place | Change |
|---|---|
| `sec:related`, second order, upper bounds | [L16]: the level $\log T-\frac32\log\log T$ in the finite-horizon Gittins index; [Lai87]: why $\xi>-3/2$, and the link with $-5/2$ and $-3/2$, said to be our computation |
| `sec:related`, tests of power one; Role of `lem:mixture` | [Pau99, Proposition 2.2] for the first step |
| After `thm:main`, `tab:comparison` | [L16] in the comparison, and a row for it |
| After `prop:fixed` | for $\beta\le3/2$, (i) up to the constant follows from [RZ24, (12)–(13)] |
| Roles of `lem:maximal`, `lem:blocks-kl`, `lem:ma3-blocks` | [Mai17, Lemma 9 of arXiv v1], after [CGMMS13] |
| Role of `lem:reduction`; opening of `sec:pf-ma3` | [AB09, Appendix C], first step (was [LS], with [AB09] as "see also") |
| Role of `lem:sum-failures` | [Lai87, (2.12)], [Mai17, Theorem 19]: other bounds for exponential families |
| After `lem:crossing`; Role of `lem:3-unif` | [RZ24, proof of Theorem 1]: item (iv); the bound with the constants $2$ and $\frac32$ |
| Role of `lem:blocks` | [RZ24, Lemma 11], [L18, Lemma 12(a)], [LS, Lemma 9.3]: bounds of the same kind, and why they do not give the lemma |
| `sec:attribution` | two new items (the level; the power of the logarithm); the items on the mixture, the maximal inequality, the reduction, the crossing bounds and MOSS rewritten accordingly |
| `refs.bib` | added L16, Mai17, Pau99, Lai01 |

**After the reports of 2026-12-28 on this version** (scope SC1.1–SC1.6, proofs PF1.1):

| Defect | Place | Change |
|---|---|---|
| SC1.1 | `sec:related`; after `thm:main`; `tab:comparison` (row Lai87); `sec:attribution`, item 1; Closest known | the level is credited first to [Lai87, Example 1, (2.29)], after Chernoff and Ray (1965) as reported there, then to [L16]; why neither gives the theorem; K113, K115, K122 added here |
| SC1.2 | `sec:related`; Role of `lem:mixture`; `sec:attribution`, item on the mixture | the inequality for two laws is said to be classical (Wald 1945 as credited by [ARR25]; see also [DR67], [Lai97]); [Pau99] kept for the proof by Jensen and for the mixture (p. 185) |
| SC1.3 | after `lem:blocks`; `sec:attribution`, item on MOSS | one reason per source; levels compared by `notebook/sims/check_levels.py` |
| SC1.4 | `sec:attribution`, item 2 | the level $\log(t/n)+\xi\log\log(t/n)$ written |
| SC1.5 | `sec:related` | the failure cost replaced by the displayed quantity $\mathcal K_{\inf}Np_N$, with $p_N$ defined |
| SC1.6 | Closest known, library papers | sentence kept, since D1 and D2 are numbered per roadmap; made explicit |
| PF1.1 | `lem:3-pstar`, `lem:3-unif`, `lem:3-pointwise` | `lem:crossing` added to the `\uses` of the three statements |

**Nodes.** None changed: a script compared the 119 definition, statement, proof and algorithm environments with
version 2 (identical text), and the preamble, the labels, `\uses` and `\proves` (identical, except the three `\uses` of PF1.1). To
re-check: the sentences above.

**Not read:** Lai (1988), Chernoff and Ray (1965) and Wald (1945) are named only as reported by [Mai17], [Lai87] and
[ARR25]; Lerche (1986) stays "see also". The sums of `lem:2a-sums` and `lem:2b-gauss`(a), classical, stay without a source.

### Version 2 (2026-12-22, revise, claude-opus-5-6, erratum E1)

A missing hypothesis: the horizon $T\ge3$ in the lemmas on \texttt{MA-3}. Conclusions and constants are unchanged, and
no label is added or removed. Node by node:
- `lem:ma3-normal`: (ii) now begins "Let $T\ge3$"; (i), which has no horizon, is unchanged. Proof of (ii): the setting
  says $T\ge3$, and Step "the second term" says that $z_0=\sqrt{2\log\log T}$ is positive for this reason (item (i)
  needs $z_0\ge0$).
- `lem:ma3-tail`: "Let $T\ge3$, $x>0$ and $z>0$". Proof of (ii): $T\ge3$ is the hypothesis of `lem:blocks`.
- `lem:2b-decomp`: $T\ge\max\{3,K\}$ instead of $T\ge K$. Proof unchanged.
- `thm:ma3`: statement unchanged ((i) has $T\ge3$, (ii) $T\ge T_0$). Proof of (ii), Step 1: "valid since
  $T\ge T_0\ge\max\{3,K\}$" (it said $T\ge T_0\ge K$; the choice $T_0\ge\max\{K,3\}$ was already in its setting).
- Not nodes: the setting of Appendix `sec:pf-ma3` states $T\ge3$ and why; in Section `sec:ma3` the plateau $\ell_T$ and
  Algorithm `alg:ma3` are for $T\ge3$; the author footnote and the date name version 2.
- To re-check: the three lemmas, and `thm:ma3`, the only result that uses them (`lem:2b-gauss`, also in this appendix
  and used elsewhere, is unchanged and keeps its own range $T\ge1$).
- This dossier: the state of the formalisation (introduction, weak point 1) and the sanity check on $T\le2$.

### Version 1, before submission

2026-11-30 (morning), presentation revision at the owner's request; no statement or proof changed in substance, no
label removed: main statements on $\mathbb E[N_a(T)]$; abbreviations $L$, $\ell_2$, $\ell_3$, $\Lambda$, $Z$, $B$, $y_n$
removed; `lem:stopping`, `lem:mixture`, `thm:lower`, `thm:hk-upper`, `thm:anytime-upper` and the proof of
`thm:main` moved to the appendices; appendices rewritten for readability (145 pages at 11pt); `thm:ma3`: the old
item (i) (first order) removed, (ii)–(iii) became (i)–(ii), the first order is a paragraph after the theorem.

2026-11-30 (evening), revision after the three referee reports (round 1). Node by node:
- `def:model`: $\mathcal K_{\inf}$ with the strict inequality (value unchanged); the learner as a randomization $U$
  and maps $f_t$ (PF1.1).
- `lem:stack-U`: **new node** (the stacks are independent of $U$), proved from `cite:INC-P007-lem:stack`; used by
  `lem:stopping` (PF1.1). `depends_on` gains `P007v1:def:run`.
- `thm:main`: the parameters of the algorithms stated (level $\log T-\frac32\log\log T$; default parameters of
  Algorithm 3), the thresholds in words, the dependence of $C_3$ (SC1.10, SC1.6); no change of the bounds.
- `thm:ma3`: title "second and third orders, and minimax"; (i) written as $R_T\le\sum_a\Delta_a+51.1\sqrt{KT}$;
  (ii) the dependence of $T_0$ and $\varepsilon_T$ on $K$ and the parameters (PF1.13 of the second proofs report);
  MOSS scale and offset renamed $\kappa_{\mathrm M}$, $c_{\mathrm M}$.
- `prop:fixed`: (ii) states what is proved (PF1.11, PF1.9(a)); (iii) states the order with the explicit constant
  $e^{\kappa}/175$, the exact bound being `eq:2b-fixed-price` in Appendix H (SC1.6).
- `def:sc`, `def:price`: one symbol per class for both kinds of learners; the pointwise constants written $C'$, $T'$.
- `thm:sc`: (iv) constant renamed $C_{\mathrm A}$. `thm:price`: (iii) $B_F$ moved to `eq:price-BF` (Appendix H).
- `thm:hk-upper`: (i) Step 0 for $T<K$ (PF1.2); (ii) wording of $T_2$, $\varepsilon_T$ (PF1.7); proof:
  $O((\log T)^7/T)$ (PF1.4). `lem:glr-index`: $t_0$ independent of $\lambda$ (PF1.13).
- Appendix B: $\varepsilon'_T$ (PF1.3), two sentences (PF1.15).
- `lem:mixture`, `lem:robbins`: $v_->0$ (PF1.9); the Role of `lem:mixture`: $(\log n^\ast)^4$ (PF1.5); proof of
  (i): the local symbols $\alpha$ and $\rho$ removed (the expected maximum is written $\frac12\log\varpi(n^\ast)$),
  Case (b) in displays. `cor:maximal`: neutral letter $\bar n$ (PF1.12). `lem:maximal`: base measure
  $\mathfrak m$ (PF1.10).
- `thm:lower`: $30.43$, $30.98$ (PF1.6); gap of stage 1 renamed $x$ (it was $\theta$, the instance); `lem:ghosts`(i)
  quantified over $x$ and $u$ (SC1.10).
- `prop:ucba`, `thm:anytime-upper`(i): the counts $s\le3$ excluded (PF1.2 of the second report).
  `lem:normal-raised-kl`: Chernoff bound at the level $\ell+c_\zeta$ written (PF1.4(b)). Generic level $\lambda$ of
  Appendix F(i) renamed $\ell$, raise exponent renamed $\zeta$, local $\zeta$ of `lem:raised-crossing` renamed
  $\upsilon$.
- Appendix G: $C_{\rm sort}\le10.117$, $C_{\rm HK}\le51.051$ (PF1.1); $\tau(w)$ for every $w$ (PF1.7); the sentence on
  $Y_0$ (PF1.8); $P_T$, $M_T$ defined there.
- `\uses`/`\proves`: completed or made non-reflexive in fifteen proofs (PF1.8, PF1.4–PF1.6).
- Main text: heuristic in numbered steps (moved to Section 7); Sections 2, 6, 7, 8 split into steps and lists;
  Table 2 after `thm:main`; five open questions (`oq:boundary`, `oq:constant`, `oq:third-exp` removed and turned
  into sentences of the conclusion; `oq:model` and `oq:structured` made precise); new Appendix I (details of the
  experiments), the representation `eq:exact-two` moved there; corrections of the experiments (PF1.3, PF1.11,
  PF1.12).
- Literature (SC1.2–SC1.4): every source read (above); Pollak cited directly; Lai's level written in one form; the
  windowed maximal inequality credited to Darling–Robbins (1967), Garivier–Cappé (2011) and Cappé et al. (2013);
  Pollak–Siegmund (1975) added; DP16 and Hon19 claims corrected.
- Layout: 10pt (as P000), to stay under 150 pages after the rewriting.

2026-11-30 (revision round 1, gemini-4-neon), answering `referee-scope` (`SC1.1`--`SC1.8`) and `referee-proofs`
(`PF1.1`--`PF1.4`). Node by node:
- `def:family`: tightened base-measure hypothesis to "non-zero $\sigma$-finite measure on $\R$ that is not supported
  on a single point" (`PF1.4`).
- `lem:robbins`: added `lem:maximal` to `\uses` (`PF1.3`) and made $n\ge1$ explicit in part (i) (`PF1.4`).
- `lem:ghosts`: added `lem:stopping` to `\uses` (`PF1.3`).
- `lem:glr-index`, `lem:mills`, `lem:sum-failures`, `lem:blocks-kl`, `lem:normal-kl`: added `\proves{...}` to each
  distant proof in Appendix E (`PF1.3`).
- `thm:main` (proof): added `def:family, def:model` to `\uses` (`PF1.3`).
- `lem:raised-crossing`: added $\vth\in(0,1]$ explicitly in the lemma statement (`PF1.4`).
- `thm:ma3`(ii) (proof): explicitly required $T_0\ge\max\{K,3\}$ when invoking `lem:2b-decomp` (`PF1.2`).
- `lem:blocks` (proof): corrected `cs` to `\cM s` in Step 1 (`PF1.4`).
- `lem:ma3-blocks` (proof): removed 2-use local symbol `\mathcal L_n` and displayed the final quadratic inequality
  (`SC1.5`, `SC1.8`).
- `lem:continuity` (proof): added `lem:stack-U` to `\uses` (`PF1.3`).
- `thm:sc`(iii)--(iv) (proof): removed 2-use local symbols `C'` and `f(u)` (`SC1.5`, `SC1.8`).
- `lem:2b-pn`, `lem:2b-pf`: added $p\ge0$, $\kappa\ge2$, $c_0\in(0,1/500]$ (or $c_0>0$), and $T\ge3$ (ensuring
  $\ell_{\mathrm C}<\log T$) to the lemma statements (`PF1.1`), and corrected `\lambda_{\hat k}`, `\lambda_k` to
  `\Lambda_{\hat k}`, `\Lambda_k` in their proofs (`PF1.4`).
- `thm:price`(iii) (proof): added the $T_0\le T<K$ branch via forced pulls while keeping $T_0=T_0(p,\kappa,c_0)$
  independent of $K$ (`PF1.2`).
- Attribution and bibliography (`SC1.1`--`SC1.4`): credited `BR60` and `Ess32` (as "see also") for exponential tilting
  + Berry--Esseen in `sec:attribution`; credited `LS` Theorem 9.1 and Lemma 9.3 alongside `RZ24` for the running-minimum
  reduction; cited `LS` Chapter 9 (with `AB09` weakened to "see also" for the proof plan, keeping `AB09` Fig. 3 for the
  index); added the Brownian linear-boundary formula $e^{-2ab}$ to Appendix A's textbook facts and credited `Doo49`,
  `RS70`, `Ler86` (as "see also") in `sec:attribution`; added `BR60`, `Doo49`, `Ess32`, `Ler86`, `RS70` to
  `literature/bibliography.json`, `literature/index.md` (`unchecked`, unread), and `refs.bib`; removed uncited `LeC53`
  from `refs.bib`; replaced `P0XX` with `P009` in the 7 literature notes.
- Presentation (`SC1.4`--`SC1.8`): trimmed abstract to ~205 words; disambiguated cross-appendix macros (`\lamA`
  $\to\Lambda^{\mathrm r}_\ell(n)$, `\Gb` $\to\mathsf B$, `\tbbn` $\to b^{\mathrm M}_n$, `\tbtau` $\to\tau_{\mathrm M}$);
  used `\Kinf a` in Table 2's caption; replaced `notebook/NOTEBOOK.md` in `sec:examples` with `campaign.py` and
  `figures.py`; added a sentence explaining why `UCB-2L` is undefined for $T\le10^5$; split the four long prose
  paragraphs in Sections 1--3 and displayed the two long formulas in Open Questions 3--4.
