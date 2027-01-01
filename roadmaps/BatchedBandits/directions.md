# Candidate directions of BatchedBandits

The open questions of accepted papers that the scope referee rated as candidates (interest,
novelty, fit), added by the loop when the paper is merged (`scripts/certify.py add-candidates`).
A writer may take an entry `C<n>` like a direction `D<n>` of [ROADMAP.md](ROADMAP.md): its paper
lists it in `directions` (META.toml). **Append-only**: entries are never edited, renumbered or
deleted; `garden` (or the owner) may add a line `Dropped (<date>, <role>, <model>): <reason>`
under an entry. The status is computed (AGENTS.md, section 4): candidate, taken (an open pull
request serves it), done by P<nnn> (a paper on `main` serves it), covered (a rejected paper served
it), dropped.

## C1 (2026-11-15, from P000v1 oq:remainders)
- Title: explicit remainders
- Statement: Is there a learner of $\Mz$ such that, for every $x\in[1,\infty)$, every grid with $\xg_\ell\to x$, every $\nu\in\cP$ and every sub-optimal arm $a$, and for every $\ell$, $\E[\Ng_a(\tl_\ell)]\le\frac{x^2}{\Ki(\nu_a,\m^\star)}\log\tl_\ell+C(\nu)\,(\log\tl_\ell)^{\alpha}+r_\ell$, with an exponent $\alpha<1$, a constant $C(\nu)$ polynomial in $1/\Ki(\nu_a,\m^\star)$, $1/(1-\m^\star)$ and $K$, and a term $r_\ell=o(\log\tl_\ell)$ given explicitly by the grid (through $\xg_\ell-x$)?
- Source: papers/P000-hy-unknown-imposed-grid, version 1, label oq:remainders
- Rating: interest high; novelty open (round-1 queries "non-asymptotic regret bound batched bandit unknown grid…", "anytime batched bandit doubly exponential grid … explicit second-order terms…"; this round's first query); fit D1, D2 (referee-scope, pull request #17, head e09963353b3a)

## C2 (2026-11-15, from P000v1 oq:liminf)
- Title: the liminf without logarithmic counts
- Statement: Let $x>1$, a grid with $\xg_\ell\to x$, a batched learner consistent on $\cP$, $\nu\in\cP$ and a sub-optimal arm $a$. Does $\liminf_\ell\E_\nu[\Ng_a(\tl_\ell)]/\log\tl_\ell\ge x^2/\Ki(\nu_a,\m^\star)$ hold without the assumption $\E_\nu[\Ng_a(\tl_\ell)]=O(\log\tl_\ell)$ of Theorem~\ref{thm:lower}(ii), or is there a consistent learner that violates it?
- Source: papers/P000-hy-unknown-imposed-grid, version 1, label oq:liminf
- Rating: interest medium; novelty open (round-1 queries; this round's fourth query); fit F4 (Appendix A, item 1) (referee-scope, pull request #17, head e09963353b3a)

## C3 (2026-11-17, from P000v3 oq:random)
- Title: random batch ends
- Statement: Let the batch ends $\tl_1<\tl_2<\cdots$ be random, independent of the rewards and of the learner's randomization, with $\log\tl_\ell/\log\tl_{\ell-1}\to x\in[1,\infty)$ almost surely, each end being revealed when it happens. Is $x^2/\Ki(\nu_a,\m^\star)$ still the optimal first-order constant of $\E[\Ng_a(\tl_\ell)]/\log\tl_\ell$: a lower bound for every consistent batched learner that knows the law of the grid, attained by \HY?
- Source: papers/P000-hy-unknown-imposed-grid, version 3, label oq:random
- Rating: interest medium; novelty open (Qiao–Wu 2611.17500: adversarial ends, orders only); fit F4 (referee-scope, pull request #58, head b7cab77c1a18)

## C4 (2026-12-03, from P000v5 oq:structured)
- Title: the factor $x^2$ in other bandit models
- Statement: Consider a structured stochastic bandit problem in the sense of \citet[Section~4, Theorem~1]{CMP17}: a known set of instances, and, for each instance $\theta$, the constant $C(\theta)$ of their Theorem~1, the value of an optimisation problem over exploration rates, such that every uniformly good learner with immediate feedback has $\liminf_TR_T/\log T\ge C(\theta)$, with $R_T$ its regret. Is $x^2C(\theta)$ the optimal first-order constant of the regret at the ends of the batches, on every grid with $\xg_\ell\to x$, that is: \begin{enumerate}[label=(\roman*),leftmargin=*] \item for every $x\in[1,\infty)$ and every grid with $\xg_\ell\to x$, does every batched learner that is consistent on the set of instances (Definition~\ref{def:learner}, with this set in place of $\cP$) satisfy, for every instance $\theta$, \[ \limsup_{\ell\to\infty}\frac{\Reg(\tl_\ell)}{\log\tl_\ell}\ \ge\ x^2\,C(\theta)\,? \] \item is there a learner of $\Mz$, which does not know $x$, whose regret satisfies $\lim_\ell\Reg(\tl_\ell)/\log\tl_\ell=x^2C(\theta)$ for every instance $\theta$, every $x\in[1,\infty)$ and every grid with $\xg_\ell\to x$, as \HY{} does for $\cP$? \end{enumerate} The question includes unstructured parametric classes other than distributions on $[0,1]$ (one-parameter exponential families), and structured ones (linear, Lipschitz, unimodal bandits).
- Source: papers/P000-hy-unknown-imposed-grid, version 5, label oq:structured
- Rating: interest high; novelty open (queries 1 and 3); fit D5 (referee-scope, pull request #166, head a62d41d9a57e)

## C5 (2026-12-14, from P011v1 oq:random)
- Title: random batch ends
- Statement: Let $x\in(1,\infty)$ and let the batch ends be random, independent of the rewards and of the learner's randomisation, with a law known to the learner, such that the ratios of logarithms converge to $x$ almost surely, each end being revealed when it happens. Is there a learner, which during batch $\ell+1$ knows only the ends up to $\tl_\ell$ and the current round, whose expected counts, now averaged over the grid, satisfy, for every $\nu\in\cP$ and every sub-optimal arm $a$, \begin{equation*} \liminf_{t\to\infty}\frac{\E[\Ng_a(t)]}{\log t}\ =\ \frac{x}{\Ki(\nu_a,\ms)} \qquad\text{and}\qquad \lim_{\ell\to\infty}\frac{\E[\Ng_a(\tl_\ell)]}{\E[\log\tl_\ell]}\ =\ \frac{x^2}{\Ki(\nu_a,\ms)}\ ? \end{equation*}
- Extends: D6, C3
- Source: papers/P011-doubly-anytime-all-rounds, version 1, label oq:random
- Rating: interest medium; novelty open (query 3 above; round-1 queries 8 and 12); fit D6, C3 (referee-scope, pull request #332, head 3aa2d2a10115)

## C6 (2026-12-21, from P012v1 oq:mixed)
- Title: classes with a partial boundary
- Statement: Let $\Th\subseteq\cP$ have unique optimal arms, and let $\theta\in\Th$ with $0<\GLb(\theta)<\GL(\theta)$: some confusing instances accumulate at the boundary and others stay away from it. Let $x>1$ and fix a grid with ratio limit $x$. Is the optimal batch-end constant $\kap{}(\theta)$ equal to the two-level constant $\GLx{x}(\theta)$? A first case: the union of $\ThB$ with finitely many instances whose laws are not Bernoulli. \emph{Why it is open.} Every consistent learner with logarithmic counts pays at least $\GLx{x}(\theta)$ (Theorem~\ref{thm:twolevel}). In this program the alternatives at the boundary constrain the counts at $\tl_{\ell-1}$, and the other confusing instances the counts at $\tl_\ell$, against the same horizon $\tl_{\ell+1}$. A matching learner would have to explore at two levels at once, whereas $\BSP(\varepsilon)$, on the Bernoulli classes where it applies, certifies against all confusing instances at level $x^2$.
- Extends: C4
- Source: papers/P012-finite-classes-linear-factor, version 1, label oq:mixed
- Rating: interest medium; novelty open (round-1 queries: "two-level linear program regret lower bound batched bandits confusing instances decision boundary"; "structured bandits finite set of instances regret batched feedback \"linear in x\" OR \"factor x\" imposed checkpoints"); fit C4 (referee-scope, pull request #417, head 006cbb23edbb)

## C7 (2026-12-21, from P012v1 oq:finite)
- Title: the optimal constant of a finite class
- Statement: Let $\Th\subseteq\cP$ be finite with unique optimal arms and $x\ge1$. Characterise \begin{equation*} \inf\Big\{\limsup_{\ell\to\infty}\frac{\Reg_\theta(\tl_\ell)}{\log\tl_\ell}\Big\}, \end{equation*} the infimum over the learners batched on a grid with ratio limit $x$ and consistent at its batch ends on $\Th$, as a function of $x$ and $\theta$. Is it the value of a large-deviation problem over multi-stage tests, attained by a learner of $\Mz$ that adapts its exploration to the estimated instance? A first case: the class $\Theta_{q,r}$ of Definition~\ref{def:qr}, where Corollary~\ref{cor:twofull} brackets it, for $x>1$. \emph{Why it is open.} It is not $x\GL(\theta)$ in general (Corollary~\ref{cor:twofull}). The lower bound tilts one batch only. A learner can split its exploration between the batches before a decision, and adapt the size of each to the evidence gathered so far, as a multi-stage sequential test does (see \citealp[Theorem~3]{L83}, where adaptive stage sizes attain the sequential bound); \FEML{} does neither.
- Extends: C4
- Source: papers/P012-finite-classes-linear-factor, version 1, label oq:finite
- Rating: interest medium; novelty open (round-1 queries: "finite hypothesis class bandit regret lower bound multi-stage tests large deviations Chernoff information batched"; "group sequential test fixed analysis times geometric spacing asymptotic expected sample size factor relative to SPRT"); fit C4 (referee-scope, pull request #417, head 006cbb23edbb)

## C8 (2026-12-24, from P014v1 oq:horizon)
- Title: a horizon, on all grids with bounded ratios
- Statement: Let $X>1$, $Y>1$ and, on every grid, let $\vartheta_\ell:=\log(3+\log\tl_\ell)$. Let $\nu\in\cP$ have a sub-optimal arm. For a learner $\Pi$ that sees up to the power $Y$ and is consistent at the batch ends of every grid with $\limsup_\ell\xg_\ell\le X$, let \begin{equation*} p(\Pi):=\sup\Big\{\limsup_{\ell\to\infty}\frac{\Reg_{\nu,\pi^g}(\tl_\ell)}{\Gam_\ell(\vartheta)}:\ g\in\Gr,\ \limsup_\ell\xg_\ell\le X\Big\} . \end{equation*} What is the infimum of $p(\Pi)$ over these learners, as a function of $X$, $Y$ and $\nu$? Is it $X^2/Y$ for $Y\le X$?
- Extends: D3
- Source: papers/P014-grid-by-grid, version 1, label oq:horizon
- Rating: interest medium; novelty open (queries of this round "bandit learner sees batch ends within a time window…" and of round 2 "online decision learner sees future observation times within window t^Y…"); fit yes: advance notice of imposed batch ends is the subject of the roadmap; extends D3 (referee-scope, pull request #531, head 1ce5dd5cb6de)

## C9 (2026-12-24, from P014v1 oq:size)
- Title: a remainder of moderate size
- Statement: Fix $X\ge1$, $\tl_1$ and an upper bound on $\ms$ smaller than $1$. Is there a learner of $\Mk{3}$ that satisfies the bound of Corollary~\ref{cor:uniform}, on the same grids, with a remainder at most polynomial in $1/\Dm$ in place of $e^{7X^3/\Dm^2}$?
- Extends: D1, D2, C1
- Source: papers/P014-grid-by-grid, version 1, label oq:size
- Rating: interest medium; novelty open (queries of this round "explore-then-commit batched bandit finite-time bound leading constant 1/KL-inf…" and of round 2 "finite-time regret bound asymptotically optimal bandit remainder polynomial in inverse gap…"); fit yes: explicit bounds on imposed grids; extends D1, D2, C1 (referee-scope, pull request #531, head 1ce5dd5cb6de)
Dropped (2026-12-25, garden, claude-opus-5-6): answered negatively for $X>1$ by papers/P015-optimality-vs-gap-uniformity, version 1, label cor:incompatible (a paper proof, not yet formalised). Take Bernoulli instances with means in a compact interval of $(0,1)$ below the bound on $\ms$, and a grid of the class of cor:uniform with $\xg_\ell\to x\in(1,X]$ (for example $\tl_{\ell+1}=\lfloor\tl_\ell^x\rfloor$, for $\tl_1$ large). With a remainder polynomial in $1/\Dm$, the bound of cor:uniform would give both $\E[\Ng_a(\tl_\ell)]\le C\,(1+\log\tl_\ell)\,\Dm^{-2q}$, for some $C$ and $q$, and the constant $x^2/\Ki(\nu_a,\ms)$ of $\log\tl_\ell$; the corollary excludes this, even for a learner that knows the grid. It is stated with $\Dg_c$ in place of $\Dm$, which is the same for $K=2$; for $K\ge3$ its proof applies as it is, since the instances that it compares have smallest gap $\sigma$. For $X=1$ no grid satisfies $\xg_\ell\le1$. A remainder between polynomial and $e^{7X^3/\Dm^2}$ stays open, close to C12.

## C10 (2026-12-24, from P014v1 oq:structured)
- Title: the price of information in structured problems
- Statement: Let $\Arms$ be the set of vertices of a graph, and consider the unimodal Bernoulli bandits on this graph \citep[Definition~5.9]{INC-P012}: there is one best arm $c^\star$, and every other arm is joined to it by a path along which the means increase. For such an instance $\nu$, the sequential constant of the regret is \begin{equation*} S'(\nu):=\sum_{b\text{ neighbour of }c^\star}\frac{\Dg_b}{\kl(\mean_b,\ms)} . \end{equation*} Let $X\ge1$ and $k\in\{0,1,2,3\}$. For $\Pi\in\Mk{k}$ that is consistent for the unimodal instances at the batch ends of every grid of $\GX_X$, let \begin{equation*} p'(\Pi):=\sup_{g\in\GX_X}\ \limsup_{\ell\to\infty}\ \frac{\Reg_{\nu,\pi^g}(\tl_\ell)}{S'(\nu)\,\log\tl_{\ell+2}} . \end{equation*} Is the infimum of $p'(\Pi)$ over these learners $X^2$, $X^2$, $X$ and $1$ for $k=0,1,2,3$, as in Theorem~\ref{thm:price}(iii)?
- Extends: D3, D5, C4
- Source: papers/P014-grid-by-grid, version 1, label oq:structured
- Rating: interest medium; novelty open (queries of this round "unimodal bandit graph structure batched or delayed feedback…" and of round 2 "unimodal bandits batched feedback imposed batch ends…"); P012 answers it only for convergent grids and learners that know no future end; fit yes: imposed grids, and unimodal bandits are not among the excluded settings; extends D3, C4 (referee-scope, pull request #531, head 1ce5dd5cb6de)

## C11 (2026-12-24, from P015v1 oq:general)
- Title: where does the trade-off come from?
- Statement: Consider a bandit problem in which the reward of round $s$ is revealed at a deterministic round $d(s)\ge s$, known to the learner, with $d$ non-decreasing. For which functions $d$ is there a learner such that, for every Gaussian instance in $[0,1]^{\Arms}$ and every sub-optimal arm $c$, the ratio $\limsup_t\E_\mean[\Ng_c(t)]/\log t$ is the smallest possible among consistent learners, and that is \unif{\beta} at all rounds for some finite $\beta$?
- Extends: D1
- Source: papers/P015-optimality-vs-gap-uniformity, version 1, label oq:general
- Rating: interest high; novelty open; fit D1 (referee-scope, pull request #533, head 54c2388fb544)

## C12 (2026-12-24, from P015v1 oq:remainder)
- Title: superpolynomial bounds without knowing the grid
- Statement: Consider the Gaussian case, $x>1$ and $\Psi(u):=\exp\big((\log2u)^2\big)$. Is there a learner of $\Mz$ such that, on every grid of $\Gx_x$, \begin{equation*} \limsup_{\ell\to\infty}\frac{\E_\mean[\Ng_c(\tl_\ell)]}{\log\tl_\ell}\ \le\ \frac{2x^2}{\Dg_c^2} \quad\text{and}\quad \E_\mean[\Ng_c(\tl_\ell)]\ \le\ \varphi(\tl_\ell)\,\Psi\big(\tfrac1{\Dg_c}\big) \end{equation*} for every $\mean\in[0,1]^{\Arms}$, every sub-optimal arm $c$ and every $\ell\ge1$, where $\varphi$ may depend on the grid and $\varphi(t)/t^\alpha\to0$ for every $\alpha>0$?
- Extends: D1, D2
- Source: papers/P015-optimality-vs-gap-uniformity, version 1, label oq:remainder
- Rating: interest medium; novelty open; fit D1, D2 (referee-scope, pull request #533, head 54c2388fb544)

## C13 (2026-12-24, from P015v1 oq:families)
- Title: exponential families and bounded rewards
- Statement: Let the rewards be Bernoulli with means in a compact interval of $(0,1)$, $x>1$ and $\beta>x$. Is the supremum of Theorem~\ref{thm:lower}(ii) the infimum, over the \unif{\beta} learners, of the $\limsup$ of the normalised count?
- Extends: D1, D5
- Source: papers/P015-optimality-vs-gap-uniformity, version 1, label oq:families
- Rating: interest medium; novelty open; fit D1, D5 (referee-scope, pull request #533, head 54c2388fb544)

## C14 (2027-01-01, from P019v1 oq:ends)
- Title: future ends in structured problems
- Statement: Let $\mathcal I$ be a set of instances with $K$ arms for which some learner with sequential feedback has a regret $O(\log T)$ on every instance. For a grid $g$ and $\nu\in\mathcal I$, let $\mathfrak r_g(\nu)$ be the infimum of \begin{equation*} \limsup_{\ell\to\infty}\frac{\Reg_{\nu,\pi}(\tl_\ell)}{\log\tl_\ell} \end{equation*} over the learners $\pi$ batched on $g$ whose regret at the batch ends is $O(\log\tl_\ell)$ on every instance of $\mathcal I$. Let $k^\star(\mathcal I)\in\{0,1,\dots,\infty\}$ be the smallest $k$ such that one learner of $\Mk{k}$ attains the value $\mathfrak r_g(\nu)$ for every $\nu\in\mathcal I$ and every grid $g$ with a limit and long batches. First case: let $K\ge3$, and let $\mathcal I$ be the set of unimodal Gaussian instances, where the variances are $1$ and the means increase strictly up to one arm, then decrease strictly. Is $k^\star(\mathcal I)=2$? In general, which values can $k^\star(\mathcal I)$ take?
- Extends: D5, C4
- Source: papers/P019-sequential-to-batched, version 1, label oq:ends
- Rating: interest medium; novelty open; fit yes: knowledge of imposed batch ends in structured problems, and unimodal bandits are not excluded; extends D5, C4 (referee-scope, pull request #732, head 751f96e61587)

## C15 (2027-01-01, from P019v1 oq:dichotomy)
- Title: between guards and fragility
- Statement: Let $\cF$ be a class with an optimal box, whose pairs $(P,\mean(Q))$, $\mean(P)<\mean(Q)$, are all regular. If $\cF$ is not fragile, is there a learner in $\Mk{0}$ with $\limsup_\ell\Enu_\nu[\Ng_a(\tl_\ell)]/\log\tl_\ell\le x^2/\Ka$ for every $x\ge1$, every grid with limit $x$ and long batches, every instance and every sub-optimal arm $a$?
- Extends: D5
- Source: papers/P019-sequential-to-batched, version 1, label oq:dichotomy
- Rating: interest medium; novelty open; fit yes: exact constant on imposed grids beyond [0,1]; extends D5 (referee-scope, pull request #732, head 751f96e61587)

## C16 (2027-01-01, from P019v1 oq:between)
- Title: pairs that are not regular
- Statement: Let $x>1$, let $\cF$ be a class with a logarithmic box and let $P,Q\in\cF$ with $\mean(P)<\mean(Q)$. What is $\cg(P,Q)$ when $(P,\mean(Q))$ is not regular? Is it the inverse of \begin{equation*} \inf_{P^-,P^+,G}\ \max_\pm\Big\{\frac1{x^2}\,\KL(P,P^\pm)+\Big(\frac1x-\frac1{x^2}\Big)\KL(G,P^\pm)\Big\}, \end{equation*} over the laws $P^\pm\in\cF$ with $\mean(P^-)<\mean(Q)<\mean(P^+)$ and the probability measures $G$?
- Extends: D1, D5, C7
- Source: papers/P019-sequential-to-batched, version 1, label oq:between
- Rating: interest medium; novelty open; fit yes: optimal constant on a grid with limit x for classes that are not regular; extends D1, D5, C7 (referee-scope, pull request #732, head 751f96e61587)
