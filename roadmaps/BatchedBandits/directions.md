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
