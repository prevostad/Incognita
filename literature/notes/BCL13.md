# BCL13: Bandits with heavy tail

| | |
|---|---|
| Work | S. Bubeck, N. Cesa-Bianchi, G. Lugosi, *Bandits With Heavy Tail*, IEEE Transactions on Information Theory 59(11), 7711–7717, 2013 (see `bibliography.json`) |
| Identifiers | DOI 10.1109/TIT.2013.2277869; arXiv:1209.1727 (v1, read here; the numbering of the IEEE version was not compared) |
| Read | arXiv:1209.1727v1 PDF, page images of pp. 3–4 (§2 opening, Assumption 1, Figure 1 Robust UCB, Proposition 1 with (3)–(5)) and pp. 6–7 (end of the proof of Proposition 1, §2.1 truncated empirical mean, Lemma 1 and its proof, Theorem 1 with (9) and the two paragraphs after it, Theorem 2 with (10)–(11)). Not read in this session: §1, §2.2–§3, the appendix |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading (roadmap draft, 2026-11-14) is recorded in `index.md` |

## Results (arXiv v1 numbering), verbatim

- **Assumption 1 (p. 3).** "Let $\varepsilon\in(0,1]$ be a positive parameter and let $c,v$ be positive constants. Let
  $X_1,\ldots,X_n$ be i.i.d. random variables with finite mean $\mu$. Suppose that for all $\delta\in(0,1)$ there exists an
  estimator $\hat\mu=\hat\mu(n,\delta)$ such that, with probability at least $1-\delta$,
  $\hat\mu\le\mu+v^{1/(1+\varepsilon)}\bigl(\frac{c\log(1/\delta)}n\bigr)^{\varepsilon/(1+\varepsilon)}$ and also, with probability at least $1-\delta$,
  $\mu\le\hat\mu+v^{1/(1+\varepsilon)}\bigl(\frac{c\log(1/\delta)}n\bigr)^{\varepsilon/(1+\varepsilon)}$."
- **Robust UCB (Figure 1, p. 4).** $\hat\mu_{i,s,t}$ the estimate $\hat\mu(s,t^{-2})$ from the first $s$ rewards of arm $i$; index
  "$B_{i,s,t}=\hat\mu_{i,s,t}+v^{1/(1+\varepsilon)}\bigl(\frac{c\log t^2}s\bigr)^{\varepsilon/(1+\varepsilon)}$, for $s,t\ge1$ and $B_{i,0,t}=+\infty$. At time $t$, draw an arm
  maximizing $B_{i,T_i(t-1),t}$."
- **Proposition 1 (p. 4).** "Let $\varepsilon\in(0,1]$ and let $\hat\mu(s,\delta)$ be a mean estimator. Suppose that the distributions
  $\nu_1,\ldots,\nu_K$ are such that the mean estimator satisfies Assumption 1 for all $i=1,\ldots,K$. Then the regret of
  the Robust UCB policy satisfies $R_n\le\sum_{i:\Delta_i>0}\bigl(2c\bigl(\frac v{\Delta_i}\bigr)^{\frac1\varepsilon}\log n+5\Delta_i\bigr)$. (3) Also, if $n$ is such that
  $\log n\ge\max_i\bigl(5\Delta_i^{(1+\varepsilon)/\varepsilon}/(2cv^{1/\varepsilon})\bigr)$, then $R_n\le n^{\frac1{1+\varepsilon}}\bigl(4Kc\log n\bigr)^{\frac\varepsilon{1+\varepsilon}}v^{1/(1+\varepsilon)}$. (4)"
- **Lemma 1 (p. 6).** "Let $\delta\in(0,1)$, $\varepsilon\in(0,1]$, and $u>0$. Consider the truncated empirical mean $\hat\mu_T$ defined as
  $\hat\mu_T=\frac1n\sum_{t=1}^nX_t\mathbb 1\bigl\{|X_t|\le\bigl(\frac{ut}{\log(\delta^{-1})}\bigr)^{\frac1{1+\varepsilon}}\bigr\}$. If $\mathbb E|X|^{1+\varepsilon}\le u$, then with probability at least $1-\delta$,
  $\hat\mu_T\le\mu+4u^{\frac1{1+\varepsilon}}\bigl(\frac{\log(\delta^{-1})}n\bigr)^{\frac\varepsilon{1+\varepsilon}}$."
- **Theorem 1 (p. 7).** "Let $\varepsilon\in(0,1]$ and $u>0$. Assume that the reward distributions $\nu_1,\ldots,\nu_K$ satisfy
  $\mathbb E_{X\sim\nu_i}|X_i|^{1+\varepsilon}\le u\quad\forall i\in\{1,\ldots,K\}$. (9) Then the regret of the Robust-UCB policy used with the truncated
  mean estimator defined above satisfies $R_n\le\sum_{i:\Delta_i>0}\bigl(8\bigl(\frac{4u}{\Delta_i}\bigr)^{\frac1\varepsilon}\log n+5\Delta_i\bigr)$."
  **The moment bound is on the raw (not centred) moment of order $1+\varepsilon$, known to the learner ($u$ is a
  parameter of the estimator); the constant is $8(4u/\Delta_i)^{1/\varepsilon}$, not $1/\mathcal K_{\inf}$.** The text after it: when
  $\varepsilon=1$ "the only assumption of the theorem above is that each reward distribution has a finite variance", and
  "the kl-ucb algorithm of Garivier and Cappé [2011] is never worse than Robust-ucb in case of bounded rewards."
- **Theorem 2 (p. 7).** "For any $\Delta\in(0,1/4)$, there exist two distributions $\nu_1$ and $\nu_2$ satisfying (9) with $u=1$ and
  with $\mu_1-\mu_2=\Delta$, such that the following holds. Consider an algorithm such that for any two-armed bandit
  problem satisfying (9) with $u=1$ and with arm 2 being suboptimal, one has $\mathbb ET_2(n)=o(n^a)$ for any $a>0$. Then on
  the two-armed bandit problem with distributions $\nu_1$ and $\nu_2$, the algorithm satisfies
  $\liminf_{n\to+\infty}\frac{R_n}{\log n}\ge\frac{0.4}{\Delta^{\frac1\varepsilon}}$. (10) Furthermore, for any fixed $n$, there exists a set of $K$ distributions satisfying (9)
  with $u=1$ and such that for any algorithm, one has $R_n\ge0.01K^{\frac\varepsilon{1+\varepsilon}}n^{\frac1{1+\varepsilon}}$. (11)"

## Techniques

Robust mean estimators with sub-Gaussian-like deviations under a moment of order $1+\varepsilon$ (truncated
empirical mean by Bernstein's inequality, Lemma 1; median of means and Catoni's M-estimator in §2.2–§2.3,
not read), plugged into a UCB index (Proposition 1, proof by the usual count of the pulls of a
suboptimal arm, (5), and Hölder's inequality for (4)).

## Where Incognita uses it

- `papers/P004-imed-finite-variance/`: related work ("Heavy-tailed bandits": Theorem 1, a constant
  polynomial in the ratio of the moment bound to the gaps, not $1/\mathcal K_{\inf}$, which the source confirms) and
  its comparison table.
- `papers/P007-stochastic-setting/`: the model of laws with a bound on the raw moment of order $1+\varepsilon$
  (Theorem 1, (9): confirmed).
- `roadmaps/StochasticBandits/KNOWN.md`, K18 (checked 2026-12-03 by Claude Opus 5.5, bibliographer, on the page
  image of p. 7 of arXiv v1): the exponent $1/\varepsilon$ of $(4u/\Delta_i)$ is as K18 reads it. K18 asks for a check on the published
  version (IEEE Trans. Inf. Theory 2013). That cannot be done: arXiv has only v1 (abstract page, 2026-12-03),
  and the IEEE Xplore page returned no content.
