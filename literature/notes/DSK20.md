# DSK20: Structure adaptive algorithms for stochastic bandits

| | |
|---|---|
| Work | R. Degenne, H. Shao, W. M. Koolen, *Structure Adaptive Algorithms for Stochastic Bandits*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:2443–2452, 2020 |
| Identifiers | arXiv:2007.00969 (v1 2 Jul 2020); proceedings.mlr.press/v119/degenne20b.html |
| Read | arXiv:2007.00969v1 PDF, page images of pp. 2–3 (end of §1.1, Assumption 1, the interaction and the regret, §1.2, §1.3, §2.1 Theorem 1 with (1), §2.2 Lemma 1 with (2a)–(2c), Theorem 2, §2.3 opening, Assumption 2, §2.3.1 opening with (3)–(5)), pp. 6–7 (end of §2.4, §2.5 Theorem 3, §3 opening and the list of compared algorithms) and p. 9 (end of §3, §4). ICML (PMLR) PDF: text layer of Theorem 2 and of the headings (same numbering and pages). Not read: §1 before the end of §1.1, §§2.3.1–2.4 except as listed, the appendices (Assumptions 3–7, all proofs) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Statements marked "verbatim" are copied from the page images of arXiv v1, formulas transcribed in
LaTeX with the source's symbols; the rest is summarised. The divergence $d$ is that of the arms'
family (one-parameter exponential families or sub-Gaussian arms, Assumptions 3–4 of the appendix,
seen only as headings).

## Results

### Setting (§1)

- $K$ arms, a structure $\mathcal M\subseteq\Theta^K$ of admissible mean vectors, assumed inside a
  compact $\mathcal C\subseteq\Theta^K$; at stage $t$ the algorithm pulls $k_t$, observes
  $X^{k_t}_t\sim\nu_{k_t}$, and accrues $\mu^{k_t}$. Gaps $\Delta^k=\mu^*-\mu^k$, counts $N^k_T$,
  $\mathbb ER_T=T\mu^*-\sum_t\mathbb E\mu^{k_t}=\sum_k\Delta^k\mathbb EN^k_T$.
- For $j\in[K]$, $\neg j=\mathrm{cl}(\{\mu\in\mathcal M\mid i^*(\mu)\ne j\})$, and
  $\neg_xi=\{\lambda\in\mathbb R^K:\lambda^i=x\}\cap\neg i$.
- **Assumption 1 (Regularity, simplified), verbatim.** "There exists $c_{\mathcal M}$ such that for all
  $\mu\in\mathcal M$, denoting $i^*(\mu)=*$, if $\neg_{\mu^*}*\ne\emptyset$ then for all $\lambda\in\neg*$
  there exists $\xi\in\neg_{\mu^*}*$ such that for all $k\in[K]$, $|\xi^k-\lambda^k|\le c_{\mathcal M}|\mu^*-\lambda^*|$."
  The text says the results hold for the *regular* structures of Assumption 7 (appendix C, not read),
  and that Assumption 1 is verified by all the structures considered except the Sparse one.

### Lower bound (§2.1)

- Asymptotic consistency (summary): every sub-optimal arm is sampled sub-polynomially often,
  $\mathbb E_\mu[N^k_T]\in\cap_{\alpha>0}o(T^\alpha)$, for every $\mu\in\mathcal M$.
- **Theorem 1 (Graves & Lai 1997), verbatim.** "An algorithm asymptotically consistent for bandit
  structure $\mathcal M$ must incur regret
  $$\liminf_{T\to\infty}\frac{\mathbb E_\mu[R_T]}{\ln T}\ \ge\ V^{\mathcal M}(\mu)\quad\text{for any instance }\mu\in\mathcal M$$
  where the instance-dependent asymptotic regret rate $V^{\mathcal M}(\mu)$ is the value of the
  optimisation problem (here $\Lambda:=\neg i^*(\mu)$)
  $$\min_{N\ge0}\sum_kN^k\Delta^k\quad\text{s.t.}\quad\inf_{\lambda\in\Lambda}\sum_kN^kd(\mu^k,\lambda^k)\ge1.\qquad(1)"$$

### Perturbed game (§2.2)

- $\varepsilon$-perturbed gaps $\Delta^k_\varepsilon=\Delta^k\vee\varepsilon$, and $V^{\mathcal M}_\varepsilon(\mu)$
  the value of (1) with these gaps.
- **Lemma 1, verbatim.** "The reciprocal $D^{\mathcal M}_\varepsilon(\mu):=1/V^{\mathcal M}_\varepsilon(\mu)$ satisfies
  $$D^{\mathcal M}_\varepsilon(\mu)=\max_{w\in\triangle}\inf_{\lambda\in\Lambda}\frac{\sum_kw^kd(\mu^k,\lambda^k)}{\sum_kw^k\Delta^k_\varepsilon}\qquad(2a)$$
  $$=\max_{\tilde w\in\triangle}\inf_{\lambda\in\Lambda}\sum_k\tilde w^k\frac{d(\mu^k,\lambda^k)}{\Delta^k_\varepsilon}\qquad(2b)$$
  $$=\inf_{q\in\triangle(\Lambda)}\max_k\frac{\mathbb E_{\lambda\sim q}[d(\mu^k,\lambda^k)]}{\Delta^k_\varepsilon}\qquad(2c)"$$
- **Theorem 2, verbatim (identical in the ICML version).** "Under Assumption 1, there is a $c>0$ such
  that for small $\varepsilon$ we have $D^{\mathcal M}_\varepsilon\ge D^{\mathcal M}-c\sqrt{\varepsilon D^{\mathcal M}}$
  and hence $V^{\mathcal M}_\varepsilon\le V^{\mathcal M}+c\sqrt{\varepsilon V^{\mathcal M}}$." (Proof in Appendix E,
  not read.)
- **Assumption 2** (summary): an *alt-min oracle* computing
  $\arg\min_{\lambda\in\mathcal M:\lambda_k\ge\lambda_j}\sum_iw^id(\mu^i,\lambda^i)$, (3), for any $\mu$,
  non-negative weights $w$ and arms $j\ne k$.

### Main result (§2.5)

- **Theorem 3, verbatim.** "For any $k$-learner or $\lambda$-learner with regret bound of order
  $\mathcal O(\sqrt n)$ after $n$ steps, the expected regret of our structure adaptive algorithm verifies
  for all $\mu\in\mathcal M$,
  $$\lim_{T\to+\infty}\frac{\mathbb E_\mu[R_T]}{\ln T}\le V^{\mathcal M}(\mu)."$$
  (The source prints $\lim$; proof in Appendix C, not read, for regular structures.) The text says the
  argument gives a finite-time bound with many $o(\ln T)$ terms, not detailed.

### Open problems (end of §3 and §4, p. 9)

- End of §3 (experiments): the authors cannot characterise the problems on which their algorithms
  adapt to the structure at small horizons, and call obtaining such a characterisation, or methods
  that adapt at small times, "the most obvious open problem for structured bandits".
- §4 (summary): dependence of the non-asymptotic bound on $K$; computing the best response only
  approximately (error of order $1/\sqrt n$ at the $n$-th exploration step); adapting the
  concentration inequality behind the explore/exploit test to the structure ("in general an open
  question"); shortening the initial phase, whose length can depend exponentially on the instance in
  their bounds, for example by better confidence regions than $\mathrm{UCB}^k_t$ of (17).

## Techniques

- **Lower bound as a zero-sum game** between an allocation (or regret-fraction) player and a confusing
  alternative (Lemma 1), with $\varepsilon$-perturbed gaps to avoid dividing by the zero gap of the
  optimal arm (Theorem 2).
- **Exploration by two online learners playing the game** ($k$-learner with best-response $\lambda$, or
  $\lambda$-learner with best-response $k$, (4)–(5)), inspired by the game approach to pure exploration
  of Degenne et al. (2019), as the source says.
- **Explore-or-exploit test** based on a log-likelihood ratio, credited to OSSB (Combes et al., 2017);
  one saddle-point instance per candidate best arm; optimistic gains $\mathrm{UCB}^k_t$ (17), credited
  to the optimism principle (Agrawal, 1995).

## Where Incognita uses it

- `roadmaps/StochasticBandits/KNOWN.md`: K28 (Assumption 1, Theorems 2–3), K56 (§2), K67 (§4);
  `roadmaps/StochasticBandits/ROADMAP.md`: D14 (Assumption 1) and D16 (the same "most obvious open
  problem" quotation, also attributed to §4).
  Checked on 2026-12-04 (bibliographer):
  - **K28 misstates Theorem 2.** It writes $V_{\mathcal M}\le V^\varepsilon_{\mathcal M}\le V_{\mathcal M}+c\varepsilon V_{\mathcal M}$,
    but the source has $V^{\mathcal M}_\varepsilon\le V^{\mathcal M}+c\sqrt{\varepsilon V^{\mathcal M}}$: a square-root
    dependence on $\varepsilon$ (text layer and page image of arXiv v1 p. 3; the same in the ICML
    version). K28's lower inequality $V_{\mathcal M}\le V^\varepsilon_{\mathcal M}$ is not in the statement of
    Theorem 2, but it is immediate, since $\Delta^k_\varepsilon\ge\Delta^k$.
  - K28's account of Theorem 3 agrees with the source.
  - In K67 (and `ROADMAP.md` D16), the quotation "the most obvious open problem for structured
    bandits" is from the end of §3 (p. 9), not from §4; the structure-adapted concentration question
    is in §4.
