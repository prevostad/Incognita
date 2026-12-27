# DSK20: Structure adaptive algorithms for stochastic bandits

| | |
|---|---|
| Work | R. Degenne, H. Shao, W. M. Koolen, *Structure Adaptive Algorithms for Stochastic Bandits*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:2443–2452, 2020 |
| Identifiers | arXiv:2007.00969 (v1 2 Jul 2020); proceedings.mlr.press/v119/degenne20b.html |
| Read | arXiv:2007.00969v1 PDF, page images of pp. 2–3 (end of §1.1, Assumption 1, the interaction and the regret, §1.2, §1.3, §2.1 Theorem 1 with (1), §2.2 Lemma 1 with (2a)–(2c), Theorem 2, §2.3 opening, Assumption 2, §2.3.1 opening with (3)–(5)), pp. 6–7 (end of §2.4, §2.5 Theorem 3, §3 opening and the list of compared algorithms) and p. 9 (end of §3, §4). ICML (PMLR) PDF: text layer of Theorem 2 and of the headings (same numbering and pages). And, by Claude Opus 5.5 (revise, P012), 2026-12-21: arXiv v1 PDF, page images of pp. 5–7 (end of §2.3.2 with (14) and the tracking rule, Algorithm 1, §2.4 with (15)–(17), "How our algorithm relates to previous techniques", §2.5); ICML PDF text layer of (15), Algorithm 1 and that paragraph (same numbering). Not read: §1 before the end of §1.1, §§2.3.1–2.4 except as listed, the appendices (Assumptions 3–7, all proofs) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; Claude Opus 5.5 (revise, P012), 2026-12-21 (Algorithm 1, (15), the OSSB credit) |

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

### Algorithm 1 and the explore/exploit test (15) (§2.4, pp. 5–7), read 2026-12-21

Read by Claude Opus 5.5 (revise, P012), 2026-12-21: page images of pp. 5–7 of the arXiv v1 PDF;
the ICML (PMLR) PDF, text layer only, has the same numbers ((15), Algorithm 1, §2.4, "How our
algorithm relates to previous techniques").

- **Algorithm 1, verbatim** (p. 5; the **else** after line 6 carries no number in the source, whose
  numbering goes from 6 to 8).
  "**Algorithm 1** SP$_k$ Learner.
  **Require:** Exploration threshold $f(t)$. **Require:** Learner $\mathcal A$ for linear losses on the simplex.
  1: Start an instance $\mathcal A_j$ for each arm $j$.
  2: Pull each arm once and get $\hat{\boldsymbol\mu}_K$.
  3: Initialise $N^k_t=1$ and $n^k_t=0$ for all $k\in[K]$.
  4: **for** $t=K+1,\cdots,T$ **do**
  5: **if** there is an exploit-worthy $i$ for which (15) **then**
  6: $k_t=i$ (pick any if there are several suitable).
  **else**
  8: Estimate best arm: $j_t=\operatorname{argmax}_k\hat\mu^k_{t-1}$.
  9: **if** $n^{j_t}_t$ is even **then** $k_t=j_t$. **else**
  10: Compute confidence interval $[\underline{\mu^k_{t-1}},\overline{\mu^k_{t-1}}]$ for every arm $k\in[K]$ using (16).
  11: Estimate gaps: $\tilde\Delta^k_{\varepsilon_t}=\max\{\varepsilon_t,\overline{\mu^{j_t}_{t-1}}-\underline{\mu^k_{t-1}}\}$.
  12: Get $\tilde{\boldsymbol w}_t$ from $\mathcal A_{j_t}$, compute $w^k_t\propto\tilde w^k_t/\tilde\Delta^k_{\varepsilon_t}$.
  13: Find the best response in $\neg j_t$ to $\boldsymbol w_t$ given $\hat{\boldsymbol\mu}_{t-1}$:
  $$\boldsymbol\lambda_t=\operatorname*{argmin}_{\boldsymbol\lambda\in\neg j_t}\sum_kw^k_td(\hat\mu^k_{t-1},\lambda^k).$$
  14: Compute estimates $\mathrm{UCB}^k_t$ as in (17)
  15: Feed $g_t(\tilde{\boldsymbol w})=\bigl(\sum_kw^k_t\tilde\Delta^k_{\varepsilon_t}\bigr)\sum_k\tilde w^k\,\mathrm{UCB}^k_t$ to $\mathcal A_{j_t}$.
  16: Pull $k_t=\operatorname{argmin}_{k\in[K]}N^k_{t-1}-\sum_{s=1}^tw^k_s$.
  17: **end if** 18: Increase $n^{j_t}_t$ by 1. 19: **end if**
  20: Access reward $X^{k_t}_t$, update $\hat{\boldsymbol\mu}_t$ and $\boldsymbol N_t$.
  21: **end for**"
- **The test (15), verbatim** (p. 5, right column). "The main distinction made by our algorithm is
  whether to *explore* or *exploit*. Exploitation occurs when we are certain enough that we have the
  right best arm for our bandit $\boldsymbol\mu$, that is when
  $$\exists i\in[K],\ \min_{\boldsymbol\lambda\in\neg i}\sum_kN^k_{t-1}d(\hat\mu^k_{t-1},\lambda^k)\ >\ f(t-1),\qquad(15)$$
  where we will use a threshold $f(t)$ ($\approx\ln t$ plus lower order) that is high enough so that the
  cumulative contribution to the regret of rounds where (15) fails is bounded by a constant. Note that
  we cannot afford a failure probability $\ge\frac1t$, for then the contribution of the failure cases
  would be of order $\ge\ln T$, voiding asymptotic optimality."
  Then (p. 5–6): "During the other rounds, our algorithm explores." The exploration rounds are those
  under the complement of (15), "which now fulfils the role of the stopping condition 'running as
  long as …' in Section 2.3."
  - Summary: (15) is a generalised log-likelihood-ratio test: it exploits arm $i$ when the
    count-weighted divergence from the empirical means $\hat{\boldsymbol\mu}_{t-1}$ to the closest
    instance of $\neg i$ (the closure of the instances of $\mathcal M$ whose best arm is not $i$, §1)
    exceeds a threshold $f(t-1)\approx\ln t$; $f$ is not specified further on the pages read.
    The ICML text layer has the same display, numbered (15).
- **Credit to OSSB, verbatim** (p. 7, "How our algorithm relates to previous techniques"): "Our
  algorithm employs a explore/exploit test based on a log-likelihood ratio, as is done in the OSSB
  algorithm (Combes et al., 2017). While the exploration phase of OSSB is akin to the exploration
  algorithm Track-and-Stop (Garivier & Kaufmann, 2016b), our exploration phase is inspired from the
  game point of view of (Degenne et al., 2019)." ("a explore/exploit" as printed.)
- Also read on these pages (summary): the exploration side keeps one saddle-point instance per
  candidate best arm $j_t$ ("Estimating $i^*(\boldsymbol\mu)$", Appendix C.7.2 not read), the
  confidence intervals (16) with $N^k_td(\hat\mu^k_t,x)=\ln(n)+\mathcal O(\ln\ln t)$, the optimistic
  gains $\mathrm{UCB}^k_t$ (17), the tracking rule with $-\ln(K)\le N^k_t-\sum_{s\le t}w^k_s\le1$
  (compared to Garivier & Kaufmann 2016a, Lemma 15, proof in Appendix B, not read).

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

- `papers/P012-finite-classes-linear-factor/` (revision of 2026-12-21): the explore/exploit test, cited as [DSK20, (15) and
  Algorithm 1], with its credit to OSSB (CMP17) on p. 7.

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

`papers/P018-structured-prior-data/`: Section 1 (closed set of alternatives), Theorem 3 (an algorithm that does not know the horizon), `tab:comparison`.
