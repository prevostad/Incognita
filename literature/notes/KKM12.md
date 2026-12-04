# KKM12: Thompson sampling: an asymptotically optimal finite-time analysis

| | |
|---|---|
| Work | E. Kaufmann, N. Korda, R. Munos, *Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis*, Algorithmic Learning Theory (ALT 2012), Lecture Notes in Computer Science 7568, Springer, pp. 199–213, 2012 |
| Identifiers | DOI 10.1007/978-3-642-34106-9_18; arXiv:1205.4217 (v2 19 Jul 2012) |
| Read | arXiv:1205.4217v2 PDF, page images of pp. 1–4: abstract, §1 (with (1)–(3), Theorem 1), §2 (preliminaries), §3.1 (sketch of the analysis, Proposition 1, Remark 1, Theorem 2). Not read: the proofs (§§3.2–3.3), §4 (experiments), the ALT (Springer) version |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Statements marked "verbatim" are copied from the page images of arXiv v2 (the version cited by
`roadmaps/StochasticBandits`), formulas transcribed in LaTeX with the source's symbols; the rest is
summarised. The arXiv v2 title page prints the compilation date "November 27, 2024" under the
authors (an artefact of arXiv's recompilation); the arXiv stamp is 19 Jul 2012.

## Results

### Setting (§1–2)

- $K$ actions with Bernoulli laws $\mathcal B(\mu_a)$; at time $t$ the agent chooses $A_t$ and receives
  $R_t\sim\mathcal B(\mu_{A_t})$. Regret (1): $\mathcal R(T):=T\mu^*-\mathbb E[\sum_{t=1}^TR_t]
  =\sum_{a\in A}(\mu^*-\mu_a)\mathbb E[N_{a,t}]$, with $\mu^*=\max_a\mu_a$ and $N_{a,t}$ the number of
  draws of arm $a$ at the end of round $t$.
- (2), the Lai–Robbins bound as recalled by the source: strongly consistent policies (those with
  $\mathcal R(t)=o(t^\alpha)$ for all $\alpha\in(0,1)$) satisfy
  $\liminf_{T\to\infty}\mathbb E[N_{a,T}]/\ln T\ge1/K(\mu_a,\mu^*)$ for every suboptimal $a$, where
  $K(p,q):=p\ln\frac pq+(1-p)\ln\frac{1-p}{1-q}$.
- Thompson sampling: uniform prior on each $\mu_a$; posterior
  $\pi_{a,t}=\mathrm{Beta}(S_{a,t}+1,N_{a,t}-S_{a,t}+1)$ with $S_{a,t}$ the number of successes of $a$ by
  time $t$; at time $t$ the algorithm samples $\theta_{a,t}\sim\pi_{a,t}$ for every $a$ and plays the
  arm with the largest sample.
- §2: "we assume action 1 is the unique optimal action", and without loss of generality
  $\mu_1>\mu_2\ge\dots\ge\mu_K$ (footnote 2 refers to Appendix A of Agrawal and Goyal for the case of a
  second optimal arm).

### Main results

- **Theorem 1, verbatim.** "For every $\epsilon>0$ there exists a problem-dependent constant
  $C(\epsilon,\mu_1,\dots,\mu_K)$ such that the regret of Thompson Sampling satisfies:
  $$\mathcal R(T)\le(1+\epsilon)\sum_{a\in A:\mu_a\ne\mu^*}\frac{\Delta_a(\ln(T)+\ln\ln(T))}{K(\mu_a,\mu^*)}+C(\epsilon,\mu_1,\dots,\mu_K)."$$
- **Proposition 1, verbatim.** "There exists constants $b=b(\mu_1,\mu_2)\in(0,1)$ and
  $C_b=C_b(\mu_1,\mu_2)<\infty$ such that
  $$\sum_{t=1}^\infty\mathbb P\big(N_{1,t}\le t^b\big)\le C_b."$$
- **Remark 1** (summary): a bound like $\mathbb E[N_{1,t}]\ge t-K\ln(t)$ does not imply a deviation
  inequality for $N_{1,t}$, so Proposition 1 is a strong result.
- **Theorem 2, verbatim.** "Let $\epsilon>0$. With $b$ as in Proposition 1, for every suboptimal arm
  $a$, there exist constants $D(\epsilon,\mu_1,\mu_a)$, $N(b,\epsilon,\mu_1,\mu_a)$ and $N_0(b)$ such that:
  $$\mathbb E[N_{a,T}]\le(1+\epsilon)\frac{\ln(T)+\ln\ln(T)}{K(\mu_a,\mu_1)}+D(\epsilon,\mu_1,\mu_a)+N(b,\epsilon,\mu_1,\mu_a)+N_0(b)+5+2C_b."$$
  The source deduces from it, $\epsilon$ being arbitrary, the asymptotic optimality of Thompson
  sampling.

## Techniques

- **Control of the number of draws of the optimal arm** (Proposition 1, proof in §3.3, not read): the
  key step, since a Thompson sample of the optimal arm is not an optimistic index.
- **Comparison of the sample of a suboptimal arm with a lower confidence bound**
  $\mu_a-\sqrt{6\ln(t)/N_{a,t}}$ rather than with $\mu_a$ (§3.1), inside the usual
  under-estimation / over-estimation decomposition of $\mathbb E[N_{a,T}]$ for index policies.
- **Beta–Binomial trick** $F^{\mathrm{Beta}}_{a,b}(y)=1-F^B_{a+b-1,y}(a-1)$ (§2), credited to
  Agrawal and Goyal and to the Bayes-UCB paper; comparison with the KL-UCB and Bayes-UCB indices
  ($q_{a,t}<u_{a,t}$, credited to the Bayes-UCB paper).

## Where Incognita uses it

- `roadmaps/StochasticBandits/KNOWN.md`, K12 (Theorems 1–2). Checked on 2026-12-04 (bibliographer):
  K12's form of Theorem 1 agrees with the source, and "the count form" is Theorem 2, whose divergence
  is $K(\mu_a,\mu_1)$ with arm 1 the unique optimal arm (§2).
