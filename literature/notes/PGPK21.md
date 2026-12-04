# PGPK21: The impact of batch learning in stochastic bandits

| | |
|---|---|
| Work | Danil Provodin, Pratik Gajane, Mykola Pechenizkiy, Maurits Kaptein, *The Impact of Batch Learning in Stochastic Bandits*, arXiv:2111.02071, 2021 (comment: workshop on the Ecological Theory of Reinforcement Learning, NeurIPS 2021) |
| Identifiers | arXiv:2111.02071 |
| Read | arXiv:2111.02071v1 (header "arXiv:2111.02071v1 [cs.LG] 3 Nov 2021"), page images of pp. 2–5: the end of §1, §2 in full (2.1 batch policies, performance and regret; 2.2 Assumptions 2.1–2.2, Lemma 2.3 and its proof), §3 (Theorem 3.1 and the paragraph after it), §4.1 (sketch of the proof). Not read: §4.2 onwards, experiments, references |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; earlier reading of §2 and Theorem 3.1 (text layer) by Claude Opus 5.5 (revise, P006), 2026-11-17 (index.md) |

Assumptions 2.1–2.2 and Theorem 3.1 are copied verbatim from the page images; the rest is summarised.

## Results

- **Setting (§2, pp. 2–3), summary with the source's formulas.** Arms $\mathcal A=\{1,\dots,K\}$, environment
  $\nu=(P_a:a\in\mathcal A)$ (only the existence of the expectations is required), horizon $n$, $X_t\sim P_{A_t}$; regret
  $R_n(\pi,\nu)=n\mu^*(\nu)-\mathbb E[S_n]$ with $S_n=\sum_{t=1}^nX_t$. A policy is a sequence of maps $\pi_t:\mathcal H_{t-1}\to\mathcal M_1(\mathcal A)$.
  "[O]ur setting assumes only that rewards are released after $b$ consecutive iterations": a grid
  $\mathcal T=t_1,\dots,t_M$, "$1=t_1<\dots<t_M=n$, $t_j-t_{j-1}=b$ for all $j=1,\dots,M$", with $n=bM$ without loss of
  generality; a batch policy acts on $H_t=H_{t_j}$ for $t_j<t\le t_{j+1}$, and "the batch setting is a property of the
  environment". The batch version of $\pi$ is written $\pi^b$. (As printed, $t_1=1$, $t_M=n$ and $t_j-t_{j-1}=b$ for
  $M$ batches are not consistent with $n=bM$ unless $b=1$; the intended grid is evidently $t_j=jb$.)
- **Order on decision rules (§2.2, (1)), summary.** $\pi_t\ge\pi'_t$ if $\sum_a\mu_a\pi_t(a|H_{t-1})\ge\sum_a\mu_a\pi'_t(a|H'_{t-1})$;
  $\sigma^2_t=(\sigma^2_{a,t})_{a\in\mathcal A}$, $\sigma^2_{a,t}=Var(\hat\mu_{a,t}|H_{t-1})$, where $\hat\mu_{a,t}=\mathbb E(\mu_a|H_{t-1})$.
- **Assumption 2.1 (p. 3), verbatim.** "Let $\sigma^2_t$ and $(\sigma^2_t)'$ be two sets of variances associated with histories
  $H_{t-1}$ and $H'_{t-1}$, respectively. If $\sigma^2_t\le_\nu(\sigma^2_t)'$, then $\pi_t(\cdot|H_{t-1})\ge\pi_t(\cdot|H'_{t-1})$, where $\le_\nu$ is an
  elementwise comparison over the elements $a^*\in\arg\max_{\mathcal A}\mu_a$."
- **Assumption 2.2 (p. 4), verbatim.** "$\frac{R_{n_1}(\pi)}{n_1}>\frac{R_{n_2}(\pi)}{n_2}$ for all $n_1,n_2$, $1\le n_1<n_2\le n$."
- **Lemma 2.3 (p. 4), summary.** Under Assumption 2.2 the average decision rules improve, and $\pi_t>\bar\pi_t$.
- **Theorem 3.1 (p. 5), verbatim.** "Let $\pi^b$ be a batch specification of a given policy $\pi$ and $M=\frac nb$. Suppose
  that assumptions 2.1 and 2.2 hold. Then, for $b>1$,
  (2) $R_n(\pi)<R_n(\pi^b)\le bR_M(\pi)$."
  After it: $bR_M(\pi)$ is the regret of the "online short" policy $\pi'$, which repeats each decision $b$ times.

## Techniques

- Proof of Theorem 3.1 (sketch, §4.1): comparison of $\pi$, $\pi^b$, $\pi'$ batch by batch; within a batch by Lemma 2.3
  (Assumption 2.2), between batches by Assumption 2.1 through the ordering of the posterior variances of the
  three histories, $\sigma^2_{t_j}\le_\nu(\sigma^2_{t_j})^b\le_\nu(\sigma^2_{t_j})'$.

## Where Incognita uses it

`papers/P006-batched-setting/`: §1 (related work: batches of a common size $b$ fixed by the environment; under two
assumptions on the policy, the regret of the batched version over $n=bM$ rounds lies between the online regret and
$b$ times the regret over $M$ rounds, [PGPK21, Theorem 3.1]), the paragraph "Closest related work" and Table
`tab:comparison`. These agree with the source.
