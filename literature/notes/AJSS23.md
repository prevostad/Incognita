# AJSS23: Optimal best-arm identification in bandits with access to offline data

| | |
|---|---|
| Work | S. Agrawal, S. Juneja, K. Shanmugam, A. S. Suggala, *Optimal Best-Arm Identification in Bandits with Access to Offline Data*, arXiv preprint, 2023 |
| Identifiers | arXiv:2306.09048 (v1, 15 Jun 2023, as printed in the margin of p. 1) |
| Read | arXiv:2306.09048v1 PDF, page images: p. 1 (title, authors), pp. 3–5 (end of §1; §2 "Problem setting and lower bound" in full: distributional assumption, MAB setup and objective, δ-correct policy, §2.1 with (P1), (1)–(2) and Theorem 2.1; start of §2.2 with Figure 1 and cases (a)–(c)), pp. 15–16 (Appendix A: SPEF, Lemma A.1; Appendix B.1: proof of Theorem 2.1 with (10)–(13); start of B.2, Definition B.1). Not read: §3 onwards, the other appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. Earlier readings of the HTML through a fetch tool (write-paper P003, 2026-11-15; revise P008, 2026-11-17) are recorded in `index.md`; the statements below are copied from the PDF |

## Results

### Setting (§2, pp. 3–4), verbatim extracts

- "**Distributional assumption:** As is common in the MAB literature, we assume that the arm
  distributions belong to a known *canonical single-parameter exponential family* of distributions
  (SPEF). Then each distribution can be indexed by its mean." $\mathcal S\subset\Re$ is the set of
  possible means.
- "**MAB setup and objective:** The algorithm is presented with $K$ unknown probability distributions or
  *arms*, $\mu=(\mu_1,\ldots,\mu_K)$, where each $\mu_i\in\mathcal S$ denotes the mean of the distribution
  from the SPEF under consideration […] we assume that there is a unique arm with the largest mean.
  […] Without loss of generality, let $\mu_1>\mu_a$ for all $a\ne1$."
- Offline data (p. 4): "In addition to the unknown bandit instance $\mu$ from which the algorithm can
  generate samples, it has access to $\tau_1$ samples from the arms in $\mu$. We refer to these historical
  samples as the offline data and denote it by $H=\{(a_t,x_t)\}_{t=1}^{\tau_1}$. The arm choice $a_t$ in $H$
  depends on the unknown offline policy $\pi^0$ that collected the data and is a function of the past
  data $\{(a_{t'},x_{t'})\}_{t'<t}$. Reward $x_t$ is a realization from distribution $\mu_{a_t}$, that is assumed to
  be generated independent of the past data." The online phase starts at $\tau_1+1$ and stops at a random
  stopping time $\tau_1+\tau_\delta$. **The offline samples have the same laws as the online ones.**
- "*$\delta$-correct policy/algorithm:* Given $\delta>0$, we are interested in an online policy that stops at
  time $\tau_1+\tau_\delta>0$ and outputs a best arm estimate $k_{\tau_1+\tau_\delta}$ such that
  $\mathbb P(k_{\tau_1+\tau_\delta}\ne1)\le\delta$ […] Here, the probability is with respect to joint distribution over the
  offline data as well as online sampling." "A nuance in our analysis is that the amount of offline
  data, $\tau_1$, is allowed to be a function of $\delta$."

### §2.1 Lower bound (p. 4), verbatim

- $N^o_a$: "the total number of samples from arm $a$ in the offline data"; $N_a$: "from online sampling
  till time $\tau_\delta$". Problem (**P1**): "$\min\ \sum_{a=1}^KN_a$ s.t. $S_{1,a}(\mathbf N)\ge\log\frac1{2.4\delta}$ $\forall a\ne1$,
  $N_a\ge0$", with
  $$S_{1,a}(\mathbf N)=\inf_x\ \{(\mathbb E[N^o_1]+N_1)\,\mathrm{KL}(\mu_1,x)+(\mathbb E[N^o_a]+N_a)\,\mathrm{KL}(\mu_a,x)\}.\qquad(1)$$
  "It is known that for the SPEF family, the infimum in $S_{1,a}$ is given by (see Lemma A.1):
  $x_{1,a}=\frac{(\mathbb E[N^o_1]+N_1)\mu_1+(\mathbb E[N^o_a]+N_a)\mu_a}{\mathbb E[N^o_1]+N_1+\mathbb E[N^o_a]+N_a}$. (2)" $T^*$ is the optimal value of (P1).
- **Theorem 2.1.** "For all $\mu\in\mathcal S^K$, $\mu_1>\mu_a$, $a\ne1$, a $\delta$-correct policy satisfies:
  $\mathbb E[\tau_\delta]\ge T^*$."
  The offline counts enter only through $\mathbb E[N^o_a]$. The text after it: the bound "is obtained by a
  *change-of-measure* argument, which is captured by the data processing inequality […] (see [37, 20,
  27]). We give a formal proof in Appendix B."

### Appendix B.1, proof of Theorem 2.1 (pp. 15–16)

- Notation: the $N^o_a$ offline samples of arm $a$ are $\{Y_{a,i}\}$, $i\le N^o_a$, and the online ones
  $i\in\{N^o_a+1,\ldots,N^o_a+N_a(\tau_\delta)\}$; $L_\mu(\{Y_{a,i}\}_{a,i})=\prod_{a=1}^K\prod_{i=1}^{N^o_a+N_a(\tau_\delta)}\mu_a(Y_{a,i})$ and the same
  with $\tilde\nu$.
- **(10), verbatim.** "Taking expectation of the log-likelihood ratio with respect to all the randomness
  in the system,
  $$\mathbb E\Bigl[\log\frac{L_\mu(\{Y_{a,i}\}_{a,i})}{L_{\tilde\nu}(\{Y_{a,i}\}_{a,i})}\Bigr]=\sum_{a\in[K]}(\mathbb E[N^o_a]+\mathbb E[N_a(\tau_\delta)])\,\mathrm{KL}(\mu_a,\tilde\nu_a).\qquad(10)$$"
  It is followed by "Clearly, the L.H.S. above is KL divergence between the joint distribution of
  $\{Y_{a,i}\}_{a,i}$ when the samples are generated from bandit instance $\mu$ and that when they are generated
  from the bandit instance $\tilde\nu$." **No proof of (10) is given**: no Wald identity or stopping-time
  argument is written, and the offline policy is not mentioned in the proof. As printed, $L_\mu$ is the
  product of the reward densities only (the arm choices of the policies do not appear in it).
- Then data processing ("[27], Section 2.8 in [21]"): the left side is at least
  $d(\mathbb P_\mu(\mathcal E),\mathbb P_{\tilde\nu}(\mathcal E))$ for every $\mathcal E\in\mathcal F_{\tau_1+\tau_\delta}$; (11) the infimum over
  $\mathrm{Alt}(\mu)$ is at least $d(\delta,1-\delta)$; (12) reduction to the alternatives $\tilde\nu_a\ge\tilde\nu_1$ (credited to
  [26] and [40, Chapter 33]), $\ge\log\frac1{2.4\delta}$; (13) by Lemma A.1.
- **Lemma A.1 (p. 15)** "(Lemma 3 in [26]). Consider two distributions from the SPEF family
  $\mu_1,\mu_2\in\mathcal S$ with $\mu_1>\mu_2$. For fixed $\lambda_1,\lambda_2\in\Re^+$.
  $\inf_{x\le y,\ x,y\in\mathcal I}\{\lambda_1\mathrm{KL}(\mu_1,x)+\lambda_2\mathrm{KL}(\mu_2,y)\}=\inf_{x\in\mathcal I}\{\lambda_1\mathrm{KL}(\mu_1,x)+\lambda_2\mathrm{KL}(\mu_2,x)\}$.
  Furthermore, the infimum is attained at $x^*=\frac{\lambda_1\mu_1+\lambda_2\mu_2}{\lambda_1+\lambda_2}$."

### Appendix J, regret with offline data (pp. 41–44; text layer, Claude Opus 5.6 (revise, P016), 2026-12-25)

- **Setting.** The offline samples come "from the same set of $K$ distributions using some adaptive policy that is independent of the
  algorithm"; $N^o_a(T)$ and $N_a(T)$ are the offline and online counts; the regret counts the online samples only (53). An algorithm is
  consistent if, for every $\kappa\in\mathcal S^K$ and $a\ne a^*(\kappa)$, $\mathbb E_\kappa[N_a(T)]=o(T^\alpha)$ for every $\alpha>0$, "where the
  expectation is with respect to all the randomness in the system including offline policy, offline data, online algorithm, and online data".
- **Proposition J.1.** "For $\mu\in\mathcal S^K$ with $a^*(\mu)=1$, any consistent algorithm satisfies"
  $$\liminf_{T\to\infty}\frac{\mathbb E[N^o_a(T)]+\mathbb E[N_a(T)]}{\log T}\ge\frac1{\mathrm{KL}(\mu_a,\mu_1)}.$$
  Proof: data processing for the event $\{N_1(T)\le T-\sqrt T\}$, with the expected offline counts in the divergence (54).
- **Theorem J.2** (unit-variance Gaussian arms; o-o UCB, index $\hat\mu_a(t)+\sqrt{4\log t/(N^o_a+N_a(t))}$ with the mean of all the samples).
  $$\mathbb E[N_a(T)]\le\mathbb E\Big[\max\Big\{1,\frac{8\log T}{\Delta_a^2}-N^o_a+1\Big\}\Big]+o(\log T).$$
  The analysis is said to follow [ACF02, Theorem 1].
- *Reader's remark (not in the source).* The offline count is inside the positive part through its expectation in J.1, and the expectation is outside in
  J.2. The constants differ too: $1/\mathrm{KL}=2/\Delta_a^2$ for these laws, against $8/\Delta_a^2$.

## Techniques

- Change of measure for fixed-confidence best-arm identification, applied to the concatenation of
  offline and online samples: the divergence decomposition (10), asserted, then the data-processing
  inequality for an event at the stopping time (Appendix B.1, pp. 15–16; credited to [27], [21, §2.8],
  and [37, 20, 27] in §2.1).
- Lower-bound optimisation problem (P1) in which the offline counts appear only through their
  expectations; the closed form (2) of the infimum for exponential families (Lemma A.1, credited to
  [26]).

## Where Incognita uses it

- `papers/P003-transfer-setting/`: Related work (Section 2, the setting of offline data from an unknown
  adaptive policy on the online instance), the comparison with (10) in the closest related work and in
  Table `tab:comparison` (status "asserted"), and the techniques table (Appendix B.1, (10)). The paper's
  description agrees with the source: (10) is written with expectations "with respect to all the
  randomness in the system", for offline data with the online laws, without proof.
- `papers/P008-transfer-lower-bound/`: Section 2 and Theorem 2.1 (the offline counts enter only through
  $\mathbb E[N^o_a]$), and Appendix B.1, (10).
- `papers/P016-value-of-source-data/` (revision of 2026-12-25): Appendix J (Proposition J.1, Theorem J.2) in the related work, Table 1 and
  the remark after `cor:same-laws`; Appendix B.1 in the appendix "Sources of the techniques".
- `papers/P018-structured-prior-data/` (revision of 2026-12-27): related work; Appendix J, regret with offline data; Appendix B.1 in the
  appendix "Sources of the techniques".
- `papers/P002-transfer-drift-between-laws/` (version 4, 2026-12-28): related work (Proposition J.1, Theorem J.2: the regret
  without drift) and the appendix "Sources of the techniques" (Appendix B.1, (10); Appendix J, (54), Proposition J.1).
