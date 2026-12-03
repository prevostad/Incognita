# LS: Bandit Algorithms

| | |
|---|---|
| Work | T. Lattimore, Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 |
| Identifiers | DOI 10.1017/9781108571401 |
| Read | Session of 2026-11-15 (Claude Opus 5.5, revise, P001): the free online edition, https://tor-lattimore.com/downloads/book/book.pdf ("This is the (free) online edition"; PDF dated 12 Aug 2024), read as extracted text (via r.jina.ai), not as page images; page numbers are those of this edition, inferred from running headers, and the online edition states that its page numbers differ from the print edition. Parts read: Chapter 4 title; §4.6 heading, first two sentences and the stack-of-rewards passage; Chapter 9 title; §9.1 Algorithm "MOSS" (numbered Algorithm 7 in this edition) and Theorem 9.1; Chapter 15 title; text before Theorem 15.2, Theorem 15.2 and the paragraph after it; Exercise 15.2 (setup, displays of parts (a)–(c), part (d)). Read earlier, see index.md: §9.2; §9.3 Notes 1–3; §15.1 Lemma 15.1 statement; §16.1–16.4 parts; Exercise 16.4; §25; §36.5–36.6. Not read: the proofs of Theorems 9.1 and 15.2. Session of 2026-11-16 (Claude Opus 5.5, write-paper, P005): the free online PDF (text layer): §3.3 Theorem 3.9 (maximal inequality); §16.1 Definition 16.1, the definition of $d_{\inf}$ and Theorem 16.2 with the start of its proof; §16.3 Notes 1–3; §16.4. Session of 2026-11-17 (Claude Opus 5.5, revise, P006): the free online PDF (text layer): §4.6 pp. 63–65 in full (Definition 4.7, conditions (a)–(b), Proposition 4.8, the density (4.7), the random-table and reward-stack models and the sentence on their equivalence); §4.10 Exercises 4.1–4.4 (p. 69). Session of 2026-12-03 (Claude Opus 5.5, bibliographer): the free online PDF, page images of pp. 124–126 (Theorem 9.2, Lemma 9.3 and their proofs, proof of Theorem 9.1 to the bound on $\Delta_i\mathbb E[\kappa_i]$) |
| By, date | agent (roadmap draft), 2026-11-14; Claude Opus 5.5 (revise, P001), 2026-11-15; Claude Opus 5.5 (write-paper, P005), 2026-11-16 (the results from §3.3 and §16); Claude Opus 5.5 (revise, P006), 2026-11-17 (§4.6 in full, Exercises 4.1–4.4) |

## Results

The quotations come from the extracted text. Fractions were flattened in extraction (for example
"127" for $\frac1{27}$), so the fraction layout below is reconstructed and has to be checked on a page
image before it is quoted as printed.

- **Chapter 4, "Stochastic Bandits"; §4.6, "The Canonical Bandit Model", pp. 63–65.** The section opens: "In
  most cases the underlying probability space that supports the random rewards and actions is never
  mentioned. Occasionally, however, it becomes convenient to choose a specific probability space,
  which we call the canonical bandit model". The alternative model with a table of rewards: "Define a
  collection of independent random variables $(X_{si})_{s\in[n],i\in[k]}$ such that the law of $X_{ti}$ is
  $P_i$." This "corresponds to sampling a stack of rewards for each arm at the beginning of the
  game. Each time the learner chooses an action, they receive the reward on top of the stack."
  (p. 65), with $X_t = X_{T_{A_t}(t),A_t}$ (extracted as "Xt = XTAt (t),A t").
- **§4.6, the rest, pp. 64–65 (read 2026-11-17, Claude Opus 5.5, revise, P006; text layer of the
  online PDF).** Definition 4.7: "A policy π is a sequence $(\pi_t)_{t=1}^n$, where $\pi_t$ is a
  probability kernel from $(\Omega_{t-1},\mathcal F_{t-1})$ to $([k],2^{[k]})$", with
  $\Omega_t=([k]\times\mathbb R)^t$. The two conditions: "(a) the conditional distribution of action
  $A_t$ given $A_1,X_1,\dots,A_{t-1},X_{t-1}$ is $\pi_t(\cdot\mid A_1,X_1,\dots,A_{t-1},X_{t-1})$
  almost surely. (b) the conditional distribution of reward $X_t$ given $A_1,X_1,\dots,A_t$ is
  $P_{A_t}$ almost surely." Proposition 4.8 (proof: Exercise 4.2): "Suppose that P and Q are
  probability measures on an arbitrary measurable space $(\Omega,\mathcal F)$ and
  $A_1,X_1,\dots,A_n,X_n$ are random variables on Ω, where $A_t\in[k]$ and $X_t\in\mathbb R$. If both
  P and Q satisfy (a) and (b), then the law of the outcome $(A_1,X_1,\dots,A_n,X_n)$ under P is the
  same as under Q". The canonical measure is given by the density (4.7),
  $p_{\nu\pi}=\prod_t\pi(a_t\mid a_1,x_1,\dots)p_{a_t}(x_t)$ with respect to $(\rho\times\lambda)^n$.
  The random-table model ($X_t=X_{tA_t}$) and the reward-stack model ($X_t=X_{T_{A_t}(t),A_t}$),
  with $(X_{si})_{s\in[n],i\in[k]}$ independent, $X_{ti}$ of law $P_i$, then: "All of these models
  are convenient from time to time. The important thing is that it does not matter which model we
  choose because the quantity of ultimate interest (usually the regret) only depends on the law of
  $A_1,X_1,\dots,A_n,X_n$, and this is the same for all choices (Exercise 4.4)." Infinite horizon
  (p. 66): existence "follows directly from the theorem of Ionescu–Tulcea (Theorem 3.3)".
- **§4.10, Exercises, p. 69.** "4.2 (Uniqueness of law) Prove Proposition 4.8." "4.3 (Definition of
  canonical probability measure) Prove that the measure defined in terms of the density in Eq. (4.7)
  satisfies the conditions (a) and (b) in Section 4.6." "4.4 (Random table versus stacked-reward
  models) Show that both the random-table and the stacked-reward models give rise to a probability
  distribution that satisfy the condition (b) in Section 4.6. Hint When reasoning about the
  stacked-reward model, use Doob's optional stopping theorem (Theorem 3.8), which continues to hold
  if N in the theorem is replaced by [t] for some t ∈ N+ assuming that τ ≤ t".
- **Chapter 9, "The Upper Confidence Bound Algorithm: Minimax Optimality"; §9.1, "The MOSS Algorithm",
  Algorithm 7 (MOSS) of this edition, p. 123.** Index: $A_t = \operatorname{argmax}_i\ \hat\mu_i(t-1) +
  \sqrt{\frac{4}{T_i(t-1)}\log^+\!\left(\frac{n}{kT_i(t-1)}\right)}$, where $\log^+(x) = \log\max\{1,x\}$
  (extracted as "√4 / Ti(t − 1) log+( nk / Ti(t − 1) )": the placement of $k$ in the denominator is a
  reconstruction).
- **Theorem 9.1, p. 124.** "For any 1-subgaussian bandit, the regret of Algorithm 7 satisfies
  $R_n \le 39\sqrt{kn} + \sum_{i=1}^k \Delta_i$."
- *Page images of pp. 123–126 of the online edition (PDF pages 133–135 of book.pdf), bibliographer,
  2026-12-03:* the MOSS index (Algorithm 7, p. 123, read in the text layer) is
  $A_t=\operatorname{argmax}_i\hat\mu_i(t-1)+\sqrt{\frac4{T_i(t-1)}\log^+\bigl(\frac n{kT_i(t-1)}\bigr)}$, which confirms the
  reconstruction above.
- **Theorem 9.2, p. 124, verbatim.** "Let $X_1,X_2,\ldots,X_n$ be a sequence of independent
  $\sigma$-subgaussian random variables and $S_t=\sum_{s=1}^tX_s$. Then, for any $\varepsilon>0$,
  $$\mathbb P\,(\text{exists }t\le n:S_t\ge\varepsilon)\le\exp\Bigl(-\frac{\varepsilon^2}{2n\sigma^2}\Bigr)\,.\qquad(9.1)$$"
  Proof: Doob's submartingale inequality (Theorem 3.10) applied to $\exp(\lambda S_t)$, $\lambda=\varepsilon/(n\sigma^2)$.
- **Lemma 9.3, p. 124, verbatim.** "Let $\delta\in(0,1)$ and $X_1,X_2,\ldots$ be independent and 1-subgaussian
  and $\hat\mu_t=\frac1t\sum_{s=1}^tX_s$. Then, for any $\Delta>0$,
  $$\mathbb P\Bigl(\text{exists }s\ge1:\hat\mu_s+\sqrt{\frac4s\log^+\Bigl(\frac1{s\delta}\Bigr)}+\Delta\le0\Bigr)\le\frac{15\delta}{\Delta^2}\,."$$
  Proof (p. 125): "the peeling device": a union bound over the geometric grid $s\in[2^j,2^{j+1}]$, then
  Theorem 9.2 on each block, then $(a+b)^2\ge a^2+b^2$ and a sum–integral comparison for a unimodal
  integrand.
- **Proof of Theorem 9.1 (pp. 125–126), summary.** With the first arm optimal, the random variable
  "$\Delta=\bigl(\mu_1-\min_{s\le n}\bigl(\hat\mu_{1s}+\sqrt{\frac4s\log^+(\frac n{ks})}\bigr)\bigr)^+$" measures "how far
  below the index of the optimal arm drops below its true mean"; arms with $\Delta_i>2\Delta$ are pulled at
  most $\kappa_i=\sum_{s=1}^n\mathbb I\{\hat\mu_{is}+\sqrt{\frac4s\log^+(\frac n{ks})}\ge\mu_i+\Delta_i/2\}$ times, because the
  optimal index then always exceeds $\mu_i+\Delta_i/2$; Lemma 9.3 (with $\delta=k/n$) and Proposition 2.8 give
  $\mathbb E[2n\Delta]\le16\sqrt{kn}$, and Lemma 8.2 bounds $\Delta_i\mathbb E[\kappa_i]\le\Delta_i+15\sqrt{n/k}$ for $\Delta_i\ge8(k/n)^{1/2}$.
  (The bound on $\kappa_i$ and the end of the proof, on p. 127, were not read.)
- **Chapter 15, "Minimax Lower Bounds"; §15.2, pp. 199–200.** The text before the theorem: "Recall that
  $\mathcal E^k_{\mathcal N}(1)$ is the class of Gaussian bandits with unit variance, which can be
  parameterised by their mean vector $\mu\in\mathbb R^k$. Given $\mu\in\mathbb R^k$, let $\nu_\mu$ be the
  Gaussian bandit for which the $i$th arm has reward distribution $\mathcal N(\mu_i,1)$."
- **Theorem 15.2, pp. 199–200.** "Let $k > 1$ and $n \ge k-1$. Then, for any policy $\pi$, there exists
  a mean vector $\mu\in[0,1]^k$ such that $R_n(\pi,\nu_\mu)\ge\frac1{27}\sqrt{(k-1)n}$." It is followed
  by: "Since $\nu_\mu\in\mathcal E^k_{\mathcal N}(1)$, it follows that the minimax regret for
  $\mathcal E^k_{\mathcal N}(1)$ is lower-bounded by the right-hand side of the above display as soon
  as $n\ge k-1$: $R^*_n(\mathcal E^k_{\mathcal N}(1))\ge\frac1{27}\sqrt{(k-1)n}$."
- **Exercise 15.2, "(Alternative proof of Theorem 15.2)", pp. 203–204.** "Here you will prove Theorem 15.2
  with a different method." "Let $c>0$ and $\Delta = 2c\sqrt{k/n}$, and for each
  $i\in\{0,1,\dots,k\}$, let $\mu^{(i)}\in\mathbb R^k$ satisfy $\mu^{(i)}_j = \mathbb I\{i=j\}\Delta$.
  Further abbreviate the notation in the proof of Theorem 15.2 by letting
  $\mathbb E_i[\cdot]=\mathbb E_{\mu^{(i)}}[\cdot]$."
  (a) (with Pinsker's inequality, Lemma 15.1 and Exercise 14.4, per the summary of the fetch tool)
  $\mathbb E_i[T_i(n)] \le \mathbb E_0[T_i(n)] + n\sqrt{\tfrac14\Delta^2\mathbb E_0[T_i(n)]} =
  \mathbb E_0[T_i(n)] + c\sqrt{nk\,\mathbb E_0[T_i(n)]}$.
  (b) $\sum_{i=1}^k\mathbb E_i[T_i(n)] \le n + c\sum_{i=1}^k\sqrt{nk\,\mathbb E_0[T_i(n)]} \le n + ckn$.
  (c) "Let $R_i = R_n(\pi, G_{\mu^{(i)}})$." "Find a choice of $c>0$ for which"
  $\sum_{i=1}^k R_i = \Delta\sum_{i=1}^k(n-\mathbb E_i[T_i(n)]) \ge \Delta(nk-n-ckn) =
  2c\sqrt{k/n}\,(nk-n-ckn) \ge \frac{nk}{8}\sqrt{k/n}$.
  (d) "Conclude that there exists an $i\in[k]$ such that $R_i\ge\frac18\sqrt{kn}$."
  The exercise states no hypothesis on $n$ (no $n\ge k$); the Gaussian unit-variance model is not
  restated in it, but it comes through "the notation in the proof of Theorem 15.2" ($G_{\mu^{(i)}}$
  is not defined in the text read). The last inequality of (c) does not hold for every $k$: with
  $c=\frac14$ it reads $\frac12\sqrt{k/n}\,n(\frac{3k}4-1)\ge\frac{nk}8\sqrt{k/n}$, that is $k\ge2$
  (our check, not the book's text). The average is over the position $i$ of the good arm.

Statements copied from the text layer of the free PDF (session of 2026-11-16); formulas rebuilt in LaTeX with the book's symbols
($R_n(\pi,\nu)$ the expected regret after $n$ rounds, $D$ the relative entropy, $\mu(P)$ the mean of $P$).

- **Theorem 3.9 (Maximal inequality).** "Let $(X_t)_{t=0}^\infty$ be a supermartingale with $X_t\ge0$ almost surely
  for all $t$. Then for any $\varepsilon>0$, $\mathbb P\big(\sup_{t\in\mathbb N}X_t\ge\varepsilon\big)\le\frac{\mathbb E[X_0]}{\varepsilon}$."
- **Definition 16.1.** "A policy $\pi$ is called consistent over a class of bandits $\mathcal E$ if for all $\nu\in\mathcal E$
  and $p>0$, it holds that $\lim_{n\to\infty}\frac{R_n(\pi,\nu)}{n^p}=0$. (16.1) The class of consistent policies over
  $\mathcal E$ is denoted by $\Pi_{\mathrm{cons}}(\mathcal E)$."
- **Definition of $d_{\inf}$ (§16.1).** "Let $\mathcal M$ be a set of distributions with finite means, and let
  $\mu:\mathcal M\to\mathbb R$ be the function that maps $P\in\mathcal M$ to its mean. Let $\mu^*\in\mathbb R$ and $P\in\mathcal M$
  have $\mu(P)<\mu^*$ and define $d_{\inf}(P,\mu^*,\mathcal M)=\inf_{P'\in\mathcal M}\{D(P,P'):\mu(P')>\mu^*\}$."
- **Theorem 16.2.** "Let $\mathcal E=\mathcal M_1\times\dots\times\mathcal M_k$ and $\pi\in\Pi_{\mathrm{cons}}(\mathcal E)$ be a consistent
  policy over $\mathcal E$. Then, for all $\nu=(P_i)_{i=1}^k\in\mathcal E$, it holds that
  $\liminf_{n\to\infty}\frac{R_n}{\log(n)}\ge c^*(\nu,\mathcal E)=\sum_{i:\Delta_i>0}\frac{\Delta_i}{d_{\inf}(P_i,\mu^*,\mathcal M_i)}$, (16.2)
  where $\Delta_i$ is the suboptimality gap of the $i$th arm in $\nu$ and $\mu^*$ is the mean of the optimal arm."
  The proof shows, for every suboptimal arm $i$, $\liminf_{n\to\infty}\mathbb E_{\nu\pi}[T_i(n)]/\log(n)\ge1/d_{\inf}(P_i,\mu^*,\mathcal M_i)$,
  and uses the regret decomposition (Lemma 4.5).
- **§16.3, Note 1.** Burnetas and Katehakis [1996] is the original source of Theorem 16.2. **Note 3.** The
  non-parametric classes analysed exactly are bounded and semi-bounded supports; for bounded kurtosis
  the book refers to Lattimore [2017].
- **§16.4.** Classes with bounded kurtosis are "only understood up to constant factors" (citing Lattimore
  [2017]); "plenty of open questions" remain for non-parametric classes.
- **Check of 2026-11-20 (Claude Opus 5.5, bibliographer).** The free online PDF (the edition statement on
  its first page: "The content is the same as the print edition, published by Cambridge University
  Press, except that minor typos are corrected here", and its page numbers "do not match between the
  versions"), text layer of pp. 207–208: Definition 16.1 with (16.1), the sentence that recalls that
  $\mathcal E$ is unstructured if $\mathcal E=\mathcal M_1\times\dots\times\mathcal M_k$, the definition of $d_{\inf}$ and Theorem 16.2
  with (16.2) are on p. 207 of this edition, and they agree word for word with the quotations above;
  the start of the proof (p. 208) uses Lemma 4.5, Lemma 15.1 and Theorem 14.2, as summarised. The
  alternative $P_i'$ of the proof is chosen with $D(P_i,P_i')\le d_i+\varepsilon$, so the proof implicitly
  takes $d_i<\infty$; when $d_i=\infty$ the term of arm $i$ in (16.2) is $0$ (our remark).
- **Algorithm 6, §8.1 "Asymptotically Optimal UCB", p. 117 of the online edition (page image, read
  2026-11-20, Claude Opus 5.5, bibliographer).** "1: Input $k$ 2: Choose each arm once 3: Subsequently
  choose $A_t=\operatorname{argmax}_i\Big(\hat\mu_i(t-1)+\sqrt{\frac{2\log f(t)}{T_i(t-1)}}\Big)$ where $f(t)=1+t\log^2(t)$";
  caption "Algorithm 6: Asymptotically optimal UCB." The text before it: it differs from Algorithm 3
  "only by the choice of the confidence level". **Theorem 8.1** (pp. 117–118): "For any 1-subgaussian
  bandit, the regret of Algorithm 6 satisfies
  $R_n\le\sum_{i:\Delta_i>0}\inf_{\varepsilon\in(0,\Delta_i)}\Delta_i\Big(1+\frac5{\varepsilon^2}+\frac{2\big(\log f(n)+\sqrt{\pi\log f(n)}+1\big)}{(\Delta_i-\varepsilon)^2}\Big)$. (8.1)
  Furthermore, $\limsup_{n\to\infty}\frac{R_n}{\log(n)}\le\sum_{i:\Delta_i>0}\frac2{\Delta_i}$. (8.2)" (The rest of the
  theorem after (8.2) was not read.) Algorithm 6 has no variance parameter: it is written for
  1-subgaussian rewards; a version with variance proxy $\sigma^2$ (index width multiplied by $\sigma$) is not
  printed as Algorithm 6.
- **Table 16.1, p. 209 (page image, read 2026-11-20, Claude Opus 5.5, bibliographer).** Caption "Expressions
  for $d_{\inf}$ for different parametric families when the mean of $P$ is less than $\mu^*$." Rows
  ($\mathcal M$; $P$; $d_{\inf}(P,\mu^*,\mathcal M)$): $\{\mathcal N(\mu,\sigma^2):\mu\in\mathbb R\}$; $\mathcal N(\mu,\sigma^2)$; $\frac{(\mu-\mu^*)^2}{2\sigma^2}$.
  $\{\mathcal N(\mu,\sigma^2):\mu\in\mathbb R,\sigma^2\in(0,\infty)\}$; $\mathcal N(\mu,\sigma^2)$; $\frac12\log\Big(1+\frac{(\mu-\mu^*)^2}{\sigma^2}\Big)$.
  $\{\mathcal B(\mu):\mu\in[0,1]\}$; $\mathcal B(\mu)$; $\mu\log\big(\frac{\mu}{\mu^*}\big)+(1-\mu)\log\big(\frac{1-\mu}{1-\mu^*}\big)$.
  $\{\mathcal U(a,b):a,b\in\mathbb R\}$; $\mathcal U(a,b)$; $\log\Big(1+\frac{2((a+b)/2-\mu^*)^2}{b-a}\Big)$. The text before it (p. 208):
  the calculations "are all straightforward (Exercise 16.1)"; UCB of Chapter 8 and KL-UCB of Chapter 10
  are called asymptotically optimal for $\mathcal E^k_{\mathcal N}(1)$ and $\mathcal E^k_{\mathcal B}$, in the sense of (16.3).

## Techniques

Minimax lower bound by change of measure between a base instance and instances where one arm is
raised (Theorem 15.2: two instances, Fig. 15.1, "the evil antagonist picks another environment";
Exercise 15.2: averaging over the $k$ positions of the raised arm, with Pinsker, the divergence
decomposition Lemma 15.1, Jensen and $\sum_i\mathbb E_0[T_i(n)]=n$). Canonical model as a table of
independent rewards, one stack per arm (§4.6). MOSS: UCB with a $\log^+(n/(kT_i))$ exploration bonus
(§9.1).

Change of measure on one arm (Lemma 15.1, Theorem 14.2) for Theorem 16.2.

## Where Incognita uses it

- `papers/P001-minimax-constant/`: thm:bounds, Main result (Context), Closest known, sec:app-exp (MOSS).
- `papers/P005-bounded-kurtosis/`: node `cite:LS-16.2` (the lower bound paired with the main theorem); the
  maximal inequality (Theorem 3.9), used by name in the proof of the upper deviation.
- `roadmaps/StochasticBandits/KNOWN.md`: K1, K43, K63.
- `Incognita/P006/KnownCases.lean`: `[LS, Algorithm 6]` (the learner `ucbF (1 / 4)`) and `[LS, Table 16.1]`
  (the Bernoulli constant $\mathrm{kl}(p_a,p^\star)$), both followed by "(to be checked)"; read on 2026-11-20
  (above): the Bernoulli row of Table 16.1 is that constant; Algorithm 6 is the 1-subgaussian version,
  of which `ucbF (1 / 4)` is the variant with variance proxy $1/4$. `catalogue/garden.md` cites Table 16.1
  likewise.
