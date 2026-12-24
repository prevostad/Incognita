# MCP14: Lipschitz bandits, regret lower bound and optimal algorithms

| | |
|---|---|
| Work | S. Magureanu, R. Combes, A. Proutiere, *Lipschitz Bandits: Regret Lower Bound and Optimal Algorithms*, Proceedings of The 27th Conference on Learning Theory, PMLR 35, 975–999, 2014 (see `bibliography.json`; the arXiv version, read here, says "Lower Bounds" in its title) |
| Identifiers | arXiv:1405.4758 (v1, the only version); its first page carries the header "JMLR: Workshop and Conference Proceedings vol 35:1–25, 2014" |
| Read | arXiv:1405.4758v1 PDF: page images of pp. 3–5 (§2 model with (1), §3 Theorem 1 with (2)–(4) and Figure 1, §4 opening, Algorithm 1 OSLB, §4.1 in full with the index $b_k(n)$); text layer of p. 1 (header) and p. 6 (Algorithm 2 CKL-UCB, §4.2, start of §5). Not read in this session: §5 from §5.1 on (Theorems 2–4 and the concentration inequality), §6–§7, the appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading of §4.1 in the HTML (revise P002, 2026-11-15) is recorded in `index.md`; §5 (Theorem 2) read on 2026-12-03 (second session, see below); Appendix B and Corollaries 10–11 read by Claude Opus 5.5 (revise, P012), 2026-12-21 (page images of pp. 14–18) |

## Results

### Model (§2, p. 3)

$K$ arms $x_1<\cdots<x_K$; "the sequence of rewards $(X_k(n))_{n\ge1}$ is i.i.d. with Bernoulli distribution of mean
$\theta_k$ (the results can be generalized to distributions belonging to a certain parametrized family of
distributions, but to simplify the presentation, we restrict our attention to Bernoulli rewards)."
Lipschitz structure (1): "$|\theta_k-\theta_{k'}|\le L\times|x_k-x_{k'}|$", $L$ known; $\Theta_L$ the vectors of $[0,1]^K$ satisfying (1).

### Theorem 1 (§3, pp. 3–4), verbatim

$I(x,y)=x\log(\frac xy)+(1-x)\log(\frac{1-x}{1-y})$; $\mathcal K^-=\{k\in\mathcal K:\theta_k<\theta^\star\}$; for $k\in\mathcal K^-$,
"$\lambda^k_i=\max\{\theta_i,\theta^\star-L|x_k-x_i|\}$" (the "most confusing" reward vector). "**Theorem 1** Let $\pi\in\Pi$ be a
uniformly good algorithm. For any $\theta\in\Theta_L$, we have: $\liminf_{T\to\infty}\frac{R^\pi(T)}{\log(T)}\ge C(\theta)$, (2) where $C(\theta)$ is the
minimal value of the following optimization problem: $\min_{c_k\ge0,\forall k\in\mathcal K^-}\sum_{k\in\mathcal K^-}c_k\times(\theta^\star-\theta_k)$ (3)
s.t. $\forall k\in\mathcal K^-$, $\sum_{i\in\mathcal K}c_iI(\theta_i,\lambda^k_i)\ge1$. (4)" Credited to Graves and Lai (1997).

### §4.1 OSLB (p. 5), verbatim extracts

- $t_k(n)$: "the number of times arm $k$ has been selected up to round $n-1$"; $\hat\theta_k(n)$ the empirical reward;
  $L(n)=\arg\max_k\hat\theta_k(n)$ the leader; "$f(n)=\log(n)+(3K+1)\log\log(n)$"; "for all $q\ge0$ and $k$, the Lipschitz
  vector $\lambda^{q,k}$ such that for any $k'$, $\lambda^{q,k}_{k'}=q-L|x_k-x_{k'}|$."
- **Index:** "The index $b_k(n)$ of arm $k$ for round $n$ is defined by:
  $$b_k(n)=\sup\Bigl\{q\in[\hat\theta_k(n),1]:\ \sum_{k'=1}^Kt_{k'}(n)I^+(\hat\theta_{k'}(n),\lambda^{q,k}_{k'})\le f(n)\Bigr\}."$$
  ($I^+$ is not defined on the pages read; the text says "for all $x>0$, $I^+(0,x)=-\log(1-x)$".) **One KL budget
  $f(n)$ shared by the samples of all the arms, tied by the Lipschitz structure; every sample comes from an
  arm pulled by the learner.**
- **Algorithm 1 OSLB($\epsilon$):** "If $\hat\theta^\star(n)\ge\max_{k\ne L(n)}b_k(n)$, then $k(n)=L(n)$; Else If
  $t_{\underline k(n)}(n)<\frac\epsilon Kt_{\overline k(n)}(n)$, then $k(n)=\underline k(n)$; Else $k(n)=\overline k(n)$", where $\overline k(n)$ is the least played arm among those
  with $t_k(n)\le\hat c_k(n)\log(n)$ ($\hat c$ the solution of (3)–(4) at $\hat\theta(n)$) and $\underline k(n)$ the least played arm.
- **Algorithm 2 CKL-UCB (p. 6, text layer):** forced $\log\log(n)$ exploration; "Else if $b_{L(n)}(n)\ge\max_{k\ne L(n)}b_k(n)$, then
  $k(n)=L(n)$; Else $k(n)=\arg\min_k\{t_k(n):b_k(n)>b_{L(n)}(n)\}$", with the same indexes $b_k(n)$.

### §5 (p. 7), read 2026-12-03 (second session, Claude Opus 5.5, bibliographer; page image of p. 7)

- **Theorem 2, verbatim.** "For all $\delta\ge(K+1)$ and $n\in\mathbb N$ we have:
  $$\mathbb P\Bigl[\sum_{k=1}^Kt_k(n)I^+(\hat\theta_k(n),\theta_k)\ge\delta\Bigr]\le e^{-\delta}\Bigl(\frac{\lceil\delta\log(n)\rceil\delta}K\Bigr)^Ke^{K+1}.\qquad(5)"$$
  Here $B(n)$ is any predictable sampling rule of Bernoulli samples, $t_k(n)=\sum_{t=1}^{n-1}B_k(t)$ (§5.1).
- **Assumption 1, verbatim.** "The solution of the LP (3) is unique." The text adds that such $\theta$ form a dense subset
  of $\Theta_L$.
- **Theorem 3, verbatim.** "For all $\epsilon>0$, under Assumption 1, the regret achieved under $\pi=$ OSLB($\epsilon$) satisfies:
  for all $\theta\in\Theta_L$, for all $\delta>0$ and $T\ge1$,
  $$R^\pi(T)\le C^\delta(\theta)(1+\epsilon)\log(T)+C_1\log\log(T)+K^3\epsilon^{-1}\delta^{-2}+3K\delta^{-2},\qquad(6)$$
  where $C^\delta(\theta)\to C(\theta)$, as $\delta\to0^+$, and $C_1>0$." Hence, for every $\zeta>0$, some $\epsilon,\delta$ give
  $\limsup_{T\to\infty}R^\pi(T)/\log(T)\le C(\theta)(1+\zeta)$ under OSLB($\epsilon$). The parameter of the algorithm is $\epsilon$; $\delta$ is
  a free analysis parameter, and $C^\delta(\theta)$ is indexed by it.
- §3, after Theorem 1 (text layer, p. 4): the lower bound "is only valid for bandits with a finite set of
  arms, and cannot easily be generalized to problems with continuous sets of arms"; §7 (text layer):
  continuous arms are handled by a uniform discretization, in experiments only.

### Appendix B, proof of Theorem 2 (pp. 15–18), read 2026-12-21

Read by Claude Opus 5.5 (revise, P012), 2026-12-21: page images of pp. 14–18 of arXiv v1 (end of
Appendix A, Appendix B in full, Appendix C opening with Corollaries 10–11).

- $I^+$ is **not defined** on any page read (pp. 3–7, 14–18). It is used only with first argument
  below the second: in the proof of Lemma 6, $x_k(t)$ solves $tI^+(x,\theta_k)=\zeta_k$ for
  $0\le x\le\theta_k$, "By monotonicity of $I^+$"; the proof of Corollary 11 says "$I^+$ is
  increasing in its second argument". The proof of Lemma 6 then bounds the event by
  $\{\hat\theta_k(n)\le x_k(\cdot)\}$ (lower deviations only) and Lemma 7 has $0\le C_k\le\theta_k$:
  the inequality is one-sided, for under-estimation of each $\theta_k$.
- **Proof of Theorem 2 (peeling), summary with the source's displays.** Assume $t_k(n)\ge1$. For
  $\delta\ge K+1$, $\eta>0$, $D=\lceil\log(n)/\log(1+\eta)\rceil$, $\mathcal D=\{1,\ldots,D\}^K$:
  $$A=\Bigl\{\sum_{k=1}^Kt_k(n)I^+(\hat\theta_k(n),\theta_k)\ge\delta\Bigr\},\qquad B_d=\cap_{k=1}^K\bigl\{(1+\eta)^{d_k-1}\le t_k(n)\le(1+\eta)^{d_k}\bigr\},\ d\in\mathcal D;$$
  $\mathbb P[A]\le\sum_{d\in\mathcal D}\mathbb P[A\cap B_d]$; Lemma 6 with $\bar t_k=(1+\eta)^{d_k-1}$ and
  $\eta=1/(\delta-1)$ gives $\mathbb P[A\cap B_d]\le(\frac{\delta e}K)^Ke^{-\delta/(1+\eta)}$, hence
  $\mathbb P[A]\le(\frac{D\delta e}K)^Ke^{-\delta/(1+\eta)}$, and with $\log(1+\eta)\ge1/\delta$,
  $\mathbb P[A]\le e^{-\delta}\bigl(\frac{\delta\lceil\delta\log(n)\rceil}K\bigr)^Ke^{K+1}$.
- **Lemma 6, verbatim.** "For any $k=1,\ldots,K$, let $1\le\bar t_k\le n$. Let $\eta>0$. Define the
  event: $C=\cap_{k=1}^K\{\bar t_k\le t_k(n)\le(1+\eta)\bar t_k\}$. For $\delta\ge(1+\eta)K$, we have:
  $$\mathbb P\Bigl[\mathbf 1_C\sum_{k=1}^Kt_k(n)I^+(\hat\theta_k(n),\theta_k)\ge\delta\Bigr]\le\Bigl(\frac{\delta e}K\Bigr)^Ke^{-\delta/(1+\eta)}."$$
  Proof: $\mathbb P[\cap_k\{\mathbf 1_Ct_k(n)I^+(\hat\theta_k(n),\theta_k)\ge\zeta_k\}]\le e^{-(\sum_k\zeta_k)/(1+\eta)}$
  for all $\zeta\in(\mathbb R^+)^K$ (via Lemma 7), then Lemma 8 with $a=1/(1+\eta)$.
- **Lemma 7, verbatim.** "For any $k=1,\ldots,K$, let $1\le\bar t_k\le n$. Then for all $0\le C_k\le\theta_k$ we have:
  $$\mathbb P[\cap_{k=1}^K\{\hat\theta_k(n)\le C_k,\bar t_k\le t_k(n)\}]\le\prod_{k=1}^Ke^{-\bar t_kI(C_k,\theta_k)}."$$
  Proof: the product over arms of exponential martingales $G(n)=\exp(\sum_k\lambda_kS_k(n)-t_k(n)\phi_k(\lambda_k))$,
  $\phi_k(\lambda)=\log(\theta_ke^\lambda+1-\theta_k)$, with $\lambda_k=\arg\max_{\lambda\le0}\{\lambda C_k-\phi_k(\lambda)\}$ (15)
  (so $\lambda_kC_k-\phi_k(\lambda_k)=I(C_k,\theta_k)$), and Markov's inequality; the sampling
  indicators $B_k(n')$ are $\mathcal F_{n'-1}$-measurable.
- **Lemma 8, verbatim.** "Let $a>0$, $K\ge2$. Let $Z\in\mathbb R^K$ be a random variable such that for
  all $\zeta\in(\mathbb R^+)^K$: $\mathbb P[Z\ge\zeta]\le e^{-a\sum_{k=1}^K\zeta_k}$. Then for all
  $\delta\ge K/a\in\mathbb R^+$: $\mathbb P[\sum_{k=1}^KZ_k\ge\delta]\le\bigl(\frac{a\delta e}K\bigr)^Ke^{-a\delta}$."
  Proof: upper-orthant domination by independent exponentials of parameter $a$ (Lemma 9, an
  equivalence for $\le_{uo}$ credited to Müller and Stoyan (2002), Theorem 3.3.16), then a Chernoff
  bound with $\lambda=a-K/\delta$.
- **Corollaries 10–11, verbatim** (p. 18). "**Corollary 10** Let $f(n)=\log(n)+(3K+1)\log\log(n)$.
  There exists $n_0$ such that for all $n\ge n_0$:
  $\mathbb P\bigl[\sum_{k=1}^Kt_k(n)I^+(\hat\theta_k(n),\theta_k)\ge f(n)\bigr]\le\frac1{n\log(n)}$."
  "**Corollary 11** Let $f(n)=\log(n)+(3K+1)\log\log(n)$, and define $\lambda^{q,k}_{k'}=q-L|x_k-x_{k'}|$.
  Then there exists $n_0$ such that for all $n\ge n_0$: $\mathbb P[b_k(n)<\theta_k]\le\frac1{n\log(n)}$."

## Techniques

Lower bound through Graves and Lai's controlled Markov chains (§3, proofs in the appendix, not read).
Index $b_k(n)$: the largest value $q$ such that the Lipschitz vector peaked at $q$ on arm $k$ stays within a
weighted-sum KL budget $f(n)$ of the empirical means of all the arms (§4.1); a concentration inequality
for weighted sums of KL divergences, extending Garivier (2013) (§5.1; the attribution to Garivier
was not re-read on 2026-12-21). Its proof (Appendix B, read 2026-12-21): peeling of each count
$t_k(n)$ on the geometric grid $(1+\eta)^{d_k}$, a product of per-arm exponential martingales on each
cell (Lemma 7), and a bound on sums of upper-orthant-dominated vectors by independent exponentials
(Lemma 8, with Lemma 9 from Müller and Stoyan 2002).

## Where Incognita uses it

`papers/P002-transfer-drift-between-laws/`: related work ("Structured bandits": the index of OSLB and
CKL-UCB, Section 4.1, maximises a mean under one budget shared by several samples, each from an arm
chosen by the learner, which the source confirms) and the techniques table.

`papers/P012-finite-classes-linear-factor/` (revision of 2026-12-21): Theorem 2 and its proof in
Appendix B (the one-sided $I^+$ concentration with peeling), Corollaries 10–11.

`roadmaps/StochasticBandits/KNOWN.md`, K82 (checked 2026-12-03): Theorem 1 with (2)–(4), Assumption 1 and
the quotation of §3 agree with the source. The display of Theorem 3, left "to be checked" there, agrees
term by term, but K82 names the algorithm OSLB($\gamma$) and its constant $C_\gamma(\theta)\to C(\theta)$ "as $\gamma\to0$", while the source
has OSLB($\epsilon$) (the same $\epsilon$ as in the factor $1+\epsilon$) and $C^\delta(\theta)\to C(\theta)$ as $\delta\to0^+$.
