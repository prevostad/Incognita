# MCP14: Lipschitz bandits, regret lower bound and optimal algorithms

| | |
|---|---|
| Work | S. Magureanu, R. Combes, A. Proutiere, *Lipschitz Bandits: Regret Lower Bound and Optimal Algorithms*, Proceedings of The 27th Conference on Learning Theory, PMLR 35, 975–999, 2014 (see `bibliography.json`; the arXiv version, read here, says "Lower Bounds" in its title) |
| Identifiers | arXiv:1405.4758 (v1, the only version); its first page carries the header "JMLR: Workshop and Conference Proceedings vol 35:1–25, 2014" |
| Read | arXiv:1405.4758v1 PDF: page images of pp. 3–5 (§2 model with (1), §3 Theorem 1 with (2)–(4) and Figure 1, §4 opening, Algorithm 1 OSLB, §4.1 in full with the index $b_k(n)$); text layer of p. 1 (header) and p. 6 (Algorithm 2 CKL-UCB, §4.2, start of §5). Not read in this session: §5 from §5.1 on (Theorems 2–4 and the concentration inequality), §6–§7, the appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading of §4.1 in the HTML (revise P002, 2026-11-15) is recorded in `index.md` |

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

## Techniques

Lower bound through Graves and Lai's controlled Markov chains (§3, proofs in the appendix, not read).
Index $b_k(n)$: the largest value $q$ such that the Lipschitz vector peaked at $q$ on arm $k$ stays within a
weighted-sum KL budget $f(n)$ of the empirical means of all the arms (§4.1); a concentration inequality
for weighted sums of KL divergences, extending Garivier (2013) (§5.1, not read).

## Where Incognita uses it

`papers/P002-transfer-drift-between-laws/`: related work ("Structured bandits": the index of OSLB and
CKL-UCB, Section 4.1, maximises a mean under one budget shared by several samples, each from an arm
chosen by the learner, which the source confirms) and the techniques table.

`roadmaps/StochasticBandits/KNOWN.md`, K82 (checked 2026-12-03): Theorem 1 with (2)–(4), Assumption 1 and
the quotation of §3 agree with the source. The display of Theorem 3, left "to be checked" there, agrees
term by term, but K82 names the algorithm OSLB($\gamma$) and its constant $C_\gamma(\theta)\to C(\theta)$ "as $\gamma\to0$", while the source
has OSLB($\epsilon$) (the same $\epsilon$ as in the factor $1+\epsilon$) and $C^\delta(\theta)\to C(\theta)$ as $\delta\to0^+$.
