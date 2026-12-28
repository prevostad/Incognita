# Mai17: Boundary crossing for general exponential families

| | |
|---|---|
| Work | O.-A. Maillard, *Boundary Crossing for General Exponential Families*, ALT 2017, PMLR 76:151–184 |
| Identifiers | arXiv 1705.08814 (v1, 24 May 2017, titled "Boundary Crossing Probabilities for General Exponential Families") |
| Read | arXiv v1 PDF, page images of pp. 9–13 (§4: Theorems 1–3, Lemma 9, Corollaries 1–2, Remarks 5–11, discussion of the technique); text layer of pp. 1–3 and of the proof of Lemma 9 up to the supermartingale. Not read: §3, §5 (proof of Theorem 3), the rest of the appendix; the rest of the PMLR version |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24; Claude Opus 5.6 (revise, P009), 2026-12-28: PMLR PDF, text layer of §4 (pp. 10–14 of the PDF) |
| Numbers in the PMLR version | Theorems 1, 2, 3 of arXiv v1 are Theorems 17, 18, 19; Corollaries 1, 2 are 22, 23; Remarks 5, 10, 11 are 20, 26, 27. Lemma 9 (Dimension 1) was not found in the PMLR text: Theorem 17 is followed by Theorem 18, and a search of the text layer for the lemma gives nothing |

## Results

$\mathcal B^\psi$ is the Bregman divergence of the log-partition function, $\hat\theta_n$ the empirical parameter of $n$
samples, $K$ the dimension of the family (not the number of arms), $f$ the level: KL-ucb uses $f(t)$, KL-ucb+ uses $f(t/n)$.

- **Theorem 1 (p. 10), recalled from Cappé et al. (2013).** For $K=1$ and $f(x)=\log(x)+\xi\log\log(x)$, the probability that the
  index of the optimal arm falls below $\mu^\star$ for some $n\le t-A+1$ is at most $e\lceil f(t)\log(t)\rceil e^{-f(t)}$.
- **Theorem 2 (Lai, 88) (p. 10), verbatim**, a restatement by Maillard ("in a way that is suitable for a more direct
  comparison with other results"); the original was not read. "Let us consider an exponential family of dimension $K$. Define for $\gamma>0$ the cone
  $\mathcal C_\gamma(\theta)=\{\theta'\in\mathbb R^K:\langle\theta',\theta\rangle\ge\gamma|\theta||\theta'|\}$. Then, for a function $f$ such that
  $f(x)=\alpha\log(x)+\xi\log\log(x)$ it holds for all $\theta^\dagger\in\Theta$ such that $|\theta^\dagger-\theta^\star|^2\ge\delta_t$, where $\delta_t\to0$,
  $t\delta_t\to\infty$ as $t\to\infty$,
  $$\mathbb P_{\theta^\star}\Big\{\bigcup_{n=1}^t\hat\theta_n\in\Theta_\rho\cap n\mathcal B^\psi(\hat\theta_n,\theta^\dagger)\ge f\Big(\frac tn\Big)\cap\nabla\psi(\hat\theta_n)-\nabla\psi(\theta^\dagger)\in\mathcal C_\gamma(\theta^\dagger-\theta^\star)\Big\}$$
  $$\stackrel{t\to\infty}=O\Big(t^{-\alpha}|\theta^\dagger-\theta^\star|^{-2\alpha}\log^{-\xi-\alpha+K/2}(t|\theta^\dagger-\theta^\star|^2)\Big)
  =O\Big(e^{-f(t|\theta^\dagger-\theta^\star|^2)}\log^{-\alpha+K/2}(t|\theta^\dagger-\theta^\star|^2)\Big).$$"
  After it: $\xi>K/2-1$ is enough for a $o(1/t)$ bound; "For $K=1$, this means we can even use $\xi>-1/2$".
- **Lemma 9 (Dimension 1) (p. 11), verbatim.** "Consider a canonical one-dimensional family (that is $K=1$ and
  $F_1(x)=x\in\mathbb R$). Then, for all $f$ such that $f(t/n)/n$ is non-increasing in $n$,
  $$\mathbb P_{\theta^\star}\Big\{\bigcup_{m\le n<M}\mathcal B^\psi(\hat\theta_n,\theta^\star)\ge f(t/n)/n\Big\}\le\exp\Big(-\frac mMf(t/M)\Big).$$"
  Credited to the proof of Theorem 1, that is to Cappé et al. (2013). The proof treats one side
  ($\hat F_n$ below its mean), by one exponential supermartingale.
- **Theorem 3 (p. 11).** Non-asymptotic bound for the levels $f(t/n)$ in dimension $K$ (geometric grid, factor
  $f^{K/2}$, explicit constant $C(K,b,\rho,p,\eta)$). Not copied. Remark 5: the same for the constant level $f(t)$.
- **Corollaries 1 and 2 (p. 12).** For the level $f(t)$, a bound of order
  $t^{-1}\log(t)^{-\xi+K/2}e^{-\chi_\varepsilon\sqrt{\log(t)+\xi\log\log(t)}}$ at a fixed gap; for $f(t/n)$, $\xi\ge\max(K/2-1,0)$, a bound of order
  $\frac1{t\log t}\log(t)^{K/2-\xi}$ if $\xi\in[K/2-1,K/2]$, and $\frac1{t\log t}$ if $\xi\ge K/2$ (the bracket keeps a constant term).
- **Remark 10 (p. 12).** $K/2-1$ "(when it is non-negative)", hence for $K\ge2$ only, "appears to be a critical value for $\xi$": the source
  says that the crossing probabilities are summable in $t$ above it and not at or below it. It says nothing there for $K=1$, the case of P009.
  *Reader's remark, not in the source:* the printed bounds for the level $f(t/n)$ do not give this summability. Above $K/2-1$ the bound of
  Corollary 2 is $o(1/t)$, but it is at least of order $\frac1{t\log t}$ for every $\xi$, so its sum over $t$ diverges. The order in
  Theorem 2 with $\alpha=1$, at a fixed gap, is $t^{-1}(\log t)^{K/2-1-\xi}$, summable if and only if $\xi>K/2$: for $K=1$ the threshold is
  $\xi>\frac12$, as in item 2 of `catalogue/attribution/P009.md`, not $\xi>-\frac12$.
- **Remark 11 (p. 13).** In experiments with $K=1$, KL-ucb+ has linear regret for $\xi<0$ and logarithmic regret for $\xi=0$; for KL-ucb the transition is at a negative
  $\xi$ that depends on the problem.

## Techniques

The discussion of pp. 12–13 credits Lai (1988) with the method: two changes of measure (to a perturbed parameter, then to a mixture
over a ball around it), concentration, peeling, and a separate treatment of the ratios of consecutive terms, which allows
$\xi$ down to $K/2-1$; and Lai (1987) with the use of the Bregman divergence.

## Where Incognita uses it

`catalogue/attribution/P009.md`: `lem:maximal`, `lem:blocks-kl`, `lem:ma3-blocks` (Lemma 9), and the role of the power of the
logarithm (Theorem 2). `papers/P009-regret-beyond-log/` (version 3, 2026-12-28) cites Lemma 9 of arXiv v1 and Theorems 17–19 of the PMLR
version.
