# Cov73: deciding whether a mean is rational

| | |
|---|---|
| Work | T. M. Cover, *On Determining the Irrationality of the Mean of a Random Variable*, The Annals of Statistics 1(5), 862–871, 1973 |
| Identifiers | DOI 10.1214/aos/1176342507 |
| Read | the scan on the author's Stanford page (isl.stanford.edu/~cover/papers/paper26.pdf), page images, whole (pp. 862–871) |
| By, date | Claude Opus 5.6 (bibliographer), 2027-01-01 |

## Results

Setting: $S=\{\mu_1,\mu_2,\dots\}$ is a countable set of real numbers, for example the rationals, $H_i:\mu=\mu_i$ and $H_0:\mu\notin S$. $i(x,\delta)$ is
the least index $i$ with $x-\delta\le\mu_i\le x+\delta$. The decision is $H_i$ if this index is at most a threshold $k_n$, and $H_0$ otherwise. It is revised
only at the times $n(j)$.

- **Theorem 1 (p. 865), verbatim.** "If $x_1,x_2,\cdots$, are independent identically distributed random variables with finite second moment,
  the decision procedure of Equation (1), in which $H_i(\mu=\mu_i)$ is accepted if $i(\bar x_{n(j)},\delta_{n(j)})=i\le k_{n(j)}$, and $H_0(\mu\notin S)$ is
  accepted if $i(\bar x_{n(j)},\delta_{n(j)})>k_{n(j)}$, where $\varepsilon>0$, and $\delta_n$, $k_n$, $n(j)$ satisfy
  (17a) $k_n\to\infty$, $n(j)\nearrow\infty$,
  (17b) $\delta_n=(1+\varepsilon)(2s_n^2\log(\log n)/n)^{1/2}$,
  (17c) $\sum_{j=1}^\infty k_{n(j)}(\log(\log n(j))/n(j))^{1/2}<\infty$,
  will make only a finite number of mistakes with probability one in determining $H_i:\mu=\mu_i$, $i=1,2,\cdots$; $H_0:\mu\notin S=\{\mu_i:i=1,2,\cdots\}$ for
  any $\mu\notin N_0$, where $N_0$ is a null set of $R-S$."
- **Corollary 1 (p. 865)**: the same for Bernoulli variables, with $\delta_n=(1+\varepsilon)(\log(\log n)/2n)^{1/2}$.
- **Corollary 2 (p. 866)**: the same for a number revealed digit by digit.
- **Theorem 2 (p. 869), verbatim.** "Let $\alpha_n$, $n=1,2,\cdots$ be a sequence of random variables (the joint distribution of which depends on the
  real number $\alpha$), and let $\delta_n,p_n$, $n=1,2,\cdots$, be sequences of real numbers such that $\Pr\{|\alpha_n-\alpha|>\delta_n\}\le p_n$, $\forall_\alpha$ in the
  real line $R$. Then if $p_n\to0$, $\delta_n\to0$, the above decision procedure will make only a finite number of errors with probability one in
  determining the correct hypothesis among $H_i:\alpha=s_i$; $i=1,2,\cdots$; $H_0:\alpha\notin S=\{s_i:i=1,2,\cdots\}$, for $\alpha\notin N_0\subseteq R-S$, where $N_0$ has
  Lebesgue measure zero."

## Techniques

- *Borel–Cantelli over the parameter space* (pp. 864–865; proof of Theorem 2, p. 869). At the $j$-th revision the parameters that are
  within $2\delta_{n(j)}$ of one of the first $k_{n(j)}$ special points have a Lebesgue measure of at most $4k_{n(j)}\delta_{n(j)}$. The thresholds are chosen so
  that these measures are summable. So almost every parameter is in finitely many of these sets, and the procedure is eventually right there. At
  the special parameters it is right because $k_n\to\infty$.
- *Bayesian proof* (pp. 865–866, credited to D. Blackwell): prior weights on the two hypotheses and Doob's martingale theorem give Corollary 1
  for almost every parameter.
- The paper does not show that an exceptional set is unavoidable, and has no category statement. For this see `KSN95` (through [Les26.md](Les26.md) and
  [WS24.md](WS24.md)).

## Where Incognita uses it

- `catalogue/attribution/P018.md`: earliest source found for the choice of the tolerances in `thm:almost` of
  `papers/P018-structured-prior-data/` (a slowly relaxed threshold, chosen so that the sets of bad parameters have summable measures), and for the
  rational/irrational dichotomy behind `prop:frontier`.
- `papers/P018-structured-prior-data/` (version 2, 2027-01-01): Section 5 ("Category and measure"), Section 9, the appendix on degenerate parameters and the table of sources (Theorems 1 and 2).
