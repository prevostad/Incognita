# ANKJ20: no logarithmic regret without a known class

| | |
|---|---|
| Work | K. Ashutosh, J. Nair, A. Kagrecha, K. Jagannathan, *Bandit algorithms: Letting go of logarithmic regret for statistical robustness*, AISTATS 2021, PMLR 130:622–630 (the key keeps the year 2020 of the preprint) |
| Identifiers | arXiv:2006.12038 (v1, 22 Jun 2020); https://proceedings.mlr.press/v130/ashutosh21a.html |
| Read | arXiv v1 PDF, text extracted with pdftotext: abstract, §2, §3 (Theorem 1), §4 (Definition 1, Theorems 2 and 3), App. A (Theorem 4, Lemma 1), App. D (Definition 2, Algorithms 3 and 4, Theorem 5). Not read in detail: §5 (experiments), the proofs of App. B, C and D |
| Read later | the PMLR version, text layer: Theorems 1 and 3 (same numbers as arXiv v1), §4.3 with Algorithms 3–4 and Theorem 4 (App. D, Theorem 5 in arXiv v1); Claude Opus 5.6 (revise, P019), 2026-12-30 |
| By, date | Claude Opus 5.6 (write-paper, P019), 2026-12-30 |

## Results

Model: $k$ arms, laws in a class $\mathcal M$, regret $R_n(\pi,\nu)=\sum_i\Delta_i\mathbb E[T_i(n)]$, feedback after every round. Consistent over $\mathcal M^k$: $R_n(\pi,\nu)=o(n^a)$ for
all $a>0$ and all $\nu\in\mathcal M^k$. Classes: $\mathcal B$ (bounded laws), $\mathcal{SG}$ (sub-Gaussian), $\mathcal{SE}$ (subexponential), $\mathcal G(\epsilon,B)=\{F:\int|x|^{1+\epsilon}dF(x)\le B\}$ and
$\mathcal G=\{F:\int|x|^{1+\epsilon}dF(x)<\infty\text{ for some }\epsilon>0\}$.

- **Theorem 1** (verbatim): "Let $\mathcal M\in\{\mathcal B,\mathcal{SG},\mathcal{SE},\mathcal G\}$. For any algorithm $\pi$ that is consistent over $\mathcal M^k$, and any instance $\nu\in\mathcal M^k$,
  $\lim_{n\to\infty}R_n(\pi,\nu)/\log(n)=\infty$." (An instance with a sub-optimal arm is meant.)
- **Definition 1**: $f:\mathbb N\to(0,\infty)$ is *slow growing* if it is non-decreasing, tends to infinity and $f(t)/t^a\to0$ for all $a>0$.
- **Theorem 2**: R-UCB (empirical means, width scaled by $f$), for $\mathcal{SE}$ and $\mathcal{SG}$: regret of order $f(t)\log t$ from an instance-dependent time.
- **Theorem 3** (verbatim): "Consider the algorithm R-UCB-G with a specified slow growing scaling function $f$ taking values in $(1,\infty)$. For an instance $\nu\in\mathcal G(\epsilon,B)^k$, there exists a
  threshold $t_{\min}(\epsilon,B)$ such that for $t>t_{\min}(\epsilon,B)$, the regret under R-UCB-G satisfies
  $R_t(\nu)\le\sum_{i:\Delta_i>0}\big(\frac{32f(t)\log(t)}{1-\Delta_i\log(f(t))^2}+4\Delta_i\big)$." The layout of the fraction is uncertain in the extracted text: check the PDF before using the constant. The order $f(t)\log t$ is stated in the text after it.
- **Theorem 5** (App. D of arXiv v1; Theorem 4, §4.3 in PMLR 130): R-UCB-G-MoM, an index with a median of means and two functions $f$ (slow growing) and $g$ (slow decaying); regret at most
  $\sum_{i:\Delta_i>0}\big(\Delta_i(2f(t)/\Delta_i)^{1/g(t)}\,32\log t+4\Delta_i\big)$ for $t$ larger than $t_{\min}(\epsilon,B)$, for $\nu\in\mathcal G(\epsilon,B)^k$.

Footnote 1 of the source: laws with a finite mean that are not in $\mathcal G$ "are quite pathological"; they are not covered.

## Techniques

- *Zero information number* (App. A, Lemma 1): for $F\in\mathcal M$, $a>0$ and $b>\mu(F)$ there is $F'\in\mathcal M$ with $D(F,F')\le a$ and $\mu(F')\ge b$, by moving a small mass far to the right. With the
  lower bound recalled as Theorem 4 (credited to Lattimore and Szepesvári, Theorem 16.2), it gives Theorem 1. For unbounded laws the source credits Lemma 1 of Agrawal et al. (2020).
- *Slowly growing scaling*: unknown parameters of the class are eventually dominated by $f(t)$ (§4).
- *Median of means with a number of bins of order $\log t$* (App. D, Algorithm 4), credited to Bubeck et al. (2013).

## Where Incognita uses it

- `papers/P019-sequential-to-batched/`: `sec:related` (Theorems 1 and 3), `sec:free` and the table of sources (§4.3, Theorem 4 of the PMLR version) for `prop:free`, the analogue on imposed grids.
