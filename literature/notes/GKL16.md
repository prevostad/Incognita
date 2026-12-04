# GKL16: On explore-then-commit strategies

| | |
|---|---|
| Work | A. Garivier, E. Kaufmann, T. Lattimore, *On Explore-Then-Commit Strategies*, Advances in Neural Information Processing Systems 29 (NIPS 2016) |
| Identifiers | arXiv:1605.08988 (v2, 14 Nov 2016, with the NIPS 2016 footer) |
| Read | arXiv:1605.08988v2 PDF, page images of pp. 1–6: abstract, §1, §2 ((1)–(3) and the table of constants), §3 (Algorithms 1–3, Theorems 1–5), §4 to Theorem 7 (Algorithm 4). Pages 7 onwards (Algorithm 5, Theorem 8, §5, appendices with the proofs) not read in this session |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Theorems 3, 4 and 6 are copied verbatim from the page images; the other results are summarised with the
source's constants.

## Setting (§§1–2, pp. 1–3), summary

Two arms with Gaussian rewards $\mathcal N(\mu_{A_t},1)$, horizon $T$ known, regret
$R^\pi_\mu(T)=T\max\{\mu_1,\mu_2\}-\mathbb E_\mu[\sum_{t=1}^T\mu_{A_t}]$ (1); $\Delta=|\mu_1-\mu_2|$, $\mathcal H=\mathbb R^2$,
$\mathcal H_\Delta=\{\mu:|\mu_1-\mu_2|=\Delta\}$. An ETC strategy is a pair $(\tau,\hat a)$: uniform alternate
sampling up to an even stopping time $\tau$, then the $\mathcal F_\tau$-measurable arm $\hat a$; fixed-design if
$\tau=2n$ a.s. Classes $\Pi_{\rm ALL}\supset\Pi_{\rm ETC}\supset\Pi_{\rm DETC}$; uniformly efficient on $\mathcal S$:
$R^\pi_\mu(T)=o(T^\alpha)$ for all $\mu\in\mathcal S$, $\alpha>0$ (3). Summary table (p. 3): the asymptotic constants
$C^\Pi_{\mathcal S}$ of $\log(T)/|\mu_1-\mu_2|$ are $2,4,$ NA on $\mathcal H$ and $1/2,1,4$ on $\mathcal H_\Delta$ for
$\Pi_{\rm ALL},\Pi_{\rm ETC},\Pi_{\rm DETC}$.

## Results

- **Theorem 1 (p. 4), summary.** FB-ETC (Algorithm 1, $n$ given by the Lambert function) with known $\Delta$:
  explicit upper bound $\frac4\Delta\log(\frac{T\Delta^2}{4.46})-\frac2\Delta\log\log(\frac{T\Delta^2}{4\sqrt{2\pi}})+\Delta$
  when $T\Delta^2>4\sqrt{2\pi e}$, and $\inf_{1\le n\le T}R^n_\mu(T)\sim4\log(T)/\Delta$.
- **Theorem 2 (p. 5), summary.** SPRT-ETC (Algorithm 2: alternate until $|\hat\mu_{1,n}-\hat\mu_{2,n}|\ge\log(T\Delta^2)/(n\Delta)$,
  then commit) has $R\le\frac{\log(eT\Delta^2)}\Delta+\frac{4\sqrt{\log(T\Delta^2)}+4}\Delta+\Delta$ if $T\Delta^2\ge1$, and less than
  $10\sqrt{T/e}+\Delta$ for all $T$ and $\Delta$.
- **Theorem 3 (p. 5), verbatim.** "Let $\pi$ be an ETC strategy that is uniformly efficient on $\mathcal H_\Delta$. Then
  for all $\mu\in\mathcal H_\Delta$, $\liminf_{T\to\infty}\frac{R^\pi_\mu(T)}{\log(T)}\ge\frac1\Delta$."
- **Theorem 4 (p. 5), verbatim.** "Let $\pi$ be a uniformly efficient ETC strategy on $\mathcal H$. For all $\mu\in\mathcal H$,
  if $\Delta=|\mu_1-\mu_2|$ then $\liminf_{T\to\infty}\frac{R^\pi_\mu(T)}{\log(T)}\ge\frac4\Delta$."
- **Theorem 5 (p. 5), summary.** BAI-ETC (Algorithm 3, threshold $\sqrt{4\log(T/(2n))/n}$) with unknown gap:
  $R\le\frac{4\log(T\Delta^2/4)}\Delta+\frac{334\sqrt{\log(T\Delta^2/4)}}\Delta+\frac{178}\Delta+2\Delta$ if $T\Delta^2>4e^2$, and
  $32\sqrt T+2\Delta$ in any case.
- **Theorem 6 (p. 6), verbatim.** "Let $\pi$ be a strategy that is uniformly efficient on $\mathcal H_\Delta$. Then for
  all $\mu\in\mathcal H_\Delta$, $\liminf_{T\to\infty}\frac{R^\pi_\mu(T)}{\log T}\ge\frac1{2\Delta}$"
- **Theorem 7 (p. 6), summary.** $\Delta$-UCB (Algorithm 4) attains $\limsup R/\log T\le(2\Delta)^{-1}$ and
  $R\le328\sqrt T+5\Delta$ on $\mathcal H_\Delta$.

## Techniques

- Sequential tests in the exploration phase: SPRT (Wald 1945; Siegmund 1985, as credited p. 4) for a known
  gap; a fixed-confidence best-arm identification stopping rule (Kaufmann et al. 2014) with a threshold
  in $\log(T/(2n))$ for an unknown gap; the authors note a similar strategy of Lai et al. (1983) in
  continuous time (p. 5).
- Lower bounds by a "novel and generic proof" (Appendix A, not read).

## Where Incognita uses it

`papers/P001-minimax-constant/`, appendix "Sources of the techniques", item "Test then commit, for the
two-arm upper bound": "explore-then-commit for two Gaussian arms is studied in [GKL16]". Consistent with
§3 (ETC strategies for two Gaussian arms of variance $1$, known horizon).
