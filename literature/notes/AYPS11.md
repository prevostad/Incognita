# AYPS11: Improved algorithms for linear stochastic bandits

| | |
|---|---|
| Work | Y. Abbasi-Yadkori, D. Pál, Cs. Szepesvári, *Improved Algorithms for Linear Stochastic Bandits*, NIPS 2011 (see `bibliography.json`) |
| Identifiers | proceedings PDF, papers.nips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf |
| Read | The proceedings PDF: page image of p. 7 (end of §5.2 with Theorem 5 and the comparison after it; §6 to Theorem 7); text layer of p. 6 (§5.2 opening: the gap $\Delta_t$, $\bar\Delta_n$). Not read: §1–§5.1 (the setting is not restated here beyond what §5.2 recalls), the appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 |

## Results

- **§5.2 (pp. 6–7).** $\Delta_t$ is "the 'gap' at time step $t$ as defined in (Dani et al., 2008)" (the difference between the
  best and the second best action of $D_t$); $\bar\Delta_n=\min_{1\le t\le n}\Delta_t$, which covers a fixed polytope or a finite $D_t$.
- **Theorem 5 (p. 7, page image), verbatim.** "Assume that $\lambda\ge1$ and $\|\theta_*\|_2\le S$ where $S\ge1$. With probability at least
  $1-\delta$, for all $n\ge1$, the regret of the OFUL satisfies
  $$R_n\le\frac{16R^2\lambda S^2}{\bar\Delta_n}\Bigl(\log(Ln)+(d-1)\log\frac{64R^2\lambda S^2L}{\bar\Delta_n^2}+2(d-1)\log\Bigl(d\log\frac{d\lambda+nL^2}d+2\log(1/\delta)\Bigr)+2\log(1/\delta)\Bigr)^2."$$
  ($R$ the sub-Gaussian constant of the noise, $L$ a bound on the norm of the actions, $\lambda$ the regulariser: from
  §§2–4, not read in this session.) After it: Dani et al. (2008) scale like $O(\frac{d^2}\Delta\log^3n)$, "while our bound
  scales like $O(\frac1\Delta(\log^2n+d\log n+d^2\log\log n))$, where $\Delta=\inf_n\bar\Delta_n$."
- **Theorem 7 (§6, p. 7), verbatim.** "Assume that the noise $\eta_t$ is conditionally 1-sub-Gaussian, with probability at
  least $1-\delta$, the total regret of the UCB($\delta$) is bounded as $R_n\le\sum_{i:\Delta_i>0}\bigl(3\Delta_i+\frac{16}{\Delta_i}\log\frac{2d}{\Delta_i\delta}\bigr)$."

## Techniques

Self-normalized tail inequality for vector-valued martingales (§3, not read) and the confidence
ellipsoids built on it (§4, not read).

## Where Incognita uses it

`roadmaps/StochasticBandits/KNOWN.md`, K72 (checked 2026-12-03): the display of Theorem 5, left "to be checked"
there, is copied above. K72 summarises it as $O((\log(1/\delta)+d\log n)^2/\bar\Delta_n)$. That follows from the display, but it is
looser than the display: inside the square, $d$ multiplies $\log(1/\bar\Delta_n^2)$ and $\log(d\log n)$, not $\log n$; the authors'
own summary is $O(\frac1\Delta(\log^2n+d\log n+d^2\log\log n))$. K79 cites the self-normalized bound of [AYPS11] (§3, not read here).
