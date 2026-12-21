# RJX24: Optimal batched linear bandits

| | |
|---|---|
| Work | X. Ren, T. Jin, P. Xu, *Optimal Batched Linear Bandits*, Proceedings of the 41st International Conference on Machine Learning, PMLR 235:42391–42416, 2024 |
| Identifiers | arXiv:2406.04137 (v1 6 Jun 2024, the only version; comment "To appear in the proceedings of the 41st International Conference on Machine Learning (ICML 2024)"); proceedings.mlr.press/v235/ren24a.html |
| Read | arXiv:2406.04137v1 PDF, page images of pp. 3–7: Table 1; §2 Related Work; §3 Preliminary (model, regret, (3.1), Lemma 3.1, the definition of asymptotic optimality, (3.2)); §4 (Algorithm 1 E$^4$, Definition 4.1 with (4.1), Remark 4.2, Definition 4.3, Remark 4.4, batches 1, 2 and $\ge3$, the stopping rule (4.2)–(4.4)); §5 up to Remark 5.9 (Definition 5.1, Theorem 5.2, Remark 5.3, Theorem 5.4, Remarks 5.5–5.6, Theorem 5.7, Remarks 5.8–5.9); §6 opening. PMLR PDF: text layer only, to check that Lemma 3.1, Definition 5.1, Theorems 5.2, 5.4, 5.7 and Remark 5.3 carry the same numbers. Not read: abstract and §1 (seen only as the arXiv listing), the experiments after the §6 opening, all appendices (all proofs: Appendix B for Theorem 5.2, Lemmas C.6–C.7) |
| By, date | Claude Opus 5.5 (revise, P012), 2026-12-21 |

Statements marked "verbatim" are transcribed from the page images of arXiv v1, formulas in LaTeX
with the source's symbols; the rest is summarised. **There is no Theorem 5.3**: the source's 5.3 is a
Remark.

## Results

### Setting and asymptotic optimality (§3, pp. 3–4)

- Summary: $K$ arms $\mathcal X\subset\mathbb R^d$, $|\mathcal X|=K$, spanning $\mathbb R^d$; reward
  $r(\mathbf x)=\langle\mathbf x,\boldsymbol\theta^*\rangle+\varepsilon$, $\varepsilon$ zero-mean
  1-subgaussian; $|\langle\mathbf x,\boldsymbol\theta^*\rangle|\le L$; "We assume the best arm
  $\mathbf x^*=\operatorname{argmax}_{\mathbf x\in\mathcal X}\langle\mathbf x,\boldsymbol\theta^*\rangle$
  is unique." Gaps $\Delta_{\mathbf x}=\langle\mathbf x^*-\mathbf x,\boldsymbol\theta^*\rangle$,
  $\mathbf H_{\boldsymbol\alpha}=\sum_{\mathbf x}\alpha_{\mathbf x}\mathbf x\mathbf x^\top$. Consistent:
  $R_T=o(T^p)$ for all $\boldsymbol\theta^*$ and $p>0$.
- **(3.1), verbatim.** "$c^*(\boldsymbol\theta^*)\triangleq\inf_{\boldsymbol\alpha\in\mathbb R^K_{\ge0}}\sum_{\mathbf x\in\mathcal X}\alpha_{\mathbf x}\Delta_{\mathbf x}$
  s.t. $\|\mathbf x-\mathbf x^*\|^2_{\mathbf H_{\boldsymbol\alpha}^{-1}}\le\frac{\Delta^2_{\mathbf x}}2,\ \forall\mathbf x\in\mathcal X^-$,
  where $\mathcal X^-=\mathcal X-\{\mathbf x^*\}$. We write $c^*:=c^*(\boldsymbol\theta^*)$ when no
  ambiguity arises."
- **Lemma 3.1 (Lattimore & Szepesvari (2017)), verbatim.** "Any consistent algorithm $\pi$ for the
  linear bandits setting with Gaussian noise has regret $R_T$ satisfying
  $\liminf_{T\to\infty}R_T/\log T\ge c^*$, where $c^*$ is given by (3.1)."
  Then: "We call an algorithm asymptotically optimal if it achieves $\lim_{T\to\infty}R_T/\log T=c^*$."

### Batches (§5, p. 6)

- **Definition 5.1, verbatim.** "For a linear bandit problem with time horizon $T$, we say that the
  batch complexity of a learning algorithm is (at most) $M$, if the learner decides $T_1$ and
  $\pi_1$ before the learning process starts, and executes $\pi_1$ in the first $T_1$ time steps
  (which corresponds the first batch). Based on the data (context sets, played actions and the
  rewards) obtained from the first $T_1$ steps, the learner then decides $T_2$ and $\pi_2$, and
  executes $\pi_2$ for $T_2$ time steps (the second batch). The learner repeats the process for $M$
  times/batches. In general, at the beginning of the $k$-th batch, the learner decides $T_k$ (the
  size of the batch) and $\pi_k$ based on the data collected from the first $(k-1)$ batches. The
  batch sizes should satisfy that $\Sigma^M_{k=1}T_k=T$."
  Summary: the grid is **adaptive** (chosen by the learner, each batch size from the data of the
  previous batches), not fixed in advance.
- **Theorem 5.2, verbatim.** "If an algorithm achieves asymptotic optimality defined in Lemma 3.1,
  then on some bandit instances it must have at least 3 batches in expectation as $T\to\infty$."
- **Remark 5.3** (summary): the proof (Appendix B, not read) first shows that an algorithm with at
  most 2 batches is not asymptotically optimal, then that, "even with randomly chosen batch sizes",
  the expected number of batches of an asymptotically optimal algorithm is at least 3; "the first
  batch complexity lower bound in the literature for asymptotically optimal algorithms".
- **Theorem 5.4, verbatim.** "In Algorithm 1, let the parameters be set to
  $\alpha=(1+1/\log\log T)(1+d\log\log T/\log T)$, $\delta=1/(KT^2)$, $\gamma\in(0,1)$, and
  $\varepsilon_\ell=\sqrt{d\log(1/\delta)/T_\ell}$, $\forall\ell\ge1$. Let the exploration rate be defined as
  $$\mathcal T_1=\{T_1=(\log T)^{1/2},T_2=(\log T)^{1/2},T_3=(\log T)^{1+\gamma},\ T_\ell=T^{1-\frac1{2^{\ell-3}}}\text{ for }\ell\ge4\}.$$
  Then the regret of Algorithm 1 satisfies
  $$R_T=O\bigl(\log\log T\cdot\sqrt{dT\log(KT)}\bigr)=\tilde O\bigl(\sqrt{dT}\bigr),$$
  and only needs at most $O(\log\log T)$ batches. As $T\to\infty$,
  $$\limsup_{T\to\infty}\frac{R_T}{\log T}\le c^*,$$
  only runs with 3 batches in expectation. Furthermore, Algorithm 1 runs with 3 batches with
  probability at least $1-2/(\log T)^2$ as $T\to\infty$."
- **Theorem 5.7, verbatim** (p. 7). "Let the exploration rate in Algorithm 1 be chosen as
  $$\mathcal T_2=\{T_1=(\log T)^{1/2},T_2=(\log T)^{1/2},T_3=(\log T)^{1+\gamma},\ T_\ell=d\log(KT^2)\cdot2^{\ell-3}\text{ for }\ell\ge4\},$$
  and all other parameters remain the same as in Theorem 5.4. Then Algorithm 1 satisfies
  $R_T=O(\sqrt{dT}\cdot\log(KT))=\tilde O(\sqrt{dT})$, and
  $R_T=O((\log T)^{1+\gamma}+d\log(KT)/\Delta_{\min})$ with at most $O(\log T)$ batches and in
  expectation $O(\log(1/\Delta_{\min}))$ batches. Furthermore, the regret of Algorithm 1 satisfies
  $\limsup_{T\to\infty}R_T/\log T\le c^*$ with 3 batches in expectation."
- Remark 5.6 (summary): for $T$ large the stopping rule (4.2) holds after batch 2 with probability
  at least $1-2/(\log T)^2$, the while loop is skipped, and the asymptotics do not depend on the
  later exploration rates.

### Algorithm 1, E$^4$ (§4, pp. 4–5) — summary

Batch 1: D-optimal design exploration $f(\mathbf x,\mathcal A,T_1)$ (Definition 4.1:
$f(\mathbf x,\mathcal A,M)=\lceil2\pi^*_{\mathbf x}g(\pi^*)M/d\rceil$, $\pi^*$ the minimiser (4.1) of
$\max_{\mathbf x\in\mathcal A}\|\mathbf x\|^2_{\mathbf H_\pi^{-1}}$); least squares (3.2); the allocation
$\mathbf w$ of Definition 4.3 (the program (3.1) at the estimates, with $\hat\Delta_{\mathbf x}-4\epsilon$,
$\epsilon=1/\log\log T$, and $w_{\hat{\mathbf x}^*}\le(\log T)^\gamma/\alpha$). Batch 2: D-optimal
exploration with $T_2$ plus $n_{\mathbf x}=\min\{w_{\mathbf x}\alpha\log T,(\log T)^{1+\gamma}\}$ pulls of
each arm, re-estimation on this batch only, then "Chernoff's stopping rule" (4.2):
$\{Z(b_2)\ge\beta(b_2,1/T)$ and $\sum_{s=1}^{b_2}\mathbf x_s\mathbf x_s^\top\ge c\mathbf I_d\}$, with
$Z(b_2)=\min_{\mathbf x\ne\hat{\mathbf x}^*}\hat\Delta^2_{\mathbf x}/(2\|\mathbf x-\hat{\mathbf x}^*\|^2_{\mathbf H^{-1}_{b_2}})$ (4.3) and
$\beta(t,\delta)=(1+1/\log\log T)\log((t\log\log T)^{d/2}/\delta)$ (4.4); if it holds, commit to
$\hat{\mathbf x}^*$. Batches $\ell\ge3$: phased elimination with D-optimal design (margin
$2\varepsilon_\ell$). Each estimation stage uses only the data of its own batch.

## Techniques

- Chernoff's stopping rule from best-arm identification ("inspired from best arm identification
  problems (Garivier & Kaufmann, 2016; ...)", p. 5), used once, at the end of batch 2, as the
  explore/exploit test.
- Allocation (3.1) solved at estimates with shrunk gaps $\hat\Delta_{\mathbf x}-4\epsilon$ (Definition
  4.3; Remark 4.4 calls it novel; its convergence to (3.1) is Lemma C.6, not read).
- D-optimal design exploration (Lattimore & Szepesvári 2020, Frank–Wolfe, Remark 4.2).

## Where Incognita uses it

`papers/P012-finite-classes-linear-factor/` (revision of 2026-12-21): batched asymptotic optimality
with a learner-chosen grid, [RJX24, Definition 5.1, Theorems 5.2 and 5.4].
