# JXSXG21: MOTS: Minimax optimal Thompson sampling

| | |
|---|---|
| Work | T. Jin, P. Xu, J. Shi, X. Xiao, Q. Gu, *MOTS: Minimax Optimal Thompson Sampling*, Proceedings of the 38th International Conference on Machine Learning, PMLR 139:5074–5083, 2021 |
| Identifiers | arXiv:2003.01803 (v1 3 Mar 2020, v2 22 Jun 2020, v3 1 Oct 2020); proceedings.mlr.press/v139/jin21d.html |
| Read | arXiv:2003.01803v3 PDF: page images of pp. 5–7 (§3.2 with (2)–(4), §4.1 Theorems 1–3 with (5)–(7) and the comments after them, Remark 1, §4.2 Algorithm 2, (8), Theorem 4 with (9), Remark 2) and p. 13 (§7); text layer of pp. 1–4 (abstract, §1 with (1) and the notation, Table 1, §2, Algorithm 1, §3.1) and pp. 8–10 (§5 up to the decomposition of the proof of Theorem 1: Lemmas 1–5 and (16)). PMLR PDF: page image of p. 4 (end of §3.3, §4.1, Theorems 1–3, Remark 2), text layer of the headings and numbered results. Not read: the proofs (rest of §5, Appendix), §6 (experiments) except its last paragraph |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Statements marked "verbatim" are copied from the page images of arXiv v3 (the numbering cited by
`roadmaps/StochasticBandits`), formulas transcribed in LaTeX with the source's symbols; the rest is
summarised. **Numbering of the two versions.** §3.1–3.2, §4, (1)–(9), Theorems 1–4, Algorithms 1–2,
Lemmas 1–5 and §7 carry the same numbers in arXiv v3 and in PMLR. The remarks differ: PMLR has a
Remark 1 in §3.2 (on the dependence of (2) on the horizon $T$, with an anytime variant) that v3 does
not have, so v3's Remark 1 (after Theorem 1) is PMLR's Remark 2 and v3's Remark 2 (after Theorem 4)
is PMLR's Remark 3. PMLR also has a §3.3 that v3 does not. In Theorem 3, v3 writes "$m\ge 2$ is an arbitrary integer independent of $T$",
PMLR "$m\in O_T(1)$ is an arbitrary integer independent of $T$"; (7) is the same in both.

## Results

### Setting and notation (§1, pp. 1–2; text layer)

- $K$ arms, horizon $T$; at each step $t$ the agent plays $A_t\in\{1,\dots,K\}$ from the past
  observations and observes a reward $r_t$ "independently generated from a 1-subGaussian
  distribution with mean value $\mu_{A_t}$". Regret (1): $R_\mu(T)=T\cdot\max_{i\in\{1,\dots,K\}}\mu_i
  -\mathbb E_\mu\big[\sum_{t=1}^T r_t\big]$.
- 1-subGaussian: $\mathbb E_X[\exp(\lambda X-\lambda\mathbb E_X[X])]\le\exp(\lambda^2/2)$ for all
  $\lambda\in\mathbb R$. $\log^+(x)=\max\{0,\log x\}$; $[K]=\{1,\dots,K\}$; without loss of
  generality $\mu_1=\max_{i\in[K]}\mu_i$; $\Delta_i:=\mu_1-\mu_i$; $T_i(t)$ the number of plays of arm
  $i$ up to step $t$ and $\hat\mu_i(t)$ its average reward up to time $t$.

### MOTS (Algorithm 1 and §3.2, pp. 4–5)

- **Algorithm 1** (summary): play each arm once and set $T_i(K+1)=1$; for $t=K+1,\dots,T$, sample
  $\theta_i(t)$ independently from $D_i(t)$ for every $i$, play $A_t=\arg\max_{i\in[K]}\theta_i(t)$,
  and update $\hat\mu_i$ and $T_i$ of the arm played.
- **(2), verbatim.** "for all arm $i\in[K]$, we define a *confidence range* $(-\infty,\tau_i(t))$, where
  $$\tau_i(t)=\widehat\mu_i(t)+\sqrt{\frac{\alpha}{T_i(t)}\log^+\Big(\frac{T}{KT_i(t)}\Big)},\qquad(2)$$
  $\log^+(x)=\max\{0,\log x\}$, and $\alpha>0$ is a constant. Given $\tau_i(t)$, we first sample an
  instance $\widetilde\theta_i(t)$ from Gaussian distribution $\mathcal N(\widehat\mu_i(t),1/(\rho T_i(t)))$,
  where $\rho\in(1/2,1)$ is a tuning parameter"; then
  $$\theta_i(t)=\min\big\{\widetilde\theta_i(t),\ \tau_i(t)\big\}.\qquad(3)$$
- **(4)** is the density of this clipped Gaussian law: the Gaussian density
  $\varphi(x\mid\widehat\mu_i(t),\frac1{\rho T_i(t)})$ for $x<\tau_i(t)$, an atom of mass
  $1-\Phi(\tau_i(t)\mid\widehat\mu_i(t),\frac1{\rho T_i(t)})$ at $\tau_i(t)$ (written with a Dirac delta), and
  $0$ above $\tau_i(t)$.

### Regret of MOTS (§4.1, pp. 5–6)

- **Theorem 1 (Minimax Optimality of MOTS), verbatim.** "Assume that the reward of arm $i\in[K]$ is
  1-subGaussian with mean $\mu_i$. For any fixed $\rho\in(1/2,1)$ and $\alpha\ge4$, the regret of
  Algorithm 1 satisfies
  $$R_\mu(T)=O\Big(\sqrt{KT}+\sum_{i=2}^K\Delta_i\Big).\qquad(5)$$"
- **Theorem 2, verbatim.** "Under the same conditions in Theorem 1, the regret $R_\mu(T)$ of
  Algorithm 1 satisfies
  $$\lim_{T\to\infty}\frac{R_\mu(T)}{\log(T)}=\sum_{i:\Delta_i>0}\frac{2}{\rho\Delta_i}.\qquad(6)$$"
  The comment after it compares with the Gaussian lower bound $\sum_{i:\Delta_i>0}2/\Delta_i$, which it
  attributes to Lai and Robbins (1985): MOTS matches it "up to a multiplicative factor $1/\rho$".
- **Theorem 3, verbatim.** "Assume the reward of each arm $i$ is 1-subGaussian with mean $\mu_i$,
  $i\in[K]$. In Algorithm 1, if we choose $\alpha\ge4$ and $\rho=1-(\mathrm{ilog}^{(m)}(T)/40)^{-1/2}$,
  then the regret of MOTS satisfies
  $$R_\mu(T)=O\Big(\sqrt{KT}\,\mathrm{ilog}^{(m-1)}(T)+\sum_{i=2}^K\Delta_i\Big),\quad\text{and}\quad
  \lim_{T\to\infty}\frac{R_\mu(T)}{\log(T)}=\sum_{i:\Delta_i>0}\frac{2}{\Delta_i},\qquad(7)$$
  where $m\ge2$ is an arbitrary integer independent of $T$ and $\mathrm{ilog}^{(m)}(T)$ is the result
  of iteratively applying the logarithm function on $T$ for $m$ times, i.e.,
  $\mathrm{ilog}^{(m)}(x)=\max\{\log(\mathrm{ilog}^{(m-1)}(x)),e\}$ and $\mathrm{ilog}^{(0)}(a)=a$."
  In (7), the factor $\mathrm{ilog}^{(m-1)}(T)$ multiplies $\sqrt{KT}$; it is not under the square
  root (page images of arXiv v3, p. 6, and of PMLR, p. 4). The comment after it: MOTS then forgoes
  minimax optimality "by up to a factor of $O(\mathrm{ilog}^{(m-1)}(T))$" (for $m=4$, $\log\log\log T$).
  It also argues that the Gaussian lower bound is valid for the 1-subGaussian class, so MOTS is
  asymptotically optimal there.
- **Remark 1** (PMLR Remark 2), summary: it compares MOTS with TS with Beta priors (gain
  $O(\sqrt{\log T})$) and with Gaussian priors (gain $O(\sqrt{\log K})$) of Agrawal and Goyal (2017).

### MOTS-$\mathcal J$ (§4.2, p. 7)

- **Algorithm 2** (summary): identical to Algorithm 1, except that $\widetilde\theta_i(t)$ is sampled from
  $\mathcal J(\widehat\mu_i(t),1/T_i(t))$ and $\theta_i(t)=\min\{\widetilde\theta_i(t),\tau_i(t)\}$ with
  $\tau_i(t)$ of (2) (no $\rho$).
- **(8), verbatim.** "The distribution $\mathcal J(\mu,\sigma^2)$ has the following PDF:
  $$\phi_{\mathcal J}(x)=\frac1{2\sigma^2}\cdot|x-\mu|\cdot\exp\Big[-\frac12\Big(\frac{x-\mu}{\sigma}\Big)^2\Big].\qquad(8)$$
  Note that $\mathcal J$ is a Rayleigh distribution if it is restricted to $x\ge0$."
- **Theorem 4, verbatim.** "Assume that the reward of each arm $i$ follows a Gaussian distribution
  $\mathcal N(\mu_i,1)$, and that $\alpha\ge2$ in (2). The regret of MOTS-$\mathcal J$ satisfies
  $$R_\mu(T)=O\Big(\sqrt{KT}+\sum_{i=2}^K\Delta_i\Big),\quad\text{and}\quad\lim_{T\to\infty}\frac{R_\mu(T)}{\log(T)}=\sum_{i:\Delta_i>0}\frac2{\Delta_i}.\qquad(9)$$"
- **Remark 2** (PMLR Remark 3), summary: the authors' claim that MOTS-$\mathcal J$ is the first
  Thompson-sampling-type algorithm with both optimalities; the clipping threshold (2) resembles the
  MOSS index, and MOTS-$\mathcal J$ needs only $\alpha\ge2$.

### Lemmas of §5 (pp. 8–9; text layer, statements not copied)

- Lemma 1 is quoted from [LS, Lemma 9.3] (a maximal inequality for the MOSS index, $\alpha\ge4$,
  bound $15K/(T\Delta^2)$, (10)); Lemma 2 is a sum-of-tail bound (11); Lemma 3 is quoted from
  [LS, Theorem 36.2] (to be checked) (the decomposition (12)–(13) of $\mathbb E[T_i(T)]$ for Thompson-type algorithms,
  first proved by Agrawal and Goyal (2017), as the source says); Lemma 4 bounds
  $\mathbb E[\sum_s(1/G'_{1s}(\epsilon)-1)]$ by $c/\epsilon^2$ when $\rho\in(1/2,1)$, (14); Lemma 5 shows
  that with $\rho=1$ the decomposition (12) only gives $\Omega(\sqrt{KT\log T})$, (15).

### Open question (§7, p. 13)

- The authors observe in their experiments that MOTS is never worse than MOTS-$\mathcal J$, and call
  it "an interesting future direction" to investigate whether MOTS with clipped Gaussian distributions
  can also achieve both minimax and asymptotic optimality.

## Techniques

- **Clipping the posterior sample at a MOSS-type index** ((2)–(3), §3.2): the threshold $\tau_i(t)$ is
  the MOSS index (the source credits Audibert and Bubeck (2009) for it, Remark 2); clipping prevents
  overestimation of suboptimal arms (PMLR §3.3, "Overestimation and underestimation in Thompson
  sampling", which arXiv v3 does not have; only its end, on PMLR p. 4, was read).
- **Inflated posterior variance** $1/(\rho T_i(t))$ with $\rho<1$ (Lemmas 4–5): makes the term
  $\mathbb E[\sum_s(1/G_{1s}-1)]$ of the Thompson decomposition of order $1/\epsilon^2$ without a
  $\log$ factor.
- **Decomposition of the pulls of Thompson-type algorithms** (Lemma 3 = [LS, Theorem 36.2] (to be checked), from
  Agrawal and Goyal (2017)), combined with the MOSS-type proof through
  $\Delta=\mu_1-\min_{s}(\widehat\mu_{1s}+\sqrt{(\alpha/s)\log^+(T/(sK))})$, (16).
- **A Rayleigh-type sampling law** (8) for MOTS-$\mathcal J$, which removes the need for $\rho<1$ for
  Gaussian rewards (Theorem 4).

## Where Incognita uses it

- `roadmaps/StochasticBandits/KNOWN.md`: K23 (Theorems 1–4), K52 ((2)–(4), (8), Algorithm 2), K69
  (§7); `roadmaps/StochasticBandits/ROADMAP.md`: direction D6 (Theorem 3, §7).
- Checked against K23, K52, K69 on 2026-12-04 (bibliographer):
  - K52 and K69 agree with the source. In K52, $\mathcal J(\widehat\mu_i(t),1/T_i(t))$ has the density
    $\frac{T_i(t)}2|x-\widehat\mu_i(t)|\exp(-\frac{T_i(t)}2(x-\widehat\mu_i(t))^2)$ by (8), as written.
  - **K23 misstates the first bound of Theorem 3.** It writes
    $R_\mu(T)=O(\sqrt{KT\,\mathrm{ilog}^{(m-1)}(T)}+\sum_i\Delta_i)$, but (7) is
    $O(\sqrt{KT}\,\mathrm{ilog}^{(m-1)}(T)+\sum_{i=2}^K\Delta_i)$, with the factor outside the square root.
    Table 1 ("minimax ratio" $\mathrm{ilog}^{(m-1)}(T)$) and the comment after the theorem agree with
    (7). K23 thus credits the source with a stronger bound than it proves.
  - For Theorem 2, K23's "up to the factor $1/\rho$" is right; the display (6) is the equality
    $\lim_T R_\mu(T)/\log T=\sum_{i:\Delta_i>0}2/(\rho\Delta_i)$.
