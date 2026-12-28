# Hon19: A note on KL-UCB+ policy for the stochastic bandit

| | |
|---|---|
| Work | J. Honda, *A Note on KL-UCB+ Policy for the Stochastic Bandit*, arXiv preprint, 2019 |
| Identifiers | arXiv 1903.07839 |
| Read | arXiv:1903.07839v2 (20 Mar 2019), page images of pp. 1–3: abstract, §1, §2 with Algorithm 1 and the index $\overline\mu_i(t)$, §3: Theorem 1 with (1), Remarks 1–2 with (2), the start of the proof with (3). Not read in this session: pp. 4–6 (the rest of the proof, references); the whole was read on 2026-11-30 (see `index.md`) |
| Read later | arXiv v2 PDF, text layer: Remark 3 (p. 5); Claude Opus 5.6 (revise, P004), 2026-12-28 |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Theorem 1, Remarks 1–2 and the index are copied verbatim from the page images.

## Results

### Setting and the policy (§2, p. 2)

Bernoulli rewards $\mathrm{Ber}(\mu_i)$, $K$ arms, $\mathrm{regret}(T)=\sum_{t=1}^T(\mu^*-\mu_{i(t)})$, $d(x,y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$, $N_i(t)$ the
number of pulls of arm $i$ before round $t$, $\hat\mu_i(t)$ its empirical mean. KL-UCB($\alpha$), $\alpha\ge0$: pull each arm once, then
$i(t)=\operatorname{argmax}_{i\in[K]}\overline\mu_i(t)$ with, verbatim,
"$\overline\mu_i(t)=\sup\Big\{\mu\in[0,1]:d(\hat\mu_i(t),\mu)\le\frac{\log\frac t{(N_i(t))^\alpha}}{N_i(t)}\Big\}$."
"Here $\alpha=0$ corresponds to the KL-UCB policy and $\alpha=1$ corresponds to the KL-UCB+ policy." The horizon $T$ is not used
by the policy (Algorithm 1 loops to $T$).

### Theorem 1 (§3, p. 3), verbatim

"Assume $\mu^*<1$. The expected regret of the KL-UCB($\alpha$) policy is bounded for any $\epsilon\in(0,(\mu^*-\max_{i\ne i^*}\mu_i)/2)$ by
$\mathbb E[\mathrm{regret}(T)]\le\sum_{i\ne i^*}(\mu^*-\mu_i)\Big(n_i+\frac1{2\epsilon^2}\Big)+\mathrm e\Gamma(\alpha+2)\Big(1+\log\frac1{1-\mu^*}\Big)\Big(\frac{\mu^*(1-\mu^*+\epsilon)}{\epsilon^2}\Big)^{\alpha+2}$, (1)
where $\Gamma(\cdot)$ is the gamma function and $n_i=\sup\{x\ge0:x^\alpha\mathrm e^{xd(\mu_i+\epsilon,\mu^*-\epsilon)}\le T\}$."

- **Remark 1, verbatim.** "The proof only uses the fact that the reward is in $[0,1]$ as a property of Bernoulli
  distributions. Thus the same regret bound holds for general distributions on $[0,1]$ like the kl-UCB policy."
- **Remark 2 (p. 3).** $n_i\le\frac{\log T}{d(\mu_i+\epsilon,\mu^*-\epsilon)}$, hence $\limsup_T\mathbb E[\mathrm{regret}(T)]/\log T\le\sum_{i\ne i^*}\frac{\mu^*-\mu_i}{d(\mu_i,\mu^*)}$; with the
  Lambert function, $n_i=\frac\alpha{d(\mu_i+\epsilon,\mu^*-\epsilon)}W_0\Big(\frac{T^{\frac1\alpha}d(\mu_i+\epsilon,\mu^*-\epsilon)}\alpha\Big)$ and, verbatim,
  "$n_i=\frac{\log T-\alpha\log\log T}{d(\mu_i+\epsilon,\mu^*-\epsilon)}+\mathrm O\Big(\frac{\log\log T}{\log T}\Big)$. (2)"
  Then: "We can expect that the same technique combined with (2) can be used to obtain a higher-order bound
  $\limsup_{T\to\infty}\frac{\mathbb E[\mathrm{regret}(T)]-\sum_{i\ne i^*}\frac{(\mu^*-\mu_i)\log T}{d(\mu_i,\mu^*)}}{\log\log T}<0$ for the KL-UCB($\alpha$) policy with $\alpha>0$, although it makes
  the analysis much longer." Not proved in the note.

- **Remark 3 (p. 5, after the proof), summary and last sentence verbatim** (text layer, 2026-12-28). The proof uses two properties of
  Bernoulli laws that fail in most models. "In fact, for the case of normal distributions with unknown means and variances, we can
  show by evaluating a term similar to (5) that the (original form of) KL-UCB policy [4] and Thompson sampling with Jeffreys prior
  [12] incur polynomial regret." Its [4] is CHK18. No proof is given.

## Techniques

- Regret decomposition (3) into pulls of a suboptimal arm while the best index is at least $\mu^*-\epsilon$ (A) and rounds where it
  is below (B). §1: the analysis of DMED and IMED (its references [3], [7]; the reference list, p. 6, was not read in
  this session) reduces the regret to "the expected waiting-time for the optimal arm to be pulled the next time",
  whereas the typical KL-UCB analysis evaluates "a hitting probability of a boundary"; the note uses the former for
  KL-UCB($\alpha$). p. 3: the derivation of (1) "is essentially the same as [7, Theorem 3] for the IMED policy".

## Where Incognita uses it

`papers/P009-regret-beyond-log/`: related work ([Hon19, Theorem 1 and Remark 2]: the level $\log(t/N^\alpha)$, the term
$-\alpha\log\log T$ in (2) beside a first order optimal only up to the fixed $\epsilon$, and the negative second order stated as
expected, not proved), which agrees with Theorem 1 and Remark 2 above.

`papers/P004-imed-finite-variance/` (version 2, 2026-12-28), `sec:counter`: Remark 3, cited as a statement without a proof.
