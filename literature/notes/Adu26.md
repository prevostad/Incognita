# Adu26: Continuous time asymptotic representations for adaptive experiments

| | |
|---|---|
| Work | K. Adusumilli, *Continuous time asymptotic representations for adaptive experiments*, arXiv preprint (econ.EM), 2026 |
| Identifiers | arXiv 2601.00739 (v1 2 Jan 2026, v2 24 Feb 2026, v3 8 Aug 2026, v4 22 Dec 2026); DOI 10.48550/arXiv.2601.00739 |
| Read | arXiv v3 PDF, text layer: §1.1, §2 to §3.3, §4.3, §5. arXiv v1 PDF, text search: the statements below are already there (Definition 1, Lemma 1, Theorems 1 and 3, the sentence on any fixed $K$). Not read: the proofs (App. A), §6, v4 |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

Numbering of v3. Two treatments $a\in\{0,1\}$, horizon $n$, $t=j/n$; $q_{n,a}(t)$ is the share of the observations given to $a$ up to
time $t$, $x_{n,a}(t)=z_{n,a}(q_{n,a}(t))$ the score process, $P_{n,h}$ the local alternatives at scale $n^{-1/2}$. The limit signals are
$z_a(q)=I_a^{1/2}h^{(a)}q+W_a(q)$, with independent $d$-dimensional Wiener processes $W_a$ (2.1).

- **Any fixed $K$, asserted (§2.2).** "we focus on the case $K=2$, though our results extend to any fixed $K$". No proof for $K\ge3$ in the
  parts read.
- **Assumption 1.** The class $\{P^{(a)}_\theta\}$ is quadratic mean differentiable around $\theta_0^{(a)}$ for each $a$, with an invertible
  information matrix.
- **Definition 1 (allocation process), verbatim.** "Let $(z_1(\cdot),z_0(\cdot),U)$ represent a collection of independent stochastic
  processes and random variables defined on a common probability space $(\Omega,\mathcal F,\mathbb P)$, where $\{z_a(\cdot)\}_a$ are defined as
  in (2.1) and $U$ is an exogenous Uniform$[0,1]$ random variable. A collection of non-negative stochastic processes, $\{q_a(\cdot)\}_a$,
  indexed by $t\in[0,1]$, is termed an allocation process if: (i) With probability 1, $q_1(t)+q_0(t)=t$ $\forall t$; (ii) Each $q_a(\cdot)$ is
  almost surely non-decreasing; and (iii) For any $\gamma_1,\gamma_0,t\in[0,1]$ such that $\gamma_1+\gamma_0\ge t$, the event
  $\{q_1(t)\le\gamma_1,q_0(t)\le\gamma_0\}$ is measurable with respect to $\mathcal G_{\gamma_1,\gamma_0}$, the augmented version of the
  filtration $\mathcal F^{(1)}_{\gamma_1}\vee\mathcal F^{(0)}_{\gamma_0}\vee\sigma(U)$."
- **Lemma 1, verbatim.** "Under $h=(0,0)$, the processes $x_1(\cdot),x_0(\cdot)$ are $\mathcal I_t$-martingales with quadratic variations
  $q_1(t)I_d,q_0(t)I_d$, where $I_d$ is the $d$-dimensional identity matrix." Here $x_a(t)=z_a(q_a(t))$ and
  $\mathcal I_t=\mathcal G_{q_1(t),q_0(t)}$.
- **Theorem 1, verbatim.** "Suppose Assumption 1 holds. Let $\{x_{n,a}(\cdot),q_{n,a}(\cdot)\}_a$ be any sequence of score and allocation
  processes induced by a sequence of policies $\{\pi_{n,j}\}_j$ in the actual experiment. Then, there exists a further subsequence,
  $\{n_k\}_{k=1}^\infty$, and a random collection $\{z_a(\cdot),q_a(\cdot),U\}_a$ defined on a probability space $(\Omega,\mathcal F,\mathbb P)$
  such that: (i) $\{z_a(\cdot)\}_a$ are independent standard $d$-dimensional Wiener processes and $U\sim$ Uniform$[0,1]$ is independent of
  $\{z_a(\cdot)\}_a$; (ii) $\{q_a(\cdot)\}_a$ is an allocation process in the sense of Definition 1; (iii)
  $\{x_{n_k,a}(\cdot),q_{n_k,a}(\cdot)\}_a\xrightarrow[P_{n,0}]{d}\{x_a(\cdot),q_a(\cdot)\}_a$, where $x_a(t):=z_a(q_a(t))$; and (iv)
  $\{q_a(\cdot)\}_a$ is almost surely Lipschitz continuous, with a Lipschitz constant of 1."
- **Assumption 2.** $\{x_{n,a}(\cdot),q_{n,a}(\cdot)\}_a$ has a weak limit under $P_{n,0}$. When it fails, the paper says to extract
  convergent subsequences.
- **Corollary 1.** Under Assumptions 1–2, the same convergence under $P_{n,h}$, with the drift $I_a^{1/2}h^{(a)}$ in $z_a$; the allocation
  process, as a function of $(U,z)$, is the same for every $h$.
- **Assumption 3.** The mean rewards satisfy $\sqrt n\,\mu_{n,a}(h)=\dot\mu_a^\intercal h+\delta_n|h|^2$ for every $h$, with $\delta_n\to0$.
- **Theorem 3, verbatim.** "Suppose Assumptions 1-3 hold. Then, for any sequence of policies $\{\pi_{n,j}\}_j$ inducing the regret function
  $W_n(h)$, there exists a limit experiment $\{x_a(\cdot),q_a(\cdot)\}_a$ with regret function $W(h)$ such that $W_n(h)\to W(h)$ for each $h$."
  $W_n$ is the in-sample (cumulative) regret divided by $\sqrt n$, and
  $W(h)=\max_a\dot\mu_a^\intercal h-\sum_a\dot\mu_a^\intercal h\,\mathbb E_h[q_a(1)]$.

Not in the parts read: a minimax theorem, compactness or convexity of the set of allocation processes, attainment of a minimax value, a
rate, uniformity over the policies, a numerical constant. For the optimal Bayes and minimax risks, §5 refers to the earlier work of the
same author ([Adu25] here).

## Techniques

Tightness of the partial-sum processes and of the allocation processes (1-Lipschitz up to $1/n$); stable convergence to keep the
adaptedness of the limit allocation (stated in the sketch after Theorem 1); change of measure in the manner of Le Cam's third lemma
(Corollary 1). §1.1 relates the result to Le Cam's work on stopping times.

## Where Incognita uses it

`catalogue/attribution/P001.md`: limit policies (`def:limit`, `lem:g-compact`) and the qualitative lower bound of `thm:main`. The paper
P001 does not cite it (version 7).
