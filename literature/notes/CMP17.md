# CMP17: Minimal exploration in structured stochastic bandits

| | |
|---|---|
| Work | R. Combes, S. Magureanu, A. Proutiere, *Minimal Exploration in Structured Stochastic Bandits*, Advances in Neural Information Processing Systems 30 (NIPS 2017) (see `bibliography.json`; the venue was not on the pages read) |
| Identifiers | arXiv:1711.00400 (v1, "1 Nov 2017" in the margin of p. 1) |
| Read | arXiv:1711.00400v1 PDF, page images of pp. 2–7: §1 (model, regret, contributions), §2, §3 (the six examples), §4 (Assumption 1, Theorem 1 with (1)–(4), the examples after it), §5 (empirical averages, Algorithm 1 OSSB, Assumptions 2–6, Theorem 2), §6 (Lemma 1 and the finite-time bound); text layer of p. 1 (title, authors). On 2026-12-24: App. A and B.1, text layer. On 2026-12-27: end of §6 and App. B.3, text layer. On 2027-01-01: App. B.2, text layer. Not read: §7 |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading (roadmap draft and P002, 2026-11-14) is recorded in `index.md` |

## Results

### Model (§1, p. 2), verbatim extracts

"In each round, the decision maker selects an arm from a finite set $\mathcal X$. Each arm $x\in\mathcal X$ has an
unknown parameter $\theta(x)\in\mathbb R$, and when this arm is chosen in round $t$, the decision maker observes a
real-valued random variable $Y(x,t)$ with expectation $\theta(x)$ and distribution $\nu(\theta(x))$. The observations
$(Y(x,t))_{x\in\mathcal X,t\ge1}$ are independent across arms and rounds. If $x$ is chosen, she also receives an unobserved
and deterministic reward $\mu(x,\theta)$, where $\theta=(\theta(x))_{x\in\mathcal X}$. The parameter $\theta$ lies in a compact set $\Theta$ that
encodes the structural properties of the problem. The set $\Theta$, the class of distributions $\nu$, and the
mapping $(x,\theta)\mapsto\mu(x,\theta)$ encode the structure of the problem, are known to the decision maker, whereas
$\theta$ is initially unknown." Regret $R^\pi(T,\theta)=T\max_{x\in\mathcal X}\mu(x,\theta)-\sum_{t=1}^T\mathbb E(\mu(x(t),\theta))$.

### §4 Regret lower bound (p. 4), verbatim

- Uniformly good: "$\pi\in\Pi$ is uniformly good if $R^\pi(T,\theta)=o(T^a)$ when $T\to\infty$ for all $a>0$ and all $\theta\in\Theta$."
  $x^\star(\theta)$ the optimal arm, $\mu^\star(\theta)=\mu(x^\star(\theta),\theta)$, "$D(\theta,\lambda,x)$ the Kullback-Leibler divergence between
  distributions $\nu(\theta(x))$ and $\nu(\lambda(x))$".
- "**Assumption 1** The optimal arm $x^\star(\theta)$ is unique."
- "**Theorem 1** Let $\pi\in\Pi$ be a uniformly good algorithm. For any $\theta\in\Theta$, we have:
  $\liminf_{T\to\infty}\frac{R^\pi(T,\theta)}{\ln T}\ge C(\theta)$, (1) where $C(\theta)$ is the value of the optimization problem:
  $\text{minimize}_{\eta(x)\ge0,\,x\in\mathcal X}\ \sum_{x\in\mathcal X}\eta(x)(\mu^\star(\theta)-\mu(x,\theta))$ (2)
  $\text{subject to}\ \sum_{x\in\mathcal X}\eta(x)D(\theta,\lambda,x)\ge1,\ \forall\lambda\in\Lambda(\theta)$, (3) where
  $\Lambda(\theta)=\{\lambda\in\Theta:D(\theta,\lambda,x^\star(\theta))=0,\ x^\star(\theta)\ne x^\star(\lambda)\}$. (4)"
  **The alternatives $\lambda$ keep the law of the optimal arm** ($D(\theta,\lambda,x^\star(\theta))=0$). "The proof of Theorem 1 is
  presented in appendix, and leverages techniques used in the context of controlled Markov chains (21)."
- p. 5: "the solutions of (2)-(3) for classical MAB is $c(x,\theta)=1/d(\theta(x),\theta(x^\star))$"; reductions for linear,
  Lipschitz (Bernoulli rewards), dueling and unimodal bandits.

### §5 OSSB (pp. 5–7)

- **Algorithm 1 OSSB($\varepsilon,\gamma$), p. 6.** At round $t$, with the empirical averages $m(t)$, compute the solution
  $(c(x,m(t)))_{x\in\mathcal X}$ of (2)–(3); "if $N(x,t)\ge c(x,m(t))(1+\gamma)\ln t$, $\forall x$ then" exploitation
  ($x(t)\leftarrow x^\star(m(t))$); otherwise $s(t)\leftarrow s(t-1)+1$, $\overline X(t)\leftarrow\arg\min_x\frac{N(x,t)}{c(x,m(t))}$, $\underline X(t)\leftarrow\arg\min_xN(x,t)$, and
  "if $N(\underline X(t),t)\le\varepsilon s(t)$" estimation ($x(t)\leftarrow\underline X(t)$), else exploration ($x(t)\leftarrow\overline X(t)$).
- Assumptions (pp. 6–7): "**Assumption 2** (Bernoulli observations) $\theta(x)\in[0,1]$ and $\nu(\theta(x))=Ber(\theta(x))$ for all
  $x\in\mathcal X$." "**Assumption 3** (Gaussian observations) $\theta(x)\in\mathbb R$ and $\nu(\theta(x))=\mathcal N(\theta(x),1)$ for all $x\in\mathcal X$."
  "**Assumption 4** For all $x$, the mapping $(\theta,\lambda)\mapsto D(x,\theta,\lambda)$ is continuous at all points where it is not
  infinite." "**Assumption 5** For all $x$, the mapping $\theta\to\mu(x,\theta)$ is continuous." "**Assumption 6** The solution to
  problem (2)-(3) is unique."
- "**Theorem 2** If Assumptions 1, 4, 5 and 6 hold and either Assumption 2 or 3 holds, then under the
  algorithm $\pi=$OSSB$(\varepsilon,\gamma)$ with $\varepsilon<\frac1{|\mathcal X|}$ we have: $\limsup_{T\to\infty}\frac{R^\pi(T)}{\ln T}\le C(\theta)F(\varepsilon,\gamma,\theta)$, with $F$ a function
  such that for all $\theta$, we have $F(\varepsilon,\gamma,\theta)\to1$ as $\varepsilon\to0$ and $\gamma\to0$."
- "**Lemma 1** The optimal value of (2)-(3), $\theta\mapsto C(\theta)$ is continuous. If (2)-(3) admits a unique solution
  $c(\theta)=(c(x,\theta))_{x\in\mathcal X}$ at $\theta$, then $\theta\mapsto c(\theta)$ is continuous at $\theta$." (§6, p. 7.)

- **Explicit bound for fixed parameters** (end of §6 and last display of App. B.3; read on 2026-12-27 by Claude Opus 5.6 (revise, P018)): for every
  $\kappa>0$, $\limsup_{T\to\infty}\frac{R^\pi(T)}{\ln T}\le(C(\theta)(1+\kappa)+2\varepsilon\psi(\theta))(1+\gamma)$, hence
  $(C(\theta)+2\varepsilon\psi(\theta))(1+\gamma)$, with $\psi(\theta)=|\mathcal X|\,\Vert c(\theta)\Vert_\infty\sum_x(\mu^\star(\theta)-\mu(x,\theta))$. So the constant is attained up to
  a factor for fixed $\varepsilon,\gamma$, and exactly only in the limit $\varepsilon,\gamma\to0$.

### A reader's remark on Lemma 1 (not in the source)

By Claude Opus 5.6 (bibliographer), 2027-01-01, for the attribution audit of P018. Not reviewed by anyone else.

- **The first sentence of Lemma 1 is false as printed**, even if the best arm is unique at every parameter of $\Theta$. Take two Bernoulli arms and
  $\Theta=\{(s,0.3):s\in[0.4,0.6]\}\cup\{(0.5,0.9)\}$, which is compact; Assumptions 1, 2, 4 and 5 hold. At $\theta=(s,0.3)$ the best arm is the first. If $s\ne0.5$, no
  parameter keeps its law and changes the best arm, so $\Lambda(\theta)=\emptyset$ and $C(\theta)=0$. At $s=0.5$, $\Lambda(\theta)=\{(0.5,0.9)\}$ and
  $C(\theta)=0.2/\mathrm{kl}(0.3,0.9)\approx0.194$.
- **The step that fails** (App. B.2): the coordinate of the best arm is set to $c'(x^\star)=\infty$, to replace $\Lambda(\theta)$ by the larger set $\Lambda'(\theta)$ of all the
  parameters with another best arm. With an infinite coordinate the later passages to the limit meet $0\cdot\infty$: here
  $D(\theta_k,\lambda,x^\star)>0$ for each $k$ and tends to $0$.
- **Assumption 1 and P018.** "The optimal arm $x^\star(\theta)$ is unique" is used here for every $\theta\in\Theta$ (proof in App. B.2). The model of `prop:frontier` of P018 has ties
  at the parameters $\tau_s$, so Theorem 2 does not apply to it. If Assumption 1 were read at the true parameter only, Theorem 2 with $C(\theta)=0$ would contradict
  `prop:frontier`(ii).
- **Consequence for Theorem 2**: its proof rests on Lemma 1. We did not look for a counterexample to Theorem 2 under Assumption 1 on all of $\Theta$.

## Techniques

Lower bound by the constraints of all confusing alternatives (semi-infinite linear program (2)–(4)),
proof through controlled Markov chains (21) (App. A, below). OSSB: certainty equivalence on the
empirical parameter, with forced estimation of the least played arm (counter $s(t)$); finite-time
analysis by continuity of the solution of (2)–(3) in the parameter (Lemma 1, a Berge-type argument
without compactness of the feasible set) and a deviation inequality (§6).

Appendices A and B.1 (read on 2026-12-24 by Claude Opus 5.6 (bibliographer), text layer of the arXiv v1 PDF):

- App. A proves Theorem 1 by applying Theorem 1 of its reference (21), Graves and Lai (1997), to constant control laws;
  it has no argument of its own for the infinitely many constraints. (It prints the conclusion with $\le$, a misprint for the
  $\ge$ of Theorem 1.)
- App. B.1, "**Lemma 2** (32) Consider either Assumption 2 or 3. Then there exists a function $G$ such that:
  $\sum_{t\ge1}\mathbb P\big[\sum_{x\in\mathcal X}N(x,t)D(m(t),\theta,x)\ge(1+\gamma)\ln t\big]\le G(\gamma,|\mathcal X|)$." Its divergence is the full one, not
  a one-sided one; the source credits the lemma to its reference (32), MCP14, and gives no proof.

## Where Incognita uses it

- `catalogue/attribution/P012.md`: App. A and Lemma 2 of App. B.1.

- `papers/P000-hy-unknown-imposed-grid/`: Section 4 and Theorem 1 (the structured setting of its remark
  on structured bandits), OSSB (Section 5, Algorithm 1) in the techniques table ("an arm is explored
  while its count is below $c(1+\gamma)\log t$", which matches the exploitation test of Algorithm 1).
- `papers/P002-transfer-drift-between-laws/`: related work (OSSB, Section 5; structured bandits).
- `papers/P007-stochastic-setting/`: the Graves–Lai constant and its constraint set (Theorem 1:
  alternatives that keep the law of the optimal arm, (4)), and Section 4 (the classical case
  $c(x,\theta)=1/d(\theta(x),\theta(x^\star))$).

- `papers/P018-structured-prior-data/`: Theorem 1 (the programme without prior data), Theorem 2 (unique allocation, constant up to a factor) in the
  comparison and `tab:comparison`; Algorithm 1 as a baseline; the explicit bound for fixed parameters, compared with `prop:fixed`.
- `catalogue/attribution/P018.md`: the remark on Lemma 1 above.
- `papers/P018-structured-prior-data/`, version 2 (2027-01-01): adds the hypothesis that the best arm is unique at every parameter (Assumption 1, as the proof in App. B.2 uses it).
