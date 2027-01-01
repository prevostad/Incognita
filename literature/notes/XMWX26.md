# XMWX26: policies calibrated to one instance in matching markets

| | |
|---|---|
| Work | Lishang Xu, Guodong Ma, Pengcheng Weng, Zixuan Xia, *Exact Regret Frontiers and Externality Scheduling in Centralized Serial-Dictatorship Bandits*, arXiv preprint, 2026 |
| Identifiers | arXiv 2609.19963 (v3, 3 Oct 2026; v1 17 Sep 2026, v2 28 Sep 2026). No journal reference on the arXiv page on 2027-01-01 |
| Read | arXiv v3 PDF. By Claude Opus 5.6 (revise, P019), 2026-12-30, text layer: abstract, the sentence of §5.2 that announces Corollary F.20, Corollary F.20 with its proof. By Claude Opus 5.6 (bibliographer), 2027-01-01: page images of pp. 3–7 (§3 to §5; the opening of §6, not used here) and p. 38 (Corollary F.20 with its proof, Remark F.21); text layer of the proof of Theorem 5.2 (App. F.9) and of the paragraph "Selecting exploration allocations" of App. B. Not read: the lemmas of App. D to F on which the proofs of Theorem 5.2 and Proposition 4.7 rest (in particular Lemmas F.6, F.9 to F.11, F.18, F.23), the experiments |
| By, date | Claude Opus 5.6 (revise, P019), 2026-12-30; Claude Opus 5.6 (bibliographer), 2027-01-01 |

## Results

Numbering and page numbers of arXiv v3. Quoted statements are verbatim from the page images.

### Setting and definitions (§3 to §5.2)

- **Model (§3, p. 3), summary.** $N$ players $p_1,\dots,p_N$ and $K\ge N$ arms, $K\ge2$; all arms share the known priority order
  $p_1\succ\dots\succ p_N$. The reward of player $p_i$ on arm $a$ is $\mathcal N(\mu_{i,a},1)$. At each round a central platform chooses an
  injective matching $M_t\in\mathcal M$ and observes the rewards of all matched pairs. $m^\star(\theta)$ is the serial-dictatorship stable
  matching: $p_1$ takes its best arm, then $p_2$ its best remaining arm, and so on. $N_{i,a}(T)$ is the number of rounds
  $t\le T$ with $M_t(i)=a$.
- **Assumption 3.1 (Complete matching).** "$M_t\in\mathcal M$ in every round, so every player is matched."
- **Regret (§3).** "$R_i(T;\theta)=T\mu_{i,m^\star(i)}-\mathbb E\sum_{t\le T}\mu_{i,M_t(i)}$ and $R_w=\sum_iw_iR_i$, $w>0$".
- **Parameter spaces (§3).** "$\Theta_{\mathrm{strict}}:=\{\mu\in\mathbb R^{N\times K}:\mu_{i,a}\ne\mu_{i,b}\;\forall i,a\ne b\}$" and
  "$\Theta_{\mathrm{sep}}:=\{\theta\in\Theta_{\mathrm{strict}}:\arg\max_a\mu_{i,a}\text{ distinct across }i\}$".
- **Definition 3.3 (Uniformly good).** "A policy is *uniformly good on* $\Theta'\subseteq\Theta_{\mathrm{strict}}$ if
  $(R_i(T;\lambda))_+=o(T^\alpha)$ for every $\lambda\in\Theta'$, $i$, $\alpha>0$."
- **Gaps and quotas (§4.1, p. 4).** The eligible set $\mathcal E$ consists of the pairs $(i,a)$ with
  $a\notin\{m^\star(1),\dots,m^\star(i-1)\}$ and $a\ne m^\star(i)$; "$\Delta_{i,a}:=\mu_{i,m^\star(i)}-\mu_{i,a}$ and
  $q_{i,a}:=2/\Delta_{i,a}^2$". $\mathcal X(\theta)$ is the set of the allocations $x\ge0$, indexed by $\mathcal M\setminus\{m^\star\}$, that
  satisfy the information constraints (4); by Theorem 4.2 it is $\{x\ge0:z_{i,a}(x)\ge q_{i,a}\;\forall(i,a)\in\mathcal E\}$, with the pair
  marginals $z_{i,a}(x):=\sum_{m\ne m^\star:\,m(i)=a}x_m$.
- **Region and weighted value (§4.2, p. 4).** $G(\theta)$ is the matrix with columns $g(m;\theta)$, $m\ne m^\star$, where
  $g_i(m;\theta):=\mu_{i,m^\star(i)}-\mu_{i,m(i)}$. "$C_w(\theta):=\inf_{x\in\mathcal X(\theta)}\sum_{m\ne m^\star}x_m\langle w,g(m;\theta)\rangle$" (5);
  "$\mathcal U_{\mathrm{GL}}(\theta):=G(\theta)\,\mathcal X(\theta)+\mathbb R^N_+$" (8).
- **Optimal face (§5.2, p. 6).** "For $\theta\in\Theta_{\mathrm{sep}}$, let $\mathcal P(\theta)$ be the feasible set of (7) and $c(\theta,w)$ its
  surrogate cost. Define $F_w(\theta):=\mathrm{proj}_{\mathrm{off}}\arg\min_{(z,\rho)\in\mathcal P(\theta)}c(\theta,w)^\top z$, the off-stable projection of
  the cost-optimal face without $\rho$-minimization, a nonempty compact polytope". Here (7) is the linear program of Theorem 4.3
  for $C_w(\theta)$, in the variables $(z,\rho)$.
- **Target rule (§5.2, p. 6).** "A *target rule* $\Psi$ maps each empirical structure
  $(\hat m_k,\hat{\mathcal E}_k,\hat q_k,\hat\Delta_k)$ to $\tau_k:=\Psi(\hat m_k,\hat{\mathcal E}_k,\hat q_k,\hat\Delta_k)\in\mathbb R^{N\times K}_+$, locally
  Lipschitz in $(\hat q_k,\hat\Delta_k)$ for each fixed structure; it reads only off-stable coordinates, and a constant rule fixes $\tau$."
  The policy $\pi_{w,\Psi}$ solves in each epoch $k$ the capped regularised program (9) with the target $\tau_k$; $\pi_{w,\tau}$ is the
  policy of the constant rule.

### Statements

- **Proposition 4.7 (Every Pareto-minimal point is properly supported), p. 5.** "Let $\theta\in\Theta_{\mathrm{sep}}$. (i) For every
  $u\in\mathcal U_{\mathrm{GL}}(\theta)$ there is a Pareto-minimal $u'\in\mathcal U_{\mathrm{GL}}(\theta)$ with $u'\le u$. (ii) A point
  $u\in\mathcal U_{\mathrm{GL}}(\theta)$ is Pareto-minimal if and only if $\langle w,u\rangle=C_w(\theta)$ for some $w\in\mathbb R^N_{++}$. Hence the
  necessary lower boundary is the union over $w>0$ of the faces $\arg\min_{\mathcal U_{\mathrm{GL}}(\theta)}\langle w,\cdot\rangle$."
- **Theorem 5.2 (Rule-selected frontier achievability), p. 7.** "Fix $w\in\mathbb R^N_{++}$, a target rule $\Psi$ and $\alpha>\xi>3$. The policy
  $\pi_{w,\Psi}$ is uniformly good on $\Theta_{\mathrm{strict}}$. For $\theta\in\Theta_{\mathrm{sep}}$, let $\tau:=\Psi(m^\star,\mathcal E,q,\Delta)$ be the rule's
  value at the true structure and $y^\tau(\theta)$ the Euclidean projection of $\tau^{\mathrm{off}}$ onto $F_w(\theta)$, off-stable coordinates
  taken with respect to $m^\star(\theta)$. Then for every off-stable pair,
  $$\frac{\mathbb E_\theta[N_{i,a}(T)]}{\log T}\to y^\tau_{i,a}(\theta),\qquad\frac{R_i(T;\theta)}{\log T}\to\sum_a\Delta_{i,a}y^\tau_{i,a}(\theta),$$
  and $R_w(T;\theta)/\log T\to C_w(\theta)$. No uniqueness assumption is made, and the rule sees data only."
- **Corollary F.20 (Pointwise attainability of the boundary), p. 38.** "Fix $\theta\in\Theta_{\mathrm{sep}}$. For every $w>0$ and every
  $y\in F_w(\theta)$, the constant rule $\tau^{\mathrm{off}}=y$, extended by zeros on stable coordinates, gives
  $R(T)/\log T\to(\sum_a\Delta_{i,a}y_{i,a})_i$. Consequently every Pareto-minimal point $r$ of $\mathcal U_{\mathrm{GL}}(\theta)$ is attained by some
  policy $\pi_{w,\tau}$ with $\tau=\tau(\theta,r)$, uniformly good on all of $\Theta_{\mathrm{strict}}$."
  After Theorem 5.2 the source says of this target that it "depends on the instance" (p. 7).

## Techniques

- **A constant target tuned to one instance** (proof of Corollary F.20, p. 38). A constant rule is Lipschitz, so Theorem 5.2 applies. A
  target $y\in F_w(\theta)$ is its own projection, so the limits are those of $y$. For a Pareto-minimal $r$, Proposition 4.7(ii) gives a
  weight $w>0$ that supports $r$; $r=G(\theta)x+v$ with $v\ge0$, minimality forces $v=0$, and $x$ is cost-optimal; its marginals give $y$.
- **Uniform goodness whatever the target**: the last step of the proof of Theorem 5.2 (App. F.9) takes it from Lemma F.23 (not read),
  on all of $\Theta_{\mathrm{strict}}$. Only the target depends on the instance: the policy still estimates the means and solves
  its program at every epoch.
- **Selection of an optimal allocation by a quadratic term** ((9)): App. B credits the general idea to Van Parys and Golrezaei (2024),
  arXiv:2007.07302v3 (our `VPG24`), Equation (20), Proposition 4 and Appendix H.3; p. 7 credits the exact regularisation to Mangasarian and Meyer
  (1979) and Friedlander and Tseng (2007), and the error bound to Hoffman (1952). None of these was checked in its source here.

## Where Incognita uses it

- `papers/P019-sequential-to-batched/`: `sec:attribution`, as a close and recent use of a learner tuned to one instance (`def:pairbox`).
  Checked 2027-01-01 (bibliographer): the source supports this. Our remark on the difference: `def:pairbox` has a screening test
  for one pair of laws, and falls back on a general learner (the duels of a logarithmic box) when the pair is not confirmed;
  $\pi_{w,\tau}$ has neither, its instance enters only through the constant target $\tau$.
