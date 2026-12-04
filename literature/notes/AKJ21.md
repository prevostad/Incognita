# AKJ21: Optimal best-arm identification methods for tail-risk measures

| | |
|---|---|
| Work | Shubhada Agrawal, Wouter M. Koolen, Sandeep Juneja, *Optimal Best-Arm Identification Methods for Tail-Risk Measures*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 25578–25590 |
| Identifiers | arXiv:2008.07606 |
| Read | arXiv:2008.07606v3 (header "arXiv:2008.07606v3 [cs.LG] 22 Jun 2021"), page images of pp. 2–6 (§1 from "Contributions", the class $\mathcal L$, (1); §2 with (2)–(3), Lemma 2.1; §3 to Proposition 3.5: (4)–(6), Lemmas 3.1–3.3, Remark 3.1, Theorem 3.4) and pp. 34–35 (end of the proof of Theorem 4.1 with (36)–(40), Lemma E.1 and its proof §E.1.1); text layer of the reference list ([10], [30]). The NeurIPS version was not read in this session; its numbering of Theorem 3.4 agrees per index.md (read 2026-11-16) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; earlier readings by Claude Opus 5.5 (write-paper and revise, P005), 2026-11-16/17 (index.md) |

The class $\mathcal L$, (1), Theorem 3.4 and Lemma E.1 are copied verbatim from the page images of arXiv v3; the
rest is summarised. The arXiv title says "Optimal Best-arm Identification Methods for Tail-Risk Measures" as in
the entry.

## Results

- **Setting (pp. 2–4), verbatim.** "Let $\mathcal P(\Re)$ denote the collection of all the probability distributions on
  the reals $\Re$, and let $B$ and $\epsilon$ be positive constants. For risk measure CVaR and for the mean-CVaR
  objective, we restrict the class of allowed arm distributions to
  $\mathcal L=\big\{\eta\in\mathcal P(\Re):\mathbb E_\eta\big(|X|^{1+\epsilon}\big)\le B\big\}$."
  With $c_\pi(\eta)$ and $x_\pi(\eta)$ the CVaR and VaR at level $\pi\in(0,1)$:
  (1) $\mathrm{KL}^{\mathrm U}_{\inf}(\eta,x):=\min_{\kappa\in\mathcal L:\,c_\pi(\kappa)\ge x}\mathrm{KL}(\eta,\kappa)$ and
  $\mathrm{KL}^{\mathrm L}_{\inf}(\eta,x):=\min_{\kappa\in\mathcal L:\,c_\pi(\kappa)\le x}\mathrm{KL}(\eta,\kappa)$.
  (2) $c_\pi(\eta)=\frac1{1-\pi}\int_{p\in[\pi,1]}x_p(\eta)dp=\min_{x_0\in\Re}\big\{x_0+\frac1{1-\pi}\mathbb E_\eta((X-x_0)_+)\big\}$.
  Lemma 2.1 (p. 4): for $\eta\in\mathcal L$, $c_\pi(\eta)\in D\triangleq[-B^{\frac1{1+\epsilon}},B^{\frac1{1+\epsilon}}(1-\pi)^{\frac{-1}{1+\epsilon}}]$
  and $x_\pi(\eta)\in C\triangleq[-B^{\frac1{1+\epsilon}}\pi^{\frac{-1}{1+\epsilon}},B^{\frac1{1+\epsilon}}(1-\pi)^{\frac{-1}{1+\epsilon}}]$.
  (Summary: $\mathrm{KL}^{\mathrm U}_{\inf}$ is a convex problem, $\mathrm{KL}^{\mathrm L}_{\inf}$ is not, because $c_\pi$ is
  concave, p. 4.)
- **Theorem 3.4 (p. 6), verbatim.** With, for $v\in D^o$, $x_0\in C$, $\boldsymbol\lambda\in\Re^3$, $\boldsymbol\gamma\in\Re^2$, $X\in\Re$,
  "$g^U(X,\boldsymbol\lambda,v)=1+\lambda_1v-\lambda_2(1-\pi)+\lambda_3(|X|^{1+\epsilon}-B)-(\lambda_1X(1-\pi)^{-1}-\lambda_2)_+$, and
  $g^L(X,\boldsymbol\gamma,v,x_0)=1-\gamma_1(v-x_0-(X-x_0)_+(1-\pi)^{-1})-\gamma_2(B-|X|^{1+\epsilon})$. Furthermore, define
  $\hat S(v)=\{\lambda_1\ge0,\lambda_2\in\Re,\lambda_3\ge0:\forall x\in\Re,\ g^U(x,\boldsymbol\lambda,v)\ge0\}$, and
  $\mathcal R_2(x_0,v)$ to be $\{\gamma_1\ge0,\gamma_2\ge0:\forall y\in\Re,\ g^L(y,\boldsymbol\gamma,v,x_0)\ge0\}$."
  "**Theorem 3.4.** For $\eta\in\mathcal P(\Re)$ and $v\in D^o$,
  (a) $\mathrm{KL}^{\mathrm U}_{\inf}(\eta,v)=\max_{\boldsymbol\lambda\in\hat S(v)}\mathbb E_\eta\big(\log(g^U(X,\boldsymbol\lambda,v))\big)$.
  The maximum in this expression is attained at a unique point $\boldsymbol\lambda^*\in\hat S(v)$. The unique probability
  measure $\kappa^*\in\mathcal L$ that achieves infimum in the primal problem satisfies
  $\frac{d\kappa^*}{d\eta}(y)=(g^U(y,\boldsymbol\lambda^*,v))^{-1}$, for $y\in\mathrm{Supp}(\eta)$. Moreover, it has mass on at most
  2 points outside $\mathrm{Supp}(\eta)$. Furthermore, for $y'\in\{\mathrm{Supp}(\kappa^*)\setminus\mathrm{Supp}(\eta)\}$,
  $g^U(y',\boldsymbol\lambda^*,v)=0$.
  (b) $\mathrm{KL}^{\mathrm L}_{\inf}(\eta,v)=\min_{x_0\in[-(\frac B\pi)^{\frac1{1+\epsilon}},v]}\ \max_{\boldsymbol\gamma\in\mathcal R_2(x_0,v)}\mathbb E_\eta\big(\log(g^L(X,\boldsymbol\gamma,v,x_0))\big)$.
  For a fixed $x_0$, the maximum in the inner problem is attained at a unique $\boldsymbol\gamma^*$ in $\mathcal R_2(x_0,v)$. The
  unique probability measure $\kappa^*\in\mathcal L$ achieving infimum in the primal problem satisfies
  $\frac{d\kappa^*}{d\eta}(y)=(g^L(y,\boldsymbol\gamma^*,v,x_0))^{-1}$, for $y\in\mathrm{Supp}(\eta)$. Moreover, size of the set
  $\{\mathrm{Supp}(\kappa^*)\setminus\mathrm{Supp}(\eta)\}$ is at most 1, and for $y'\in\{\mathrm{Supp}(\kappa^*)\setminus\mathrm{Supp}(\eta)\}$,
  $g^L(y'\boldsymbol\gamma^*,v,x_0)=0$." (The comma missing in "$g^L(y'\boldsymbol\gamma^*,v,x_0)$" is in the source.)
- **Proposition 3.5 (p. 6), summary.** A joint dual of $Z=\inf_{x\le y}\{\alpha_1\mathrm{KL}^{\mathrm U}_{\inf}(\eta_1,y)+\alpha_2\mathrm{KL}^{\mathrm L}_{\inf}(\eta_2,x)\}$
  (6), again with an outer $\min_{x_0\in C}$ of an inner maximum over a convex region.
- **Lemma E.1 (p. 34), verbatim.** "Let $\Lambda\subseteq\mathbb R^d$ be a compact and convex subset and $q$ be the uniform
  distribution on $\Lambda$. Let $g_t:\Lambda\to\mathbb R$ be any series of exp-concave functions. Then
  $\max_{\boldsymbol\lambda\in\Lambda}\sum_{t=1}^Tg_t(\boldsymbol\lambda)\ \le\ \log\mathbb E_{\boldsymbol\lambda\sim q}\big(e^{\sum_{t=1}^Tg_t(\boldsymbol\lambda)}\big)+d\log(T+1)+1.$"
  The sentence before it: the bound "is essentially the regret bound for the continuous exponentially weighted
  average predictor, which was shown for the core portfolio optimisation case by [10] and stated in general by
  [30, Theorem 7]", with [10] = Blum and Kalai, *Universal portfolios with and without transaction costs*, COLT 1997,
  pp. 309–313, and [30] = Hazan, Agarwal and Kale, *Logarithmic regret algorithms for online convex optimization*,
  Mach. Learn. 69(2-3):169–192, 2007.
- **Use of Lemma E.1 (pp. 34–35), summary.** With $d=3$ for $g^U$ and $d=2$ for $g^L$, it gives
  $N_i(n)\mathrm{KL}^{\mathrm U}_{\inf}(\hat\mu_i(n),c_\pi(\mu_i))\le\log U_i(n)+3\log(N_i(n)+1)+1$ and the analogue with
  $L_i(n)$ and $2\log(N_i(n)+1)+1$, where $U_i,L_i$ are uniform mixtures over $\hat S(c_\pi(\mu_i))$ and
  $\mathcal R_2(x_\pi(\mu_i),c_\pi(\mu_i))$ of the products of $g^U$, $g^L$: non-negative supermartingales of mean at most
  1; Ville's inequality ends the proof of $\delta$-correctness. For $\mathrm{KL}^{\mathrm L}_{\inf}$, the outer variable
  $x_0$ is fixed at the true VaR $x_\pi(\mu_i)$ ((38), an inequality).

## Techniques

- Lower information projection under a non-convex (CVaR) constraint: the variational formula (2) of CVaR turns
  the constraint into an outer minimisation over one scalar $x_0$ ranging in a compact interval, of a convex problem
  solved by Lagrangian duality (Theorem 3.4(b); proofs in Appendix D, not read).
- Proof of Lemma E.1 (§E.1.1, p. 35): the Donsker–Varadhan variational formula (41) with $r$ uniform on the shrunk
  set $\tilde\Lambda=\alpha\lambda^*+(1-\alpha)\Lambda$, so that $\mathrm{KL}(r,q)=-d\log(1-\alpha)$; exp-concavity gives
  $g_t(\lambda^*)-g_t(\lambda)\le-\log\alpha$ on $\tilde\Lambda$; $\alpha=T/(T+d)$ and $(T+d)H_2(\frac T{T+d})\le d\log(T+1)+1$.
  The proof takes a maximiser $\lambda^*$ and uses $\mathrm{KL}(r,q)=-d\log(1-\alpha)$, which needs $\Lambda$ of positive
  volume in $\mathbb R^d$ (so that $q$ exists) and the maximum attained; the statement assumes neither explicitly.
- Concentration: uniform mixtures over the dual variables of products of $g^U$, $g^L$ (supermartingales), Ville's
  inequality.

## Where Incognita uses it

`papers/P005-bounded-kurtosis/`: §1 (related work: the outer minimisation over one scalar for the lower projection
under CVaR), after `lem:repr` (the outer minimisation over a parameter, [AKJ21, Theorem 3.4]), after
`lem:mixbound` ([AKJ21, Lemma E.1 of the arXiv version], with $d=2$: $\frac1{e(n+1)^2}$, and its credit to Blum–Kalai
and Hazan–Agarwal–Kale), and the Appendix "Sources of the techniques". These uses agree with the source; P005 gives
its own proof of its mixture bound for affine integrands, so the two implicit hypotheses of Lemma E.1 noted above
do not affect it.
