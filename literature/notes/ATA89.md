# ATA89: adaptive allocation for controlled i.i.d. processes, finite parameter space

| | |
|---|---|
| Work | R. Agrawal, D. Teneketzis, V. Anantharam, *Asymptotically efficient adaptive allocation schemes for controlled i.i.d. processes: finite parameter space*, IEEE Transactions on Automatic Control 34(3), 258–267, March 1989 |
| Identifiers | DOI 10.1109/9.16415 |
| Read | whole (pp. 258–267), page images of the scan on Anantharam's page (people.eecs.berkeley.edu/~ananth/1987-1989/Agrawal/AgrawalIID89.pdf) |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Setting (§II, p. 258–259)

State space $\mathcal X$, control set $\mathcal U$ and parameter set $\Theta$ all finite; $X_n$ has law $p(\cdot;U_n,\theta)$;
one-step reward $r(X_i,U_i)$; the best control $u^*(\theta)$ is unique for every $\theta$. Loss
$L_n(\theta)=nR_\theta(u^*(\theta))-E_\theta J_n$ (2.2). A scheme is *uniformly good* if for every $\theta\in\Theta$,
$L_n(\theta)=o(n^a)$ for every $a>0$ (2.4). Assumption (2.5): the laws of a control under two parameters are
mutually absolutely continuous. $I^u(\theta,\theta')$ (2.6) is the Kullback–Leibler number of control $u$. §II-B: each control
is an arm; unlike in Lai–Robbins, the parameter is common to all arms.

## Results

- **Notation of the bound (p. 259).** "$B(\theta)=\{\theta'\in\Theta:p(\cdot;u^*(\theta),\theta')=p(\cdot;u^*(\theta),\theta)$ and
  $u^*(\theta')\ne u^*(\theta)\}$, $\mathcal U_\theta=\mathcal U-\{u^*(\theta)\}$,
  $\mathcal A_\theta=\{(\alpha^u,u\in\mathcal U_\theta):\alpha^u\ge0,\sum_{u\in\mathcal U_\theta}\alpha^u=1\}$,
  $d_\theta(u)=R_\theta(u^*(\theta))-R_\theta(u)$. (3.1)"
- **Theorem 3.1 (p. 259).** "Let $\theta\in\Theta$ be such that $B(\theta)$ is nonempty. Then for any uniformly good control
  scheme $\phi$, under the parameter $\theta$,
  1) $\lim_{n\to\infty}P_\theta\Big(\sum_{\mathcal U_\theta}T_n(u)d_\theta(u)<\frac{\log n}{1+2\rho}\cdot
  \frac1{\max_{\alpha\in\mathcal A_\theta}\min_{\theta'\in B(\theta)}\frac{\sum_{\mathcal U_\theta}\alpha^uI^u(\theta,\theta')}{\sum_{\mathcal U_\theta}\alpha^ud_\theta(u)}}\Big)=0\ \forall\rho>0$. (3.2)
  Consequently,
  2) $\liminf_{n\to\infty}\frac{L_n(\theta)}{\log n}\ge\min_{\alpha\in\mathcal A_\theta}\max_{\theta'\in B(\theta)}
  \frac{\sum_{\mathcal U_\theta}\alpha^ud_\theta(u)}{\sum_{\mathcal U_\theta}\alpha^uI^u(\theta,\theta')}$. (3.3)"
  The right side is, by homogeneity (our remark), the value of the linear program of [CMP17, Theorem 1] on a finite class.
- **Lemma 3.1 (p. 260).** "For each $u\in\mathcal U$, let $X_1^u,X_2^u,\cdots$, be the sequence of states observed when the preceding
  control action is $u$. Then for every $\epsilon>0$, $\rho>0$, $u\in\mathcal U$, and $\theta'\in\Theta$ there is a constant
  $K^u(\epsilon,\rho,\theta')<\infty$, and an event $A^u(\epsilon,\rho,\theta')$ with $P_\theta(A^u(\epsilon,\rho,\theta'))>1-\epsilon$, such that
  $\frac1n\sum_{i=1}^n\log\frac{p(X_i^u;u,\theta)}{p(X_i^u;u,\theta')}<(1+\rho)I^u(\theta,\theta')+\frac{K^u(\epsilon,\rho,\theta')}n$ for all $n\ge1$ on
  $A^u(\epsilon,\rho,\theta')$. (3.4)" Proof: the strong law of large numbers.
- **Lemma 3.2 (p. 260)**: under $\theta'\in B(\theta)$, few pulls of $\mathcal U_\theta$ have probability $o(n^{a-1})$, by Markov.
- After Theorem 3.1 (p. 261): when $B(\theta)$ is empty the theorem gives no lower bound, and schemes with finite loss exist.
- **Theorem 4.2 (p. 264).** For the scheme $\phi^*$ and $u\ne u^*(\theta)$: (4.18) $E_\theta T_n(u)$ is at most
  $\big(\frac{\alpha^u(\theta)}{\min_{\theta'\in B(\theta)}\sum\alpha^u(\theta)I^u(\theta,\theta')}+o(1)\big)\log n$ if $B(\theta)$ is nonempty, and at most a constant
  $M<\infty$ if it is empty; (4.19) the loss attains (3.3), and is bounded if $B(\theta)$ is empty. (Summarised.)

## Techniques

- Change of measure by a mixture over $B(\theta)$ (proof of Theorem 3.1, p. 260–261), after Lai and Robbins.
- Partial sums of the log-likelihood ratio of one arm, indexed by its pulls, bounded for all $n$ at once by the strong
  law, with a constant of probability $1-\epsilon$ (Lemma 3.1); then used at the random counts $T_n(u)$.
- The scheme (§IV-B, p. 262): identify $\theta$ by $\epsilon$-neighbourhoods of the empirical measures. If $B(\theta)$ is
  empty, play $u^*(\theta)$. Otherwise compare the likelihood ratio of $\theta$ against $B(\theta)$ with
  $K_n=n(\log n)^p$, $p>1$: above, play $u^*(\theta)$; below, randomise with the optimal $\alpha(\theta)$, with round-robin forcing at
  the perfect squares. "Certainty equivalent control with forcing" is attributed (§I) to its reference [1],
  Kumar and Varaiya, *Stochastic Systems*, 1986 (not read).

## Where Incognita uses it

- P012: "see also" in version 1; from version 2 on, the source of the constant on finite classes, of the scheme, of the strong-law step
  and of the likelihood-ratio test. The attribution audit (`catalogue/attribution/P012.md`).
- P007: "see also".
- `papers/P018-structured-prior-data/` (revision of 2026-12-27): related work, `tab:comparison` and the sources of the techniques: Theorems 3.1 and 4.2 are
  `thm:finite` without prior data. Lemma 3.1 is a source of its Lemma A.1 (`cite:INC-P016-lem:lln`).
