# Kat25: Minimax and Bayes Optimal Best-Arm Identification

| | |
|---|---|
| Work | M. Kato, *Minimax and Bayes Optimal Best-Arm Identification*, arXiv preprint (econ.EM), 2025 |
| Identifiers | arXiv 2506.24007 (v1 30 Jun 2025, v6 25 Jul 2026); DOI 10.48550/arXiv.2506.24007 |
| Read | arXiv v6 PDF, text layer: abstract, §2 (part, with Table 1), §4, opening of §5 with Definition 5.1, §6 (Theorems 6.1–6.2, Corollary 6.3), App. C (Theorem C.1, Definition C.1); abstracts of v4 and v5. Not read: the proofs of Theorems 6.1–6.2 (App. E–G), §7 |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

Fixed budget $T$, $K$ arms, **simple** regret of the recommended arm (not the cumulative regret). Numbering of v6.

- **The Gaussian game (§4, Definition C.1).** At round $t\le n$ a randomized history-dependent policy selects $A_t\in S$ and observes
  $X_t=u_a/\sqrt n+s_aZ_t$ when $A_t=a$; its loss is the simple regret in $u$. $G^C_{S,n}(s)$ is the minimax value over $u\in[-C,C]^S$, and
  $\mathsf g^C_S(s)=\lim_nG^C_{S,n}(s)=\inf_{n\ge|S|}G^C_{S,n}(s)$, $G^\uparrow_S(s)=\sup_{C<\infty}\mathsf g^C_S(s)$ (finite, Theorem D.2).
- **The constant (§4).** $\Gamma(P):=\sup_{m\in\mathcal M}G^\uparrow_{[K]}\big((\sigma_a(m))_{a\in[K]}\big)$: a supremum over the common mean of
  the tied arms.
- **Two arms (§4, Lemma D.6).** $G^\uparrow_{\{a,b\}}(s_a,s_b)=(s_a+s_b)\sup_{x\ge0}x\Phi(-x)$, with $\sup_{x\ge0}x\Phi(-x)\approx0.1699712$. For
  $K\ge3$ the constant is given only as the value of the game.
- **Theorem 6.1 (lower bound), verbatim.** "Fix $K\ge2$, an outcome space $\mathcal Y$, and a parameter space $\mathcal M$ with
  $\min\mathcal M<\max\mathcal M$, and let $P=(P_a)_{a\in[K]}$ be a true collection of arm families satisfying Definition 3.1, with variance
  functions $\sigma^2=(\sigma^2_a)_{a\in[K]}$ and induced bandit model $\mathcal B(P)$. The collection $P$ is fixed, and the supremum below is
  over the mean vectors of $\mathcal B(P)$. Then
  $\inf_{\delta\in\mathcal A}\liminf_{T\to\infty}\sqrt T\sup_{\mu\in\mathcal M^K}\mathrm{Regret}^\delta_T(\mu)\ge\Gamma(P)$, where $\Gamma(P)$ is
  the global sequential minimax constant of Definition D.1."
- **Theorem 6.2 (upper bound).** The strategy SMAS satisfies
  $\limsup_T\sqrt T\sup_{\mu\in\mathcal M^K}\mathrm{Regret}^{\mathrm{SMAS}}_T(\mu)\le\Gamma(P)$.
- **Corollary 6.3.** For every fixed finite $K\ge2$ the limit exists and equals $\Gamma(P)$: SMAS is asymptotically minimax over all adaptive
  experiments.

Table 1 of the paper leaves exact minimax optimality for the cumulative regret empty ("–").

## Techniques

- A pilot phase that screens the arms and estimates the variances, then a policy computed for a Gaussian game (§5).
- Least favourable instances: near ties, with gaps of order $T^{-1/2}$ (§4); the value of the game does not decrease when arms are added
  (Lemma D.7, quoted in §4; not read).
- Lower bound: comparison with the Gaussian game through posterior Bellman recursions (stated after Theorem 6.1; proof not read).
- Minimax duality on a finite grid by the Kneser–Fan theorem (Theorem C.1), with a mixture of policies selected before round 1.

## Where Incognita uses it

`catalogue/attribution/P001.md`: the closest analogue of `thm:main`, for another criterion. The paper P001 does not cite it (version 7).
