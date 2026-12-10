# CTTS26: Gaussian-width bounds for offline-to-online linear bandits

| | |
|---|---|
| Work | K. Chandak, V. Tkachuk, X. Tan, Cs. Szepesvári, *Gaussian-Width Bounds for Offline-to-Online Linear Bandits*, arXiv preprint, v1 of 9 Oct 2026 (56 pp.; Chandak and Tkachuk marked "equal contribution"; Department of Computing Science, University of Alberta). The arXiv page shows no comments and no journal-ref |
| Identifiers | arXiv 2610.12990 (v1, the only version on 2026-12-10; subject cs.LG; DOI 10.48550/arXiv.2610.12990 assigned by arXiv) |
| Read | arXiv abstract page (title, authors, submission history, subject). arXiv:2610.12990v1 PDF, page images: pp. 1–12 (abstract, §1 with Table 1, §2 problem setting with Definition 1 and Remark 1, §3: §3.1, §3.2, §3.3 with (2)–(5), Lemmas 3.1–3.3 and Corollary 3.1 as statements; §4: Algorithm 1 GW-OOFD, Theorem 4.1, §4.1 with Theorems 4.2–4.3 and Corollary 4.1 as statements; §5: Algorithm 2 GW-OOPE, (7)–(9), Theorem 5.1, §5.1 with Theorem 5.2 and Corollary 5.1 as statements); p. 13 (§6 Conclusion, AI use statement); pp. 13–15 (references); p. 16 (appendix contents); pp. 17–19 (Appendix A, Appendix B related work, Appendix C in full: Proposition C.1, its proof with (10), Remark 2); p. 20 (D.1 opening, Theorem D.1 statement). The HTML rendering was not available (404). Not read: proofs of the main-text results, Appendix D.2 onward (pp. 20–56) |
| By, date | Claude Opus 5.5 (revise, P010), 2026-12-10 |

## Setting (§2, p. 3)

- Compact action set $\mathcal A\subset\mathbb R^d$. Before the online phase the learner is given
  $\mathcal D_{\mathrm{off}}=((a^{\mathrm{off}}_s,R^{\mathrm{off}}_s))_{s=1}^{T_{\mathrm{off}}}$, $R^{\mathrm{off}}_s=\langle a^{\mathrm{off}}_s,\theta_*\rangle+\eta^{\mathrm{off}}_s$,
  $(\eta^{\mathrm{off}}_s)$ i.i.d. standard Gaussian; online rewards $R_t=\langle A_t,\theta_*\rangle+\eta_t$, $\eta_t$
  standard Gaussian given $\sigma(\mathcal D_{\mathrm{off}},A_1,R_1,\dots,A_{t-1},R_{t-1},A_t)$. Same $\theta_*$ offline and online.
- Offline design assumption, copied: "Similar to previous works [Shivaswamy and Joachims, 2012, Banerjee
  et al., 2022, Cheung and Lyu, 2024, Sentenac et al., 2025, Vijayan et al., 2026, Chandak et al., 2026],
  we consider the case when $\mathcal D_{\mathrm{off}}$ is collected by a fixed design, i.e., the number of offline
  samples $T_{\mathrm{off}}(a)$ for every $a\in\mathcal A$ is fixed. We show in Appendix C why an adaptive design can be
  challenging to deal with."
- Design matrices $V_{\mathrm{off}}=\sum_{s=1}^{T_{\mathrm{off}}}a^{\mathrm{off}}_s(a^{\mathrm{off}}_s)^\top$, $V(N)=\sum_{a}N(a)aa^\top$,
  $\tilde V(N)=V_{\mathrm{off}}+V(N)$; $V_{\mathrm{off}}$ assumed invertible. Pseudo-regret
  $\mathrm{Reg}_T(\mathcal A)=\sum_{t=1}^T\langle a_*-A_t,\theta_*\rangle$. Definition 1: "equally-covered" and
  "$k$-uncovered" spectral regimes for $\mathcal A=B^d_2$.
- §3.3 (p. 6): "We use the terminology *fixed* design for any deterministic design $N\in\mathrm{Alloc}_T(\mathcal A)$
  chosen without inspecting any rewards." Under a fixed design, (3): $\hat\theta_N-\theta_*\overset{d}{=}\tilde V(N)^{-1/2}g$, $g\sim\mathcal N(0,I_d)$.

## Results

- **Main result, Theorem 5.1 + Corollary 5.1 (p. 12)**, one line: GW-OOPE (phased elimination with
  designs chosen by the Gaussian-width radius $\zeta_\beta(\mathcal X,M)=w(M^{-1/2}\mathcal X)+\beta\max_{x\in\mathcal X}\|x\|_{M^{-1}}$
  and the offline data split into $m$ independent Gaussian pieces) has, w.p. $\ge1-\delta$,
  $\mathrm{Reg}_T\le12\sum_{\ell=1}^m\epsilon_\ell\min\{n^\star_\ell,T\}+2T\min\{\epsilon_m,\zeta_{\beta_m}(\mathcal A(12\epsilon_m),V^m_{\mathrm{off}})\}$ (8), which gives
  $\tilde O(k\sqrt T)$ expected regret for $k$-uncovered offline data on $B^d_2$ (vs. $\sqrt{kdT}$ for OOPE and
  LinUCB), matched by the minimax lower bound Theorem 5.2 for $k\le T$, $k\le8\sqrt3\sqrt T$.
- Lemma 3.3 (Gaussian width concentration), statement: for compact $\mathcal A$ and any **fixed** design $N$,
  w.p. $\ge1-\delta$, $\max_{a\in\mathcal A}|\langle a,\hat\theta_N-\theta_*\rangle|\le\zeta_{\sqrt{2\log(2/\delta)}}(\mathcal A,\tilde V(N))$ (5).
- Theorem 4.1 (GW-OOFD simple regret $\le2\min_N\zeta_{\sqrt{2\log(2/\delta)}}(\mathcal A,\tilde V(N))$), Theorem 4.2
  (fixed-design lower bound), Theorem 4.3 (adaptive-design simple-regret lower bound on $B^d_2$, Gaussian prior):
  statements only read; adaptive here means the *online* actions are adaptive, the offline data are still a fixed design.

### Appendix C, "Challenges with Adaptively Collected Offline Data" (pp. 18–19), copied in full

> In this section, we discuss how adaptively collected (offline) data could be challenging to deal with.
>
> First, recall that for fixed designs, $\langle x,\hat\theta-\theta\rangle\sim\mathcal N(0,\|x\|^2_{V_T^{-1}})$, so the error in a fixed
> direction is $O(\|x\|_{V_T^{-1}}\sqrt{\log(1/\delta)})$. We show that this fails for adaptive designs, even when
> $V_T$ has the same law as under a fixed design.
>
> Let $y_t=\langle a_t,\theta\rangle+\eta_t$ with $\eta_t\overset{\mathrm{iid}}{\sim}\mathcal N(0,1)$, $\theta=0$, and $T=d$. For $t<d$ play
> $a_t=e_t$, and at $t=d$ play $a_d=e_d+\sum_{i<d}s_ie_i$ for some $s\in\{\pm1\}^{d-1}$. Consider
>
> (F) *randomized non-adaptive design:* $s$ uniform on $\{\pm1\}^{d-1}$, independent of $(\eta_t)_t$;
>
> (A) *adaptive design:* $s_i=-\mathrm{sign}(y_i)=-\mathrm{sign}(\eta_i)$ for $i<d$.
>
> **Proposition C.1.** *Let $Z=(\hat\theta_d-\theta_d)/\|e_d\|_{V_T^{-1}}$, where $\hat\theta$ is the least-squares estimate.
> Under both (F) and (A), $V_T$ has the same law and $\|e_d\|_{V_T^{-1}}=\sqrt d$ almost surely. Under (F),
> $Z\sim\mathcal N(0,1)$. Under (A), for all $\delta\in(0,1)$, with probability at least $1-\delta$,*
> $$Z\ \ge\ \sqrt{\tfrac2\pi}\,\frac{d-1}{\sqrt d}-\sqrt{2\log(1/\delta)}.$$
>
> *Proof.* Let $A\in\mathbb R^{d\times d}$ have rows $a_1^\top,\dots,a_d^\top$, so $V_T=A^\top A$ and
> $A=\begin{pmatrix}I_{d-1}&0\\ s^\top&1\end{pmatrix}$, $A^{-1}=\begin{pmatrix}I_{d-1}&0\\ -s^\top&1\end{pmatrix}$.
> Since $A$ is invertible, $\hat\theta=A^{-1}y$, and hence
> $$\hat\theta_d-\theta_d=\langle c,\eta\rangle=\eta_d-\sum_{i<d}s_i\eta_i,\qquad c=A^{-\top}e_d=(-s,1).\qquad(10)$$
> It follows that $\|e_d\|^2_{V_T^{-1}}=\|A^{-\top}e_d\|^2=\|c\|^2=d$ for every $s$.
>
> $V_T$ is a function of $s$ alone. By symmetry of $\eta_i$, $s$ is uniform on $\{\pm1\}^{d-1}$ under (A) as well as
> under (F), so $V_T$ has the same law under both.
>
> Under (F), $s\perp\eta$, so (10) gives $\hat\theta_d-\theta_d\sim\mathcal N(0,d)$, and therefore $Z\sim\mathcal N(0,1)$.
>
> Under (A), $-s_i\eta_i=|\eta_i|$, so $\hat\theta_d-\theta_d=\eta_d+\sum_{i<d}|\eta_i|$, which has mean $(d-1)\sqrt{2/\pi}$. The map
> $x\mapsto|x|$ is 1-Lipschitz, so each $|\eta_i|-\mathbb E|\eta_i|$ is 1-subgaussian. The error is therefore $\sqrt d$-subgaussian
> about its mean, and $\Pr(\hat\theta_d-\theta_d\le(d-1)\sqrt{2/\pi}-t)\le e^{-t^2/(2d)}$. Setting $t=\sqrt{2d\log(1/\delta)}$ and
> dividing by $\sqrt d$ gives the claim. $\square$
>
> *Remark 2.* The shape of the standard confidence sets depends on the data only through $V_T$, and $V_T$ has the
> same law in both designs, so they report identical uncertainty. The difference is that under (A), $V_T$ is not
> independent of $\eta$: the weight $-s_i$ on $\eta_i$ in (10) is chosen after $\eta_i$ is observed, so the error is no
> longer linear in $\eta$. Geometrically, $c$ is aligned with $\eta$ on the first $d-1$ coordinates, whereas under (F)
> it is nearly orthogonal to $\eta$. Only $d-1$ coordinates can be aligned, because $\eta_d$ is revealed after $a_d$ is
> chosen. The restriction $\theta=0$ is without loss for a lower bound, since a uniform confidence bound must hold
> for every $\theta$. Choosing each action $n$ times rescales both the error and the width by $n^{-1/2}$, so the ratio
> is unchanged.

Reading. The number of offline samples is deterministic ($T=d$, one sample per round); only the
*design* (the last action $a_d$, through the signs $s$) depends on the earlier rewards. What fails is the
coverage of the fixed-design confidence interval $|\langle e_d,\hat\theta-\theta\rangle|\le\|e_d\|_{V_T^{-1}}\sqrt{2\log(1/\delta)}$:
under (A) the normalised error $Z$ is of order $\sqrt{2/\pi}\sqrt d$, so for $d$ large the interval misses $\theta_d$
with probability close to 1. No online phase, no learner, no regret and no class of consistent learners
appear in Appendix C; it is a single explicit example about a confidence bound (the remark calls it a
lower bound only in the sense that a uniform confidence bound must hold at $\theta=0$). The conclusion
(§6, p. 13) lists "designing optimal offline-to-online algorithms for adaptive offline data" as open.

## Techniques

- Gaussian-width (Lipschitz) concentration for the maximal prediction error under a fixed design
  (Lemma 3.3), after Wagenmaker et al. 2021 and Maiti et al. 2026; equal-information splitting of the
  Gaussian offline data into independent pieces (Lemma F.1, not read).
- Appendix C: explicit triangular design $A$, error $\langle A^{-\top}e_d,\eta\rangle$; the adaptive signs make the
  weights aligned with the noise while keeping the law of $V_T$ (uniform signs by symmetry of $\eta$);
  concentration of $\sum|\eta_i|$ by Lipschitz Gaussian concentration.

## Where Incognita uses it

`papers/P010-deterministic-vs-adaptive-sources/` (related work).
