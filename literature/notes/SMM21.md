# SMM21: IMED for unimodal bandits (IMED-UB)

| | |
|---|---|
| Work | H. Saber, P. Ménard, O.-A. Maillard, *Indexed Minimum Empirical Divergence for Unimodal Bandits*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), pp. 7346–7356, 2021 |
| Identifiers | arXiv 2112.01452 (v1, 2 Dec 2021, the only version; the arXiv page notes text overlap with arXiv:2006.16569, which is [SMM20], and arXiv:2007.03224) |
| Read | arXiv:2112.01452v1 PDF (footer "35th Conference on Neural Information Processing Systems (NeurIPS 2021)"), text layer (`pdftotext -layout`; displays reconstructed from the layout): abstract; §1; §2 (Definition 1, Proposition 2); §3.1 (the index, Algorithm 1); §3.2 (Theorem 5, Corollary 6); §4.1–§4.3 opening (Lemmas 7–8 with proofs, (2)–(3), (7)–(8)); Appendix A.1 (proof of Lemma 10, (28)–(38)); Appendix B (Lemmas 13–14, Theorem 15). Not read: §4.3 onwards beyond (8), §5, the rest of the appendices. The earlier preprint [SMM20] is recorded in `index.md` |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-18 (attribution audit of P004) |

Numbering of the arXiv v1 PDF (the NeurIPS camera-ready). Of the proceedings PDFs, only (33)–(36) of
the supplementary material were compared: they are the same as in arXiv v1. The
setting: one-parameter exponential families $p(\mu)$ with a unimodal structure on a graph $G$; the
index $I_a(t)=N_a(t)\,\mathrm{KL}(\hat\mu_a(t)|\hat\mu^\star(t))+\log(N_a(t))$, with
$\hat\mu^\star(t)=\max_a\hat\mu_a(t)$; $\hat a^\star_t$ a current best arm; $\mathcal V_a$ the neighbours
of $a$.

## Results

- **Algorithm 1 (IMED-UB).** "Pull each arm once"; then choose $\hat a^\star_t\in\operatorname{argmin}_{\hat a^\star\in\hat{\mathcal A}^\star(t)}N_{\hat a^\star}(t)$
  and "Pull $a_{t+1}\in\operatorname{argmin}_{a\in\{\hat a^\star_t\}\cup\mathcal V_{\hat a^\star_t}}I_a(t)$ (chosen arbitrarily)".
- **Theorem 5 (Upper bounds).** For $0<\varepsilon<\varepsilon_\nu$ and every $T\ge1$:
  - for $a\in\mathcal V_{a^\star}$, $\mathbb E_\nu[N_a(T)]\le\frac{1+\alpha_\nu(\varepsilon)}{\mathrm{KL}(\mu_a|\mu_{a^\star})}\log(T)+2d\,C_\varepsilon\sqrt{\log(c_\varepsilon T)}+d(1+c^{-1}_{\varepsilon_\nu})+d(2d+3)\frac{2\sigma^2_{\varepsilon_\nu}e^{\varepsilon_\nu^2/2\sigma^2_{\varepsilon_\nu}}}{\varepsilon^2}+1$;
  - for the other arms, the same bound without the $\log T$ term.

  Corollary 6 gives the asymptotic optimality.
- **Lemma 7 (Empirical lower bounds).** "Under IMED-UB, at each step time $t\geqslant|\mathcal A|$, for
  all $a\in\mathcal V_{\hat a^\star_t}$, $\log\big(N_{a_{t+1}}(t)\big)\leqslant N_a(t)\,\mathrm{KL}(\hat\mu_a(t)|\hat\mu^\star(t))+\log(N_a(t))$ (4)
  and $N_{a_{t+1}}(t)\leqslant N_{\hat a^\star_t}(t)$ (5)."
  - Proof: $\log N_a(t)\le I_a(t)$ for every arm. The pulled arm has the minimal index, which is at
    most the index of $\hat a^\star_t$, equal to $\log N_{\hat a^\star_t}(t)$.
  - The authors add (§4.2) that these empirical bounds are "of independent interest and not a priori
    restricted to the unimodal structure".
- **Lemma 8 (Empirical upper bounds).** "Under IMED-UB at each step time $t\geqslant|\mathcal A|$,
  $N_{a_{t+1}}(t)\,\mathrm{KL}(\hat\mu_{a_{t+1}}(t)|\hat\mu^\star(t))\leqslant\log(t)$ (6)."
- **Lemma 14 (Time-uniform concentration), App. B.** "For all arm $a\in\mathcal A$, for $x<\mu_a$,
  $m\geqslant1$, we have $\mathbb P_\nu\big(\bigcup_{t\geqslant1,\,N_a(t)\geqslant m}\{\hat\mu_a(t)<x\}\big)\leqslant\exp(-m\,\mathrm{KL}(x|\mu_a))$."
- **Theorem 15 (Boundary crossing probabilities), App. B.** "For all arm $a\in\mathcal A$, for all
  $\varepsilon>0$, for all $n\geqslant1$, we have
  $\mathbb P_\nu\big(\bigcup_{t\geqslant1,\ \hat\mu_a(t)<\mu_a-\varepsilon,\ 1\leqslant N_a(t)\leqslant n}\{N_a(t)\,\mathrm{KL}(\hat\mu_a(t)|\mu_a-\varepsilon)\geqslant\log(n/N_a(t))\}\big)\leqslant\frac{C_\varepsilon}{n\sqrt{\log(c_\varepsilon n)}}$".
  The text layer garbles the root sign. The denominator is reconstructed from (37)–(38), where the
  sum over $n$ is bounded by $\int\frac{c_\varepsilon\,dx}{c_\varepsilon x\sqrt{\log(c_\varepsilon x)}}=2\sqrt{\log(c_\varepsilon T)}$
  (to be checked on the page image). The constants $c_\varepsilon,C_\varepsilon$ are
  not defined in the part read. App. B credits Lemma 14 and Theorem 15 to "Maillard [2018]"
  (boundary crossing probabilities for exponential families).

## Techniques

- **The rounds blocked by an underestimated arm, counted once per value of the pulled arm's count
  (Appendix A.1, proof of Lemma 10, (33)–(36)).**
  - The set counted is $K^-_{a,a'}(\varepsilon)\setminus E^-_{a,a'}(\varepsilon)$: the rounds where
    $a'$ is pulled, $1\le N_a(t)<N_{a'}(t)$, $\hat\mu_a(t)\le\mu_a-\varepsilon$ and
    $\log(N_{a'}(t))\le N_a(t)\,\mathrm{KL}(\hat\mu_a(t)|\mu_a-\varepsilon)+\log(N_a(t))$ (33). The
    last condition is Lemma 7 with the level lowered to $\mu_a-\varepsilon$, by the monotonicity of
    KL.
  - The stopping times $\tau_n=\inf\{t\ge1:N_{a'}(t)=n\}$ index these rounds by $n$, each value at
    most once (34). (35) is meant to be
    $\le\sum_{n=2}^{T-1}\mathbb 1\{1\le N_a(\tau_{n+1}-1)<n,\ N_a(\tau_{n+1}-1)\,\mathrm{KL}(\hat\mu_a(\tau_{n+1}-1)|\mu_a-\varepsilon)\ge\log(n/N_a(\tau_{n+1}-1))\}$,
    which is (34) without the empirical-mean condition.
  - **Typo in the paper.** Both the arXiv v1 PDF and the NeurIPS 2021 supplementary PDF print (35)
    without the factor $N_a(\tau_{n+1}-1)$ in front of $\mathrm{KL}$ (checked in both text layers,
    2026-12-18). As printed, (35) does not follow from (34). The next step, (36), has the factor back:
    $\mathbb P_\nu\big(\bigcup\{N_a(t)\,\mathrm{KL}(\hat\mu_a(t)|\mu_a-\varepsilon)\ge\log(n/N_a(t))\}\big)$,
    the event of Theorem 15. The display above is the corrected form.
  - Then (36) takes expectations with a union over the sample sizes $1\le N_a\le n$ of arm $a$, and
    Theorem 15 gives (37)–(38): $\le1+c^{-1}_\varepsilon+2C_\varepsilon\sqrt{\log(c_\varepsilon T)}$.
  - In words: a round is counted only if $n\le\sup_{s}s\,e^{s\,\mathrm{KL}(\hat\mu_{a,s}|\mu_a-\varepsilon)}\mathbb 1\{\hat\mu_{a,s}<\mu_a-\varepsilon\}$,
    so the count is at most that supremum. This is the count at a random level of
    [INC-P004, lem:sup(b)] (see `catalogue/attribution/P004.md`).
- **The rounds where an arm with more pulls deviates (Appendix A.1, (28)–(32)).** The same stopping
  times, then Lemma 14 and Pinsker's inequality (Lemma 13).

## Where Incognita uses it

`catalogue/attribution/P004.md` (bibliographer, 2026-12-18). It is the earliest source found for the
count by a supremum at a random level of P004's lem:sup(b), and Lemma 7 is the step of P004's
lem:explore. Cited for both in `papers/P004-imed-finite-variance/paper.tex` since its version 2 (2026-12-28).
