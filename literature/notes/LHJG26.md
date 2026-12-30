# LHJG26: the exact worst-case tail probability under bounded kurtosis

| | |
|---|---|
| Work | X. Li, A. Han, J. Jiang, J. Gao, *The Exact Worst-Case Tail Probability under Bounded Kurtosis*, arXiv preprint, 2026 |
| Identifiers | arXiv:2607.05226 (v1, 6 Jul 2026; v2, 7 Jul 2026) |
| Read | arXiv v2 PDF, text layer: from the start to §3.4 (§1, Table 1, Assumption 2.1, the notation, Theorem 3.1 with its proof sketch and the comments after it). Not read: the full proofs in the appendices, the numerical part |
| By, date | Claude Opus 5.6 (revise, P005), 2026-12-30; Claude Opus 5.5 (bibliographer), 2026-12-19 (HTML extracts, see `index.md`) |

## Results

- **Assumption 2.1, verbatim.** "Fix $\kappa\ge1$. The class $\mathcal C(\kappa)$ consists of all laws of real random variables $X$ with
  (A1) $\mathbb EX=0$, (A2) $\mathbb EX^2=1$, and (A3) $\mathbb EX^4\le\kappa$." For $t>0$, $V_1(t,\kappa)=\sup_{X\in\mathcal C(\kappa)}\mathbb P(X\ge t)$.
- **Theorem 3.1** (four regimes for $V_1$), with $b(\kappa),c(\kappa)=\frac12(\sqrt{\kappa+3}\mp\sqrt{\kappa-1})$:
  - (I) for $b(\kappa)\le t\le c(\kappa)$, $V_1=1/(1+t^2)$ (Cantelli);
  - (II) for $t\ge c(\kappa)$, $(t,\kappa)\ne(1,1)$, $V_1=\frac{\kappa-1}{(t^2-1)^2+\kappa-1}$, attained by a three-point law;
  - (IIIa), verbatim: "(Plateau.) If $1<\kappa\le\kappa^*=\frac32$ and $\max(\tau(\kappa),0)\le t\le b(\kappa)$ (with $t>0$), then, independently of $t$,
    $V_1(t,\kappa)=\frac12\Big(1+\sqrt{\frac{\kappa-1}{\kappa+3}}\Big)=\frac{c(\kappa)}{\sqrt{\kappa+3}}$, attained by the two-point law
    $\mu^\star=\frac c{\sqrt{\kappa+3}}\delta_b+\frac b{\sqrt{\kappa+3}}\delta_{-c}$, which does not depend on $t$. The plateau window is nonempty exactly for
    $\kappa\le\kappa^*$, and $\tau(\kappa)\le0$ exactly for $\kappa\le\kappa^{**}$, so for $\kappa\le\kappa^{**}$ the plateau covers the whole range
    $0<t\le b(\kappa)$." Here $\kappa^{**}=(3\sqrt3-3)/2\approx1.098$;
  - (IIIb) for the other parameters, the value at a solution of an explicit system, whose solvability is checked numerically
    ("at every parameter point we evaluated").
- No statement on the largest atom of a law, and no mention of bandits, in the text (text search of the PDF, 2026-12-30).

## Techniques

Polynomial majorants of an indicator (sum-of-squares certificates), matched with an extremal law in each regime.

## Where Incognita uses it

- `papers/P005-bounded-kurtosis/paper.tex` (version 2, 2026-12-30): Theorem 3.1(I) at $t=b(\kappa)$ and (IIIa) after `lem:atom` (the value is
  the $q_\kappa$ of P005; the lemma follows for $\kappa\le\kappa^{**}$), Assumption 2.1 in the appendix "Sources of the techniques". `DOSSIER.md` gives the derivation.
- `catalogue/attribution/P005.md`.
