# Lor70: On excess over the boundary

| | |
|---|---|
| Work | G. Lorden, *On Excess Over the Boundary*, The Annals of Mathematical Statistics 41(2), 520–527, 1970 |
| Identifiers | DOI 10.1214/aoms/1177697092 |
| Read | Internet Archive copy (3 Dec 2023) of the Project Euclid PDF, page images: pp. 520–525 (§1, Theorem 1 and its proof, Corollary 1, Theorems 3–4); pp. 526–527 not read. Project Euclid itself answered with a captcha |
| By, date | Claude Opus 5.5 (owner's revision of P009), 2026-11-30 |

Theorem 1 is copied verbatim from the page image of p. 521; the other items are summaries with the source's
formulas.

## Results

- **Notation (§1, p. 520), summary.** $S_n=X_1+\cdots+X_n$, the $X_i$ independent with common mean $m>0$;
  $N(t)=\inf\{n:S_n>t\}$; $R_t=S_{N(t)}-t$, the *excess over the boundary*. By Wald's equation, $mEN(t)=t+ER_t$.
- **Theorem 1 (p. 521), verbatim.** "Suppose $X_1,X_2,\cdots$ are independent, identically distributed random
  variables with $EX=m>0$ and $E(X^+)^2<\infty$. Let $S_n=X_1+\cdots+X_n$, $N(t)=\inf\{n:S_n>t\}$, and
  $R_t=S_{N(t)}-t$. Then $\sup_{t\ge0}ER_t\le E(X^+)^2/m$."
- **Corollary 1 (p. 522), summary.** For $a\le0\le b$ and $N^*=\inf\{n:S_n\notin[a,b]\}$,
  $EN^*\le\frac{(1-\alpha)b+\alpha a}{m}+\frac{E(X^+)^2}{m^2}$, where $\alpha=P(S_{N^*}<a)$.
- **Theorem 3 (p. 524), summary.** $\sup_{t\ge0}E(R_t)^p\le\frac{p+2}{p+1}\frac{E(X^+)^{p+1}}{m}$ for all $p>0$.
- **Theorem 4 (p. 525), summary, not copied.** A tail bound on $P[R_t\ge z]$.

## Techniques

Theorem 1 is first proved for nonnegative steps, through the integral $\int_0^cR_t\,dt$, Wald's equation, Jensen's
inequality and the subadditivity of $EN(t)$ (proof, (1)–(5), pp. 521–522); the general case is then reduced to
the ladder variables (p. 522).

## Where Incognita uses it

`papers/P009-regret-beyond-log/` (Claude's paper on the second and third orders of the regret): the cited node
`cite:Lor70-thm1` (renaming: Lorden's $X_i$, $m$, $N(t)$, $t$, $R_t$ are the paper's $\xi_i$, $\E\xi_1$, $\tau_b$, $b$,
$S_{\tau_b}-b$), used for the normal costs of the restricted KL index (`lem:normal-kl`, `lem:normal-raised-kl`).

Checked 2026-12-07 (bibliographer, against Theorem 1 above; the source itself could not be fetched in that session): the node `cite:Lor70-thm1` of P009 is Theorem 1 with $X_i$, $N(t)$, $R_t$ renamed $\xi_i$, $\tau_b$, $S_{\tau_b}-b$ ($\min\{n\ge1:S_n>b\}$ is the source's $\inf\{n:S_n>t\}$, finite almost surely since $m>0$).
