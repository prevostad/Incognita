# vEH14: Rényi divergence and Kullback–Leibler divergence

| | |
|---|---|
| Work | T. van Erven, P. Harremoës, *Rényi Divergence and Kullback-Leibler Divergence*, IEEE Transactions on Information Theory 60(7), 3797–3820, 2014 |
| Identifiers | DOI 10.1109/TIT.2014.2320500, arXiv 1206.2459 |
| Read | arXiv PDF, text layer: Theorem 3 with its proof, Theorems 4–5, §V-A up to Corollary 2 (Theorem 30, (51)–(54), Remark 3), Theorem 31. The journal version not compared |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

- **Theorem 3 (Increasing in the Order).** "For $\alpha\in[0,\infty]$ the Rényi divergence $D_\alpha(P\|Q)$ is nondecreasing in $\alpha$. On
  $\mathcal A=\{\alpha\in[0,\infty]\mid0\le\alpha\le1$ or $D_\alpha(P\|Q)<\infty\}$ it is constant if and only if $P$ is the conditional
  distribution $Q(\cdot\mid A)$ for some event $A\in\mathcal F$."
- **Theorem 4.** $D_0(P\|Q)=-\ln Q(p>0)$. **Theorem 5.** $D_1(P\|Q)=D(P\|Q)$.
- **(51).** "$p_\alpha=\frac{q^{1-\alpha}p^\alpha}{\int q^{1-\alpha}p^\alpha d\mu}$", the density of $P_\alpha$.
- **Theorem 30.** "For any simple order $\alpha$, $(1-\alpha)D_\alpha(P\|Q)=\inf_R\{\alpha D(R\|P)+(1-\alpha)D(R\|Q)\}$, (52) with the convention that
  $\alpha D(R\|P)+(1-\alpha)D(R\|Q)=\infty$ if it would otherwise be undefined. Moreover, if the distribution $P_\alpha$ with density (51) is well
  defined and $\alpha\in(0,1)$ or $D(P_\alpha\|P)<\infty$, then the infimum is uniquely achieved by $R=P_\alpha$."
- **(53)** (proof of Theorem 30): $\alpha D(R\|P)+(1-\alpha)D(R\|Q)=D(R\|P_\alpha)-\ln\int p^\alpha q^{1-\alpha}d\mu$.
- **Remark 3**: Theorem 30 was proved for finite sets by Shayevitz (their [17]); (53) was used by Csiszár (their [51]).

With $\alpha=\frac12$ and $\mathrm{Ch}_{1/2}(P,Q)=-\ln\int\sqrt{pq}\,d\mu=\frac12D_{1/2}(P\|Q)$ (our remark): (53) at $R=P_{1/2}$ is
$D(P_{1/2}\|P)+D(P_{1/2}\|Q)=2\mathrm{Ch}_{1/2}$, (53) at $R=P$ is $D(P\|Q)=2D(P\|P_{1/2})+2\mathrm{Ch}_{1/2}$, and Theorem 3 between the orders
$\frac12$ and $1$ is $2\mathrm{Ch}_{1/2}\le D(P\|Q)$ with its case of equality.

## Where Incognita uses it

The attribution audit of P012 (`catalogue/attribution/P012.md`): lem:midpoint, lem:chernoff (ii), the comparison of thm:fluct. Cited by P012 from version 2 on.
