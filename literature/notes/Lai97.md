# Lai97: On optimal stopping problems in sequential hypothesis testing

| | |
|---|---|
| Work | Tze Leung Lai, *On Optimal Stopping Problems in Sequential Hypothesis Testing*, Statistica Sinica 7(1), 33–51, 1997 |
| Identifiers | no DOI found (index.md); journal page www3.stat.sinica.edu.tw/statistica/j7n1/j7n12/j7n12.htm |
| Read | the journal PDF (www3.stat.sinica.edu.tw/statistica/oldpdf/A7n12.pdf, header "Statistica Sinica 7(1997), 33-51"), page images of pp. 33–39: abstract, §1 in full (§1.1–§1.3, (1.1)–(1.14)), the opening of §2 to (2.1). Not read in this session: §2 after (2.1), §3, references. pp. 47–51 were read on 2026-11-30 (index.md) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; earlier reading by Claude Opus 5.5 (owner's session, P009), 2026-11-30 (index.md) |

§1 is a survey: its displays report results of other authors. (1.9)–(1.11) are copied verbatim from the page
images, with the sentences that attribute them; the rest is summarised.

## Results

- **§1.1 (pp. 34–35), summary.** Optimality of the SPRT (Wald–Wolfowitz) through the auxiliary Bayes problem (1.1);
  Kiefer–Weiss problem (1.2) at a fixed parameter $\lambda$ of an exponential family $f_\theta(x)=e^{\theta x-\psi(\theta)}$;
  the 2-SPRT (1.3) and Lorden's (1976) result $E_\lambda T^*(B,B')-n(B,B')\to0$ as $\min(B,B')\to\infty$.
- **§1.2 (pp. 35–37), summary.** Bayes sequential tests of $H_0:\theta\le\theta_0$ versus $H_1:\theta\ge\theta_1$ (Sobel,
  Schwarz): the Bayes risk (1.4), Schwarz's limiting continuation region (1.5) and GLR stopping rule (1.6), the
  Kullback–Leibler number (1.7) $I(\theta,\lambda)=E_\theta\log(f_\theta(X_1)/f_\lambda(X_1))=(\theta-\lambda)\psi'(\theta)-(\psi(\theta)-\psi(\lambda))$,
  Wong's (1968) asymptotics of the Bayes risk (1.8); problems without an indifference zone (Chernoff, Moriguti–Robbins,
  Lai 1988a,b).
- **§1.3 (pp. 37–38), verbatim.** "To test a simple null hypothesis $H_0:f=f_0$ based on i.i.d. observations
  $X_1,X_2,\dots$ with a common density function $f$ with respect to some $\sigma$-finite measure $\nu$, suppose that
  one continues sampling until one has enough evidence against $H_0$, whereupon one rejects $H_0$. Assuming a simple
  alternative $f_1$ and a cost $c$ per observation under $f_1$, Chow, Robbins and Siegmund (1971), pages 107-108,
  showed that the optimal stopping rule that minimizes $P_0(T<\infty)+cE_1(T)$ is of the form
  (1.9) $\tau=\inf\big\{n\ge1:(\prod_{i=1}^nf_1(X_i))/(\prod_{i=1}^nf_0(X_i))\ge B\big\}$ ($\inf\emptyset=\infty$),
  which is the stopping rule of a one-sided SPRT. Choosing $B$ such that $P_0(\tau<\infty)=\alpha$, the stopping rule
  (1.9) also minimizes $E_1(T)$ among all stopping times $T$ with $P_0(T<\infty)\le\alpha$, by a
  Lagrange-multiplier-type argument."
  "[…] suppose that one has a parametric family of densities $\{f_\theta,\theta\in\Theta\}$ with respect to the measure
  $f_0d\nu$, where the parameter space $\Theta$ is some subset of the real line. To treat composite alternatives,
  Robbins (1970) proposed to generalize (1.9) to
  (1.10) $\tau_G=\inf\big\{n\ge1:\int_\Theta\prod_{i=1}^nf_\theta(X_i)dG(\theta)/\prod_{i=1}^nf_0(X_i)\ge B\big\}$,
  where $G$ is a probability measure on $\Theta$. Since $\{\prod_{i=1}^n(f_\theta(X_i)/f_0(X_i)),n\ge1\}$ is a martingale
  under $P_0$, so is $\{\int_\Theta\prod_{i=1}^n(f_\theta(X_i)/f_0(X_i))dG(\theta),n\ge1\}$ and therefore
  $P_0\{\tau_G<\infty\}=P_0\big\{\int_\Theta\prod_{i=1}^n(f_\theta(X_i)/f_0(X_i))dG(\theta)\ge B\text{ for some }n\ge1\big\}\le B^{-1}$,
  which gives a simple upper bound for the type I error $P_0\{\tau_G<\infty\}$ of the sequential mixture likelihood ratio
  test. For the case of an exponential family $f_\theta(x)=e^{\theta x-\psi(\theta)}$ and $\Theta$ a closed interval
  $[a,b]$ not containing 0, Pollak (1978) proved the following asymptotic optimality property of the rule (1.10) in
  which $G$ has a positive continuous density function on $[a,b]$ with respect to Lebesgue measure: As $B\to\infty$,
  (1.11) $\sup_{a\le\theta\le b}I(\theta,0)E_\theta(\tau_G)=\log B+(\log\log B)/2+O(1)$
  $=\inf\big\{\sup_{a\le\theta\le b}I(\theta,0)E_\theta(T):T\text{ is a stopping time and }P_0(T<\infty)\le B^{-1}\big\}+O(1)$,
  where $I(\theta,\lambda)$ denotes the Kullback-Leibler information number (1.7)."
- **§1.3, after (1.11) (p. 38), summary.** Pollak's proof uses bounds in the Bayes problem of minimising
  $\omega\int_a^bcE_\theta(T)dG(\theta)+(1-\omega)P_0(T<\infty)$. Lerche (1986b), without separating the alternatives
  from the null, for the drift of a Wiener process with cost $c\mu^2$ and a normal prior (1.12): the Bayes risk of a
  mixture test (1.14) is minimal up to $o(c)$, with the expansion (1.13); also for a half-normal prior.

## Techniques

- The type I error bound of (1.10): the mixture of the likelihood ratios is a $P_0$-martingale, hence the maximal
  (Ville) inequality $P_0\{\tau_G<\infty\}\le B^{-1}$ (p. 37), credited to Robbins (1970).
- The optimality (1.11) is reported from Pollak (1978) (a Bayes problem with a prior mixing the null and the
  alternatives); Lai97 gives no proof of it.

## Where Incognita uses it

`papers/P009-regret-beyond-log/`: the related work on tests of power one ("see also [Lai97, Section 1.3]" after
the $\log B+\frac12\log\log B+O(1)$ of [Pol78, Theorem 1] and the mixture rules of Rob70). The source agrees: (1.11)
reports Pollak's theorem with the same constants, for $\Theta=[a,b]$ not containing $0$ and a positive continuous
mixing density. See [notes/Pol78.md](Pol78.md) for the statement in the original. Version 3 (2026-12-28) also cites §1.3 for the
optimality of the one-sided SPRT among the stopping times with $P_0(T<\infty)\le\alpha$.
